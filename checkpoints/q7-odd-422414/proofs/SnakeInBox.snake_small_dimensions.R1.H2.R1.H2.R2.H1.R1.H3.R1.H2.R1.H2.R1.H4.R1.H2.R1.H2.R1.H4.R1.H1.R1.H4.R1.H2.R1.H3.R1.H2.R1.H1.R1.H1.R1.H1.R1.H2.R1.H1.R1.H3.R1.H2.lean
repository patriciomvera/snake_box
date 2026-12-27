import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2543664 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63227757764691) (lf 141838208024582) (lf 141838208024582)) (node (lf 120409073868939) (lf 196819561496614) (lf 120409073868939) (lf 120409073868939)) (node (lf 97318323159184) (lf 136905573990584) (lf 97318323159184) (lf 97318323159184)) (node (lf 68723570860061) (lf 3440975) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11476885643) (lf 16443449557) (lf 11476885643) (lf 11476885643)) (node (lf 160532187676712) (lf 1941613) (lf 160532187676712) (lf 160532187676712)) (node (lf 12685058227) (lf 210015311609918) (lf 12685058227) (lf 12685058227)) (node (lf 516155) (lf 3244397) (lf 516155) (lf 516155))) (node (node (lf 10403111059) (lf 136903762043081) (lf 10403111059) (lf 10403111059)) (node (lf 15637815465) (lf 134706483716307) (lf 15637815465) (lf 15637815465)) (node (lf 1515577) (lf 3490077) (lf 1515577) (lf 1515577)) (node (lf 1630279) (lf 3187075) (lf 1630279) (lf 1630279))) (node (node (lf 14429642887) (lf 121510733455517) (lf 14429642887) (lf 14429642887)) (node (lf 15906250925) (lf 139104933028083) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455804051498) (lf 3440955) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119860459298954) (lf 133053390143546) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 9799024774) (lf 133605092925651) (lf 9799024774) (lf 9799024774)) (node (lf 10478164998020038606860) (lf 991337) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 32439284424723) (lf 14020102025498824769596) (lf 32439284424723) (lf 32439284424723)) (node (lf 103916399665309) (lf 3424599) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 918820095555379338) (lf 12617996333166656798742) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12081004712) (lf 16980484301) (lf 12081004712) (lf 12081004712)) (node (lf 16443220149) (lf 1056833) (lf 16443220149) (lf 16443220149)) (node (lf 11806492703664705601592) (lf 3482023) (lf 11806492703664705601592) (lf 11806492703664705601592))) (node (node (lf 14161240211) (lf 12765570287955624935450) (lf 14161240211) (lf 14161240211)) (node (lf 1400875) (lf 134156727894226) (lf 1400875) (lf 1400875)) (node (lf 3825655849) (lf 3359023) (lf 3825655849) (lf 3825655849)) (node (lf 13423403142) (lf 3359103) (lf 13423403142) (lf 13423403142))) (node (node (lf 3825377289) (lf 139103053717661) (lf 3825377289) (lf 3825377289)) (node (lf 1360121175547920398) (lf 139104933028021) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 103916399648939) (lf 3375425) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738507) (lf 136352327729216) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13355835527) (lf 133605361344659) (lf 13355835527) (lf 13355835527)) (node (lf 1269903) (lf 1941731) (lf 1269903) (lf 1269903)) (node (lf 102816619585683) (lf 139104127525053) (lf 102816619585683) (lf 102816619585683)) (node (lf 139101174472885) (lf 3440987) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 139279) (lf 118761685926038) (lf 139279) (lf 139279)) (node (lf 100616656707719) (lf 1657395038865129552) (lf 100616656707719) (lf 100616656707719)) (node (lf 11437260579116744491030) (lf 3449251) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12953559217) (lf 3424627) (lf 12953559217) (lf 12953559217))) (node (node (lf 5704491029) (lf 120410684874907) (lf 5704491029) (lf 5704491029)) (node (lf 12550758539) (lf 2007157) (lf 12550758539) (lf 12550758539)) (node (lf 136901614297269) (lf 3506479) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564270279) (lf 3473791) (lf 14564270279) (lf 14564270279))) (node (node (lf 12550643867) (lf 1135028616763703452) (lf 12550643867) (lf 12550643867)) (node (lf 4362477613) (lf 1135043461982617780) (lf 4362477613) (lf 4362477613)) (node (lf 103366643826858) (lf 3522881) (lf 103366643826858) (lf 103366643826858)) (node (lf 14832738445) (lf 2031736) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 1140924423) (lf 14564368595) (lf 1140924423) (lf 1140924423)) (node (lf 1581213) (lf 15906463915) (lf 1581213) (lf 1581213)) (node (lf 837769598330101906) (lf 139104060407996) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 4362592315) (lf 3309923) (lf 4362592315) (lf 4362592315))) (node (node (lf 10035389090457605750796) (lf 8120901719) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879653543) (lf 1990771) (lf 11879653543) (lf 11879653543)) (node (lf 101167352135846) (lf 3375377) (lf 101167352135846) (lf 101167352135846)) (node (lf 1679561) (lf 3408249) (lf 1679561) (lf 1679561))) (node (node (lf 12282159251) (lf 120410617757850) (lf 12282159251) (lf 12282159251)) (node (lf 7315234829) (lf 68727329415253) (lf 7315234829) (lf 7315234829)) (node (lf 136902151184565) (lf 3424567) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107537483) (lf 1179664) (lf 6107537483) (lf 6107537483))) (node (node (lf 14698111123) (lf 778327) (lf 14698111123) (lf 14698111123)) (node (lf 4362477613) (lf 13872528070709319761976) (lf 4362477613) (lf 4362477613)) (node (lf 1548349) (lf 3293509) (lf 1548349) (lf 1548349)) (lf 663629)))) (node (node (node (node (lf 1138823) (lf 63228026200147) (lf 1138823) (lf 1138823)) (node (lf 8043618171440365453450) (lf 196819561267238) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466419) (lf 136904768684216) (lf 1466419) (lf 1466419)) (node (lf 68723839311901) (lf 3457359) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7453250302387237781643) (lf 16443482325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417385) (lf 8389501005) (lf 1417385) (lf 1417385)) (node (lf 16443154611) (lf 1056893) (lf 16443154611) (lf 16443154611)) (node (lf 516151) (lf 3375473) (lf 516151) (lf 516151))) (node (node (lf 12013723795) (lf 119311374647496) (lf 12013723795) (lf 12013723795)) (node (lf 12416524425) (lf 134706483716275) (lf 12416524425) (lf 12416524425)) (node (lf 3825655861) (lf 3178789) (lf 3825655861) (lf 3825655861)) (node (lf 598087) (lf 3375485) (lf 598087) (lf 598087))) (node (node (lf 14429905047) (lf 139103053766861) (lf 14429905047) (lf 14429905047)) (node (lf 15906218125) (lf 139104664576213) (lf 15906218125) (lf 15906218125)) (node (lf 11584834534455804051482) (lf 3473723) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1679437) (lf 136351925076026) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1105927) (lf 133605361377491) (lf 1105927) (lf 1105927)) (node (lf 121508719730843) (lf 860233) (lf 121508719730843) (lf 121508719730843)) (node (lf 63225878470707) (lf 14020102025498287898684) (lf 63225878470707) (lf 63225878470707)) (node (lf 139100906021045) (lf 3490135) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 918828892453732493) (lf 12617996332616565440534) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1368103) (lf 16980484269) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 3162371) (lf 1499191) (lf 1499191)) (node (lf 11806492703664705601584) (lf 3539313) (lf 11806492703664705601584) (lf 11806492703664705601584))) (node (node (lf 14161436819) (lf 121510733439179) (lf 14161436819) (lf 14161436819)) (node (lf 3959775243) (lf 134156727894194) (lf 3959775243) (lf 3959775243)) (node (lf 8120639543) (lf 3408175) (lf 8120639543) (lf 8120639543)) (node (lf 1646665) (lf 3383707) (lf 1646665) (lf 1646665))) (node (node (lf 5973155849) (lf 139103053652125) (lf 5973155849) (lf 5973155849)) (node (lf 1360121175547887630) (lf 1135043461982863540) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 103916399648923) (lf 3408193) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906480331) (lf 1753174) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 11208417415) (lf 981902380739747986) (lf 11208417415) (lf 11208417415)) (node (lf 1237135) (lf 1941707) (lf 1237135) (lf 1237135)) (node (lf 133603213631667) (lf 139104597410012) (lf 133603213631667) (lf 133603213631667)) (node (lf 139101174472877) (lf 3490139) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 9731956875) (lf 118761685827734) (lf 9731956875) (lf 9731956875)) (node (lf 11275657350) (lf 1657395038865129520) (lf 11275657350) (lf 11275657350)) (node (lf 101717107957927) (lf 3482023) (lf 101717107957927) (lf 101717107957927)) (node (lf 12953526449) (lf 3342709) (lf 12953526449) (lf 12953526449))) (node (node (lf 1237015) (lf 120960977617098) (lf 1237015) (lf 1237015)) (node (lf 102266125508746) (lf 68727597867123) (lf 102266125508746) (lf 102266125508746)) (node (lf 106115288719529) (lf 3522863) (lf 106115288719529) (lf 106115288719529)) (node (lf 15638012103) (lf 3506559) (lf 15638012103) (lf 15638012103))) (node (node (lf 14698127515) (lf 1135028616763637916) (lf 14698127515) (lf 14698127515)) (node (lf 4362477609) (lf 13872528070710125199448) (lf 4362477609) (lf 4362477609)) (node (lf 103366643826842) (lf 3547567) (lf 103366643826842) (lf 103366643826842)) (node (lf 1504253957957566534) (lf 2064508) (lf 1504253957957566534) (lf 1504253957957566534)))) (node (node (node (lf 4899086345) (lf 14832804051) (lf 4899086345) (lf 4899086345)) (node (lf 1581201) (lf 1859787) (lf 1581201) (lf 1581201)) (node (lf 1089971177462849682) (lf 1056863) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 4362592311) (lf 3424615) (lf 4362592311) (lf 4362592311))) (node (node (lf 10035389090457605750792) (lf 8120901717) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416524455) (lf 64329148555315) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135830) (lf 3490065) (lf 101167352135830) (lf 101167352135830)) (node (lf 1745097) (lf 3424633) (lf 1745097) (lf 1745097))) (node (node (lf 14429642899) (lf 1810525) (lf 14429642899) (lf 14429642899)) (node (lf 11879686315) (lf 68727329415221) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184553) (lf 3473719) (lf 136902151184553) (lf 136902151184553)) (node (lf 6107521035) (lf 1277980) (lf 6107521035) (lf 6107521035))) (node (node (lf 12550627467) (lf 1859683) (lf 12550627467) (lf 12550627467)) (node (lf 4362477609) (lf 136905641107641) (lf 4362477609) (lf 4362477609)) (node (lf 35738222026805) (lf 3342661) (lf 35738222026805) (lf 35738222026805)) (lf 663625)))) (node (node (node (node (lf 1204359) (lf 63228026183699) (lf 1204359) (lf 1204359)) (node (lf 10478020865789331144716) (lf 196819158614054) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 32439284441139) (lf 2072701) (lf 32439284441139) (lf 32439284441139)) (node (lf 106115557187757) (lf 3490127) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 15944059559947) (lf 1761367) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482921) (lf 8389500973) (lf 1482921) (lf 1482921)) (node (lf 12685090997) (lf 8658067521) (lf 12685090997) (lf 12685090997)) (node (lf 1581121) (lf 3441009) (lf 1581121) (lf 1581121))) (node (node (lf 14161207443) (lf 136354006204616) (lf 14161207443) (lf 14161207443)) (node (lf 15637881001) (lf 134706483585203) (lf 15637881001) (lf 15637881001)) (node (lf 4362543159) (lf 3309861) (lf 4362543159) (lf 4362543159)) (node (lf 712775) (lf 3391869) (lf 712775) (lf 712775))) (node (node (lf 118209782145159) (lf 121510733389981) (lf 118209782145159) (lf 118209782145159)) (node (lf 8707709976289488486540) (lf 139104664576181) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 11584834534455803985946) (lf 3506491) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7315529805) (lf 117660629778496) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 10134610055) (lf 120410953375891) (lf 10134610055) (lf 10134610055)) (node (lf 14832607389) (lf 136904835670185) (lf 14832607389) (lf 14832607389)) (node (lf 102816619602099) (lf 139104664527037) (lf 102816619602099) (lf 102816619602099)) (node (lf 139100906021037) (lf 3359067) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1171471) (lf 119311441748119) (lf 1171471) (lf 1171471)) (node (lf 335911) (lf 15906480301) (lf 335911) (lf 335911)) (node (lf 11437260579666835947558) (lf 3293443) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 11806492703664705568816) (lf 3359091) (lf 11806492703664705568816) (lf 11806492703664705568816))) (node (node (lf 1946329107) (lf 121510733439131) (lf 1946329107) (lf 1946329107)) (node (lf 102815948431499) (lf 134156727763122) (lf 102815948431499) (lf 102815948431499)) (node (lf 8120705081) (lf 3440943) (lf 8120705081) (lf 8120705081)) (node (lf 7047028745) (lf 3408255) (lf 7047028745) (lf 7047028745))) (node (node (lf 1269787) (lf 1135028616763703500) (lf 1269787) (lf 1269787)) (node (lf 1360121175145234446) (lf 1117027414004367540) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 103916399583387) (lf 3440961) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832771277) (lf 1785946) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 13355901063) (lf 1089990970819895442) (lf 13355901063) (lf 13355901063)) (node (lf 10335993998) (lf 1941675) (lf 10335993998) (lf 10335993998)) (node (lf 133602945163411) (lf 139104597409980) (lf 133602945163411) (lf 133602945163411)) (node (lf 139101174472861) (lf 3318163) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 9731956871) (lf 118211594469526) (lf 9731956871) (lf 9731956871)) (node (lf 1384489) (lf 1657395038864932912) (lf 1384489) (lf 1384489)) (node (lf 101717107957911) (lf 3547567) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115490054320) (lf 3252619) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 3691175955) (lf 990912328639266970) (lf 3691175955) (lf 3691175955)) (node (lf 1417261) (lf 66528306159701) (lf 1417261) (lf 1417261)) (node (lf 136902151184567) (lf 3359031) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638143177) (lf 3539327) (lf 15638143177) (lf 15638143177))) (node (node (lf 120409073885339) (lf 1135028616360984732) (lf 120409073885339) (lf 120409073885339)) (node (lf 532529) (lf 13872528070710125199416) (lf 532529) (lf 532529)) (node (lf 103366643761306) (lf 3178821) (lf 103366643761306) (lf 103366643761306)) (lf 1504253957957566478))) (node (node (node (lf 11476787339) (lf 16443416787) (lf 11476787339) (lf 11476787339)) (node (lf 12953297041) (lf 1859755) (lf 12953297041) (lf 12953297041)) (node (lf 1089973376486105234) (lf 1056831) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 532543) (lf 3457383) (lf 532543) (lf 532543))) (node (node (lf 7674638247921714299016) (lf 8120901705) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 15637749927) (lf 64329148424243) (lf 15637749927) (lf 15637749927)) (node (lf 101167352037526) (lf 3522833) (lf 101167352037526) (lf 101167352037526)) (node (lf 1745101) (lf 3449251) (lf 1745101) (lf 1745101))) (node (node (lf 118209782145171) (lf 68725718605853) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992683) (lf 68727597867061) (lf 12684992683) (lf 12684992683)) (node (lf 864792845495992488) (lf 3359035) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14698520779) (lf 1490998) (lf 14698520779) (lf 14698520779))) (node (node (lf 14698111115) (lf 23757471843) (lf 14698111115) (lf 14698111115)) (node (lf 106114751766673) (lf 136905574121688) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738222026781) (lf 3375433) (lf 35738222026781) (lf 35738222026781)) (lf 663569)))) (node (node (node (node (lf 1204363) (lf 120410953392339) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606868) (lf 1908841) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 63225610018867) (lf 14020102025498824900700) (lf 63225610018867) (lf 63225610018867)) (node (lf 139101174472891) (lf 3539279) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 24740957921293) (lf 12617996333166656897094) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482925) (lf 1639378441399271468) (lf 1482925) (lf 1482925)) (node (lf 16443187381) (lf 1056889) (lf 16443187381) (lf 16443187381)) (node (lf 96718788228421268288241712) (lf 3457393) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 12013756563) (lf 12765570287955625000986) (lf 12013756563) (lf 12013756563)) (node (lf 15637749897) (lf 133605898215603) (lf 15637749897) (lf 15637749897)) (node (lf 66524816023607) (lf 3326245) (lf 66524816023607) (lf 66524816023607)) (node (lf 118210990497927) (lf 3416479) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 3825393685) (lf 139103053766813) (lf 3825393685) (lf 3825393685)) (node (lf 1360121175547920422) (lf 139104933028053) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 11584834533905444192282) (lf 3522875) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315496973) (lf 1572928) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 11208351879) (lf 133605092909203) (lf 11208351879) (lf 11208351879)) (node (lf 1269911) (lf 15638003880) (lf 1269911) (lf 1269911)) (node (lf 133602945179827) (lf 139104664395965) (lf 133602945179827) (lf 133602945179827)) (node (lf 139100906021021) (lf 3391835) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1140973575) (lf 118761685926086) (lf 1140973575) (lf 1140973575)) (node (lf 450599) (lf 138554371571884) (lf 450599) (lf 450599)) (node (lf 11437260579666835947542) (lf 3350935) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12953559225) (lf 3391859) (lf 12953559225) (lf 12953559225))) (node (node (lf 3557007381) (lf 121510733373595) (lf 3557007381) (lf 3557007381)) (node (lf 12550774955) (lf 133605831098546) (lf 12550774955) (lf 12550774955)) (node (lf 106115288719541) (lf 3457327) (lf 106115288719541) (lf 106115288719541)) (node (lf 99135754527527676485877768) (lf 3441023) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 50031738724379) (lf 995415378645057692) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450033) (lf 1135041812513849524) (lf 1450033) (lf 1450033)) (node (lf 102816351084699) (lf 3473729) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906611405) (lf 1982578) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13356032135) (lf 7852466261) (lf 13356032135) (lf 13356032135)) (node (lf 1286289) (lf 15906660523) (lf 1286289) (lf 1286289)) (node (lf 133603213598867) (lf 139104597278908) (lf 133603213598867) (lf 133603213598867)) (node (lf 9298010295745849426076) (lf 3514795) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 79174434898054) (lf 1777753) (lf 79174434898054) (lf 79174434898054)) (node (lf 7046766601) (lf 1657395038596497456) (lf 7046766601) (lf 7046766601)) (node (lf 828762948696850582) (lf 3383707) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 178126521466952) (lf 3375481) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 3691175943) (lf 120960977551514) (lf 3691175943) (lf 3691175943)) (node (lf 7315234859) (lf 66528306159669) (lf 7315234859) (lf 7315234859)) (node (lf 136901614297257) (lf 3408183) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663051) (lf 105562780467216) (lf 1663051) (lf 1663051))) (node (node (lf 12550627475) (lf 778331) (lf 12550627475) (lf 12550627475)) (node (lf 401425) (lf 13872528070710125068344) (lf 401425) (lf 401425)) (node (lf 102816283967642) (lf 3227973) (lf 102816283967642) (lf 102816283967642)) (lf 1504253957957533710))) (node (node (node (lf 13624270987) (lf 14832836821) (lf 13624270987) (lf 13624270987)) (node (lf 12886179984) (lf 129757540335786) (lf 12886179984) (lf 12886179984)) (node (lf 12416622771) (lf 778303) (lf 12416622771) (lf 12416622771)) (node (lf 4228341815) (lf 3539303) (lf 4228341815) (lf 4228341815))) (node (node (lf 3422773267) (lf 136903762043093) (lf 3422773267) (lf 3422773267)) (node (lf 12416589993) (lf 1666395641519685682) (lf 12416589993) (lf 12416589993)) (node (lf 100617260679318) (lf 3375389) (lf 100617260679318) (lf 100617260679318)) (node (lf 14228750536) (lf 3539321) (lf 14228750536) (lf 14228750536))) (node (node (lf 12282159239) (lf 139103053766869) (lf 12282159239) (lf 12282159239)) (node (lf 15906218155) (lf 13724936101522781667380) (lf 15906218155) (lf 15906218155)) (node (lf 1116998273120764072) (lf 3391803) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 14698504331) (lf 1523770) (lf 14698504331) (lf 14698504331))) (node (node (lf 14698373275) (lf 1982691) (lf 14698373275) (lf 14698373275)) (node (lf 106114751733905) (lf 136905574121656) (lf 106114751733905) (lf 106114751733905)) (node (lf 68723839311931) (lf 3359055) (lf 68723839311931) (lf 68723839311931)) (lf 1728595)))))
set_option maxRecDepth 65536 in
private def p2543664 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a1fac0f707b1 0xfc21fbc0f701ea 0xf2c1b443f98512 0xdc619a837087f7) (w 0xdb41ddc3bd0775 0xffe1e5834887fb 0xc82200c28905e5 0xeda19bc3370792)) (q (w 0xf2c1e444038796 0xd761e5835c880b 0x4ea203c3330739 0x10141db44098176) (w 0xfec1a444058642 0x100e20183548693 0xf24205c3cb0745 0xcee1cb833a881b))) (q (q (w 0x6b2207c11302e1 0xf4c190441181ea 0x45e08b800887a7 0x4b2209c0630129) (w 0x49c1784415828e 0x106608f8118882f 0x6aa20dc35d06d1 0xea41c1441d8332)) (q (w 0xc840fb83d10707 0xe161cb83848753 0xcc41ac441f86a2 0xd661e5838c8663) (w 0xfca1c6c3c706bd 0xcbc1bd4421864a 0xc82211c347036e 0xccc1a743cf879e)))) (q (q (q (w 0x109613c83ea869f 0x109e03c807d0011 0xd561b483cb06a9 0xd4a1c4c3bd0711) (w 0x98c0df4353866a 0xf161e383c48853 0xf741f3814707e1 0x28419783468857)) (q (w 0xd1e1708300865f 0x22216c07f0129 0xf72217c07b00ee 0xd5a218c3e70336) (w 0x4c40b18433871a 0x10de1e5837e886b 0xfa21c7c3c7071d 0xfc21f4c3270652))) (q (q (w 0xfec1e44439864e 0xe9a1e4c3210356 0x9741f643fb8666 0xbda21dc3db07e6) (w 0xef41d8443d85a6 0xeb61e583ac8763 0xf1c1ab43cb8746 0xedc17c443f875e)) (q (w 0x47c09281728883 0xc1c1e283b88887 0x6a420d8162860f 0x111613b83ec8773) (w 0xd0c195c3c10655 0xeba1a1c0a10002 0x100c09643af878e 0x100e1d683b68783))))) (q (q (q (q (w 0x6aa0a5c14b07e1 0xd2a1a4c0e90692 0x592223c35f078e 0xc6c0bf81a90836) (w 0x65c0da441b863e 0x112605780ec832f 0xc2219ac33506cd 0xccc1ad436785a6)) (q (w 0x4b421f82be8897 0x11061448440887f 0xdfa226c28905f1 0xccc1b7437f8816) (w 0xc6c0be83b88667 0xfe415943b9863e 0xcce19983a68817 0x10a21d3c4330259))) (q (q (w 0xc7c224425f84be 0x10ce11082ec8853 0xd560d48355025d 0xe72224c24d02e9) (w 0xc7c142812d0896 0x112e1118318873b 0x722226c31b0899 0x8d4118844f83a2)) (q (w 0xe6e1de839a88a3 0x8d21dec4090165 0x6fa204c013002e 0x5c1194453843e) (w 0x1e603c809488ab 0x100e17b8403057d 0x9fc14f445785a6 0xc0c09382ee88b3)))) (q (q (q (w 0xb4417e445b85fa 0xc04062828e88bb 0x77c12c445f85fa 0x118e1de813e88c3) (w 0x6dc000832b06e9 0x41408483428657 0x119613d82ca86eb 0x5da233c113027d)) (q (w 0x6140ba44698226 0x108e21180a088d7 0x9ca236c2e10625 0x95a138c271037a) (w 0xbf2139c26303ba 0xc02237c28d0482 0xf2062c2fd018a 0xb3a01ec1ed03e2))) (q (q (w 0xe3c1e641ed8226 0x7640ed832a88e3 0x48c16282ec83b3 0xcae068846883b7) (w 0xc82239c0b90165 0xdec0db43cd879a 0xe2e1cb838a86f7 0x8c223ac0d1022d)) (q (w 0x58a00ac22f002a 0xf4419044778302 0x540e4822e87a3 0x4ec00980b288f3) (w 0x1034190447b8272 0x11f6022813a881b 0xf321bbc377036d 0x4ea1afc35f078e)))))) (q (q (q (q (q (w 0x2f414743c785f6 0x11fe1688308817b 0x6da240c2450461 0xe5c1c941b786f2) (w 0xe4e10f825286f3 0x91a1afc35f02c5 0x11c6037832108e2 0x6b2241c0370129)) (q (w 0x5541804485828a 0x6960d283f6890f 0x1052193c3270801 0x67c21a44018336) (w 0x61968000833f 0x73a050c3450141 0xf5419041cf86fa 0xcb61cb83408643))) (q (q (w 0xdda19ec3730679 0xe540004341876a 0x6de1ca81b68003 0x11da0edc21d03b5) (w 0x12c165434580de 0x11ca1b9c2c90426 0xdde09d813900be 0xdf6002804508c5)) (q (w 0xe56165821d059d 0xe5e02f80590011 0xbe2109c0450425 0xb321dac1ad07fa) (w 0xff608183d583fe 0x4ea20ac10308c9 0xc6221ac11500b2 0x8140ec4465830e)))) (q (q (q (w 0x5c403b811a83b3 0x56c054420582ea 0xaf4123415b82b2 0x108a15ec309068a) (w 0xea2152c2a50546 0xb441804345838a 0x5fc1e443a98282 0x97403782bc88e7)) (q (w 0x6b419982b6857b 0xdf6025837c8667 0x6fa23bc0110469 0x852244c26904d6) (w 0x122e119822f008a 0x82617182090591 0x8ca171c2e50595 0x77c12b42e58382))) (q (q (w 0x5d2040c081091b 0x45c0bb448f830e 0x12461b481ac822f 0x7e60fc82a30561) (w 0x6fa151c1130271 0x6d2130c26504c2 0x47c08e426582aa 0x6fa158c13f027a)) (q (w 0x34a11fc241047e 0x54417f44938042 0x63418c449585d2 0x5b414f44978556) (w 0x77413982a90632 0x126609482ee82db 0xb2a0ecc20303b1 0x33c0b84203878e))))) (q (q (q (q (w 0x84416743c78226 0x126e12f846c8423 0x7ae0f781eb04a5 0x8fa129c26308d9) (w 0x5ca0f5c20b03d6 0x7ac129449d8226 0x63c13741eb847e 0x94e170846d062a)) (q (w 0x6d224fc27b053d 0x44c23d44a1830a 0xaf60c082bc8947 0x117a252c0c1051d) (w 0xc52253c1bb05ce 0x64405444a98556 0x6ec13744ab8326 0x3e407d832e895b))) (q (q (w 0x3ee0f4845281f3 0x83e107805d0461 0x1102257c2190429 0xba41804441866e) (w 0x12ce11082ee8963 0x16408e44b585fe 0x91a25bc139027a 0x11400444b980de)) (q (w 0x18404a40458026 0x12f606881768977 0x28607880f30141 0xb2203ac07502e9) (w 0x84a078c2210432 0xa241da40f38432 0x10412c421381ea 0xed615082b484b3)))) (q (q (q (w 0x11611780450465 0xfca03cc05b00f1 0x98412f83db0302 0x2641f34261888a) (w 0x98412b44bf87b6 0x5141aa4261888a 0x5f41aac31f0636 0x12be25782328983)) (q (w 0xb3a261c0430011 0x40c08583ef0416 0xbec0e38244859f 0xb2411a82310442) (w 0x4fc09e811d0416 0x109c22244c580c2 0xfc40a5843c884f 0x5141ee443d8636))) (q (q (w 0x2840658000828b 0xdc419a81a702ca 0xe741cf8109020a 0x2bc18f831b050a) (w 0x2861d381628003 0x2bc000827b059e 0xc7c11a81c1028a 0x600583dd084a)) (q (w 0x9fc14f81fd0769 0x111c0b040cb8636 0xfd405780ea820b 0xa3c17f4109863e) (w 0x2ec08e813a82cb 0x69e15880b3014a 0xfd407a809b07cd 0xc540f7826e84f7))))))) (q (q (q (q (q (q (w 0xa1c14042cf862e 0xe76085812c866b 0x8ca1cfc0f50909 0x21d3c1d503a6) (w 0x58c08583ef0416 0x5f40d5836906ba 0x109c036831f0636 0x1cc1ed807f07be)) (q (w 0x422000c12b088a 0x32a084c3d90062 0x127a065c2510416 0x70411f828503ba) (w 0xfe406582350462 0xa8415b84450192 0x26c1ec81fd056a 0x59a065c27b0636))) (q (q (w 0x2dc05780cb06ea 0xadc15a80d9004a 0xcec1d180390076 0xd441ff838d0736) (w 0x7f4084834b069a 0xf9c04d83d90062 0xc7c18d827b0002 0xf7c213800b00da)) (q (w 0x25403983db00fe 0xa6c1c94001888a 0x71c1f38155048a 0x8d411884c50772) (w 0x82c08781030282 0x2e158813f027a 0xd8c17f83fb0815 0x6040dc8163017a)))) (q (q (q (w 0xa7c1f982a1055e 0x48409180d3062e 0x40c08e8133014e 0x9ec1ef831f0636) (w 0x84c1f840b784fe 0xc6c0a7815107ce 0x3aa065c141063e 0xf641a980d38062)) (q (w 0x57c226809b077e 0x50413d831f07e2 0xfcc064841a8213 0xf9c1568313053e) (w 0x4240aa823f05f6 0x4ec0a080cb0152 0x8dc05880ab016e 0x82c13f8017008a))) (q (q (w 0x11141ef800b0812 0x2c2048251049a 0xf7c1ed800107ba 0x1cc03f842700da) (w 0x6222809500fa 0xfc40a583c10899 0x1e4000400b863e 0x11842224001888a)) (q (w 0x16c0308009011e 0x3440ba40458002 0x18c047811b0242 0x402d80610012) (w 0x2de22280450416 0x31409281af02b9 0xc3c24c40cb8602 0x23c05b84bc8213))))) (q (q (q (q (w 0x402d80610012 0x98c0c9802a816f 0xd9c06483f30046 0xd5c1c683c502c2) (w 0x32c1f8814b025e 0xc6c12d824b0212 0x26c04c8445063e 0x42c0bc835507ce)) (q (w 0x111424683dd07de 0x24047848c8197 0x4222805b00c2 0x37c07180228257) (w 0xf9c26083da81c7 0xa54011802b0136 0x81c065831501c6 0x16c0308009045a))) (q (q (w 0x98c168824b011e 0xafc16983f304ce 0x52c0978357075e 0x42c0ff831f00a6) (w 0x18c1ee80b707be 0x82c1f783f10002 0xae0958445008a 0xafa099c17f06a9)) (q (w 0xcc41d8812f0752 0x9840b0412f863e 0x6e40f880230192 0x4cc1f3809904ea) (w 0x4c2011c31f07e6 0xf9a098c31f015e 0x38c0548159073e 0xb4418080c5062a)))) (q (q (q (w 0x4c41ab83af057e 0x4bc1b683610046 0x32c095824b0056 0xfbc05b83df0216) (w 0x7fc116820b040e 0x111418f831b008a 0x18c1ee808f00a6 0x402d80610012)) (q (w 0x5fc0c084be8003 0x8c4008844e8047 0xcd417f402b846a 0xf9c18481af0576) (w 0x77412b839f04b6 0xe6c1b4843d047e 0xd341ff83c50776 0x8dc05784290696))) (q (q (w 0x4409f823307ba 0x5e424c8009001e 0x5dc0b980c9003a 0xb418f831b0206) (w 0xfbc10682070122 0x24c015820b07e6 0xa0a022c4450002 0xc2c152828b0386)) (q (w 0x77412b814904b6 0x4b416c82db047e 0xcc41cd82bf087a 0xd341d783c50776) (w 0xf7405784290696 0xc6c0b9813f02f2 0x7fc048802d063e 0x11410583f307de)))))) (q (q (q (q (q (w 0x8cc11b800f0192 0x83400e80090022 0x404984450056 0x10f41208164816f) (w 0x47c091834d0776 0xf7408d8429014a 0xfcc1f7820d005a 0x4049802b0416)) (q (w 0xfc2065c237088a 0x504054815708ae 0x2dc065813d021a 0x3c0088233046e) (w 0x32400e80cf0012 0xfbc10681ff0636 0x24c015820b07e6 0x2de02284450002))) (q (q (w 0x441198237064d 0xd9c12d80810012 0xafc1d683b70786 0x8340ff831b05a6) (w 0x5e402283f307de 0xac10580b702ea 0x404884450126 0x95c0f7829e808b)) (q (w 0xe9c22d408183ba 0x20604081bf047e 0x24405b804507e2 0xac105827f040e) (w 0x11622280010126 0x244105827f0101 0x24c222802b040e 0x52c21f40818002)))) (q (q (q (w 0x2de18f80af0216 0x32e0d3800f0561 0x2de1f882d3016d 0x204064810501d9) (w 0xf74057810b016e 0x1141ef80230196 0x7fc016831f07e6 0xac10583ef041a)) (q (w 0x8e22280010126 0x2c141823705c9 0x4b41ad84070512 0x2bc18f83f10296) (w 0x83406583dd0216 0x24c015820b07de 0x2e1ef84450002 0x8fc15f83a708b9))) (q (q (w 0xd5c13983af037e 0x7fc048831f025a 0xf7408580af040e 0x82c1f7820d0196) (w 0x111400080930056 0x116011800b07be 0x6fc11f83a70605 0x2c022814104e6)) (q (w 0x24c01582070122 0x2e22280230002 0x7412b810902e9 0xbf40088009003e) (w 0x6fc11f83a70466 0x82c10682070122 0x111400080930056 0x404882730016))))) (q (q (q (q (w 0x8ca022c4450046 0x7c0048011048a 0x2440dc826304ae 0x24c015820d040e) (w 0x11422280230002 0xa540ed8314803f 0x108a040c17502e6 0x35c0f282d505ae)) (q (w 0xacc15b82bf015a 0xeb41fd810301d6 0xda41b7817707fe 0x3d41a481ab0192) (w 0x2040bc818707ce 0xb418f831b0512 0x82c1f781ff0122 0x1141f8800b0046))) (q (q (w 0x81c00f81bf0396 0x404984450056 0x1cc13382568003 0x7e1cb80948017) (w 0x4f409c805f0985 0x600084248047 0x11605180b9032d 0x4e402f80b3014a)) (q (w 0x9c1a140738276 0x5a408c4093804a 0xc540f48121053e 0xa7a05bc2a90626) (w 0xc4c18a824b02d2 0x35e18884488197 0x35c18b816b04ad 0x10640658293052a)))) (q (q (q (w 0x8fc0ea837305fe 0xb2402580b7037e 0x2de07882e10596 0x2a4155818d0629) (w 0xc040628419023e 0xb2c164804b016e 0x7140fb40b785c2 0x35e0fe82b68197)) (q (w 0xf72071c0af07b9 0x60c1ed40ed8346 0x42603f8174820b 0x85208cc07b02e9) (w 0x105a08dc24d0436 0x5c2090c2cb072a 0x112c176412b824a 0x47e08f812a825b))) (q (q (w 0xf7a095c12d05d5 0x5c257412d8342 0x6741f3412f8812 0xcc01a80088263) (w 0x7400880088267 0x24204813e803b 0x74209807b02de 0x25200ec063046a)) (q (w 0x18c00e80770056 0xae22180a8803b 0x526098815501d9 0x52e03080110129) (w 0x6e40de82150901 0x1ec066817482bf 0x4c40d7812d0012 0x54c0a780a8819b)))))))) (q (q (q (q (q (q (q (w 0x4c406680ed02c3 0x1dc02d8482819b 0x26c09680cd000e 0xa7409040cd8262) (w 0x100a090c11302e2 0x8cc08181ff046e 0x4240a58173003a 0xb4c0a0831d00fe)) (q (w 0x184076812107de 0xfc409681af019a 0x42609883f30292 0x40c1c883b1057d) (w 0x5c036813f048e 0x85410c82330296 0x184002831f03fe 0xbdc150830682cb))) (q (q (w 0x5400e823701ca 0xfb421d802902ca 0xfbc169810902be 0x54c0a781210152) (w 0xc741f883f301da 0x2640a4812d0282 0x4c40d7809b0366 0x33403080050006)) (q (w 0x91410f8316803b 0x8d423381d10866 0x1192014c409002a 0x5c413780a901be) (w 0x85412281130372 0xc5a06fc0050432 0x119c09f811b03b6 0x37c119814b002e)))) (q (q (q (w 0x140a9814f0052 0x2640a480ed00c2 0x740668131035e 0x20411a4029825a) (w 0x74014807f0296 0x4b40d780cd00c2 0xc5200ec1490262 0x62c0b8402985c2)) (q (w 0x33616883d48103 0xbfc18081d50179 0x6ec05e830281bf 0x2f606f82ef0442) (w 0x6d203ac18f00e9 0x140e440e5830e 0x3aa084c2150916 0x10841f3411b883e))) (q (q (w 0x5260aa81388243 0xfc20a5c1550605 0x12c08e415f8472 0x59e09182c502cb) (w 0x104a0afc15f07d5 0x74c1814169885e 0x8b4079416b845e 0x5ae120816a81e7)) (q (w 0x11ca0b7c19b073d 0x674109417f8332 0x65e19181f88307 0x5ba0b6c26302d9) (w 0xc940bf416f8652 0x60e194818282ff 0x6661ca82f10595 0x6d20cdc00d08ed))))) (q (q (q (q (w 0x6d20dec14f0322 0x1405941c1829e 0x3409e411d823a 0xbe017803a838f) (w 0x5ca0e4c1fd07b1 0x43405440418082 0x74614482f48397 0x21c026804f0125)) (q (w 0x4c09d404d8112 0x4ea044c1130546 0x4e00980b10396 0xbba007c00f038d) (w 0xc220e3c113021a 0xf0c066c247019a 0x74e1e9833706f2 0xc0a0a5c4b50295))) (q (q (w 0x2a20edc2ff0966 0x2a20f2c15102ae 0xb8417f41f182a6 0x7e60c3817083ef) (w 0xe72103c1870629 0xc8c1e8420d8342 0x6841af42138342 0xa0416884148433)) (q (w 0xcc41cd82f50802 0x3d40d542218776 0x8b601883d88357 0x5b614f816d0925) (w 0xbd2117c1130599 0x3e41d94239880a 0x94615c84b6849b 0x33212bc1a1066d)))) (q (q (q (w 0x11fa066c3c5071e 0x4190426184b6 0x9d6000833684c7 0x5fa13dc2e1062d) (w 0x9f4140417f81ea 0x2860d080a084fb 0x48e06f81230179 0x49609381250629)) (q (w 0xd1c0fb81d50949 0x9ec0ea8488824f 0xc02140c34703ee 0x1254174828f03aa) (w 0xa1608782e28507 0xbd417c821705bd 0x6fc1468302842f 0x128406d846a8527))) (q (q (w 0x87c0ea8242852b 0xf22150c30105fe 0x46c06542a381ea 0x40c10c411b815e) (w 0x2ac0a0813c8433 0xa8a152c0eb035a 0x71c18042a38652 0x9240ec8246838f)) (q (w 0x9262538292848f 0xf8a149c0db0151 0x29c08041d183a2 0xc8c1a242ad814a) (w 0xabe1f583f30392 0xac617482a1062d 0x5d2159c0fd0151 0xa3412142bb80e2)))))) (q (q (q (q (q (w 0x3c60fb834701e2 0xb8415084ab04f5 0x6160c283c68487 0x4f411a801708a1) (w 0xd1c07982c8802f 0x64c254423585c2 0xa3617080de84f7 0x64c155812b04f5)) (q (w 0x54c04480088257 0xa140f680a906fa 0x5cc0108185053a 0x860c3840f0226) (w 0x4ec09e80b90395 0x384080418581ca 0xab40948264850b 0x3dc20680d68253))) (q (q (w 0x11ec08e84b6855b 0x3c041801e823b 0x4f410580b30006 0x3e21a8063002e) (w 0x18c00780450279 0xbfa007c073021e 0xaca00fc14b0252 0x6840b1404581fe)) (q (w 0x20e13c80ca80e7 0x102065c0a70255 0xca420840418086 0x3fe0d082bc8087) (w 0x5b2021c19d0085 0x68c08d412b8552 0x52e13b82468237 0x58e044832b0011)))) (q (q (q (w 0x58a0b6c29d0331 0x44c09d8435011e 0x5840d783c682c7 0x4bc0b4416182c6) (w 0x4be031809100fe 0x58e0cd8011095d 0x11b209bc0ab026d 0x90c15080f10522)) (q (w 0x59400b419985c2 0x4bc14a41658276 0x4f409d81850222 0xdfc041418580c6) (w 0x68e01882b70337 0xf641fa81c907f2 0x35a0d7c09b07d6 0xa1c0d1419b8336))) (q (q (w 0x55400f81c907ea 0xfac0d7809b07b2 0xd041008226803f 0xa9c18183a1046e) (w 0x73406c81e7050e 0xec01c80d7056a 0x10dc19e83890746 0x71404183870702)) (q (w 0xf641fa81c90062 0xc141f783eb02aa 0x7e04d81af003e 0xf7c0d08031055d) (w 0x26c00f816107b2 0x6bc0aa801f0332 0x3660fe8082803f 0x220ccc1fd0335))))) (q (q (q (q (w 0x26c1fa41118222 0x68e00e83368337 0x7fc06b83cb057d 0x5c16983f90206) (w 0xfbc1f883f30276 0x26c031819b07b2 0xfe411c4017803e 0xfbc1f883f305a6)) (q (w 0x50400f801d0207 0x1ac17941af802e 0xcf41dd803b05ea 0x7f406b83ab074a) (w 0x35e0b081ae80d7 0x4ea035c28900d5 0x3c00b416180c6 0xeda007c0d7003e))) (q (q (w 0xf8416981d10346 0x3c06b8141003e 0x5c0d08102802f 0x5e1f9800f0282) (w 0xcbc1cc80ad04f9 0x8ec16e837b036e 0x35417a8197047a 0xedc05483f90882)) (q (w 0x84c1fd8407066e 0x2b60a083df0572 0xd6403983fd0971 0x53c05640d586ba) (w 0x7c007801d02a6 0x2641f980d7002e 0x6cc0c2400f87e2 0x7c200bc00f003e)))) (q (q (q (w 0x32c00b80e50382 0x3c010800f030e 0xf641fc82ac801f 0x3e007812d0136) (w 0x119a00bc14d0305 0x85a00ec113077a 0x454108401f849a 0x12e025847c8043)) (q (w 0x58a056c141026d 0x41c1a140cb800a 0x40e068800881af 0x46008800d0465) (w 0x74a083c09707b1 0x4b600081a10432 0x4de0dc81bb04d9 0x4b60c0806f0259))) (q (q (w 0x95a0a9c09904e1 0x40bf41638002 0xfcc0a983e702ff 0x5ec1fc801e82a7) (w 0xc140d081a9035a 0xdc41db814d07e2 0x68415c8321066e 0x54c1f383f107d2)) (q (w 0x6e4256401f8002 0x68423883da82f7 0xa4409241838002 0xe9c03180b702ba) (w 0x5760bd845e824b 0x724199418585c2 0x12220cbc3e70652 0x3141a38185024a))))))) (q (q (q (q (q (q (w 0x54c00f82e105fa 0xfb421c8182803f 0x96c0bd847903fe 0x2a2092c01f0132) (w 0xd1c062815904f6 0x54c00f812505c2 0x87c0bd8244803f 0x53422040c5803e)) (q (w 0x8dc0d083f107ce 0x49600083e9003e 0x31609280990189 0x73a092c06f01a9) (w 0xdec0fd81c30516 0x10740d480f900d2 0x21c02780510652 0x1bc06a8369067e))) (q (q (w 0x8dc0d083db07ce 0x13e000817905c2 0x132028c0010249 0x724018803b0032) (w 0x1bc04d819b07b2 0xf6c028833f0672 0xb8413d80a9016a 0xfb40bc804f0322)) (q (w 0x96c13782cf03c6 0x3140a982e1043e 0x3141208489003e 0x7200fc153003e) (w 0x6aa026c46708aa 0x7c1ef404f833a 0x1460798202803f 0x1a61f38145032d)))) (q (q (q (w 0x146089805103d9 0x11e2043c0710975 0x882062c21b043e 0x4404340d5828e) (w 0x5dc0c4816c8023 0x4423a40f982e6 0x11e407c82c7053e 0x7a40628071048a)) (q (w 0x9c4062826d03de 0x132008c137003e 0x88c11740f9848a 0x2340ba41258436) (w 0x234020414580e2 0x1c404380950012 0xb407a80e8810f 0x51406480d1010e))) (q (q (w 0xf9c000832106a6 0x117a043c1210862 0x9c2046c4790582 0xfca043c01f010e) (w 0x26404340e98646 0x40c14f408784e2 0x134046820f00ca 0x103c0458468809b)) (q (w 0x9c40268051053a 0x9b40f481ef026e 0x7c0088087024a 0x13600083ce8023) (w 0xfe41b680af01a9 0xfa41f881470086 0x81a028c3e707ba 0xa7414881f90586))))) (q (q (q (q (w 0x66c03583d880cb 0x8b421c83f10136 0x82416782d10136 0x44028818700ca) (w 0x1460288099003e 0x1a2032c0bf024d 0xd408b406987ee 0xf601e80330122)) (q (w 0x1a614380c700d2 0x7dc061803d013d 0x10c4032829d00d2 0x62c0c680a904de) (w 0x7c0bd80c5059e 0x14400882e1016e 0x7bc11f815c807b 0xb8400f803d040e))) (q (q (w 0x2a201ec01100a2 0x2dc1558297023e 0x1224170828108de 0x9ac1348253031e) (w 0x4400f8051007a 0x14603180f8807b 0x142034c18d078d 0xf400f812502f6)) (q (w 0x63c038849c80a3 0x4401e801f00a2 0xd1c079813a80a3 0x44c117806903ca) (w 0xf4028801f05c2 0x31408440118022 0x8a200fc01108f2 0x4115403d8002)))) (q (q (q (w 0x1ae00081f480a3 0xf32043c00103e5 0x41e9408b8002 0x24600083d0811b) (w 0x84a05bc00101fd 0x41e440bf8002 0x31600080cc8187 0xa8a063c0010235)) (q (w 0x400740cd8002 0x3e1c5803c8003 0x81206ac10f0151 0x3ce072818702b2) (w 0x1142006c00d0195 0xa92065c00506fa 0x12f207cc37106a6 0x67406640ff80f6))) (q (q (w 0x4f4044812e819b 0xd1a030c06100ee 0x782081c23503d6 0xca41f3410983d2) (w 0x45e0c68174821f 0xdc23180470129 0x1602c8007000a 0x4b2023c2750921)) (q (w 0x974062405984ba 0x11e07a8046818b 0x3e0e2800f0119 0xfc2000c4390001) (w 0x3d4073411b829a 0x4860c782ba823f 0x71a08cc0d10231 0x76c14781bb03aa)))))) (q (q (q (q (q (w 0x332092c10d0226 0x17c088412d82f2 0xf9c0968118826f 0xc41fa8198825b) (w 0xa1c07483eb07b2 0x4b424781db0136 0x4d4086811301a2 0x4b609b807b00c6)) (q (w 0xf9a09ac21d0429 0x19425b4105820a 0x2ec01540658172 0x64c07e82648057) (w 0x4340a783768177 0x4b409e40fd837a 0x4de0aa8149021b 0x127423480dd0055))) (q (q (w 0xae089813b027e 0x55c06ec10d0271 0xca4027410d8162 0x47e0ce811e809f) (w 0x3e2095c1dd0255 0x54414140f9833a 0x1de03b812e8273 0x37202ec05d0195)) (q (w 0x49c075811d0156 0x5540c981b501de 0x28c053831d0002 0xe140e480828197) (w 0x3a405d80cb06a2 0x55403240cb8002 0xf2032c0a50002 0x12dc0298347046e)))) (q (q (q (w 0xf60008155027a 0x37407280b90201 0x2a2097c00102aa 0xfd4075413f8272) (w 0xe24097803d0156 0x20c1c3838106a6 0x2940e2831d0392 0x3a404d8001027e)) (q (w 0xa403b403d8196 0x61c09780e1052a 0x26c07483eb01ca 0x1de000815501ba) (w 0x29c070802902c9 0x404000815500c6 0x4f404d81b10172 0x32e000815500c6))) (q (q (w 0x2c41468005034d 0x9940de81930152 0x26c031813d0196 0x3a41f5800102aa) (w 0x8b201ec03d00ee 0x3c201ec03d0136 0x4415040778206 0x1dc148846d0936)) (q (w 0xb841a381f703aa 0x40aa813d096e 0x6d4142802880ef 0x28c0c980bb096e) (w 0x409b8155014e 0x2ec03b80a88177 0x47203bc001026e 0x55409380650272))))) (q (q (q (q (w 0xfd406940658002 0xd3c04d80bb87b2 0xf7c0d080910197 0x6f401e80770156) (w 0x1de000815501ca 0x93c084406580ca 0x38423284590232 0xa4c054848f081e)) (q (w 0x3740c380b901fa 0x40aa807700ca 0xf6c04e80ba80cb 0x68405f8059069e) (w 0x28c05e84a307be 0xf403283f3014e 0x1de00081550156 0x55423d80d50245))) (q (q (w 0x2204ec0650002 0x29405880bd086a 0x40aa8077013a 0xa6c12c407780ca) (w 0x45402580210276 0x29405880bd0012 0x86000815500ca 0xf7c0d080cb017d)) (q (w 0xfb4010847b024a 0x40aa80ab00ee 0x554011806507e6 0xe3c05b40218002) (w 0x58c04583c3071a 0xfbc1f683db0342 0x19401e83f307be 0x59c06f40238132)))) (q (q (q (w 0x18c09d813d08a2 0x84001800102aa 0xfb402c83da8007 0x8c04c83f307be) (w 0x952011c065007a 0x8dc0ff848704c2 0x254029800f00a2 0x20c043802d03ae)) (q (w 0x1341c183c30712 0x6840e2809104ea 0x7241ed83eb0302 0xf400083f307be) (w 0xc010807d00ca 0x2f2001c0990046 0x37c03d81290656 0x40aa800301ba))) (q (q (w 0x604d802100ca 0x30a001c1c900d5 0x5040b0400f834a 0x76044801c8043) (w 0x8e01880f7018d 0xfca01ec00107cd 0xba025c3df02fe 0xa6418c40198032)) (q (w 0xf7401183d8805f 0x6c408740238392 0x116022810e809b 0x114a028c09b021d) (w 0xc5418b81d50552 0x5640c882e905fe 0x2640bd4053821e 0x6d418c82fb003e))))))))) (q (q (q (q (q (q (w 0x43c074819304f6 0x1660ad810e803f 0xcb4042809307b1 0x1540a1806706ca) (w 0x67c050807300ae 0x2a403780b500a2 0x6540c8810b07b6 0x3940da83df02f2)) (q (w 0x2bc1f6801f00b2 0x43c00083dd01d2 0x46008846c803f 0x3a4008801f07dd) (w 0x6d41868300803f 0xaac1548059047e 0x7e074810f003e 0x12c418180c10151))) (q (q (w 0xaa402c823f00a3 0x3a202ac0e90556 0x35a028c05900a2 0x7640a582bf007e) (w 0xc00d8025004e 0x64018803b0072 0xebc19d838507b2 0x39c1a58351071e)) (q (w 0x9ac14f83db0192 0x13418c825b01f6 0x3040e482ff05a2 0x9040548045016a) (w 0x164028823f00a6 0xf7405780e9063a 0x154077810f0002 0x4d40d9816a8007)))) (q (q (q (w 0x4240f48007037e 0x36c18c82e708b2 0x9fc001819304f6 0x7c02a801107de) (w 0xe1f680e9021e 0xb8400080cf01e5 0x1184004400784f6 0x54118805b011e)) (q (w 0xd5c1d782bf03fe 0x1c1ef810b041a 0xb4417082fb07de 0x6d40a0805904f6) (w 0xf7400180af01d2 0x9ca003c10f0002 0x8fc12440118256 0x4424d827e8033))) (q (q (w 0x2a400c81b90552 0x43c0c9819100b2 0x22008c00301d2 0x77c00a803700f2) (w 0x14406d84590496 0xba412f80450482 0x15418a83190052 0x3a40018011000e)) (q (w 0xfac04d80228007 0x10e408780030002 0x232003c2630007 0xc0d640118006) (w 0x6615c8214802b 0xfba00dc11307dd 0x119c1f7401f8656 0x9600182748047))))) (q (q (q (q (w 0x1162013c2b90179 0xa041f740298572 0xe615c8204806f 0xfba006c2b90019) (w 0xc07c403b80d2 0xfbc00180c4807f 0xae01583ee808b 0xfba007c003001d)) (q (w 0xc023401d803a 0x11e02583e68007 0x372025c0a50271 0x4e05381510026) (w 0x4e009810d0151 0x3b201ac0350129 0x44026c1310002 0x1e02680068023))) (q (q (w 0x14605481cb0101 0x52012c04d0049 0x13405d4015809a 0x3e026800e80a7) (w 0x14a001c04d0005 0x12400c404d81c6 0x12621580028033 0x400383530099)) (q (w 0x1361f380018136 0x134012836902dd 0x5f401b83da804b 0xc066814102f2) (w 0xc056811e806f 0x5e0af8016809b 0x5f4018810707b5 0x3d400380cd007e)))) (q (q (q (w 0x534001403180c6 0x2ac04b805280ab 0x941ee804b04a2 0x5f41ed805507e2) (w 0xc06683530282 0xf7c1f38047000e 0xc400b404b8002 0xf9c1ef802507ba)) (q (w 0x11a012c3f10002 0xf9c1ef804b006e 0x33c012c0250002 0xde06880248063) (w 0x92023c07f0049 0x1c4012404b80f6 0x1560b8802480a7 0x9202bc18f0049))) (q (q (w 0x634012401b8036 0x16e217802480b3 0x9200fc01f0049 0x125c01240238046) (w 0x19e216802480cb 0x92034c0750049 0xe4012406b82d2 0x1be07f80248073)) (q (w 0x92030c0610049 0x10401240718242 0x1ce08c80248083 0x9203ac0dd0049) (w 0xac0124077825a 0x7600e80248057 0x9201dc03b0049 0x4c01240798222)))))) (q (q (q (q (w 0x1ee08b80248027 0xba012c0510049 0x2e02b800b04ce 0x62017c10507e5) (w 0x1a200cc231094e 0x3641eb400b8016 0xaac084802880a3 0xa6009803100ca)) (q (w 0xfc2018c03100f5 0x2940134017802e 0xc0a080750166 0x24020804c804f) (w 0x3340bc80550192 0x5bc1f3404180f2 0x136003837107ba 0x4c17d80590951))) (q (q (w 0x1ac03380610032 0x17403181330826 0x2200cc04d07d6 0x1c40058037001a) (w 0x160028413013e 0xfac0028053013d 0x47a002c019009a 0x2e003835301c6)) (q (w 0x2c06482b10071 0x13c00181790282 0x894003837107ce 0x1dc04a4005800a) (w 0xf9a005c06f0066 0x3600383530082 0x2c006805f0069 0xa402d400b800a)))) (q (q (q (w 0xf9a00cc04b008e 0x340398179001e 0x340188012801b 0x1600280190016) (w 0x14c1f3802f0199 0x18c07a803e8017 0x1c20983e7005a 0x13401383e6801b)) (q (w 0x1441f2400f800a 0xd401683f7007e 0xe14007805f012a 0x1340088007001a) (w 0xf9a002c0050016 0x1e01e80050092 0x1c002811b0005 0xe5c00e40038002))) (q (q (w 0x6c037803b03ca 0xe5c01540058006 0x11c00f8003008e 0x47a003c003009a) (w 0xda401283ff0192 0x8c02180ab0162 0x18c010805d0012 0xc01d801b00de)) (q (w 0x1341f38005002e 0xfb40828044800b 0x50400a836b07b6 0x4ec07a806d00a6) (w 0xc1f9801b0056 0xf9c0268007000a 0x140378396800b 0x4001804d0036)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2543664 : (runProg 5 (evenMask 217) (s2543664,get4 s2543664 0) p2543664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h48 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h117 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u23 := (R (R (R Z4025 u48 48) u87 87) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u51 := (R (R (R Z4135 u48 48) u112 112) u115 115)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have good : Claims4 f s2543664 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2067,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z664,(R (R (R u51 Z2616 51) u55 55) u59 59),Z664,Z664⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z3120 u123 123) u128 128),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1510,Z3683,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2157 98),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2753,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1319 82),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u63 (R u23 Z1568 23) 63),Z3813,(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩⟩,⟨⟨(R u65 Z443 65),Z2257,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1009 82),Z2946,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1394,Z3456,Z1394,Z1394⟩,⟨Z1746,Z3866,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z556 79),Z2362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u82 Z1115 82),Z2992,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1469 u61 61),Z3593,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z1900 u97 97) u103 103),Z4062,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2093,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z695 u16 16),(R u56 (R u51 Z2652 51) 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1247,(R Z3200 u61 61),Z1247,Z1247⟩,⟨Z1532,Z3719,Z1532,Z1532⟩⟩,⟨⟨(R Z295 u66 66),(R Z2195 u59 59),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u117 Z2787 117),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1332 82),(R u63 (R u56 Z3273 56) 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1629 u16 16),Z3830,(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2300 u61 61),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1023,(R (R Z2959 u123 123) u125 125),Z1023,Z1023⟩,⟨(R u12 Z1402 12),Z3536,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),Z3880,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u12 Z579 12),Z2374,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R u23 Z1153 23) u55 55),Z3004,(R (R u23 Z1153 23) u55 55),(R (R u23 Z1153 23) u55 55)⟩,⟨Z1478,Z3614,Z1478,Z1478⟩,⟨(R u98 Z1936 98),Z4077,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2109,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u119 (R u117 Z2727 117) 119),(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1273,Z3223,Z1273,Z1273⟩,⟨Z1539,Z3737,Z1539,Z1539⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R (R Z2219 u111 111) u123 123),(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z951,(R u56 (R Z2880 u55 55) 56),Z951,Z951⟩,⟨(R Z1367 u59 59),Z3333,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u80 Z1646 80),Z3837,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨(R u12 Z472 12),Z2320,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u117 Z1069 117),Z2965,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1424,Z3542,Z1424,Z1424⟩,⟨(R u98 Z1827 98),Z3884,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z647 79),(R Z2378 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u23 Z1184 23),(R Z3017 u114 114),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3619,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1949 98),(R (R Z4139 u48 48) u112 112),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R u98 Z2145 98),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u117 Z2736 117),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R Z1282 u81 81),(R (R Z3227 u125 125) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u63 Z1557 63),Z3773,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R Z377 u16 16),(R u12 Z2233 12),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u82 Z997 82),Z2912,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3392,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3859,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2328 u111 111) u125 125),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u18 Z1095 18),Z2971,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1433,Z3575,Z1433,Z1433⟩,⟨(R u39 Z1854 39),(R (R Z3909 u48 48) u112 112),(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩,⟨⟨(R u79 Z657 79),(R u63 (R u39 Z2399 39) 63),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u56 Z1197 56),(R Z3096 u59 59),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1500,Z3639,Z1500,Z1500⟩,(R u56 (R u39 Z2014 39) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2070,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z669,(R (R (R u51 Z2619 51) u55 55) u59 59),Z669,Z669⟩,⟨Z1235,(R (R Z3122 u123 123) u128 128),Z1235,Z1235⟩,⟨Z1516,Z3684,Z1516,Z1516⟩⟩,⟨⟨Z244,(R u98 Z2160 98),Z244,Z244⟩,⟨(R u82 Z906 82),(R u56 Z2767 56),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),(R u63 (R u56 Z3266 56) 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u63 (R u23 Z1571 23) 63),Z3826,(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2271 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1010 82),Z2947,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u12 Z1397 12),Z3488,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u51 (R u39 Z1752 39) 51),Z3873,(R u51 (R u39 Z1752 39) 51),(R u51 (R u39 Z1752 39) 51)⟩⟩,⟨⟨(R u79 Z557 79),Z2363,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u82 Z1121 82),Z2997,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1470 u61 61),Z3594,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1905,Z4063,Z1905,Z1905⟩⟩⟩,⟨⟨⟨Z88,Z2102,Z88,Z88⟩,⟨Z707,(R u56 (R u51 Z2653 51) 56),Z707,Z707⟩,⟨Z1248,(R Z3201 u61 61),Z1248,Z1248⟩,⟨Z1533,Z3722,Z1533,Z1533⟩⟩,⟨⟨(R Z299 u66 66),(R Z2196 u59 59),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z917,(R u117 Z2788 117),Z917,Z917⟩,⟨Z1341,Z3317,Z1341,Z1341⟩,⟨(R Z1630 u16 16),Z3832,(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩,⟨⟨(R u65 Z452 65),Z2307,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u23 Z1037 23),(R (R Z2960 u123 123) u125 125),(R u23 Z1037 23),(R u23 Z1037 23)⟩,⟨(R u12 Z1404 12),Z3538,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z1799,Z3881,Z1799,Z1799⟩⟩,⟨⟨(R u12 Z585 12),Z2375,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R u23 Z1154 23) u55 55),(R Z3013 u114 114),(R (R u23 Z1154 23) u55 55),(R (R u23 Z1154 23) u55 55)⟩,⟨Z1479,Z3615,Z1479,Z1479⟩,⟨(R u98 Z1937 98),(R (R Z4115 u48 48) u112 112),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2112 u97 97),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u119 (R u117 Z2729 117) 119),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1274,(R (R Z3224 u125 125) u128 128),Z1274,Z1274⟩,⟨Z1541,Z3739,Z1541,Z1541⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2221 u111 111) u123 123),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u56 (R Z2881 u55 55) 56),(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨Z1369,Z3335,Z1369,Z1369⟩,⟨(R u80 Z1649 80),Z3849,(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨Z512,(R (R Z2323 u111 111) u125 125),Z512,Z512⟩,⟨(R (R Z1070 u81 81) u87 87),Z2966,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z1425,Z3543,Z1425,Z1425⟩,⟨(R u98 Z1828 98),Z3885,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u79 Z648 79),(R Z2379 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u23 Z1187 23),(R Z3092 u59 59),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3620,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R u39 Z1979 39) u55 55),(R (R Z4140 u48 48) u112 112),(R (R u39 Z1979 39) u55 55),(R (R u39 Z1979 39) u55 55)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R u98 Z2148 98),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u119 (R u117 Z2738 117) 119),(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1285 u81 81),(R u63 Z3235 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u63 Z1560 63),Z3787,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R Z378 u16 16),(R u12 Z2239 12),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u82 Z998 82),Z2921,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3397,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3860,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z551 79),Z2329,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u82 Z1103 82),Z2972,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1438,Z3577,Z1438,Z1438⟩,⟨(R u39 Z1867 39),(R (R Z3952 u48 48) u112 112),(R u39 Z1867 39),(R u39 Z1867 39)⟩⟩,⟨⟨(R u79 Z658 79),Z2488,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u56 Z1200 56),Z3113,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1501,Z3641,Z1501,Z1501⟩,(R u56 (R u39 Z2017 39) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2083,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1236,Z3177,Z1236,Z1236⟩,⟨Z1528,Z3686,Z1528,Z1528⟩⟩,⟨⟨Z249,Z2170,Z249,Z249⟩,⟨(R u82 Z907 82),(R u56 Z2768 56),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),(R u63 Z3268 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1606,Z3828,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2275 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1011 82),Z2948,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u12 Z1400 12),Z3495,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u51 (R u39 Z1763 39) 51),Z3874,(R u51 (R u39 Z1763 39) 51),(R u51 (R u39 Z1763 39) 51)⟩⟩,⟨⟨Z558,Z2364,Z558,Z558⟩,⟨Z1126,Z2998,Z1126,Z1126⟩,⟨(R Z1471 u61 61),Z3595,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u34 Z1917 34),Z4068,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2103,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z713 80),Z2693,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1262,Z3221,Z1262,Z1262⟩,⟨Z1535,Z3733,Z1535,Z1535⟩⟩,⟨⟨Z300,Z2200,Z300,Z300⟩,⟨(R u51 (R u23 Z924 23) 51),(R u117 Z2789 117),(R u51 (R u23 Z924 23) 51),(R u51 (R u23 Z924 23) 51)⟩,⟨(R Z1363 u59 59),Z3325,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z1631 u16 16),Z3833,(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩,⟨⟨(R u12 Z460 12),Z2309,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1057,(R (R Z2961 u123 123) u125 125),Z1057,Z1057⟩,⟨(R u12 Z1413 12),Z3539,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u34 Z1815 34),Z3882,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z618,(R Z2376 u112 112),Z618,Z618⟩,⟨(R (R u23 Z1155 23) u55 55),(R Z3015 u114 114),(R (R u23 Z1155 23) u55 55),(R (R u23 Z1155 23) u55 55)⟩,⟨Z1481,Z3616,Z1481,Z1481⟩,⟨(R u98 Z1942 98),(R (R Z4124 u48 48) u112 112),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2115 u97 97),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u119 (R u117 Z2730 117) 119),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1277,(R (R Z3225 u125 125) u128 128),Z1277,Z1277⟩,⟨Z1542,Z3756,Z1542,Z1542⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2222 u111 111) u123 123),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z970,(R u56 (R Z2883 u55 55) 56),Z970,Z970⟩,⟨Z1370,Z3339,Z1370,Z1370⟩,⟨(R (R Z1654 u95 95) u128 128),Z3854,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),(R Z2324 u111 111),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1076,Z2968,Z1076,Z1076⟩,⟨Z1427,Z3572,Z1427,Z1427⟩,⟨(R u98 Z1839 98),Z3886,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z654,(R Z2381 u112 112),Z654,Z654⟩,⟨(R u56 (R u23 Z1191 23) 56),(R Z3093 u59 59),(R u56 (R u23 Z1191 23) 56),(R u56 (R u23 Z1191 23) 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3632,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R u39 Z1982 39) u55 55)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u98 Z2151 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z817 80),(R u119 (R u117 Z2739 117) 119),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1286 u81 81),(R u63 Z3236 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u63 (R u23 Z1562 23) 63),Z3789,(R u63 (R u23 Z1562 23) 63),(R u63 (R u23 Z1562 23) 63)⟩⟩,⟨⟨Z402,(R u12 Z2243 12),Z402,Z402⟩,⟨(R u82 Z1000 82),Z2922,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3399,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3861,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z554,Z2339,Z554,Z554⟩,⟨(R u82 Z1107 82),Z2978,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1441 u76 76),Z3589,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R u117 Z1886 117),(R (R Z4041 u48 48) u112 112),(R u117 Z1886 117),(R u117 Z1886 117)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1222,(R (R Z3118 u123 123) u128 128),Z1222,Z1222⟩,⟨Z1503,Z3652,Z1503,Z1503⟩,(R u56 (R u39 Z2021 39) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z2647,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1239,(R Z3198 u61 61),Z1239,Z1239⟩,⟨Z1530,Z3688,Z1530,Z1530⟩⟩,⟨⟨Z261,(R Z2191 u59 59),Z261,Z261⟩,⟨(R u82 Z910 82),(R (R Z2778 u50 50) u53 53),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),(R u63 (R u56 Z3269 56) 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1628,Z3829,Z1628,Z1628⟩⟩,⟨⟨(R u65 Z449 65),(R Z2299 u61 61),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1012 82),Z2958,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1401,Z3496,Z1401,Z1401⟩,⟨Z1781,Z3875,Z1781,Z1781⟩⟩,⟨⟨(R u12 Z568 12),Z2365,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R u23 Z1151 23) u55 55),Z3003,(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨(R Z1473 u61 61),Z3596,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u34 Z1924 34),(R (R Z4070 u48 48) u112 112),(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2106,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R (R Z2696 u114 114) u115 115) u120 120),(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1265,Z3222,Z1265,Z1265⟩,⟨Z1536,Z3735,Z1536,Z1536⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z2217 u111 111) u123 123),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u51 (R u23 Z935 23) 51),(R (R Z2805 u114 114) u120 120),(R u51 (R u23 Z935 23) 51),(R u51 (R u23 Z935 23) 51)⟩,⟨(R Z1364 u59 59),Z3328,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u80 Z1644 80),Z3835,(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩,⟨⟨(R u12 Z471 12),Z2311,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u117 Z1058 117),(R (R Z2964 u123 123) u125 125),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1421,Z3540,Z1421,Z1421⟩,⟨Z1824,Z3883,Z1824,Z1824⟩⟩,⟨⟨Z628,(R Z2377 u112 112),Z628,Z628⟩,⟨Z1182,(R Z3016 u114 114),Z1182,Z1182⟩,⟨Z1490,Z3617,Z1490,Z1490⟩,⟨(R u98 Z1948 98),(R (R Z4138 u48 48) u112 112),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z2131 34),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u117 Z2733 117),(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1280,(R (R Z3226 u125 125) u128 128),Z1280,Z1280⟩,⟨Z1551,Z3763,Z1551,Z1551⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z2223,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R u18 Z986 18),(R u56 (R Z2884 u55 55) 56),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z1388 u95 95),Z3341,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3858,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z2326 u111 111) u125 125),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u18 Z1083 18),Z2969,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1429,Z3574,Z1429,Z1429⟩,⟨Z1852,Z3903,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z656 79),(R u63 (R u39 Z2396 39) 63),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u56 (R u23 Z1192 23) 56),(R Z3094 u59 59),(R u56 (R u23 Z1192 23) 56),(R u56 (R u23 Z1192 23) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3635,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R u39 Z1983 39) u55 55)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u98 Z2154 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u117 Z2751 117) u125 125),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u82 Z1316 82),(R u63 Z3246 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 Z1566 63),Z3792,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z423 1),Z2252,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z1007 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3451,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3864,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),Z2361,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u82 Z1109 82),(R Z2990 u50 50),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1446 u76 76),Z3591,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u117 Z1898 117),(R (R Z4056 u48 48) u112 112),(R u117 Z1898 117),(R u117 Z1898 117)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1225,(R (R Z3119 u123 123) u128 128),Z1225,Z1225⟩,⟨Z1504,Z3680,Z1504,Z1504⟩,Z2064⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2543664 ok2543664)
