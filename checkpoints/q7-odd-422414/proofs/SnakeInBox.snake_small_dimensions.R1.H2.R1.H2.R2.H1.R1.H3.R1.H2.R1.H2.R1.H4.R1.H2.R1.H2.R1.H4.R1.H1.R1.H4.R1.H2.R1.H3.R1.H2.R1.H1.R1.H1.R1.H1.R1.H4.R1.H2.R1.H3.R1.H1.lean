import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2399986 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610018867) (lf 118211661586583) (lf 3391803)) (node (lf 7600842263877932630150) (lf 172627352436762) (lf 12986944728738600517712) (lf 3244397)) (node (lf 1269903) (lf 15638143177) (lf 15772246187) (lf 1425454)) (node (lf 1417261) (lf 132505178595533) (lf 13872528070710125199416) (lf 1417261))) (node (node (lf 11208417415) (lf 93091568025198314593337364) (lf 8120901705) (lf 3293509)) (node (lf 10403111059) (lf 11806492703664571351088) (lf 16242262243) (lf 3252619)) (node (lf 1482921) (lf 981897982156300426) (lf 62129722695729) (lf 128655746220096)) (node (lf 8707709976289488486540) (lf 63227757764691) (lf 25636634718) (lf 8707709976289488486540))) (node (node (lf 13624254603) (lf 101717107957911) (lf 12765570287955624935450) (lf 3490135)) (node (lf 3691175943) (lf 56630687899719) (lf 66528037642343) (lf 95667175669776)) (node (lf 819750800968704134) (lf 15906611405) (lf 1990771) (lf 128657222615126)) (node (lf 35737416622125) (lf 1089990970954121427) (lf 3383707) (lf 35737416622125))) (node (node (lf 25839664226311) (lf 4362543145) (lf 123709890977997) (lf 3162467)) (node (lf 50029725442067) (lf 1035941177416278150) (lf 136904835670185) (lf 117658213859356)) (node (lf 15637881001) (lf 936862535504150670) (lf 2007157) (lf 136354475212896)) (node (lf 97318524493969) (lf 14832836821) (lf 3359023) (lf 97318524493969)))) (node (node (node (lf 9799024774) (lf 11289920813158069854226) (lf 118761685827734) (lf 3522875)) (node (lf 9731956873) (lf 4362575917) (lf 12987084341976316444752) (lf 3375473)) (node (lf 1581213) (lf 58829979623499) (lf 62129722712109) (lf 119858981978166)) (node (lf 4094042157) (lf 123709085573265) (lf 136905641238713) (lf 4094042157))) (node (node (lf 2751602697) (lf 12685090997) (lf 136904298930391) (lf 3539273)) (node (lf 14161240211) (lf 12953559225) (lf 1612345848116068390) (lf 3539321)) (node (lf 56628003282983) (lf 6241755211) (lf 13577380161132188794928) (lf 1572928)) (node (lf 1360113478899384334) (lf 50033618214931) (lf 8657969249) (lf 1360113478899384334))) (node (node (lf 11476885643) (lf 101167352135830) (lf 14832853195) (lf 3440987)) (node (lf 14429642899) (lf 56630687883271) (lf 66528037642313) (lf 117657408552976)) (node (lf 3288670247) (lf 1695823) (lf 1666395641519685682) (lf 1753174)) (node (lf 62126769446959) (lf 1089990970954113170) (lf 3522841) (lf 62126769446959))) (node (node (lf 9731956871) (lf 136901614297269) (lf 123709890863261) (lf 3424615)) (node (lf 14698127515) (lf 7047028807) (lf 1925227) (lf 136349911810076)) (node (lf 7181017131) (lf 1712209) (lf 1675405039931916340) (lf 133056342933606)) (node (lf 132503030849681) (lf 16443416725) (lf 3506479) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 100067639189650) (lf 66526963769431) (lf 3440961)) (node (lf 11879456909) (lf 106115557073053) (lf 123709823844560) (lf 3359091)) (node (lf 1843393) (lf 120410416455883) (lf 132507057873069) (lf 131953610063926)) (node (lf 11879686315) (lf 132506252353737) (lf 136905574121656) (lf 11879686315))) (node (node (lf 1138699) (lf 9002857885867424759956) (lf 1008925627905638600) (lf 3440975)) (node (lf 3557007381) (lf 630857) (lf 128108608413863) (lf 3359103)) (node (lf 10847144907794660253702) (lf 5436448781) (lf 132507057660081) (lf 126457662455886)) (node (lf 97318524477583) (lf 133605092925651) (lf 3187075) (lf 97318524477583))) (node (node (lf 1155085) (lf 35737953558581) (lf 990912328639266970) (lf 3244381)) (node (lf 14429905047) (lf 113812943986823) (lf 13282196226605859799080) (lf 128652524994576)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 16443662515) (lf 131956025983066)) (node (lf 35737416572945) (lf 5704933397) (lf 3178789) (lf 35737416572945))) (node (node (lf 113811198713999) (lf 136902151184565) (lf 995415378645057692) (lf 3211625)) (node (lf 1286173) (lf 7047159881) (lf 1630361895557480490) (lf 113261375242286)) (node (lf 10994736874783114616842) (lf 53331750412305) (lf 136905641074869) (lf 136355146301546)) (node (lf 132503030800529) (lf 12617996333166656897094) (lf 3391797) (lf 132503030800529)))) (node (node (node (lf 9597689991) (lf 7852171315) (lf 6510288981) (lf 3547567)) (node (lf 3422740499) (lf 103915929829532) (lf 194621209395299) (lf 3539315)) (node (lf 15101075601) (lf 129207314800843) (lf 1080994218401956012) (lf 117660629778496)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 1990875) (lf 11879686285))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 1117015867454554312) (lf 3359063)) (node (lf 116560313360530) (lf 1745101) (lf 1044962122311188646) (lf 3473791)) (node (lf 127005875314855) (lf 15906480331) (lf 1085497268139327664) (lf 136353267253326)) (node (lf 96768768688270) (lf 133604958691475) (lf 3449251) (lf 96768768688270))) (node (node (lf 918820095555379338) (lf 66524816023607) (lf 53332555816989) (lf 3473761)) (node (lf 5972877321) (lf 127007486173319) (lf 136904835915977) (lf 1179664)) (node (lf 15637749927) (lf 114912858300559) (lf 16309313715) (lf 126458870415456)) (node (lf 106114751783085) (lf 14564368595) (lf 3309861) (lf 106114751783085))) (node (node (lf 11745222791) (lf 1116998273120764072) (lf 6376087639) (lf 3441003)) (node (lf 10537361549) (lf 15638012103) (lf 15906726059) (lf 126455514972206)) (node (lf 95669055742090) (lf 62128917192777) (lf 2039929) (lf 1966192)) (node (lf 8855301943827497320592) (lf 12617996332616565440534) (lf 3473719) (lf 8855301943827497320592))))) (node (node (node (node (lf 1138823) (lf 7717953587) (lf 118761685926086) (lf 3440955)) (node (lf 44531361898505) (lf 172626681348122) (lf 12987084341976450695256) (lf 3309933)) (node (lf 1237135) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 105565330604086)) (node (lf 3288703019) (lf 123709085573321) (lf 13872528070710125068344) (lf 3288703019))) (node (node (lf 13355901063) (lf 12416622771) (lf 123709622509781) (lf 3342661)) (node (lf 12013723795) (lf 1441222253865304120) (lf 1892455) (lf 3375481)) (node (lf 1482925) (lf 1053955576194228362) (lf 62129454063665) (lf 131954281152576)) (node (lf 1433647) (lf 63228026200147) (lf 8658034801) (lf 1433647))) (node (node (lf 10403045515) (lf 101717107859607) (lf 12765570287405265141786) (lf 3539287)) (node (lf 5838659591) (lf 56630687948871) (lf 62129454243913) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 14832738445) (lf 64329148424243) (lf 131955757547606)) (node (lf 35737416622121) (lf 981902380739747986) (lf 3490065) (lf 35737416622121))) (node (node (lf 43431850270727) (lf 66524816023593) (lf 121510733455517) (lf 3342691)) (node (lf 6107144219) (lf 1035945575462789254) (lf 1080992019110232232) (lf 126454307012636)) (node (lf 1400875) (lf 114363102478478) (lf 66528306159701) (lf 1835104)) (node (lf 132503030849705) (lf 16443449557) (lf 3408175) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 100617462112403) (lf 118211594469526) (lf 3350935)) (node (lf 114908697059465) (lf 4362575901) (lf 15101305049) (lf 3457393)) (node (lf 1843357) (lf 58829979639883) (lf 1639370194860736556) (lf 123157516910646)) (node (lf 3288702989) (lf 132505178595473) (lf 136905641107641) (lf 3288702989))) (node (node (lf 4899086345) (lf 12416622741) (lf 136903762043081) (lf 3342667)) (node (lf 14161436819) (lf 12953559217) (lf 1612345298024710182) (lf 3187075)) (node (lf 56628540153895) (lf 7315497035) (lf 13577380161131920359472) (lf 117661569302606)) (node (lf 1360112928808026126) (lf 63227757748243) (lf 8657969217) (lf 1360112928808026126))) (node (node (lf 13624369291) (lf 101167352037526) (lf 14698569931) (lf 3473755)) (node (lf 118209782145171) (lf 12027736546106405347334) (lf 66528037642281) (lf 119856431841296)) (node (lf 3825541159) (lf 52232104534087) (lf 1666395090623021106) (lf 123159932829786)) (node (lf 62125695688721) (lf 1744981) (lf 3391773) (lf 62125695688721))) (node (node (lf 113809185431687) (lf 106115288719529) (lf 1008927827197329612) (lf 3457383)) (node (lf 14698111123) (lf 4899528713) (lf 1630362445917470794) (lf 1277980)) (node (lf 3154468875) (lf 53331750412365) (lf 136905641320661) (lf 136354877866086)) (node (lf 132504104607917) (lf 9003002018649834406036) (lf 3522863) (lf 132504104607917)))) (node (node (node (lf 4764852231) (lf 133052988022930) (lf 6510288983) (lf 3473729)) (node (lf 14027202705) (lf 105565801316524) (lf 1859683) (lf 3391859)) (node (lf 12953297041) (lf 129206509478091) (lf 132507057627309) (lf 136351656640566)) (node (lf 12684992683) (lf 132505178546321) (lf 136905573990584) (lf 12684992683))) (node (node (lf 2885804043) (lf 1499191) (lf 1117015867454570708) (lf 3457359)) (node (lf 99516339626131) (lf 178126521466952) (lf 127008828350631) (lf 3383707)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 132506789224625) (lf 128656685744206)) (node (lf 96218744414351) (lf 118211795902611) (lf 3326211) (lf 96218744414351))) (node (node (lf 15944059559947) (lf 3825655861) (lf 1810525) (lf 3318163)) (node (lf 118209782145159) (lf 127008023060679) (lf 136905372803303) (lf 131951059927056)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 134706483716307) (lf 133055537627226)) (node (lf 62126769446953) (lf 6241853525) (lf 3195173) (lf 62126769446953))) (node (node (lf 11745222795) (lf 136902151184553) (lf 6510338139) (lf 3342697)) (node (lf 51131384569883) (lf 99135754527527676485877768) (lf 15906726115) (lf 117659421818926)) (node (lf 96218878664843) (lf 62127843434513) (lf 136355885498548) (lf 1917034)) (node (lf 132504104607889) (lf 12617996333166656897046) (lf 3359031) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 4094107701) (lf 8120901717) (lf 3178821)) (node (lf 3422773267) (lf 1581121) (lf 133606435250403) (lf 3277173)) (node (lf 123158188490896) (lf 120410416439435) (lf 130307833036972) (lf 119859653066816)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 1925339) (lf 15906250925))) (node (node (lf 9597722763) (lf 1396146674501730326) (lf 1794139) (lf 3408215)) (node (lf 1237015) (lf 14228750536) (lf 127558852591782) (lf 3506559)) (node (lf 100617059360903) (lf 13758980237) (lf 132506990543024) (lf 1687630)) (node (lf 96768768655502) (lf 133605361377491) (lf 3482023) (lf 96768768655502))) (node (node (lf 918828891648401546) (lf 8120639543) (lf 53332555702301) (lf 3490145)) (node (lf 1261056277933637652) (lf 127008023044231) (lf 136904835915945) (lf 100066027552796)) (node (lf 12416589993) (lf 114912858267791) (lf 16309182643) (lf 128657893703776)) (node (lf 97318524526737) (lf 14832804051) (lf 3326245) (lf 97318524526737))) (node (node (lf 13892706439) (lf 4094058539) (lf 6376087631) (lf 3457387)) (node (lf 14832345243) (lf 14564335817) (lf 130307900137643) (lf 131953073193006)) (node (lf 128654538801323) (lf 53331750363153) (lf 66528306077785) (lf 136355683172466)) (node (lf 8855301943827497287824) (lf 119311441748167) (lf 3506487) (lf 8855301943827497287824))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 972895731106496662) (lf 3473723)) (node (lf 44533509398543) (lf 1548349) (lf 12987084341976450695248) (lf 3342701)) (node (lf 10335993998) (lf 1663051) (lf 1941613) (lf 113261912113206)) (node (lf 4094009387) (lf 132505178595529) (lf 13872528070709319761976) (lf 4094009387))) (node (node (lf 13356032135) (lf 12685058227) (lf 136903762043093) (lf 3162439)) (node (lf 14161207443) (lf 1441222253865304112) (lf 1612345848116297798) (lf 3424633)) (node (lf 12081004712) (lf 1053962173263995018) (lf 13577380161132188991568) (lf 133053792796736)) (node (lf 1360113478899417126) (lf 63227623530515) (lf 8658034785) (lf 1360113478899417126))) (node (node (lf 11476787339) (lf 100617327796375) (lf 121510733439179) (lf 3359067)) (node (lf 5838921751) (lf 47834057990151) (lf 66527500755017) (lf 105562780467216)) (node (lf 1035927981128999046) (lf 15906480269) (lf 1666395641519816786) (lf 133055269191766)) (node (lf 26941189333009) (lf 1089988771796639890) (lf 3522833) (lf 26941189333009))) (node (node (lf 43433863553039) (lf 8120705081) (lf 121510733389981) (lf 3359079)) (node (lf 10537361555) (lf 1646665) (lf 1117020816129196200) (lf 128653330300956)) (node (lf 3154485291) (lf 114363102445710) (lf 66528306159669) (lf 128658296356966)) (node (lf 106114751783057) (lf 14564368533) (lf 3440943) (lf 106114751783057)))) (node (node (node (lf 4764803079) (lf 133602945179827) (lf 1777753) (lf 3375425)) (node (lf 11879456911) (lf 35738221977629) (lf 15101305041) (lf 3482023)) (node (lf 1581201) (lf 50033081278475) (lf 1639371844329504812) (lf 126456051843126)) (node (lf 7315267629) (lf 132506252353741) (lf 136904835801273) (lf 7315267629))) (node (node (lf 92368641532038) (lf 16443187381) (lf 136904298930389) (lf 3359055)) (node (lf 7748434236364146507923) (lf 12953526449) (lf 128108608643271) (lf 3219847)) (node (lf 56628540203047) (lf 6241787981) (lf 132507057856721) (lf 119860592590926)) (node (lf 97318524510375) (lf 63228026183699) (lf 8657838145) (lf 97318524510375))) (node (node (lf 13624500363) (lf 100617260679318) (lf 14698569883) (lf 3490139)) (node (lf 12282159239) (lf 118211393167559) (lf 13282160193960348811304) (lf 123154966773776)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 16443662563) (lf 126458467762266)) (node (lf 62126769446957) (lf 6241820755) (lf 3490077) (lf 62126769446957))) (node (node (lf 11745239183) (lf 136902151184567) (lf 1008927827197329564) (lf 3506535)) (node (lf 14698111115) (lf 5973352521) (lf 1630362445917470762) (lf 100067235512366)) (node (lf 7181033515) (lf 53331750412361) (lf 136905641320629) (lf 1884262)) (node (lf 132503030833297) (lf 1761367) (lf 3211569) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 3825639475) (lf 5973401673) (lf 3506497)) (node (lf 1204243) (lf 105565801316508) (lf 63229100089443) (lf 3424627)) (node (lf 15100780689) (lf 113813212455051) (lf 131957302051020) (lf 1490998)) (node (lf 15906218155) (lf 132506252353681) (lf 136904768684216) (lf 15906218155))) (node (node (lf 5033287691) (lf 31339772796967) (lf 1117012018962530504) (lf 3490127)) (node (lf 98966516703378) (lf 1679561) (lf 127558852821190) (lf 3408255)) (node (lf 100617059377319) (lf 14027432139) (lf 132506990739664) (lf 131955220676686)) (node (lf 792729753094504590) (lf 133605361361107) (lf 3350935) (lf 792729753094504590))) (node (node (lf 24740957921293) (lf 35737953558569) (lf 53332555817045) (lf 3375457)) (node (lf 963870385950048390) (lf 127008023109831) (lf 132506789404873) (lf 133050571571216)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 134706483585203) (lf 136354072559706)) (node (lf 62126769446929) (lf 5973385237) (lf 3227941) (lf 62126769446929))) (node (node (lf 13892706443) (lf 864792845495992488) (lf 6510338135) (lf 3359083)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 130307900334251) (lf 119858445107246)) (node (lf 129204361732267) (lf 62128917192781) (lf 134706416484532) (lf 133057014022256)) (node (lf 7084346957107568115856) (lf 12617969311018801217558) (lf 3408183) (lf 7084346957107568115856)))) (node (node (node (lf 11208351879) (lf 3825639445) (lf 6510288969) (lf 3227973)) (node (lf 12013707411) (lf 35738222010417) (lf 15705358563) (lf 3309941)) (node (lf 160532187676712) (lf 129206509461643) (lf 131957301805228) (lf 123158187999296)) (node (lf 15906349229) (lf 1728595) (lf 16242262234) (lf 15906349229))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3424599)) (node (lf 3691175955) (lf 1630279) (lf 127008761233574) (lf 3539327)) (node (lf 127005875364007) (lf 14832771277) (lf 132506722107568) (lf 119861129461846)) (node (lf 96218677297294) (lf 120410953375891) (lf 3514795) (lf 96218677297294))) (node (node (lf 1171471) (lf 4362543157) (lf 12839352759550854397980) (lf 3514795)) (node (lf 1261056277933637640) (lf 1035945575865450695) (lf 136905372803273) (lf 105563585773596)) (node (lf 11879653513) (lf 113813078204559) (lf 133605898215603) (lf 131956428636256)) (node (lf 132503030849709) (lf 16443416787) (lf 3162407) (lf 132503030849709))) (node (node (lf 113811198697607) (lf 172627352502314) (lf 6376054863) (lf 3539307)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 15772442827) (lf 133052584837166)) (node (lf 128654404575370) (lf 62128917192721) (lf 66528306077753) (lf 1982578)) (node (lf 8855301943827363070096) (lf 119311441748119) (lf 3522871) (lf 8855301943827363070096))))) (node (node (node (node (lf 1204363) (lf 7717969971) (lf 118761685926038) (lf 3506491)) (node (lf 10035389090457605750792) (lf 4362575925) (lf 12987084341976450662480) (lf 3285391)) (node (lf 1286289) (lf 50033081294923) (lf 62129722712141) (lf 117659958689846)) (node (lf 7315234859) (lf 132506252353743) (lf 136905641238745) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 123709622509769) (lf 3342663)) (node (lf 12013756563) (lf 1441222253865271344) (lf 1612345848116297766) (lf 3449251)) (node (lf 1368103) (lf 1679437) (lf 13577380161132188991536) (lf 136352327729216)) (node (lf 1360113478899417102) (lf 63228026216531) (lf 8658034753) (lf 1360113478899417102))) (node (node (lf 13624270987) (lf 101167352135846) (lf 14832853203) (lf 3391835)) (node (lf 12282159251) (lf 56630151012359) (lf 66527500754985) (lf 113259361976336)) (node (lf 1035927981531652230) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 136353804124246)) (node (lf 35737416622097) (lf 1089990970819895442) (lf 3490073) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 106115288719541) (lf 123709890928797) (lf 3408231)) (node (lf 10537361547) (lf 5436416071) (lf 1117024664621220008) (lf 131951865233436)) (node (lf 58827026571307) (lf 113813011087502) (lf 1675403390463148084) (lf 131956831289446)) (node (lf 132504104607919) (lf 16443482325) (lf 3457327) (lf 132504104607919)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 53332287348809) (lf 3408193)) (node (lf 14026940559) (lf 106115557138589) (lf 15101272273) (lf 3506545)) (node (lf 1843345) (lf 12175328513094859710474) (lf 132507057873101) (lf 128655075131446)) (node (lf 7315365933) (lf 132505178579089) (lf 136905574121688) (lf 7315365933))) (node (node (lf 900812294115631238) (lf 16443220149) (lf 136904298930377) (lf 3408207)) (node (lf 1946329107) (lf 106115490054320) (lf 128108608643239) (lf 3416479)) (node (lf 56628003266567) (lf 7315529805) (lf 132507057856689) (lf 123159127523406)) (node (lf 97318524510351) (lf 120410953392339) (lf 3162371) (lf 97318524510351))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 14698504347) (lf 3539291)) (node (lf 14429642887) (lf 127007486189767) (lf 13282196222757367775272) (lf 126453501706256)) (node (lf 3825606697) (lf 12322785372643846045710) (lf 16443662547) (lf 128657491050586)) (node (lf 62125695672337) (lf 7852433491) (lf 3522845) (lf 62125695672337))) (node (node (lf 13892722831) (lf 136901614297257) (lf 1008927827197264028) (lf 3539303)) (node (lf 981870491076804746) (lf 7047094345) (lf 1630362445917274154) (lf 105564793733166)) (node (lf 58827026554891) (lf 62128917192783) (lf 134706483601589) (lf 131957099724906)) (node (lf 132504104607913) (lf 48934106587207) (lf 3162419) (lf 132504104607913)))) (node (node (node (lf 4764917767) (lf 4094074931) (lf 8120901719) (lf 3522881)) (node (lf 1812127763) (lf 105565801250972) (lf 194620672491619) (lf 3473779)) (node (lf 15101075613) (lf 120410282221707) (lf 131957302050988) (lf 113262583201856)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 1990891) (lf 12685025453))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 1117015867454570696) (lf 3539279)) (node (lf 116558702747794) (lf 1745097) (lf 127558852821158) (lf 3441023)) (node (lf 127005338443943) (lf 14832738507) (lf 132506990739632) (lf 133054732320846)) (node (lf 96768768688294) (lf 120410819158163) (lf 3416479) (lf 96768768688294))) (node (node (lf 774704907479523466) (lf 4362543159) (lf 53332555817037) (lf 3440993)) (node (lf 5972877333) (lf 118211393151111) (lf 132506789404841) (lf 136349106503696)) (node (lf 12416524455) (lf 114912858300615) (lf 16309313747) (lf 1785946)) (node (lf 91882494582086001678942224) (lf 7852499029) (lf 3260709) (lf 91882494582086001678942224))) (node (node (lf 113811198697611) (lf 1116994424628740264) (lf 6510338127) (lf 3391851)) (node (lf 10478164998020038606860) (lf 14564270279) (lf 15906726091) (lf 123156980039726)) (node (lf 129204361715851) (lf 53331750395921) (lf 136355885252788) (lf 136355548954736)) (node (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 3424567) (lf 8855234388183685070992)))) (node (node (node (lf 13355835527) (lf 7852204085) (lf 8120967257) (lf 3260741)) (node (lf 14161191059) (lf 1441187618913452080) (lf 16242229475) (lf 3342709)) (node (lf 1417385) (lf 1053962173398221003) (lf 1974385) (lf 126456722931776)) (node (lf 15906218125) (lf 50033618231379) (lf 1056863) (lf 15906218125))) (node (node (lf 11476770955) (lf 101717107957927) (lf 12765570287955625000986) (lf 3473751)) (node (lf 5838659603) (lf 56630151028807) (lf 1908841) (lf 85771570872336)) (node (lf 127005875298439) (lf 15906513101) (lf 1085497268139327664) (lf 123159664394326)) (node (lf 1450033) (lf 133605092909203) (lf 3547567) (lf 1450033))) (node (node (lf 25839664226315) (lf 66524816023605) (lf 123709890978005) (lf 3539297)) (node (lf 1269787) (lf 963883583378350214) (lf 136905372803241) (lf 113260167282716)) (node (lf 15637815465) (lf 114363102478534) (lf 1099011914909499570) (lf 133055940280416)) (node (lf 106114751783081) (lf 14295916693) (lf 3244331) (lf 106114751783081))) (node (node (lf 13892968591) (lf 172627352502298) (lf 1843297) (lf 3178861)) (node (lf 1269911) (lf 14027399305) (lf 15772442795) (lf 136351119769646)) (node (lf 128654538793098) (lf 123709085573325) (lf 13872528070710125199448) (lf 2031736)) (node (lf 1466419) (lf 119311441649815) (lf 3359035) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bba3c0c3bb0805 0x1b123c1c1cb03aa 0x1b063c186c10392 0xd8a3c1c2fb0575) (w 0x14aa3c2c36705ea 0x1acc33247878d82 0x17923c4c60d0ccb 0x1e36334878b8d4e)) (q (w 0x1d723c7c6b30c19 0x185a3c8c777083e 0x107c3ac46178b7e 0x1a9c35247938ed6) (w 0xa9a3cbc6110f2b 0xbec21c479983aa 0x1e7635985e08f37 0x1a9635286a70cad))) (q (q (w 0x16823cfc4c10afd 0x1ac23d0c5c10d62 0x168432a87a38d66 0x17fa3d3c4870f4b) (w 0x16ec33545ff8d66 0x1a8a3d5c4ab0f53 0x1eb62d087a38f46 0x1e3c2f0479f8f3e)) (q (w 0x1ebe12782488bc3 0xd923d8c15909cd 0xcd43c147b38036 0x1a223dbc3650f6b) (w 0x14ac35887b98d66 0xc5415d47bb8b42 0x175435086808f7b 0x170a3dfc11d0a16)))) (q (q (q (w 0x4b40d245c38cba 0x1f0e0e482a68f83 0x1b9a3e2c6bb0b41 0xdf424347c78516) (w 0x1f2e03f81ba8f93 0x1f3623984750e79 0x1f3439f84790e95 0x1ede3db83668f9b)) (q (w 0x69a3c3c4c10f0d 0x1aac2f747cf82da 0x82608e82090ba2 0x8da2f7c0d10209) (w 0x12c427247d184b2 0x8b42bb47d385f2 0x14f419f85368aef 0xbd417d84088fab))) (q (q (w 0xb841c082ba8faf 0x88c10847d985ea 0x1f762ff860c8fb7 0x134c29b47df84fa) (w 0x1f8e1ec87b48fc3 0x134c3f2c13d096d 0x1c8c37787030e3e 0x1cc00447e78e4e)) (q (w 0x196a3f5c7010fd3 0x1fbe30a87ed8cba 0x18d2319c68d0c65 0x1fc62f486358cba) (w 0x19123f9c5b90bed 0x16f430346458d66 0x1fd635786008b7b 0x1d222dec5bd0c99))))) (q (q (q (q (w 0x188a3fbc75708f2 0x1fe62ed82b30b6a 0xd7a3fdc3830575 0x11843fd47fd85aa) (w 0x1ade35b85a08ff7 0x1cf623d847d0e79 0x6a43ffc5bb0bcd 0x11f439f48018c26)) (q (w 0xdfc15d480388ee 0x3ac0768008900b 0x1d8c2398756900f 0x202e35985f29013) (w 0x203e11d880d8c1a 0x18e231ec6a70c79 0x1a3435c46398d66 0x17aa2f3c5a10bce))) (q (q (w 0x20460d485eb8b7e 0x932409c63d0c61 0x10443894815827a 0x195240bc70b0e0e) (w 0x76409248198c72 0x207603f81b89037 0x176a40fc61b0565 0x188c2dac11d0b6a)) (q (w 0x206a10ec2b3043a 0x10041b345db83be 0x20863f782a49037 0x22411c3bd080d) (w 0x1cc082482580ea 0x20a64128716904f 0xaba415c07f0209 0x1fd42fa482d83ce)))) (q (q (q (w 0x20be11e827f0feb 0x18b2418c8010549 0x20d632a88338d66 0x18ec323c6af0c8d) (w 0x1de241cc43f106f 0x12a241dc76d09a6 0xe1c3bc483d8cd2 0x1c040f38778907f)) (q (w 0x20f62dc883c9083 0x12a4421c7a90c7d 0x17de3c585f6908b 0x12ea3c5c6a70c61) (w 0x4f40de4847827a 0xd8c171804d1093 0x1d32425c07706ca 0x1baa426c769074e))) (q (q (w 0x1e3c358484f8516 0x1b8a358c5a1054a 0x6540db478f8516 0x21461c381dd0a76) (w 0x14f2429c4950eb5 0x144c29c48558fb2 0xecc20348578702 0x14dc17e84e490b3)) (q (w 0x1544109485b8a76 0x197435d485d844e 0xbec180853c8d77 0xbec19a839a90bf) (w 0x1a2a430c36506ce 0x135418148638b76 0xcfc28e4865870a 0xadc15c839a90cf)))))) (q (q (q (q (q (w 0x19d6359867490d3 0x9da16cc2d906c9 0xa9a13bc11f0246 0x2004153486b838e) (w 0x1a52400c59f038e 0x180e30186958d4e 0xd9c436c3350649 0x1acc348486f86ca)) (q (w 0x1ace28285368d23 0x14dc438c33f0a35 0x21d60b088738a7a 0x200243bc15b03e9) (w 0x1a443444879825a 0x21ee06480088d23 0x1f7413f487d819e 0x8da440c2a310ff))) (q (q (w 0x16ba441c1ab0bee 0x42e888858d56 0x59c0b78887823a 0x5be2b1858282cf) (w 0x1a4a444c41f0b05 0x5b40d5488b8d5e 0x1a4c3578666911b 0x16c42d78000911f)) (q (w 0x16c617a82e28b5f 0x334448c0c70011 0x225620f84889127 0x8f244bc02306c9) (w 0x2266103827d0fea 0x16c61b385b106c5 0x6440be489b8636 0x227e35785e2913b)))) (q (q (q (w 0x1f7414048a18c02 0x228e14c82ae8fbb 0x47c09088a583de 0x1cec23b8762914f) (w 0x22ae1c282ba9153 0x1822456c12d0355 0x96c44445bf8b7e 0x222605d81048c13)) (q (w 0x17e2457c12d0955 0x58c14048b18b76 0x22d618c83669167 0xc6439784750e55) (w 0xa9a3e6c8030f9a 0x1a942c2480384b2 0xdf40e5852a8d4b 0x22e62608584916f))) (q (q (w 0x184a316c7b90c59 0xa2c44045bb8b76 0x16ec34547b98b3e 0x1a2e10387b88b77) (w 0x8e2348c6910a95 0x1a4a3dcc2a3101a 0x1a3433d4693913e 0x64c0cb81b88cf7)) (q (w 0x20360aa81b88d1b 0x9fa335c8b10cd5 0x5b42774881840e 0x22c63578676913f) (w 0xf741e248bb8bea 0x22fe1c28364917b 0x9f2460c49509e1 0x135429a48c38b7e))))) (q (q (q (q (w 0x1d64239874c918b 0x1d6c239874e918f 0x232e25f84a49193 0x12423fdc45f0ff5) (w 0x1ec00448cd870e 0x14f425f8584919f 0x1e662cf879891a3 0x1bee37d81c70da5)) (q (w 0x1bea469c1a30392 0x167c45c46fb8d82 0x235612d87269173 0x235e03d80210209) (w 0x101c16684230575 0xbdc17048d98816 0x102246dc40b080e 0x102246ec427059a))) (q (q (w 0xf641ed849106ae 0x237e46e88d90576 0x19a4278834b0955 0x17942db85b90cee) (w 0x12540b681ab0bc6 0x16de22681048697 0x9222dcc6a70cd1 0x92233bc14302ae)) (q (w 0xb541b346a78426 0x238e23082ba91c3 0x239601080250815 0xd8a473c3e10575) (w 0xb341af48e980fe 0x1c5c03d882891d7 0x23b640381049053 0x412477c4a10969)))) (q (q (q (w 0x48c0fe48f181d6 0x1f8e3f1840891e7 0x14d429d815f09c9 0x108c21382ba91eb) (w 0x23e616b840a91ef 0x23ee11d85f70349 0xaea47ec42f0575 0x47c13c48ff85ee)) (q (w 0x240e47b84089203 0x15d2482c3db0575 0x241e2c78595045a 0x101a484c45f11c5) (w 0x47c0fc490b888e 0x119408d41f983f6 0x206e40d845083f7 0x243638f84950e41))) (q (q (w 0x8ea487c3570805 0x138a335c4a90cd6 0x24462c7859302c2 0x7f40ad815f0b29) (w 0x244e0dd81bd02e6 0x13ba48ac1770379 0xe0c40249178cf6 0x246603f8366900b)) (q (w 0x50a48dc38706bd 0x19dc126491d82ae 0x247e2fb823a8cef 0xacc00088850c35) (w 0x1ce423d87548c37 0x24861c882ba910b 0x1cf439684790e55 0x248e25f85908e7b))))))) (q (q (q (q (q (q (w 0x1d023fcc7f90239 0x1b1a399c73308fa 0x1bca492c6c908fa 0x1cd2378c6f108fa) (w 0x1bf2379c74308fa 0x8ec1038769025a 0x18342e085f30472 0x3522e0c59f054e)) (q (w 0x16b439445f3814a 0x249e17b82de8dfb 0x11ba410c8210905 0x1a3a236c46d0572) (w 0xeec203446f8cba 0x24a643f82a48d1f 0x164a495c31906bd 0x922496c58f02c2))) (q (q (w 0x1e8c2c1492f8416 0x1e9424147a38b42 0xc1c186861a9263 0xbf417a84ba860f) (w 0x24ce2148406861b 0x14da49ac3410a35 0x134c29e493783de 0xfdc40c84869273)) (q (w 0xea41cf861a9033 0x186e25f853c873f 0x9941538585037e 0x23f621688fc9277) (w 0x24d2490c38d1241 0x24f629e85350336 0x1ed415d833f0a05 0x165c1e3493f85f6)))) (q (q (q (w 0xb5420549418b36 0x203640681bc9287 0x2516025804306c5 0xc3c2d9860b0c55) (w 0x11bc32d430f8002 0x4e426b84b688df 0x196e20f84828c57 0x50a4a3c4531261)) (q (w 0x1aec320494982aa 0x1ad42d046bb8b42 0x188e31182b28d6b 0xd9a4a5c0750209) (w 0x14b42c7494d80ea 0x190632e86408a5b 0x1af24a7c0d50209 0x25462d082830b7e))) (q (q (w 0x1af42fec6190bf9 0x101a4a9c5a10472 0xd7a4aac4030046 0x16824abc363003e) (w 0xe1c4ab46b98d72 0x256e2fe823c92b3 0x25564aa82e10805 0x25761af895705c5)) (q (w 0x257e01280230495 0x24424b0c26f0b29 0x10a424849638852 0x924010814292cb) (w 0xcfc2484967848e 0x130425249698682 0x25b60ad824a92d7 0x16524b7c0a50491))))) (q (q (q (q (w 0x25c626d84b702ae 0x136c4b9c139096d 0x187630e82b292eb 0x12d425b802505bd) (w 0x12d43d884bc92ef 0x180435786b48f63 0x163a4bcc2810c03 0xc4c4ae497b89a6)) (q (w 0x25fe0ac84e292fb 0x2552310c6210565 0x197432649818852 0x1806300827e8c9b) (w 0x19a24a6c31d1299 0x1e9424246698f16 0x260e161834c8f17 0x14d24c2c2d50805))) (q (q (w 0x49c253498789a6 0x262e15e83529313 0x164a4c6c257054d 0xa6c37d498f84da) (w 0x264603a88ce8df7 0x1822432c2cf10c9 0x1cc48a46098b4a 0x1f262d487c8922b)) (q (w 0x208240cc4751031 0x1cc48948218b5a 0x62d980009227 0x4722d9c5d10239) (w 0x175408e45d18ba6 0x17562eb811c8ba7 0x88208ec5d90239 0x187c15942218be2)))) (q (q (q (w 0xbce31482f28567 0x172a2d0c6bd0b41 0x1abc11045cb8d5e 0x171e32e85c68443) (w 0x17122e6c65d0b99 0x18642e445c58c32 0x173e30c85ce8b93 0x18922ebc6ab0cc1)) (q (w 0x1aac2ee45d98d56 0x174635685d08bbb 0x18722e9c6a10ba5 0x1a1c2ea45f18d42) (w 0xace34382b28bab 0x230cc6530c41 0x5643e940018c16 0x18762d187868c17))) (q (q (w 0x129230fc0031095 0xc2c4c146219086 0x18a6323862e8c4b 0x66c08f84e50a79) (w 0x197647a86538a36 0x932330c2410fb5 0xa2c1514687803a 0x1aae1a0853a8d43)) (q (w 0x131626284c70ff1 0x131e00280a50ced 0x922356c7a10c19 0xc444ae46af87fa) (w 0x1e1e2fe82388d7b 0xc923e9c8370885 0xd941af8843808e 0x14f40cd851a9097)))))) (q (q (q (q (q (w 0x15ac4bd49838a6a 0x26561d889849327 0xf0a4cbc6ad054d 0x43314999814a) (w 0xa9c3cb85849337 0x14d40df84bf133b 0x344204499f8a76 0x268e00280ee9343)) (q (w 0x269610780c70491 0x1eba4d3c4d31279 0x55412349a983fe 0x26b61df840a9357) (w 0x264a4d7c2db0815 0x1a5431849b1885a 0xb1c1a949b38a8a 0xeb4183406380c6))) (q (q (w 0x26d635682a2875b 0x11c00182e306c9 0xfca4dcc325136f 0x7400449bb818a) (w 0x174433884cc937b 0x13ac33d863e899b 0xc2c161849507e2 0x12843d84671874e)) (q (w 0x27062698976937f 0x14da4e1c39d080d 0x15842c949c58a22 0x16ec29549c7849e) (w 0x9b42ca45bb854e 0x131e05584c69393 0xaf420549cb878e 0x273e00f840a939b)))) (q (q (q (w 0x100a4e8c5b50d09 0x10f44e9c2bd073a 0x100c05283c693ab 0x135425a49d78812) (w 0xb4c25a49d985a6 0x14ec17e853693b7 0xfdc007835493bb 0x87c2b342c5858a)) (q (w 0xd3210fc57f0b0a 0xc8a194c32d0652 0x194422e45678672 0x34c4d7445d8be2) (w 0x26be17b84388ca3 0x19ca4efc2bd0811 0xbe425b49e18b6a 0xb6c20449e3897a))) (q (q (w 0x279e30682a693cb 0x14fa4f4c0a70491 0xb0c1f849eb8a0a 0xadc16989d693db) (w 0xad426a898293df 0x119423182ba89ab 0x93c2b0859088c7 0x174c2ef817088cb)) (q (w 0x174e06789e482e3 0x241a2efc0cf0811 0x9b415749f185f2 0x12d4012814093e7) (w 0x88c10949f5896e 0x4fc4fbc24d0496 0x10ac20449f9819a 0x1744c549fb85a6))))) (q (q (q (q (w 0xaea4c5c1050812 0x109415d49fd89ba 0x136425a49ff8856 0x276e26c89da9403) (w 0x25da4f2c0d313c9 0x241a501c4b505ee 0x134c4bd8a0587ce 0xf8419e8782940f)) (q (w 0xadc26e89068f07 0x282e28785349413 0x283615b82fd120d 0x283e35b86950a89) (w 0x7d2508c2690b25 0xcdc4b24a138322 0x4842ba4a15866a 0xe8c1d64a1789c6))) (q (q (w 0x102c258824a875b 0x27b61d389ec9433 0x27b2505c9211415 0x15b450846bb8d76) (w 0x286e17d84d49423 0x10c250ec56b0862 0x2e407e4a1f87b2 0x288e1ce89549443)) (q (w 0xaea4edc49b13b5 0xb5425a4a258a1e 0xd7c17b895c944f 0x189c15882ca9453) (w 0xe404b8001061e 0xfc421e843f002e 0x15c42c9400187e6 0x75c2e885ec8073)))) (q (q (q (w 0xb5c3d98408812f 0xac61ee82ba83af 0x50a187c3690f15 0x15a22e8c4df09a6) (w 0x17b62a2854b0432 0xb2a313c4131375 0x5e1f983f1002e 0x275a000c3a70001)) (q (w 0x250a165c2b7059a 0x74c2da47b38196 0x85410449bb839a 0x28ae19b88e6842b) (w 0xd8a516c2f906bd 0x32c2034a2f863a 0xce429a4a31877e 0xe0426987fd1467))) (q (q (w 0x28de189835e946b 0x260a455c3811155 0x28e615d838509ba 0x101a475c38511d5) (w 0xad44be4a3b877e 0x1ff4421836492fb 0xb34425484385aa 0x194e19c8652947b)) (q (w 0x260a108c2250421 0x194c47a4a339466 0x212c17c89828ca7 0xe1415a85990b2e) (w 0x241619b8904947f 0x23d6c7ad0b09 0x120c32a86390c8a 0x1a7630c869c8003)))))))) (q (q (q (q (q (q (q (w 0x1142520c411090d 0x412521c40b06ba 0xf1a522c45106ba 0x2944c24a4787b2) (w 0x1ec2524c2d50812 0xd8a525c4b50602 0xb3c5004a4d80de 0x293e19c835e9403)) (q (w 0x121c2c28523054d 0x1e843f687950c1a 0x14aa291c7c50d6e 0x11be1be87c908de) (w 0xfc2528c3a707e5 0x13042954a53874e 0x10f441b83f894ab 0x296615e891a94af))) (q (q (w 0xd7a2dec5bd0501 0x29761678a5b8892 0xaea52fc0e3087d 0xd0429a4a6187ce) (w 0x134c25a4a638576 0x299e139859494cb 0x1644534c3e30ae9 0x1642536c12114d7)) (q (w 0x2940044a6f845e 0x1022539c02114e3 0x107c3894a7585ae 0xcc41ea821c94ef) (w 0x3dc07a814f0316 0x87607280088317 0x1eda198c2650e25 0xb5c20483d587b2)))) (q (q (q (w 0x39c10e4a7991f2 0x11a423382ba843b 0xa8a234c49108cf 0x47253dc28704ba) (w 0x6e253ec1c10386 0x14c40dc4a7f83d2 0x2a0629981ba8a63 0xd9a541c1dd0371)) (q (w 0xf641e14a8580ee 0x20340a281bc950f 0x294c1d388389513 0x238e1f088e29073) (w 0x2a2e0dd889d0379 0x23f2546c17d036d 0x6ea547c42d1416 0x4dc25b4a9183d2))) (q (q (w 0x2a5627c853a9527 0x266254bc07f06c9 0x1f4c4f6499987b2 0x20dc1f847d3874e) (w 0x1e2425348378886 0x10cc15b84368f13 0x87e34e821e8867 0x10de0e484c11339)) (q (w 0x6da34ec1590289 0x1c06a4137826e 0x2a660e581a6933b 0x163a54dc1270379) (w 0x285c4884a05940a 0x223c2a24a17920e 0x100c5398408953b 0x2a861038238953f))))) (q (q (q (q (w 0x2a8e08f81dd10b5 0xe5a552c5330371 0x3244784aa7866a 0x2aa62cd8a8a91e3) (w 0x1ee2555c7dd0549 0x1ee6145859f04ae 0x1022556c80f054d 0x28c0044aaf948e)) (q (w 0x2ace0f3811a9563 0x8448c87cd1515 0x1f3600180cf0046 0x2aa4012844f1231) (w 0x2aa607680eb0012 0x21b648c886d06c9 0x2a2a55ac1950249 0xd9255bc1bd0092))) (q (q (w 0x23e448c8ab98fc6 0x203c1514abb85ae 0x167c145880f84ae 0x2afe1de88da957b) (w 0x1142560c185110d 0x4f41254ac38646 0xf1419e8450958b 0x12dc29988690736)) (q (w 0x16640dd84a10126 0xbd4171813d0b36 0x2418d891911d2 0x41406880c7019a) (w 0x253c563c8a900fe 0x253e454807f000e 0x79c564c4630235 0x1004228833d0736)))) (q (q (q (w 0x4140dd8093129e 0x246447482f500fe 0x203a4a7c8a90636 0x1ca438a884f0b3e) (w 0x55c2318299055e 0x11440b981ad0242 0xb542008a89028a 0xbd403f81050176)) (q (w 0x49c18d891911d2 0x414003894f01aa 0x203e56388a900fe 0x1d8c4a7c4750e91) (w 0x2b2e4788008958f 0x22a403f880f158e 0x22a403f81050f9a 0x1f36454807f1552))) (q (q (w 0x203e03f80cf1575 0x2022554c1950a6d 0xb5448c47cd8f9a 0x6e40ab804d028a) (w 0x2a2255dc07f0376 0xd941b182d5009a 0x2b3612b8aac958f 0x12d425e81590281)) (q (w 0x81c4cd84988283 0x5b40b5800f0132 0x6a411d82370956 0x1e744058665034a) (w 0x4b42cf82a70c1a 0x2664508280801f 0x3e12b81c7001d 0xb6224cc49309e1)))))) (q (q (q (q (q (w 0x228413e42d980f6 0x22b42fb823c9337 0xb5425e45f7825a 0x2b4616a8140959f) (w 0x50c09081570d4d 0x201c40446a793ee 0x4bc094888695a7 0x3fc53c8ad295ab)) (q (w 0x2b5e103854895a7 0x140a56cc30506c1 0x2b3256dc597093e 0xcf41cd4acd8392) (w 0xd9c1b182cd15bb 0x2b34394810d15bf 0x1c0418d812d1036 0x147c3e6859f0012))) (q (q (w 0x41406780c90176 0x17bc38a880915a6 0x222c2a44acd95a6 0x2b8e2f581a495c3) (w 0x2b9636684730d95 0x1bd637b84730de9 0x2237bc207046d 0x2ba64708ae78636)) (q (w 0x1ca40e482570b81 0x2ec28f8adf021a 0x206c2cc86f90e1a 0x17bc57480090636) (w 0x41447880cf0f9a 0x26322e0cad3159a 0x155c4c246f98392 0x1be4394810d10c2)))) (q (q (q (w 0x5b4278867d0c2e 0x124c182851f0b3e 0x2418e84a11192 0x17bc06781410192) (w 0x23843e682d515a6 0x232656685c1118e 0x1c2638584730e11 0x250a37ac7cd0de9)) (q (w 0x1c2437a88c90fc6 0x231c16a88e106ca 0x2b4c2f78acd0b82 0x238455c89428b83) (w 0xfec3db47e385aa 0x11cc3a848c787b2 0x17840d248c98eba 0x1d7c23987528bc3))) (q (q (w 0x2ae618284f0931b 0x4343738abd0e51 0x2ec2e08adf08c6 0xb3456988091036) (w 0x22543b145c186ce 0x96c11d85fb0fda 0x1db244ac4530b3e 0x8ec2fc87a90952)) (q (w 0x164c2c7824f097e 0x1f641f388950efe 0x2ec2e08369057a 0xffc06480cf15d2) (w 0x202440d836706c6 0x2b4c2f7871515a6 0x206e09687008b83 0x170438a87cd0eda))))) (q (q (q (q (w 0x17bc06480cf15d2 0x33c5738ad31012 0x2b4c08288090192 0xc0417c84088b83) (w 0x6540cf804e912b 0x8e44e38548957b 0x17062e088a8938f 0x2b36353801d13ed)) (q (w 0x277a4cdc99b0355 0x7c25e49df881a 0x26444544ad3803a 0xdf43ba49918b82) (w 0x1d7c36a893d0912 0x12ac2548495097e 0x17942f485b90fda 0x1742cf816d115a))) (q (q (w 0x114c2e088a900de 0x1c042cc8773025a 0x404521876d0f9a 0x22a4205835b057a) (w 0x26441de8407081a 0x122638a85c10206 0x92c21c826d1591 0x101c1f082cd0912)) (q (w 0x4041de8a430816 0x1704454806f0206 0xf8420344899322 0x1f5c51e46d58766) (w 0x1224404475f856a 0xe04527853a8913 0x1bd40df81cb1192 0x232442f82ba915b)))) (q (q (q (w 0x1bd40df81cb115a 0xf64454806f15ca 0x170408184090816 0x12242cd88088deb) (w 0x81c348852a8913 0xda41c087091192 0x28dc12686f5131a 0xaec25080ab077a)) (q (w 0x124c00484bf112a 0x10241ce83d90aae 0xb544a184bd0976 0x1d4081859f0912) (w 0x12262e088a900f6 0x1a46306884f0549 0x1ca437d859f0f3a 0xb342318299055e))) (q (q (w 0x51c33b820b023e 0x290c36a885502ae 0x50c0ac840b02aa 0x2440483bd1286) (w 0x40403d80750912 0x1704454806f0206 0x6a438046f58f9a 0x1ca437d86f50e13)) (q (w 0x21542318299055e 0x47c0ab815902aa 0x1b5416686770416 0x290c20581470286) (w 0x2440483bd1286 0x1bc03d8489024e 0x40408188a900ea 0x51e3e685c100ba))))))) (q (q (q (q (q (q (w 0x253a244c0031339 0x224c0824147828e 0x51e0a387628b83 0x92c12380cd1561) (w 0x1bd625084bc8dab 0xd92168c2d1117d 0x1f361c2898305f2 0x228a404c4d3096d)) (q (w 0x48442ac11f02aa 0x92412380cd0286 0x186e1b4861a9147 0x20c2454c4790ead) (w 0x42c0774831838e 0x22fe42f8a24915b 0xc923dcc2070f71 0xbe417148c9866e))) (q (q (w 0x263617b82e2929f 0x105c15387971171 0x221a4c8c59f04ca 0x3d2029c05300aa) (w 0x151a02ac0e1015e 0x137429a40e1892a 0x28961618352933b 0x6aa51ec3730a55)) (q (w 0x48c0bc45e78bce 0x2b262d58778949f 0x3ee24880fb08e1 0x168241ec83d0c61) (w 0x64c0be48c39186 0x18a6314835095bf 0x6e40db80431379 0x2b9603c8008937b)))) (q (q (q (w 0x2b92574c30b0e35 0x5cc5724aeb80e6 0x2b960ee81b70376 0x2bb600e807f0285) (w 0x12f2577c9e305bd 0xb0c38c449b8936 0x55c0db4af18e3e 0xf6c1e14af382b6)) (q (w 0x6f40ba8a8a95eb 0xdc41be873495ef 0x2bee22c86ea95f3 0x2bf608d842904f1) (w 0x1d5257fc41f0dd1 0x22542c74b01883e 0x1392581cafd12c6 0x248429e4b05912a))) (q (q (w 0x2c26228859c960f 0xd6c2054b0b8646 0x2c3e111824c961b 0x6dc03c81570289) (w 0xc2c1a64b118372 0x2c561df88da9627 0x2c5e06780790209 0x93258cc6b309d9)) (q (w 0x4ec0de4b1b8276 0x2c7e1d982ba963b 0x412590c01f0209 0x33c5904b238102) (w 0x2bee57d87569643 0x2c962b284c50ed9 0x2c9e15a82b708e1 0x6ea594cafb0ec5))))) (q (q (q (q (w 0x25fa595c01b0042 0x16442c98b2d8602 0xadc4bf8594965f 0x25fe597857507c6) (w 0x1212598c2b9072d 0x1140be4b3386de 0x55c08f8af30376 0x13042934b3582b6)) (q (w 0xadc49084d4966f 0x51c2d689309673 0x24842484b3b88fe 0x2cfe1858440967b) (w 0x12921c9c3930575 0x2a7425246698cd2 0x275c00282e0953b 0xc042734b41878e))) (q (q (w 0x13b25a1c58d02c2 0xa43fc4b4582da 0xc641b1402b8056 0xe240388362968f) (w 0xa54091829680e3 0xb8c19b884a852b 0x16943bf429792ba 0x1bf43b14b498ec6)) (q (w 0x2d3613682469697 0x2d3e2d68257132d 0x1eae24a87ab0d71 0x2a7a52bc3a714ad) (w 0x139a5a8c003004a 0x67442d4b5385fa 0x2d5e223840296ab 0x1e4066813b004d)))) (q (q (q (w 0x105c209876096b3 0x1cfe20f873e96b7 0x89c2aa80ab0425 0xbf455284e28aab) (w 0xadc15c8398954b 0x2d7650289070922 0x1cfe5ad873f0e8d 0x1caa5adc30b0ee5)) (q (w 0x89c123472b8826 0x100c17c895496bf 0x2d8e02281b696c3 0x92c12380a30425) (w 0x2d9e1ad82e096cb 0x6ea563c077158d 0xf8c45f4b6396c6 0x22fe2ca88730b22))) (q (q (w 0x2da60af81590375 0x2dae4a78aa506c9 0x1e123e6c2b50f99 0x21ca5b6c2b5064a) (w 0xff44cc4b6f89be 0xe161c2899c9333 0x2a0a528c47914a1 0x34c58d4b7182ea)) (q (w 0x189623d86249637 0x2cca4f6c47b13d9 0x16b41514b338b52 0x27e600289f896e7) (w 0x2aea35dc47b0d75 0xc5634abb8006 0x2dbe08f8b6e958f 0xb123cfc5a30f3d)))))) (q (q (q (q (q (w 0xad435e42c588fa 0x1f4e23d87d28d7b 0x2c9241bc479106d 0x169c4cf45638ac6) (w 0x24ee2d3893a933f 0x189a000c4730001 0x11e4529462788ea 0x2c9621582ca94a7)) (q (w 0x1be223bc4771665 0x11e441c46f98b56 0x21b603f886c9073 0x19c252bc47914ad) (w 0x16ac21b467188fa 0x2cce4068b6a886f 0x14625b5c28b0d61 0x1941a94519832a))) (q (q (w 0x11d623a82c306e2 0x27da4e7c01b139d 0x163429b4b758276 0x6d656f81b496ef) (w 0x6e2444c05d1111 0x12542534adf8202 0x268e00189a296f3 0x2dee28485070ff1)) (q (w 0x1a7213bc277055d 0x1b625bec0250962 0x5f25bfc73b06e2 0x6dc5b18b81832a) (w 0x2e1613382ae9707 0x2cf25c3c8fd131d 0x2e2e4958b89964e 0x12a25c6c2b50a35)))) (q (q (q (w 0x31c4974b8f8586 0x2e4628081b8925f 0x92240cc8190e39 0x140a14b93844a) (w 0x8945cacb650426 0x2e662ac84a0972f 0x2e6e39d82c30ed9 0x92a5cec2e10811)) (q (w 0x2e342724b9f8036 0x2e8609e8b2e971b 0x31c5d1c20f0499 0xb8a5d3caeb174b) (w 0x21b64368b6d96da 0x92a5d4c04d0b61 0x14041924bab9742 0x2ebe02489bc975b))) (q (q (w 0x139a5d8c4ff0941 0x211a273c4b713c6 0x4925d9c4bf057a 0x13043bf4bb5925e) (w 0x27842674bb78eda 0x27862698590899f 0xe7a168c07b05a1 0x4ec00442c18582)) (q (w 0xdcc397439f8daa 0x82c1234bb98d9a 0x164411382489777 0x2bbe57784bc977b) (w 0x16c24f4c0c713d1 0x20aa5dfc003063a 0x2f061cf889313d2 0x10c25e1c0c70209))))) (q (q (q (q (w 0x14cc4744bc590d2 0x260a5e3c4b715de 0x157a5e4c535068a 0x39c08d456f8ade) (w 0x2f362b0855e9797 0x20b25e7c175036d 0x10944c74bd1850a 0x6ec305836497a7)) (q (w 0x2f5e0ac8b6497ab 0x16628a80590341 0x15d228ac13d09cd 0xf741184bd987ba) (w 0x77c1574bdb87be 0xf9c50b4bdd84e6 0x138c17e8a2c97bf 0x2f860128364945b))) (q (q (w 0x3d405780b100a5 0xdf4242405381ee 0x2f8e4dd8622815f 0x101c20582f711cd) (w 0x2e7e00e8b9e91cf 0x2f9617e82fb0b29 0x9225c6cb8d10e5 0x4f41234be78196)) (q (w 0x114026836297d3 0x2fb61c3853c97d7 0x137c5f7ca6b1391 0x1644534859497e3) (w 0x136e13984db14d3 0x2f1a5f9c0d11589 0x21240dd8a8b009a 0x27e409e8aef00fe)))) (q (q (q (w 0x9c40924bc78942 0x9a4137812497eb 0x2fe62a0859c97ef 0x1022556c59f1559) (w 0xb3421383650206 0x2f5603f8bd497f7 0x6925fec4d313e9 0x20ba349c5470d26)) (q (w 0x5145b1482f818a 0x4b43354bff8012 0x30060b6870e8cd7 0x6e22d2c5a50f4d) (w 0x514001801d02fa 0x301609686f69807 0x1fc60d387f106a1 0x301e097812902cd))) (q (q (w 0x16825cbcb9712cd 0x4b43b54ae395c6 0xe2c29e4c098e26 0xbd417d87809817) (w 0x6940198ac0981b 0xf8c2bb4ac18352 0x30460e482a4981f 0x2b5a1a2c3450a39)) (q (w 0x22c017451d874e 0x1b04391402f85fe 0x4b43b2408b91a6 0xbfe0d487cf0e1e) (w 0x1dda150cac90541 0x265a360c5ab0b4e 0x2d8c36a4ad784b2 0x30560368a7e9827))))))))) (q (q (q (q (q (q (q (q (w 0x1102480c1231201 0x17f43e845bd8b7a 0x2dce1328b72982f 0x4ca60cc54116c9) (w 0x460d281a70022 0x4200ac0150261 0x6e2008c5b30bba 0x24040be413182ee)) (q (w 0x306e33d84ec8267 0x2a2a60ec0770371 0x4ec0dd4c1f80fa 0x29ca611c07d1843) (w 0x1cfc4984a738636 0x309e18c8956984b 0x21ca4acc31912b1 0x1aca614c7e1032a))) (q (q (w 0xf6421a46b3897e 0x30b620689929857 0x1af2617c1d51479 0xe1c49c46bd86fe) (w 0x15b413885929863 0x30d60108a8a9867 0x30de11282231059 0x12425f1c37517c5)) (q (w 0x116452f4c39900a 0xf3e1e785689877 0x2c1a2b4c5dd0b65 0x2b741b145dd89ba) (w 0x11643c54add8f0a 0x12ac17484d0987b 0x12fc60544d1894e 0x30fe1a082ba9817)))) (q (q (q (w 0x230a620c53b10be 0x1740d448c382da 0xf3c2a54c43837e 0x1a7c24b83cf8a8e) (w 0x16ce2d985b50bae 0x31022ebc1bf0351 0x144c4fe4c4187c2 0xe4a4fec53b0a7a)) (q (w 0x9f21c9c9fd071e 0x26c10a4c4582da 0x2ac204dc28104fa 0x2b141238b631656) (w 0x89c4bf4215827a 0x2d8c5464c47965e 0x25ce0b08972951b 0x1432624c06506a1))) (q (q (w 0xcac28649d193a2 0x3136342850c9897 0x13c23ddc4c10f75 0x313e24a86b51162) (w 0x31461128229048d 0x2d9244fc30b113d 0x2643e74c53826a 0x22fc29b409982da)) (q (w 0x134c0f38966917f 0x1940d34c5584da 0x200e0e3880298af 0x1c0262cc2bd0975) (w 0x7441534c5b8376 0xdf43bc41d184aa 0x317e16188ae98bb 0x31860ce81970fc1))))) (q (q (q (q (w 0x2902631c07d0379 0x1b4a520c77f16fe 0x1b4e57c86c706de 0x6e257cc3710d9d) (w 0x95c1984c6583b6 0x235612b88d48663 0x1b2a62cc12718b1 0x4d40dd4c6786e2)) (q (w 0x7243584c6983c2 0x7b40f8812498d7 0x13427d856683e3 0x1c5c03286c48acf) (w 0x31be19e839698db 0x2d92638c5af0cfd 0x93c1254c738272 0x31d60d482a7024e))) (q (q (w 0x1b0a63bc4d30b29 0xc1704c79838e 0x31f614586be98f7 0x69a635c5ab18d5) (w 0xeb421f4c7f82ca 0x4b45c74c818882 0x232e46585949907 0x21ca5b5c5ad16d5)) (q (w 0x2ae2642c537033a 0x15b42c84ab982da 0xfcc16083f6990f 0x322622c86dc8583) (w 0x14da450c8a10355 0x6440924c8b833a 0x323e0968b78991b 0x1e8a648c5bf0505)))) (q (q (q (w 0x7ac0924c938822 0x325e0b68770992b 0x1dba64cc5a90ef1 0x48c0fb4c9b82da) (w 0x5b44cd41f78242 0x327620f87389337 0x1b5a64fc36f0f4d 0x121464e8371083e)) (q (w 0x107c3bf4ca18906 0x1e963d28ca09947 0x328623f8b291261 0x1d22652cb7f090d) (w 0x328c6524ca78826 0x32a65948c24994b 0x32ae39680650d95 0x1b2c65581cb0351))) (q (q (w 0x31445b24cad8ea2 0x1e541eb821e995f 0x13043cf8379065a 0x87e2d289310d6e) (w 0x236a3cfc3e3080d 0x32c6125840b004a 0x153c2ad86af131d 0x1644257855e8d5f)) (q (w 0x100c2c384b49967 0xffc25889c8996b 0x2d34659854d196a 0x12f2659c6af0492) (w 0x102a65bc24507fe 0x32dc50c4cb98962 0x15642a8898f0b22 0xaba357c6af1966)))))) (q (q (q (q (q (w 0x1f5250cc1eb1916 0x10e415d84090962 0x157a645c9d903d6 0x7bc5b74cb387c6) (w 0x317662e86d8996f 0xce429d4cbb890e 0x102265ec8430ffa 0x155c3d84cbf9496)) (q (w 0x165c4a182d50ebe 0x330606980088ebf 0xa3c5c24cc38196 0x9b45de8bee998b) (w 0x1d040b68ae2998f 0x1ff42998a268e83 0x332609f80090636 0x33240a18acd14f1))) (q (q (w 0x82c5c281bf0e82 0x128409381a3044a 0x12845678b0a8e83 0x2e161ab84509617) (w 0x236c582853d0b3a 0xae409281eb1616 0x101c17b843907c2 0x1c05380ab0816)) (q (w 0x10e64fb824d000a 0x1612585c2d5197d 0x32fe35b8795176e 0x1de2664c16d0ee5) (w 0x29cc3fe4cbf997e 0x1ec45a9898513de 0x139c16a8a271496 0x2b345f086a693df)))) (q (q (q (w 0x4846394a7393ee 0x175e2eb82ae96a7 0x2fc25f0c26b16a5 0x275a5f8c26b0242) (w 0x31ce16a898507ba 0x102a665c2d50811 0x1eda4d7c407135e 0x2f4c1e34ccd85aa)) (q (w 0x1aba5e9c0ab0aaa 0x135c4394ccf84da 0x249a26bc11f03de 0x2722668c02307fe) (w 0x8bc4f94cd389a6 0x25fc5b24cd583ee 0x22de26088b699af 0x259a66cc0250285))) (q (q (w 0x72c2374b95972a 0x4e40af84b688df 0x1954520874899b7 0x31743d34a418f42) (w 0x27846678a1c99bb 0x49250ec59719a6 0x3441248ccf841a 0x338623f8ca899bf)) (q (w 0x92c50c855b1971 0x338e0688cdf0492 0x33962cc810919c1 0x28742cb84d719c6) (w 0x2ca41874a1d88fe 0x27cc0ce85990a76 0x83423f812503d6 0x28740d181091146))))) (q (q (q (q (w 0x2e7c07785c0861f 0xeec0a18ce38006 0x26940688cb10496 0x286466f4cb19482) (w 0x28fc2cc84e519c2 0x4240d1830f1962 0x47c452430f943a 0x228c106830f114b)) (q (w 0xc3e0d18a1d0212 0xbdc46284f314c9 0xf8c068843117ca 0x334c26989e1198e) (w 0x23142cd8ca8918b 0x2ac4a04a1d88fe 0xb544a1840907b2 0x34412487a51283))) (q (q (w 0x166c0848b29143a 0x1e9623f830f118a 0x331c1f183ff0861 0x134c4f08a651436) (w 0xd8a462c4a119a6 0x2b9e5738a1d904a 0xfac22883110575 0x9242b9809d0156)) (q (w 0x2b9c07580c7125e 0x24c4432836908a6 0x1cfc2198a410f4e 0x2f842ce89f9005a) (w 0x11fc18787a5118a 0x17ac11285d68ae7 0x1d041de82128baf 0x1d061f68be11286)))) (q (q (q (w 0x1c10985d70b41 0x41402e87410102 0x9241258127100e 0x27e40d1857301a2) (w 0x15ce18787a50b3a 0x21744c7840d1941 0x2e544b3892f0212 0x15cc18781a317e2)) (q (w 0x24bc67145d78b36 0x3441258b950286 0x175c08488a719c2 0x15cc18781a30b36) (w 0x29cc0668ae68baf 0x1e965bf87a68e83 0x1034299859d0e82 0x89c497898f0b22))) (q (q (w 0x229c5ca8225055e 0x21960d181091146 0x1e9a462cca30f49 0x16743a083691946) (w 0x2e544978865118a 0xc3c0d18109114e 0x2a62187c5730bae 0x332439d877900ca)) (q (w 0x121c32f85eb0db2 0x104c3a145738da6 0x53410b82088baf 0xa0c14081a50a12) (w 0xdf4294852b0752 0x1de461d80e30396 0x33243ab86eb0e92 0x191443187730db2))))))) (q (q (q (q (q (q (w 0x195432c85eb0b7e 0x15041198cbb0cbe 0x165c2cc86af194e 0x1d7a0a6c109061e) (w 0x8262cc8ce101a2 0x344124855b080d 0x8243d2840d0e7e 0x424187847f029a)) (q (w 0x10342a88592829b 0x8260d188a30ae6 0x337210bc4130dc1 0x21540a14283994e) (w 0x92c597855511f2 0xc3c104828301a2 0x68c08488a3041a 0x33720a6c597029a))) (q (q (w 0xa0e23f82098e7e 0x33243bc81cb15c5 0x34412581270db2 0x165c187814d0506) (w 0x331c5e98cb8829b 0x15ce06882490496 0x5342b98ca71941 0x250446245738212)) (q (w 0x166c2b980d10492 0x166c5948573184a 0xaba2b9c10908fe 0x335c45181f7044a) (w 0x19666518cdc83ef 0xc3c0d1857303ee 0x16422b9c109029a 0x1de2357cbef19aa)))) (q (q (q (w 0x329a237c6d908de 0x15d425883dd196a 0x10342c98cd516ca 0x68c35784bf08de) (w 0x53418785730942 0x1de41be85a488df 0x11bc65186d90efe 0x22dc36c446f861e)) (q (w 0x1ae43c9879110c6 0x11bc0fb8cdd0efe 0x68c187814d0212 0x2c2c462414d88fe) (w 0x536086814c83ef 0xc3e004813f0da9 0x155c18683eb0575 0x158425b87d50a7a))) (q (q (w 0x1dfc2c28583097e 0x11b424186570f2a 0x42412785991652 0x11fc219873f055a) (w 0x3392219c14d04da 0xa0a237c14d04da 0x11ba2b9c14d04da 0x12cc659465781a2)) (q (w 0x28c4126840b135e 0x3384004820f077e 0x424136847f0b32 0x22259c657029a) (w 0x12cc0a1824d041e 0x195c0a6826b0346 0x1d5c44f873a8967 0x19d632a86750ee6))))) (q (q (q (q (w 0xe5c25782b91915 0x141429d89dd0a6e 0x1d43f146af8cea 0xe5c15c89ae8e83) (w 0x93429d89dd0ab6 0x9b433a86af0a0a 0x32942cc8597055a 0x99c23f81250e82)) (q (w 0x195c0a6826b04da 0x1022357c46f0966 0x141429f87d90f36 0x236c65286750762) (w 0x32423a1c47f160a 0x12143b9865f02da 0x14f42f7836901be 0x165c156874300ea))) (q (q (w 0x19dc0ff826b160a 0x166459486570346 0x9b4259846f0d5e 0x1964084847f029a) (w 0x1942237c14d04da 0x1405a84330ab6 0x9340a682670212 0x10ce23780cd027e)) (q (w 0x19445a1855d0971 0x10cc2b989e505b6 0x3340a6813f049a 0x1664077443388de) (w 0x14001807b020a 0x1e6c4f586748967 0x2c84204840b0762 0x166458280ef194a)))) (q (q (q (w 0x11fc2cb84b31482 0x932259c0050006 0x102c00e84b98ab6 0x16640778b21020a) (w 0x33421984b30506 0xab42378003000a 0x4240a6826b04da 0xda44684433821a)) (q (w 0x1e843d386a30efe 0xab423f873f08df 0x12ce0a6824f04da 0x250c22880470101) (w 0x157615c83af11ce 0x4142ae8c8b0249 0x166c2508439100e 0x1dfa2aec0d113f2))) (q (q (w 0x11fc59484850d4a 0x14dc1b484bf1946 0x167409285110a76 0x11fc0d184b30aba) (w 0x9ac1368267049e 0x10cc084814d055a 0x166c25081f68abb 0x10cc2ae828301a2)) (q (w 0x32920fbc14d04da 0x297c16a86450caa 0x2c042038409073a 0x2ca466e840d15fe) (w 0x157414180d103ee 0x534136810908fe 0x2bb44638b5083ef 0x10e4462891d11ca)))))) (q (q (q (q (q (w 0x9ac133847f0346 0x10cc0fb84b301a2 0x492141c14d04da 0x99c42d82830a22) (w 0x9b40fb82ad04d6 0x5341368659029a 0x6401741f7821a 0x67e0cf8344805f)) (q (w 0x2892045c1a30115 0x11ec589428388fa 0x10ce2d58c2e868b 0x2ef2239c4731875) (w 0x48426d44b384d2 0x15762d587c289b7 0x2cda2b9c4df18a9 0x8a45c946578b46))) (q (q (w 0x177615b85dc8cb3 0xb0233ac11f17fd 0x11ec59f42c188f2 0xbee17d8a0c88f3) (w 0x2b5a352c5a71005 0x7b41c946af8b4e 0xe4e23d8c8083db 0x2cc23a1c37106a1)) (q (w 0xdf436c475f856e 0x273c00f8aae8f23 0x4841358bd68f37 0x38c37247c3960a) (w 0xda425f853e9007 0x7dc3b1453f837e 0x72c36848558222 0x1baa0e5c16d1936)))) (q (q (q (w 0xb0c3a6486581c6 0x1d3244fc3f714a2 0x1d8a451c6e301c6 0x32ba104c10d0412) (w 0x44410448b7827a 0x1cfc23787628413 0x1c0441681e7049e 0x216a237c8550412)) (q (w 0x1e943b148c5971a 0x1c0427c81b900fe 0x674462810d10aa 0x229c39f82ab10b6) (w 0x826104846f0552 0xa3c1488c530249 0x215438088b70412 0x826088846f0552))) (q (q (w 0x1d8a237c077177d 0x1cfc2cc8b291262 0x82608881090412 0x22de09e8559048d) (w 0x231210fc21f0ec5 0x79c41688a716aa 0x23140ac8a8c91a3 0x2e8c57248f990e6)) (q (w 0xa4447c491d9126 0x1c040f3882d11a2 0x262412348d18b2e 0x215642a87009283) (w 0x1dcc3b68bb716f1 0x3444fb81270efa 0x176c104820b0ef2 0x9224c4c6b70b72))))) (q (q (q (q (w 0x21544c489af81a2 0x273425449898412 0x84c09382450156 0x16e44a0822516ca) (w 0x1db45db84950d6e 0xabc3be87790ee6 0x26824a0c9890412 0x1dcc24a896b057a)) (q (w 0x1adc2dc82090efa 0x25041278cbf081a 0x25063bf876d0ef2 0x4443b18ca3043d) (w 0x1de43b689410a82 0x22ce45981b8843f 0xd8a10fc21f0efd 0x140a4a0cadb035e))) (q (q (w 0x2ca40574989860a 0x196a057c1110ec6 0x1b6408c87631652 0x1e8432a859b015e) (w 0x314a057c21f0ef2 0x76415741198242 0x1e44295465b8522 0x49414782af037e)) (q (w 0x53438081190cb6 0x45c08987630982 0x1db43bc87a10d12 0x328c08b8762829b) (w 0x1a8c0a6824f0b0a 0x2bc3bc8bb70f42 0x2be3bf821f0b2e 0x2b3c585815913dd)))) (q (q (q (w 0xab45f9414d944e 0x145425084ff036e 0x2f841048855027a 0x77c2734159815e) (w 0x4f412382150ab2 0x1564661824c843f 0x9ac156851516c6 0x56442a813d043e)) (q (w 0x852057c0af0412 0x270a0acc26b03be 0x2ce415d421f881a 0xab62cd845f08c2) (w 0x2296090826b1149 0x6e402484f91701 0x1f5c1cb882b00fe 0x4343e1853d0faa))) (q (q (w 0x216c0f380d10222 0x2bc42a81e7114a 0xebc58649a18412 0x14f43eb82bb072e) (w 0x2e0c0dc82430f86 0x2a8c32d81950a26 0x196e0f3859d11f2 0x4923e1c26b0231)) (q (w 0x44c32d8511198a 0x1f0c42d89a1022e 0x2bc42a81e70412 0xec43cf855e8227) (w 0x2c1429e87d70576 0x144c5c18243047e 0x127447c826b1546 0x824089859711a2)))))))) (q (q (q (q (q (q (q (w 0x2bc42a81e70346 0x34408884388227 0x196e1df87b28873 0x4940ba891d0871) (w 0x2d8c0ac821504ce 0x79c089813d036e 0x2be10480af10aa 0x259a089c16d12a1)) (q (w 0x2c411042099356 0x10e609a8b628443 0x4c23cfc20f17cd 0x107c65f413180ce) (w 0x208e06588228f67 0x1ca221bc265086d 0x219a3d9c7b304ca 0x6e456d83630336))) (q (q (w 0x21560bb831d00ee 0x27da3d9c0af0f65 0x46a42dc24d0156 0x1784152486780da) (w 0x23462a086a68bc3 0x22ca48ecc890e35 0xa2426248b38b7e 0x9945b98a7b0f5a)) (q (w 0x1dfa4d0c7a10c1a 0x1cc2f747b38f66 0x2736063882a9357 0x1934498821f087d) (w 0x303c2af421f8f8a 0x27ae161873693cb 0x2e72356c6ad10d5 0xf1e1e382b707b2)))) (q (q (q (w 0x4124f7c06714fd 0x624151486790ce 0x115c3be8563054e 0x24c43d687a30c1a) (w 0x1eac39041898f42 0x24ea392c71f0e4a 0x1adc3ca85a506d2 0x2c04506c7a10c1a)) (q (w 0x27ac3b44a258f66 0x1a9a4f5ca5107ee 0x236a520c00701a2 0x14c428143c7878e) (w 0x5dc18e807706c6 0x11544d087288a63 0x1db4057893108ae 0x10e60f184389343))) (q (q (w 0x83c26389e51461 0x31fa53fc0090f3e 0x186453e85b500ba 0x97c13183650c46) (w 0x62415e82e71736 0xda43be872914a6 0x19042f5845508ae 0x1f142d089310f4e)) (q (w 0xce447a41898822 0x212e425835f056a 0x158c2da82630b09 0x107c4d045638aca) (w 0x2bc506871a9343 0x28363d987490822 0x26840578a250e35 0x28961f987489343))))) (q (q (q (q (w 0x1df466488c10ee5 0x34451248c18eda 0xe7426386a70176 0x114c3e2864108a2) (w 0xc144604a259262 0x166c35a88b1144a 0x230620f87011342 0x16c41b183af1155)) (q (w 0x25be055896e944b 0x241f883bd0e91 0x28941af8077057a 0x6042b14a25873a) (w 0xdb40f4862311f2 0xf5c512873b16fe 0x1254228839d141e 0x1e84351876d0ee6))) (q (q (w 0xda422987c50c82 0x158c62648f9865a 0x13c425f81870afe 0x23e41828a3309d6) (w 0x1a8c4588369065a 0x1ad449887a7092a 0x1db43be87730f42 0x2304394851f0b36)) (q (w 0x328c05787b31342 0x15fe26386a68ac7 0x158a460caf10e2d 0xd7a2b1c9a10b32) (w 0x3441e348f99156 0x1e941b489449343 0x201c2ce4a0f8f4e 0x27bc3d24a258ac6)))) (q (q (q (w 0x28345df81890e02 0x1ecc02480430e92 0x6260578563144a 0x14c44d047a59482) (w 0x1c0c487a50a63 0x62624f8a250f66 0x6242088a410e91 0x62420887490a62)) (q (w 0x1ecc512849f000e 0x24c40728b288313 0x158c0c4800908fe 0x626512859b083e) (w 0x10e02580430b61 0x14c600480e715f5 0x24c2089c1130dc9 0x14c63a484110a62))) (q (q (w 0x157c2b087af1925 0x14c405380a10152 0x6242b18749093a 0x39c0ff81128a63) (w 0x37c0688a7f0cee 0x87c22c8701093a 0x14c42b180df01a2 0x283a089c1890eae)) (q (w 0x2402489ef1946 0x44e3d981130ac6 0x28c410fc9e517cd 0x14c408980a70152) (w 0x166424e81890ac6 0x1dfc0c485970312 0x27dc00d8a8a8227 0x1400185990b36)))))) (q (q (q (q (q (w 0x113c1b341898276 0x16614a80588a63 0x144fb80250a61 0x158e2cf89288a63) (w 0x51a3d2c10f028d 0x1ebe0028003115a 0x9342ff81ff1889 0x178415281270c1a)) (q (w 0x23f2494c16d0b3e 0xa2c49449a18622 0x42c0e3847d0dbe 0x1bc408887290e92) (w 0x166c4fb87330276 0x33400281470b32 0x1dba378c7a5124a 0x1cce3b887651322))) (q (q (w 0xa2c37489910dcd 0x14c23c7c9290f1e 0x1bc403d81050b32 0x26443bf4531819a) (w 0x1e9609d8c1e8de3 0x17ba494c00516e9 0x2b344f2c8e5089a 0x27be069800513ee)) (q (w 0x1cec36c80650695 0x27ba1a5c77d0ee6 0x62629881890b32 0x194416d83bb0de9) (w 0x4fe2988189027e 0x1b620c4c84f0ac5 0x1cec0d4853180ca 0xa9c306879d0e02)))) (q (q (q (w 0x4fa2b1c6fb0b3e 0x19463fb813f8b36 0x273a37ac7af0bdd 0x1bd225cc01d0972) (w 0x1cc237ac651027e 0x1e6a3d7c74d08f6 0x273e37a879b800a 0x27be3a8847b0e69)) (q (w 0x194406984b90de9 0x1cec23d87568973 0x4fc25c89ce88f7 0x252a09fc65101a6) (w 0x11c1b244b981da 0x130413285ba8ca3 0x15be106856e8deb 0x258a37ac59f0de9))) (q (q (w 0x3443fb49cf8ad6 0xec446c4a0d8b32 0x15da507c37f100a 0x1e7c2af84290846) (w 0x51c10783bf1462 0x17bc50789448aef 0x12742bb800900ea 0x283409f81470b2e)) (q (w 0x31f2512c5990fee 0x2402520c2a30f32 0x6e40fe81231606 0x2cd408880e70092) (w 0x924039810f104e 0x165c2ad854f0cee 0x289446d83bf0012 0x51c2cc87f7141a))))) (q (q (q (q (w 0x2c7c46c4a0d827e 0x109c1654a2591ba 0x29f62238b608597 0x29fe0df81b90df5) (w 0x264623e89910e61 0x1c0254cc47d0e71 0x1d2437d87330f1e 0x444085810f0e52)) (q (w 0x51c06380eb139a 0x1d444d47338b36 0x4fc39980090f1f 0x208c2458a428e67) (w 0x20ac0828009098e 0x34444dc8070972 0x1cce09f81470e66 0x1ca43a481d51321))) (q (q (w 0x1d224c8c1470222 0x43c49289911532 0x1bce39986f3028e 0x249600489ab0d4d) (w 0x34440388db077a 0x283409f87330de6 0x1e3c09f80088de7 0x1640924733827e)) (q (w 0x82c66b826f0d7a 0x42c087817f03f2 0x3ac4e686770222 0x4fc3998007018e) (w 0x51c379859b141a 0x12e4411800880b3 0x51c02c80d10852 0x1cea02cc6f3027e)))) (q (q (q (w 0x1640bfc74908fa 0xebc4f882e083f3 0x34421488db0812 0x51c379805903f2) (w 0x1fdc02cca0d027e 0x1bce088814683f3 0x62221bc4370e01 0x6263aa86e901c6)) (q (w 0x6243b684370ef1 0x1bec0ff8407081a 0x1bc33b84c70216 0x4fc0a385ef139a) (w 0x344379872900b2 0x14040be418983f2 0x123c0dc843786c6 0x43c09a890103fa))) (q (q (w 0x101c33b824d00fe 0x62405480a713d2 0x4fc00486f3028e 0x285a0c4c1f901a2) (w 0x10a4203891107ba 0x16416580d10312 0x6260a38a0d03f2 0x7f40cd8adb0b39)) (q (w 0x1a9c087880d137a 0x17bc088804b0092 0x3440c4800700ea 0x283409f814703f2) (w 0x167c520418980b2 0x12a44ef88b883f3 0x1e5430686650982 0x225450b42cb8c22))))))) (q (q (q (q (q (q (w 0x19960a3842916ba 0x199444282cb03f1 0x444093810b0e52 0x25bc126810f049e) (w 0x236c1e383b30156 0x1cf43d789ef01a2 0x51c50680590312 0xd0432e4059827e)) (q (w 0x62642582cd11ea 0xc6432983011465 0x233447e82cb9452 0x260c4a7835f0892) (w 0xe1c09f86bd0b36 0x19763fb8059028e 0x3440a3813f1135 0x15dc2ce46658cba))) (q (q (w 0x12741b180750012 0x23dc47a850f0672 0xe1c332813f0852 0x19740a380d111ba) (w 0x131c412457780b2 0x101c48288e906c6 0x34446e8577119a 0x16409f83870cba)) (q (w 0x15de0bf8059828e 0x2afa32ec48f028d 0x2d8449e46658196 0x2492353c59b088e) (w 0x236c40386650776 0x1642bb813f01a2 0x114202cc05908f6 0x29122bbc31b128a)))) (q (q (q (w 0x15dc00480c701d6 0x292c399c2cf1856 0x18343ce87088f1f 0x216c1278127054e) (w 0x40422883c512de 0xd8c37d805d0206 0x43c2cf89a111d2 0x4443c7842d0e52)) (q (w 0x128409f81470922 0x1e3e02c859b0b32 0x20023d7c84f1335 0x1ebc3b886d104ca) (w 0x49c00480ad03fe 0x15dc227805d0206 0xd9425e83e50e02 0x1ccc21a8c2b1236))) (q (q (w 0x2f1c08788cd027e 0x166c26a85990942 0x444394810b00b2 0x7d226ac1470f1e) (w 0x261c269853d0336 0x1284088862b09aa 0x43c2cc859b178e 0x135602c81470f1e)) (q (w 0x11241af82cf0575 0x51c22f846100b2 0x1d451744d589aa 0x5fc26a87f68aef) (w 0x1cce524800889ab 0x12840048cc31359 0x7d4480896e8ee3 0x2406381110816))))) (q (q (q (q (w 0x18ac09e8cbd011a 0x28dc3b887b1159e 0x10a421388f70622 0xb541b280470e66) (w 0x16409f81470ffa 0xfec4df477189aa 0xb4c5ab43bb8776 0x2fcc59a85148f1f)) (q (w 0xfec22880470102 0x16642cd84a11496 0x17bc0a3810f0922 0x1643b884d5100e) (w 0x122c48547af827e 0x13540a380d10f5e 0x13643c08a048f5f 0x118422f82bb05a6))) (q (q (w 0x51c3d7842912ca 0x1dc423d84d500b2 0x1e063b8847a85a7 0x1b64380884f1061) (w 0x1ebe4fb81270b3e 0x43c068800700e6 0x166408887290216 0x201c2f7805d028e)) (q (w 0x200626a813f0f02 0x2fcc126822315f9 0x18ac4008081027a 0x201c2cd84a10bde) (w 0x42c08887810b32 0x1dc409f810f0922 0x51c02c84d501a2 0xab43c044d585a6)))) (q (q (q (w 0x164169814709aa 0x156c258824c85a7 0x2652258c4070812 0x1eba26ac80511ee) (w 0x1ca441180091356 0x174047848f0216 0x51c40385ef0222 0x11ec06882d3027e)) (q (w 0x18ae32e82d2811f 0x23c1bf82d51205 0xb4c02c814701a2 0x2d4a32ec17f011f) (w 0x213c2f0477192e6 0x16427381271992 0xe1c37d859f0e02 0x178616981470712))) (q (q (w 0x12fc12785bb0ef1 0x1bec2f0858f0b26 0xe241c383690b3e 0x12843b8814705a6) (w 0x14522f0c0590cba 0x22f42f0813d1226 0xe1c076831b08a2 0x1ca408582d30712)) (q (w 0x23c0a3862b0222 0x19742cd84a10ee2 0x16609f800900b2 0xd6422883b71009) (w 0x16406380eb020a 0x123432e82d3028e 0x23c3fb814705a6 0x11ec047c59900b3)))))) (q (q (q (q (q (w 0x1d240688a0e827f 0x1641698147027e 0x2b0a02cc08f1152 0x2202047c0070142) (w 0x93c55040a18c06 0xb4e18888f6827f 0xd6612c812d1559 0x16438886f50e19)) (q (w 0x180e18988f68bc3 0x13aa315c50f11ed 0x49c249823b1176 0x210c18a87328cbb) (w 0x7fc5e646f58ffa 0x16062cf82390b02 0x75c3fe831d0e65 0x1ebe26c8a7c8f03))) (q (q (w 0x138627084491459 0x6243fe83371085 0x20065ef89108313 0xd042818beb02f1) (w 0x15d415d8123066e 0x201c228482587ce 0xc5c0408aca9063 0x1640a083fb1062)) (q (w 0x51c47b84a1021e 0x1c4c132899e8283 0x16dc205484380b2 0x50416d8ad3019e) (w 0x16438a41418942 0x43c096834a8b6f 0x16dc3b68701028e 0x239454541418282)))) (q (q (q (w 0x23c4076844d0012 0xff4418434b820a 0xef43f54885819e 0x22141a580791062) (w 0x267c3bf434b8346 0xd2c19c884311aa 0x444394840d0282 0x1b620a0c14711ee)) (q (w 0x1ca4087876d10f2 0x1fae38081470222 0xc5c040844f0209 0x1ec41dd82db1062) (w 0x51c47b84a1021e 0xb6e18b80088103 0x1ca4087881b0ac5 0x23543b681470222))) (q (q (w 0x2040a381110b6e 0x1b641b9834e8103 0x7e430688330e76 0x1ca4087810b0ef2) (w 0x1c5446a81470222 0x102c08282bd00ba 0xd2c182844b089e 0x51c08880590102)) (q (w 0x3fc16d84508103 0x20406480cf07fa 0x7e2040c14711ee 0x42c3bc88b90f2e) (w 0x51c0888729021e 0x194145809885b7 0x1b6c38786c30dda 0x1a2c37343178e0a))))) (q (q (q (q (w 0x444394810b0eea 0x1a2c371434b828e 0x444394810b0ed2 0x504040434f828e) (w 0xf402b40818b32 0x206040847a807b 0x267a0a0ccab0f9d 0xeee20681470c56)) (q (w 0x20216dc2db0ed9 0xb6a040c47b0b36 0x444394840d0776 0x122c0a343bb828e) (w 0x15945bd40818102 0x13242c1816f0a52 0x16ec3ca88630996 0x1e641b986110c26))) (q (q (w 0x1dcc36c873b03aa 0x43c2cf87790efa 0x12440a3416f828e 0x11ec0a389090102) (w 0x1fc544408182fe 0xa040b18cc90e02 0x75c37a884f01c6 0x17fc375875700b2)) (q (w 0x122c36c87990c1a 0x9640a38467021e 0x6243bc80590e2a 0x44439441898102) (w 0x1dfc0a381890993 0x40c2ab89428313 0x158e16a8ccd1496 0x1db438082bd001d)))) (q (q (q (w 0xce43fe88e91236 0x444394840d133e 0x124402c871511ee 0x3e0a3810f0db2) (w 0x1e542c28563176d 0x3c3bc87990c22 0x1034040859f0db2 0x1ca4198810f0846)) (q (w 0x51c0c484910222 0x3e2ce877f00b2 0x1bfa0c4c0c91475 0x108e36b876b10f2) (w 0x15dc0eb887b080d 0xb5c27d8a888ac7 0x16403f8a9711d2 0x1df4602876c89f7))) (q (q (w 0x1c54352860d1016 0x1e0447a84fb0e02 0x16419880810db2 0x1bcc3948147021e) (w 0x2a2227dc00f0b2e 0x16403f88e90a02 0x58c0d387008acb 0x25a41b1850300ba)) (q (w 0x127c0a38491066e 0x11c43c081d70aca 0x18343ce856307b6 0x75c2b286fb054e) (w 0x1bcc39484910b3e 0x1e040a3810f0216 0x1bcc394833109f6 0x204007859700b2)))))))))) (q (q (q (q (w 0x1ff41dd44fb8efe 0x51c19880810c06 0x108c38943bb80b2 0x1ff402c83310776) (w 0xd8c037805d11d2 0x132404081470c06 0x3e00784fb028e 0xeee0a380c91449)) (q (w 0x51c211c9090921 0xfec41844fb801e 0xb4c471835f12ae 0x13ec0078081028e) (w 0x2424169c7f7001f 0xb4a1fdc1470922 0x21ac36c44fb8b32 0x2f5435487010c2e))) (q (q (w 0x28cc25f852f0b0a 0x43c206859f133e 0xfec04082d30b36 0x51c08887290662) (w 0x8ec38a458380b2 0x161425f84b7024e 0x184405d880b0f2a 0xd740fc81050c1a)) (q (w 0x113c2c187b10ef2 0xcc4087810b0b3e 0x128402c81110e52 0xf6416c88310b36) (w 0x242427d800f086a 0x10340a382d30102 0xb2c16d435d87f6 0xfec007840d06ba)))) (q (q (q (w 0x16408887290662 0x2060a382d30102 0x1ba4165c0c50f71 0x2043a387130ef6) (w 0x42c088872909f6 0x3e0078059028e 0x109c248810b164d 0x2fec0a3800f0e7a)) (q (w 0x22a43a4800f028e 0x1bfc6048aac8103 0x1e3a169c0590e26 0x1cea16dc147084e) (w 0x218c3bc84c10866 0xd762cf82a70c26 0x1dfa1fdc7b90ee9 0x16419881d506ba))) (q (q (w 0x2ec3b683fb0db2 0x1a9c38a88e70dd6 0x42c15a8599088e 0x1643798729021e) (w 0x51c213849105b6 0xb216dc00f0102 0xd7629e830302ba 0x1b7a16dc2db02fd)) (q (w 0x2021fdc6e108fa 0x11f439b44338b32 0x111424844358e8a 0xd7c1b28103080a) (w 0xb340a384270102 0x202c00f05b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21269980672137193424543189720009203790),(7,136353402126431),(8,6125540256393235927987932551790632),(10,10847144907794660253719),(11,6937391252185562137352696987500616),(21,3099395306545140080649),(23,114910240563337),(28,1121515068766748853),(30,774704908217745549),(33,8486466158036507517062),(41,703177749821736581388625387526),(42,10478165015064549236755),(44,1499231),(49,100949106390483070995275783),(56,1013423729169260689),(64,136354073280607),(69,1080969473349263407),(71,579422437386256546727319494803),(75,33851841631294956146851856),(76,3947873474142919671822),(77,777460801270943853281802534952),(80,1670898687700033562),(87,1116998822741934174),(112,13651113095330943262770),(125,68010121106633110146613403),(137,74961887142613322904117342),(140,1089972277175771305),(142,222104838832168),(152,1058442681200550027),(153,9150639008438275104906),(155,1040428282691272873),(159,1396217597028392982),(160,747781677786245818873681412143),(163,1835103),(166,74962330121229603585056975),(172,1040437629077020841),(179,32340684347767820887670790),(183,4908937406032322276129149066682424),(184,32038452888361113923944458),(191,14362984543),(196,133605160050835),(197,47189460052425859839010432891090083866),(207,16108069005),(218,70729134109445421756694666),(229,8855491076861515391019),(232,11806492703664235683857),(235,972895730972352647),(246,1121528812594897041),(248,132503232192657),(251,7121267441558950232111),(252,96719821601901806480793656),(253,8265136760949810135184),(260,8486331036855090684078),(264,103916064104594),(266,1040432681274704047),(267,963856088674541596),(270,10537361542),(271,5030639288877022623496438497558675),(272,126034796609696959604080669),(315,9150454358654328373421),(321,12322888959833724805134),(330,12886450332),(331,4746653366473757432139193024839814),(336,11806997106822836846640),(342,1085494518890602715),(344,134704336044232),(345,220457719136328),(352,6936839127603273488371326264623110),(354,103375480398456633684475911),(357,4243179026750915403805),(360,132505044328583),(361,5030607086716386339757133794770966),(364,127007553347719),(365,136353402175583),(377,130567825837508035028238344),(381,136905439715529),(383,91282533493058971835424782),(387,27506161805062804009533446),(390,127007620407462),(391,1040432681274458250),(395,38884097503749909855608051160819564570),(404,12322848430735546228806),(408,136351656190009),(418,12322906976431257542726),(421,73148867028295834480861210),(423,73148498048378364016123930),(428,299612622852091241447222009878),(430,596757224603021240072737521798),(450,1121528814205788361),(457,856689267197407851383156326406),(463,828762948495360138),(470,34759974995184208725999622),(477,968387733029544031),(483,599232500292500697545736077446),(487,112443752355270242096021554),(490,977397131509285006),(509,963883580424708124),(514,136353871954015),(529,1013430327178821832),(537,136355751002207),(538,1089988771393192031),(539,7674777874355515932810),(540,1085468127255666827),(558,3431499767861029175324),(561,121510733349021),(562,136904767873081),(563,123709890822301),(564,1013428677374443677),(566,123160135155868),(567,8671005660219421614219),(569,1558298803491717149),(570,100949106403997718168330257),(571,1585329197751697487),(572,12765628834750780792858),(573,14631419999),(580,117659959222411),(588,1630427866859126826),(589,1094503917571063974),(600,73450840764777346622742678),(601,1121523862846480534),(604,120410416005259),(610,36573880323514957748928556),(611,1035943925054292115),(612,1843264),(614,33853797224871843798024232),(615,36271648864101102147436584),(616,891425031574052344718489354278),(618,73450766950778903862042828),(619,1085496168560468137),(621,1121529363625943209),(624,616566683710514942423925907657),(627,9150666051479267508390),(650,74962256293718160435437736),(652,1080994218401956011),(654,13651113095329869389879),(657,316949224232501754411876884536),(662,9187577559523492823249),(664,79170139185167),(671,1085497259615461425),(682,16443400371),(686,1441214007528063023),(689,8670942610374595838159),(690,71032878341495904099418207),(691,130305953980587),(692,162181455118376),(695,8966135550450710536373),(697,75264524651099022461124785),(699,129206576603275),(703,73148498539319109830754438),(704,511836192363113260597173447264862910996502),(720,28992077918),(722,544988887534731344),(727,213856219643910),(728,8486466158039661658246),(729,7504788693721075031186426613301288),(730,224853617901608),(731,778294),(732,3449191),(733,38689795660247138023440432),(734,28413151371721600210911258),(735,3547451),(736,100615649869962),(737,3514641),(738,3547409),(739,3514649),(740,3547417),(741,3416349),(742,3514653),(743,3547421),(744,9187564044322335940742),(745,127008090284167),(746,220455571390504),(747,1080981565830078553),(748,3187015),(749,106114953126063),(750,1121528813467541680),(751,118761685827719),(752,594280736556150324916264550448),(755,4722789847075960176654),(757,3547439),(758,112443752355270242096283730),(759,118209782169742),(760,218258695880776),(761,963886330949066886),(763,31131869222130632009891854),(766,3547447),(767,3383611),(768,576512433376870426),(769,8670983143871089336523),(772,1693419988130209847),(773,136355079839911),(779,3547457),(780,222656742391880),(781,132502963167313),(782,911181903773496907051444265040),(783,64685206127272410331078795),(784,1544791853705740358),(785,224306009833544),(786,100949254004974105169363023),(787,1540284404713799735),(788,12802463769505168965646),(790,3023183),(793,3481935),(794,3514703),(796,3383639),(798,3449175),(800,3514711),(802,3383643),(803,3416411),(806,3514715),(808,936862535571259531),(809,74962293200719307437859016),(811,13577348635934797389872),(812,103916131229846),(813,8966158069548157690003),(814,562075254473510201339326947350),(816,101716839293074),(818,69521315270132644193656966),(820,1508763056686776390),(821,31435871654542306642878486),(824,284758853980834210783664201807),(826,69519950035413761118060678),(827,8486326530506415587462),(829,3481963),(835,824256598411174023),(838,103915594293390),(839,1094495120471548054),(840,1855568816974078000),(841,287236849347309189185243791398),(842,3449203),(846,1049465169229701254),(848,1441222253865271325),(850,11806461178466844139537),(853,1085489020191482032),(854,4722789856972504424465),(855,544987236320862256),(856,576512433712496688),(857,132502963200105),(858,27918336094),(859,28186771550),(860,28455207006),(861,38689869442725882091987023),(862,8486515704233438339277),(864,136355549028417),(873,1080977169931051089),(874,101167352037514),(888,74957570244190661450932272),(889,1581151),(890,579425761895394025355966275718),(891,1396179110161997862),(892,1441214007528054831),(893,1080959577744744497),(894,12885958753),(900,1360182748199043086),(914,4908922549542408554641803662852134),(917,963883576465236046),(921,8523368657784717525126),(927,136354475982937),(928,1040449725315334283),(929,100948885029553636389298190),(943,1008923428546789520),(952,1089998118584770729),(960,8671010164919097753807),(961,14832836817),(962,113813011112078),(963,1950089428668399638),(964,1445712661903589414),(965,576514084926357584),(966,2941231),(968,79172421296209),(969,1117019166458298457),(970,3449209),(972,11806425166163170754577),(973,8929206034601757237383),(974,3383599),(975,1094492919300546707),(976,27717009502),(977,4722911482202540408888),(978,8634008572235994972295),(979,576514084926324816),(980,3481959),(981,38689869460746878073749542),(982,4722911475605470642232),(983,616564567647559216708892344521),(984,9150666051479267770566),(985,74962256289190917616443486),(986,119311240405195),(987,977397681265098894),(988,4243179014655616196630),(989,38690090848697360352673840),(990,954876934080757899),(991,4021867631414115401768),(992,11142297321521979711530),(993,1089977224978096297),(994,28723642462),(995,1080949679992610877),(996,12987016787982040104977),(997,113811266068646),(998,1085496166949920910),(999,1360145914559586318),(1000,11437526296992653131814),(1001,284757342233196325944452268058),(1002,132506722082992),(1003,118211527385238),(1004,8892366588004559020166),(1005,101717040849042),(1006,176475643133978),(1007,176475643199530),(1008,1121528814205984944),(1009,1040449725315334286),(1010,1044962122311065775),(1011,559606930624056423382736355374),(1012,96217066496134),(1013,8486285952472117075982),(1014,3514721),(1015,2892097),(1016,232756908816962640674497576974),(1017,3449143),(1018,2580791),(1019,14631485535),(1020,3099395317540793450536),(1021,1013431426891784399),(1022,1040449725382910154),(1023,3481903),(1024,75264561576132710787383496),(1025,1053928081825947675),(1026,123709286916303),(1027,14698111110),(1028,1121528813870399654),(1029,3383607),(1030,96218677321870),(1031,118211392954503),(1032,1950085030084919310),(1033,2810191),(1034,1040432131183337622),(1035,9150593984536427307062),(1036,4543735158881933007472004767940630),(1038,113811266068650),(1039,213310893555784),(1040,29319919527920163474604080),(1041,986407080079843475),(1042,4969789586906404204010789223858350),(1043,96217603424395),(1044,864771402401169472),(1045,113811198787734),(1046,1085473625686343855),(1047,3210003715043029729306),(1049,3383631),(1050,2892111),(1051,27506309415048039130251290),(1052,34760011924706101771681818),(1053,136904834941030),(1054,1508763056686546982),(1055,123709085573232),(1056,106114751266862),(1058,1544791853705510950),(1059,1044962120432017583),(1060,1040432130981970062),(1061,614091105900292572028834799814),(1062,8929260079443331440723),(1063,10469515325),(1064,8892344067255361183910),(1065,8634085096041432768608),(1066,8855495627750747005067),(1067,8892375592454766067885),(1068,972895731307430035),(1069,1089987120582672534),(1070,16443138194),(1071,132505715417264),(1072,72543814295617704243101838),(1073,3481969),(1074,10469728283),(1075,8265006132368071934102),(1076,1080987070167130256),(1077,11806492703664302841873),(1078,4746653365566915461932287771361414),(1079,8634058125027579117706),(1080,130307833077932),(1081,1085496168627437740),(1082,8892384587557446713513),(1083,7084382987553988771984),(1086,14429642890),(1087,176475643199514),(1088,1414193508939915290),(1089,16926990841658739207225358),(1091,1918659564040838266886),(1092,10334953487),(1093,3416435),(1094,1360145914492403726),(1095,3039591),(1096,100615448510598),(1097,12282159242),(1098,128107534688406),(1099,936862532081139847),(1100,4243021383170227748886),(1102,128654740119690),(1103,6937153602757642903437406078885910),(1104,1418659723963842574),(1105,1035947771532460059),(1106,1085473625350676636),(1107,1085473625417785500),(1108,14630510679),(1109,132505379938511),(1110,1013429773328859274),(1111,13208332681418425950255),(1112,3416427),(1113,15975673097583686287386),(1114,1058466322848465038),(1115,8966158076143683952815),(1119,9187564043773251289260),(1120,8486466157489234174016),(1121,4722848419710847303727),(1122,74962293200719305290121384),(1123,977399330801049742),(1124,1053963823470960778),(1125,108208048306936699987705926),(1126,1085491220020134095),(1127,113809252540554),(1128,69519986919880963575038067),(1129,1080943079768596527),(1130,136352327213111),(1131,113810661916807),(1132,8302003222551797006486),(1133,8486470663288824971398),(1135,8302003220902328230038),(1136,1040449725315760270),(1137,1013431426891849928),(1139,995413729243398294),(1140,114363102478511),(1141,1085485721589465289),(1142,120406590734470),(1143,1089999768255258822),(1145,8855301946026721869968),(1147,123709622509772),(1148,1085484072322023622),(1149,16926990832651539952484374),(1150,136904298930380),(1151,119311240364231),(1152,136352328261805),(1154,121510196502728),(1155,1121529363693240532),(1156,123709890977992),(1158,8634112159971199967296),(1159,7969961829225159319755),(1160,9187577558973267247304),(1161,616566683083154481839636349067),(1162,129204361674891),(1163,1914089222441615402),(1164,113813011087535),(1165,1085491219147604166),(1166,8043645193034236928064),(1167,1364621477110136854),(1168,132506252378321),(1169,136905573728361),(1171,977398780709625990),(1172,1089971726882881671),(1173,1058466322915647686),(1174,136905573990569),(1175,101167352160403),(1176,576514084926357592),(1177,1121520016703504534),(1178,130307833176236),(1179,1085497268139204777),(1180,1121528813870252208),(1181,113650834045464184061886529),(1182,1085496168627806416),(1183,8670987647470515396778),(1184,584378731421040985658298343599),(1185,1040449725517127830),(1186,114363102093451),(1187,995365892903387224),(1188,1035925232752582790),(1189,113809789468811),(1190,129206509420683),(1192,576512432705716250),(1193,4722789852024635015190),(1194,8486475169637500305608),(1195,114363102478471),(1196,8892389113150192607367),(1197,1950088878576943126),(1198,8486466158589753508040),(1199,109413756493959),(1200,1121523865061089449),(1201,75264635363109005894017224),(1202,1121520017039089872),(1203,8486331036855090659496),(1204,130307229155533),(1205,13208413754460270772294),(1206,824256049930616982),(1207,116010826260627),(1208,1121523315976634537),(1209,1040455771153162409),(1210,1121523315976364201),(1211,8560329705974331457736),(1212,576512433376804890),(1213,1121530463808970968),(1214,8671005660219488985293),(1215,75264561576132708304060583),(1216,75264118786712700272099528),(1217,1085496168627699916),(1218,1040450275608510671),(1219,1121528814205984976),(1220,1062978719843696715),(1221,827009236169686802115452338255),(1222,1035947225669755014),(1223,1121530462130938039),(1225,9187573055923462799573),(1227,576512433712463920),(1228,119861331779735),(1229,3947873475242431397902),(1230,1121528814205796553),(1231,72846488431799447537066040),(1232,9187491979034602627275),(1233,119857237680263),(1234,133603012305043),(1235,9187564044875917402320),(1236,100615380738099),(1239,118209849516210),(1240,9187573055923462873301),(1241,1508769654561849426),(1242,576512433712496696),(1243,69521130771167260804972683),(1244,4746653365566915466453483746058440),(1245,1842034374364004401),(1248,75264524642109967228846280),(1249,118761685434451),(1250,1085496718383251629),(1251,7505259151439076775040469900345366),(1252,1121523865061171383),(1253,73148498570860252624249006),(1255,616567590663134072626495529160),(1256,4132561606655254822952),(1257,118761684885575),(1258,856719797112265680849350508615),(1259,8929206035155875692742),(1260,1085494518957662409),(1261,9187573052624927908041),(1262,132506990485680),(1263,118207567044679),(1264,1121530463808970936),(1265,127008761258150),(1266,8080642278821190549639),(1267,1855553419583356976),(1268,101167351947411),(1269,6937183316948720518830955654995990),(1270,103367400792108542938767439),(1273,1121502422705299632),(1274,8560329705972183711912),(1275,1089971726278901906),(1276,133056410607751),(1277,1121523315238314134),(1278,9187564032779745624237),(1279,136903762043084),(1280,1121523315976560841),(1281,8560329705974532849870),(1282,1121529363693281496),(1283,9187568552323835470040),(1284,1121529364297220297),(1285,8892389116998885998797),(1287,8966131047950527881366),(1288,1121529912375042229),(1289,7084346957107501006992),(1290,1121520016703463627),(1291,75264561576132710451806408),(1292,1085495066498629805),(1293,1085496168560664777),(1294,936862535503724678),(1295,1008925627905630408),(1296,544757697290793402271590924428),(1297,8486475169637231820883),(1298,8302003220902327795859),(1299,1044962122311327951),(1300,8486479672687237652682),(1301,121510599155912),(1304,1094493471136735379),(1305,1085496168627699915),(1306,9187564043225576104141),(1307,1058460275534569670),(1308,9187564044874642219212),(1310,111225898279992691517685777),(1311,133606837706953),(1313,544759813907237043329574289551),(1315,1089990971155439762),(1317,9150666051479267909830),(1318,114363102478481),(1319,99517480657034),(1320,12618090910408166268950),(1321,12618090910408166268998),(1322,111225898316026437949849648),(1323,34760011924705551143452694),(1324,1085491219147604039),(1325,995415928132460742),(1326,8523391177981945307337),(1327,12765570287955625000989),(1328,134705007132872),(1329,8892375600151817486536),(1330,1121528813870399686),(1331,1121523865061171369),(1332,1121529363692978356),(1333,9187568547375093317812),(1334,9187568547375093317801),(1335,1121523863249158325),(1336,116008611299462),(1337,599232499923529774631753007250),(1338,972895730904776839),(1339,1116992769656299574),(1340,968387729405624455),(1341,175930450911285),(1343,8855202846491604951089),(1344,8892380097151891718286),(1345,1085463729074946190),(1346,932356186829086859),(1347,981904030141407378),(1348,8486322025257252274310),(1349,1053938531213361290),(1350,1053939081573400742),(1351,9187564045425740357849),(1352,1085463728604979342),(1353,1044962122311000233),(1354,1085496716772638891),(1355,114363102445743),(1357,96218677100583),(1358,35063091988392191936053318),(1359,972895730300936330),(1360,1396179110161997846),(1362,70428415436174596618125454),(1363,8265082710607321956496),(1364,1085495065357689003),(1365,4722659249833994698778),(1368,98416425255046),(1369,8892339547163059257488),(1370,130304208887976),(1371,1053938531213467790),(1372,1630414672719790127),(1373,64987400589598832329089163),(1374,8744666513181148037259),(1376,6125438744705404038538038238920710),(1378,1040432681274695830),(1379,7933036814229268979851),(1380,16107184193),(1382,73148498413213370851410063),(1383,1040455773166624934),(1384,69823804979453883109982342),(1385,127008760782983),(1386,31131758528153741401669642),(1388,936862535235256395),(1389,1062978720112394410),(1390,72543814313632103021019278),(1391,96768768688283),(1392,1878064824006098994),(1393,4722789847626051567654),(1394,1085463729074913426),(1396,8043645166094993940544),(1397,11745247375),(1399,8523413693231168536710),(1400,8486466149785069477952),(1401,101716571013289),(1402,995415378779332754),(1403,788225053686874250),(1404,8486150848334338334799),(1405,119857237205085),(1407,1116978476005138460),(1408,1117012560865607769),(1411,1085495068646342832),(1412,8929278094948601249946),(1415,833266548525547670),(1416,8486335539904828006570),(1418,73450730012249808406995078),(1419,118209245298823),(1420,109416679050699346069438506),(1421,968374537145409671),(1422,824254950485901447),(1425,62266099870727869073277062),(1426,9187568539678377894089),(1427,121510666248348),(1428,123159933321309),(1429,96768768532615),(1430,1080992019110371495),(1431,9187577558973266985127),(1433,576949579437753854169768378502),(1434,128655277023401),(1437,53332488683585),(1438,1085491220020134100),(1440,4908912642396202648349303235002568),(1442,1630362445917470767),(1443,1058466322915647630),(1444,16644833409),(1445,15033958529),(1446,1121502422369714342),(1447,436900845263970352),(1448,118761685573767),(1452,891813343278465159),(1453,128648968003659),(1455,1103483076057931942),(1456,8597218685024632193230),(1457,96768768655499),(1458,1089972277175812262),(1459,8486443636193032790150),(1460,128104850071694),(1461,436900845263912989),(1462,4746653365566915461945481910894726),(1463,1121528814071316649),(1464,1085496714558021774),(1467,9187564045974489211056),(1468,13208386729564038815782),(1470,128106460790951),(1471,113259362132049),(1473,1067481766359851174),(1474,66499000698579723998519450),(1475,9187577550725185020087),(1476,72846082648518057325568156),(1477,40047760296415756308813478763324555420),(1479,13208337187767973437478),(1480,1058457524674879630),(1482,73148498417721920294600872),(1483,73148498440240468388593832),(1484,15705333939),(1485,126457662332999),(1487,101167351849095),(1488,75264635363083714307678375),(1490,133602945056915),(1491,1094475326510383247),(1492,69521130766643865874161798),(1493,75264635363083714307678358),(1494,981896882577301642),(1495,792729752087707787),(1496,16242204843),(1497,1040432130981437511),(1498,828762948294213779),(1499,136354877808745),(1500,8265069165717538734161),(1501,828762948898177171),(1503,8671005660219421343883),(1504,932346290217803914),(1505,100615649910926),(1506,72543814295621553272455312),(1508,1085496168627699853),(1509,1008911880050311307),(1511,1058442681200779430),(1512,1085473625417834557),(1516,134706416476340),(1517,7859263338288086687922),(1518,1121502422705234089),(1521,279803768429039432424491483185),(1522,136903225057464),(1523,968375087236792467),(1524,1040432681274720431),(1525,114363102224523),(1526,1085495068646301872),(1528,9187568552321285021865),(1529,1040449723772100783),(1530,1121502422503882920),(1531,136901614297260),(1532,15705260147),(1534,75264524642109965081100456),(1536,1053942371987087403),(1537,579425458335593382413841268903),(1539,32342565938183536623542290),(1541,1085481321462112361),(1542,1094495120404390089),(1544,11806492730053185994799),(1545,828762948562706598),(1546,132502896590993),(1547,15975425339125202829350),(1548,828762948831068275),(1549,1914089222441812010),(1550,932341891634380939),(1552,824255500577259655),(1553,932345739992227975),(1555,1058466322915647623),(1556,75264524655624065786445995),(1558,9187573055923462774873),(1560,9187564043226247192752),(1561,1121529912375124149),(1562,8633864439453518479495),(1563,1085473625216540847),(1564,1013430876934668495),(1566,4722803383716654219293),(1567,130306960687304),(1568,1085489020795486384),(1569,1360184403841900582),(1570,1414189110893363247),(1571,75264561576132708304052391),(1572,100948774286038799349047313),(1573,1639371844329496620),(1575,38689869460746878073782314),(1576,103916131229862),(1579,11142189231282564972561),(1580,127558851551271),(1581,96768164479022),(1582,131951059804241),(1583,108202661326189092844003375),(1584,1121528813870096557),(1585,932341341542989959),(1586,788225053955334286),(1587,8043428987816060264527),(1588,824254950418817166),(1589,508958439301939247),(1590,7600923328665922953231),(1591,8265136755452319170704),(1592,200662080110598),(1593,74055635715979087561023695),(1594,6491118844266153752437046743785486),(1595,1121528813870317752),(1596,6715263396914370322479),(1597,1035941177416278155),(1601,108202698242195238399959087),(1602,1085496168627544240),(1603,1121529913448792245),(1606,98967926169768),(1607,108203104088588605979025455),(1610,1085473625149415592),(1611,1117021358501781547),(1612,16107184225),(1613,1080992560945946667),(1614,1117005963795832910),(1615,4722875442960160981071),(1617,16643792985),(1619,14362091609),(1622,747788327321254800621033611302),(1623,1089975026022015142),(1627,1121528814071455913),(1632,968374535333232778),(1636,15703859243),(1637,1040450275608486038),(1639,1094475326778867880),(1640,119310837670039),(1641,9187564043225643098295),(1643,75264561576132708304085172),(1644,1035937327380496551),(1645,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399986,get4 s2399986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db43bc81d50de1 0xb6c52e800e884f 0xbe452d44458102 0x20416d800f127a) (w 0x1b64213874889f7 0x51c0888729021e 0x204222859b09f6 0xc0425a4405880a)) (q (w 0x16da213c2f70942 0x1edc02e84270fd6 0x124417b892b152e 0x3c15b8433080a) (w 0x1ca419882db0102 0x3e02c81470222 0x36c06e80b10055 0x1c1c23e87048057))) (q (q (w 0x166423d408180b2 0x164c3ed855e8163 0x287216dc56b0762 0x16416d8471142a) (w 0x1bd424e81890216 0x122c00780b103ae 0x177a058c597028e 0x2c43a442f785ae)) (q (w 0x25943a440b19152 0x3c0a388a90162 0x1ebc48440b18b32 0x51c245847b140a) (w 0x5fe058800f02fe 0x1d22202c4d31405 0xfec21a80810596 0x42c007817f12ca)))) (q (q (q (w 0x2c40a381110e52 0x2b1c50a83248103 0x3c02c814711d2 0x4b43c4886a82ff) (w 0x1dcc3b68701092a 0x43c2cf86d90efa 0x281450384bf0e52 0x122c058800f0222)) (q (w 0xfee02c8715028e 0x5fc1fd82570e29 0x16408880810e52 0x293c281417f828e) (w 0x11c42c9896904ea 0x159448283db104a 0x127c0bf85770ac6 0xbdc0858a0709be))) (q (q (w 0x4440408b25140a 0x122c058800f00b2 0x1e0437a417f828e 0xbdc592817f1002) (w 0x51c24580810162 0x5fe4548749001e 0x281448484d909c1 0x166c51c848b0162)) (q (w 0x51c0bf846108be 0x1fda0bfc00f0102 0x51c007817f12ca 0x12dc0aa8b6e87f7) (w 0xfd2213cbfd09a6 0x1bec3488639018a 0x16dc228839d084e 0xd8c3a482bd0202))))) (q (q (q (q (w 0x2684474895d06be 0x43c08580590b3e 0x259404081110e52 0x5fc248842f081a) (w 0x2c42508147001e 0x166c3fb408187f6 0x3c0bf89650102 0xec44c0400f828e)) (q (w 0x1652040c4291326 0x25c4269857104ea 0x80444340b192f6 0xf6c1f3855e82ff) (w 0x51c41f847a86bf 0x2edc2dd43f5801e 0xfd436c83fb83aa 0xda402c859f0662))) (q (q (w 0x3c0a3847b0712 0x3c1bf84d48867 0x167c1fd4435828e 0x164198800f06d2) (w 0x1b3c260858087f7 0x1e541fd86c30dae 0x7e430686111016 0xe241c3810b0ef2)) (q (w 0x1274007814708f6 0x44439480590662 0x201450783b10176 0x11ec21a8147001e) (w 0x12840a6843283f3 0x51c23d838703f2 0x7e63798729001e 0x1d3437180e3069d)))) (q (q (q (w 0x1d221a7c1470216 0x16ea0fcc8a903f2 0x2aec25f824f037e 0x31cc56884b50b26) (w 0xb5421a87330942 0xbdc1b480590b3e 0x11ec00786f30e52 0xfd40fc81470852)) (q (w 0xfd44e7859c87eb 0x51c40283870706 0x7e6007847b03f2 0x1d221fac32506cd) (w 0x16640fcc8a903f2 0x1bac05d87b887f7 0x23dc1d7810b080e 0xfec1c689210efa))) (q (q (w 0x1640a387150ef2 0x1ca2219c1f9001e 0x10ce21984358de6 0x16d4100828d0441) (w 0x14a428485070c46 0x16ec43184cb0af6 0x75420d860f0c26 0x1b640b787990842)) (q (w 0x167c085810f0dd6 0x147c0078369028e 0x1c5412c877d0ee6 0x10cc1fd877f00b2) (w 0x1fec0a3416f886a 0x3fc2284201801e 0xebc203840306ae 0xe0c1bf82bb11ee)))))) (q (q (q (q (q (w 0x806100800f028e 0xbea0b7c16f03f2 0x51c0078909181a 0xe6405882ba8443) (w 0x101c07f8451142a 0x80400780591302 0x10a4110810f0de6 0x95c2dd4201828e)) (q (w 0x10cc38a86d903aa 0x8041d78907097e 0xda402c859f05f6 0x1ca42cc84a1001e) (w 0x10a40fc810f0de6 0x1baa0b7c14702de 0x42c38a877d0596 0x166402c816f0e92))) (q (q (w 0x51c264814703f2 0x5ba0fcc59702df 0x1c42100c47b0b36 0x184c43185290696) (w 0x2b6c37d8505054e 0x12418e88e11512 0x167c06f80ef0202 0xe241c3816f06d2)) (q (w 0x1644548749001e 0x51c08887290216 0x13f403a88e08443 0xe1c0b7814d0e66) (w 0xa3617b800f028e 0xb4c2f08359069d 0x41438086fb0176 0x5bc1b4807510aa)))) (q (q (q (w 0x3c1008389070e 0x444394833103f2 0x8840048059028e 0x1ca419881f90402) (w 0xeec02c81470222 0xdfc24782f7051a 0x7e40a3800f0402 0x412110c8a90e92)) (q (w 0x4b41a7428d80f6 0x1e7402c81a50e2a 0x1662cf82a70c1a 0x67e027819f15b5) (w 0x58c02c82570b6d 0xf7446c80ff033e 0x21544b187010df6 0x2403a831d11c2))) (q (q (w 0xeec40286f30e52 0x1d24110842905ee 0xe1c1bf816f1152 0x51c10083830712) (w 0x5bc2cd81f9001e 0x6fc357877e801f 0x265a02cc00f0a76 0x235402c86c114fe)) (q (w 0x6f418b4059801e 0x14ec2588b7d037e 0x51e2048597127a 0x1e74322843f1959) (w 0x93c09382a70c1a 0x2124124824d0e02 0x51c360871514fe 0x156c1ce845300b2))))) (q (q (q (q (w 0x166394800f080e 0x191421f81410e9d 0x506007860d0f3a 0x5042ae87c7053d) (w 0x1c0404587290283 0x93c2588b7d1226 0x1644bd85930b1e 0xc024896905c2)) (q (w 0xf6c2a780ef08e2 0x101c204839d077e 0x44408080ff164e 0x165c229810b021e) (w 0x213c14f405981be 0x5be0e386d8828f 0x67e0df81b90e02 0x1e820fcc6af0e1d))) (q (q (w 0x19404c4201801e 0x2663b986d90e76 0x1de2110c8d50e05 0x11e43ab42cb8b46) (w 0x162169c7730e76 0x7c0044059891a 0x101c2048105077e 0x1f7218bc05910fa)) (q (w 0x13c0df814702c6 0x25a41a183370a76 0x51a1a5c84f091a 0x2d8c0ff81bf10fe) (w 0x100c256860b06be 0x13941a5847107b6 0x165c49e8b2716d2 0x5ea1a5c84f091a)))) (q (q (q (w 0x67c29d804d157a 0xd2c3808099037e 0x2662468597109e 0xc7a0cfc8650ead) (w 0x67c04c431f866e 0x213c4da40998662 0xcc404c800f0d82 0x43c06881030e52)) (q (w 0x7e43bf40998222 0xa7c306879d0f9e 0x234a0fcc00f109e 0xcc40fc81bf0a76) (w 0x297c36e41f98e52 0x191c30682a70e36 0x6a416585e30f3a 0x93c093877f0116))) (q (q (w 0x12c4124824d127a 0x1c04238896903f2 0xf6c2ad82e100ba 0x10240828827073a) (w 0x165c2298099080e 0x1234593810f0006 0xa0204cc00f0222 0xa7c30685ff033e)) (q (w 0x93c0df8163109e 0xd0c2c9853b009e 0x2554238854f12d2 0x165c18f89a70102) (w 0xc5c04c848d164e 0x6640fe41f980b2 0xb2e02781b9101a 0xa04303864d05a5))))))) (q (q (q (q (q (q (w 0xb2c0b1819f0687 0x14407b42cb909e 0x58c0b6804f0dca 0x172c0cf884f0686) (w 0x1c0437d82a10c1e 0x95c087884f0596 0xc7c22981f90e2a 0x16418b81110b2e)) (q (w 0x502027c1110e52 0x93c0458729033e 0x153c170859312f6 0x101c2048701073a) (w 0x114c027810300e6 0x2c9c08780030b2e 0x16418b80990222 0xb84258858e809f))) (q (q (w 0x34420384090a9e 0xc02c8099009e 0x13e0858b27062e 0x14ea028cb7d153d) (w 0x6c20440599706 0x17bc20482e1003e 0x27541a2409981a2 0x3c18588330c8a)) (q (w 0x4245a5848481ef 0x2dfc07b8655001e 0x1dcc3b1846d08a6 0x165c08387570e76) (w 0x1f12027c04f08da 0x42423640f7801e 0x7e6245804e8283 0x7e40a042a18ec6)))) (q (q (q (w 0x1bf420689468283 0x13e150804f001e 0x13a0fcc00f1261 0x312436c404f8282) (w 0x506007873b16fe 0xa86007812d0bcd 0x2582165c33d0d55 0x28c330431789be)) (q (w 0xcf6007878a863f 0x3440778c7b0811 0x11cc36f40998132 0x1f1c39143438e5a) (w 0x1dfc2d387288697 0xd5e5648728869f 0xd661ed83e112a9 0xd7e3b3812d0e21))) (q (q (w 0x1ada1cccc990ec5 0x3c35743bb801e 0x106e26f853487f7 0x3c18586290879) (w 0x10ce4cc82488843 0x13c4aa83591681 0xfc600783f086b3 0x120a21ac00f090d)) (q (w 0x3c3e44445801e 0x1106007844088f3 0x10f221fc00f087d 0x3c242443d801e) (w 0x11f6007848088f7 0xfe21fbc00f07ed 0x3c1f943f9801e 0x110e007844287e7))))) (q (q (q (q (w 0xd4a1a8c00f06a1 0x3c1a64353801e 0xd560078354869b 0x254a240c00f1041) (w 0x3c3d14483801e 0x121e00785a0890b 0x1ae2256c00f0d69 0x3c4a844b1801e)) (q (w 0x18e00780628993 0x262a194c00f0651 0x3c00b44cb801e 0x135600787a6802f) (w 0x1eaa270c00f14bd 0x3c5a744fb801e 0x142600787f089fb 0x16f22b1c00f0c01))) (q (q (w 0x3c2d24565801e 0x160600788c28af7 0x30f22c1c00f0d61 0x3c6274585801e) (w 0x16860078ae28b3f 0x2daa2d2c00f12f1 0x3c63545a7801e 0x7de00781f68b6f)) (q (w 0x1d0a2ddc00f113d 0x3c3d645bd801e 0x2be00780ae8b97 0x1c922efc00f0d59) (w 0x3c4f545e1801e 0x17fe00787b28bcf 0x148a300c00f193d 0x3c3dd4523801e)))) (q (q (q (w 0x3e00781128c1f 0x26e2089c01b1639 0xe1c29d895d0672 0xd6648483588c23) (w 0x194309c1b90e01 0x137c533462980ba 0x198613880388c57 0x137c1398a6b0c55)) (q (w 0x974603468b8242 0x17ac14f81a70352 0xd541d486370c2e 0x976161830b106e) (w 0xfda14fc95b0cdd 0x18841f843a98c82 0x28a2310cb9b0eda 0x1a4621483871342))) (q (q (w 0x2440cc80f90079 0xfc201ec53b068e 0x67429d40f9908a 0x1a9e0f589f3091e) (w 0x333c219c4330abd 0x9b42c884df0d4e 0x257c1b246a78b32 0x10cc1078009173e)) (q (w 0x1aae0b687c08d53 0x318c32187010bd6 0xaf4171802507ee 0x1abe03f87008d5b) (w 0xd8c04688e903e9 0x101432e84ba8d63 0x2a407e819e8cbb 0x157c1ce8a87106e)))))) (q (q (q (q (q (w 0x31432e849d1736 0x88c11582690e2a 0x141428981250452 0x16340ad85351792) (w 0xc2c3a4840d049e 0x1d5c2cb87730e76 0x20c1aa465d8b32 0x18cc36c80dd0c4a)) (q (w 0x190c31f81e90b92 0x95c33583f70e02 0x972041c30b018a 0x42c032884f033e) (w 0x7c40ee86d90e02 0x1c54219820d024a 0x20ec24e8b9b0106 0x16444f084bf09be))) (q (q (w 0x103428f81bf0cba 0x16643ab84290e92 0x1ca42cb877311fa 0x83421940dd8e76) (w 0x1c04601805883e3 0x1c5406282570cd6 0x49424e8b9b03e2 0x12fc269858d1076)) (q (w 0x147c29e8b6f13fa 0x43c43b40598e52 0x27844c38a8b0a26 0xb7400f80250006) (w 0x1d2402c80dd124e 0x23f449085990852 0x16621781110b2e 0x28cc0ad85130d61)))) (q (q (q (w 0x134c4f08987160e 0x2a5c0fa40dd9242 0x4b448f82fe84bb 0x23412e81dd0e02) (w 0x95c356836500ba 0x16343548715018a 0x28cc0df889d09be 0x1db45148611136e)) (q (w 0x1ca402c80dd093a 0x1d2449088fd0ee6 0x10342cc85970222 0x23ea02cc42f0852) (w 0x1c5409680c504ae 0x91c394816d0eda 0x5540f78701096e 0x6fc289812503c6))) (q (q (w 0x248447e8b070a6a 0x153421487730e92 0x161c2b685970aa2 0x1cea02cc0590b16) (w 0x19a41aa40dd8a62 0x16459e42478586 0x164216849080b3 0x157c04e80b484bb)) (q (w 0x18943b940b587d6 0xc1c1a642ff8c66 0x49c254866d0c6a 0x30c05f8415049a) (w 0x18fc1fc83f10176 0x2d41ce855b05fe 0xf2c5088597093a 0xb0c2b5858f097e))))) (q (q (q (q (w 0x2d6216810b0eda 0x165c1fc82ff0c7d 0x31411583eb073a 0x24b405a871504ea) (w 0x1db416183690b26 0x4443a4873b1362 0x2334040856b04ba 0x1df402c842d056e)) (q (w 0x1642cc875680b3 0x15ac61f40598efa 0x2322040c58f0a6a 0x2d614b895d0006) (w 0xd54254805d1535 0x332431987a90e02 0xb4c2b2864b02c6 0x1bac0cf830b0516))) (q (q (w 0x1cec39482c30ee6 0x269c25f876d016a 0x1df423385970102 0x1d243ab805908a6) (w 0x13742cb893c816b 0x2d602c877d016a 0x1dcc0f880830e29 0x7740928597093a)) (q (w 0x1cec161840d0eae 0x1592041c7490eda 0x332442780c381c6 0x1bac2cb87730616) (w 0x1cec39480830e02 0x12fc26f85870b1a 0x261c62085351452 0x28ac47e84670682)))) (q (q (q (w 0x114c3be80b5085e 0x22041c75700b2 0x1b6205ac1890aee 0x1740d381c7021e) (w 0xc1430283630ffe 0x213c07185650502 0x114c07885971992 0x1d5c02c877d009e)) (q (w 0xb341ae41f18106 0x10a4233811509ba 0x246c4828402822b 0x97624e82da8457) (w 0x75c0c480b501a2 0x134c50a88df08e2 0x75c08a8b270102 0x20c3be804f0852))) (q (q (w 0x7c438088e900b2 0x10a40eb81150dd6 0x164041877d009e 0xd8c0c48828816b) (w 0x165c12e41f18692 0x237c238818901a2 0x134c05a81f1142a 0x75c08a8b270102)) (q (w 0x1df40418429009e 0x13e02c848d00b2 0x26740ad819b0249 0x16542b683910bba) (w 0x242421784dd0b1e 0x13e02c877d009e 0x2e5200ec01d0289 0x334c4c78967044e)))))))) (q (q (q (q (q (q (q (w 0x2424466405984da 0x2062ee8c310d22 0x11c2041c27317e9 0x1e6a05acb3d0596) (w 0x8b45ec41158036 0x188a0f8c97b18ee 0xd4a12ec419083a 0x142216dc4bb057a)) (q (w 0x10d217fc30b02da 0x13cc3f0435d8fde 0x9d4058815b0942 0x6a462c83528163) (w 0xf6c47489ca8797 0x10560688407120a 0x164a02cc31700b1 0x2f9a20cc26916be))) (q (q (w 0x32c42c44718416 0x11ec19985288a13 0xcce1ba86550d12 0xac2298c0d314e9) (w 0xac62ca859309ba 0xdae1b5845708f5 0x138a312c3ff0b29 0x56c08c463f912a)) (q (w 0x9a45af89e08cbb 0x1aa60a581a48cd3 0x66e4c3819b1271 0x1ab600284c711b5) (w 0x1f821aec35d10d5 0x5b428546b18a22 0x54e0a984ce8d6b 0x31d2267c6a90021)))) (q (q (q (w 0xfda354c6170bd6 0x272405746b7857a 0x1b060398a828d73 0x121a361c007175d) (w 0x5b426446e18c2e 0x10d441a83528dcf 0x1a1c33b46ed86de 0x1bc6528871a8d0f)) (q (w 0xfda379c0770011 0x204c4f646f58c72 0x4f425e46fd8506 0x1c1e1c3819a8dff) (w 0x110a1cdc0930735 0x28428e470f874e 0x134c547897a8143 0x2a3c2508a028a3b))) (q (q (w 0x42c5a5472589a6 0xd3c4d0819f0e6f 0x8640b3473d9696 0x152c3808129017e) (w 0x129c2788a510a8a 0x19ec31e8695152e 0x192415e82c90f52 0x1cf422188370c96)) (q (w 0x12fc41d83a7092a 0x26843b98a330eae 0x147c02783050626 0xe342148749081a) (w 0xd5c5a5834f11fa 0x21dc53681f48253 0x23a426987071272 0x1504087812912ba))))) (q (q (q (q (w 0xe342178429009e 0xd5c5a5834f11fa 0x2e6c0cf88388253 0x238c1a08757130e) (w 0x10bc206804f08a6 0x23f41c684290e92 0x1cdc5a58357069e 0xe9c07c41678252)) (q (w 0x6f422881270eae 0x1c039803f078a 0x664048805703ea 0x14ec1a384bf09be) (w 0x13c2a08535007a 0x10a43a4842d081a 0xd5c1a788fd071a 0x2b7c380403d9696))) (q (q (w 0x37c1408b4502c6 0x199c22885bf1162 0x1884252839d0cde 0xa2c24a84bf0a5e) (w 0x143c3b986710eae 0x14141ab804f11fa 0x10a43a48b9b007a 0x59c3b68b4b069e)) (q (w 0x1ca4094873b081a 0x1c02048c7370dd6 0x93c38a80f9873e 0x22c40a38881168a) (w 0x19bc33386170b7e 0x7d20ccc6eb0516 0x49c0de802702ba 0x5f400481990956)))) (q (q (q (w 0x3b408080ff01d6 0x1ca439b80df021e 0x1dcc3388757092a 0xd5c02784290e92) (w 0x1cec2068b4b069e 0x1512013c1bf0252 0x185c445814708ca 0xe741f886430c76)) (q (w 0x1f540df802708a2 0x19c424a87570122 0x141428785130ee6 0x1db45cd82dd007a) (w 0x1d24217840d009e 0x1cec39487370852 0xd3c47e81670252 0x15043928b4b06ae))) (q (q (w 0xd3c2148357009e 0x1432013c1291696 0x13c40c3803318e2 0x190445882c509d6) (w 0xeac33686670c6a 0x12fc31084a5048e 0x13c3b984950a6a 0x1cec193840d0a3e)) (q (w 0x261c5cd876d060a 0x23f41c680270672 0xd3c214874906ae 0x1f4a019c1291696) (w 0xcc2cd8757033e 0xc1419c89870eda 0x1cdc094873b004e 0x10a43a4840d009e)))))) (q (q (q (q (q (w 0xd5c1a788fd071a 0x281446640279696 0xd5c0278541004e 0x1ca2019cb4b069e) (w 0x9c2c9824f028e 0xf9c23481bf069e 0x193c30b83370576 0xe1c4ae8305087a)) (q (w 0xe9c2298541140e 0x13744848757009e 0x23341a787490066 0xf601383571696) (w 0xc9401e84f70a75 0x24244ae89b7066e 0x2334503803309ba 0xd5c0278541070e))) (q (q (w 0xce0138b4b069e 0x18f407a80d707f1 0x20e432786490b9e 0x213c375819f09c2) (w 0x13c3ab83a70e52 0x114c5a5834f06ae 0x1504503876d0586 0x9c24880330e76)) (q (w 0xd3c1ab804f0e92 0x2824484403d9696 0x13c2a08491007a 0xd3c1ab80271696) (w 0xf45048466807b 0x2d2c02785410922 0xf61a78357004e 0x13c048c5411409)))) (q (q (q (w 0xd5c5a58027069e 0x2b45ac87e881af 0x152408081ff0d0e 0x9a42b08bd907d2) (w 0xc5c2ca858f005e 0xfe405d80c50e2a 0x18bc318888b0c7a 0x1db416e82c30506)) (q (w 0x1d241a7804f0a82 0xe441b480330e76 0x9c02e83571242 0x774384402f9696) (w 0x4942888537037e 0xaf425d812702ae 0x1a5c2f5863306a6 0x25dc24985450d32))) (q (q (w 0x25ec2b085710b2a 0x9c1a7804f005e 0xe441b480330e76 0x2d2c1ab803d1242) (w 0x166c3ab402f80ba 0x13c01783a701eb 0x1d245a5834f06ae 0x162404e83ea805f)) (q (w 0x92c42d89f7049a 0x150424680c50e2a 0x2484013834f009e 0xfe405d8b4b06ae) (w 0x49c2cd8757074e 0x18c431e85b90952 0x134c3b682c30506 0x13c02e802f097e))))) (q (q (q (q (w 0xcc39d8749069e 0x2d2c1ab803d06d2 0x17f444589c6805f 0x81c1fc86430c76) (w 0xd3c1ab804f018a 0x49204ec0271696 0x15c45ca812996e2 0x51e18b8c770b26)) (q (w 0x36404381c70e51 0x171431e83f914a6 0x3741a986370c62 0x51c13481290e02) (w 0x150404e8715062e 0x24841b480330e76 0xbc01e83950db2 0x166c3ab83a7004e))) (q (q (w 0xd3c1ab804f0e92 0x374408409d9696 0x14dc3808699037e 0x49c0ab81290a8a) (w 0x15842b8849309e6 0x25ec4bb8c770976 0xaf4161876d09a6 0x166c3ab83a7013a)) (q (w 0x9c1a7804f005e 0xe54019873b0e92 0xd5c01e89210722 0x29943b6402f9696) (w 0xd3c1ab82bd0586 0x276019873b0e92 0x93407f8ab908a1 0x151c1d381ff0eae)))) (q (q (q (w 0x163c2b083dd0a8a 0x12fc38a812701ae 0x12542528c5f0956 0x1dcc4908749004e) (w 0x16e4317888b1162 0x128404e83530c62 0xd3c0278541005e 0xd5c1ca80dd0e76)) (q (w 0xf41b480331696 0x23c572812481af 0x81c0938715049a 0x16e42a384ab03fe) (w 0xe3431786311116 0x28143b98495013a 0x163c1ee85710ac2 0x1c0459a8921004e))) (q (q (w 0x12844e0876d01ae 0xe440278541005e 0xd3c0198b4b007a 0x2aa4541408f86ae) (w 0xd4c02e812503ba 0xda439d8b35011e 0x1db406b8701013a 0x150401784a11382)) (q (w 0x15c40198391009e 0x24841a780270b1e 0x23e5a58357007a 0x1d5c1d389b30689) (w 0x9c2c78561011e 0x2741b4873b0e92 0x12844e0876d092a 0xcc01e83910a82))))))) (q (q (q (q (q (q (w 0xd5c027802f0ee6 0x23b2047cb4b069e 0x1bdc38a813b0486 0x1d5c02e81bb024e) (w 0x17f431a834506a6 0x14cc252866f0cda 0x35c380808f097e 0x2741b4873b049e)) (q (w 0x12844e0876d092a 0xcc01e83910a82 0xd5c027802f0ee6 0x1c52047cb4b069e) (w 0x81c0b980eb073e 0xc14380812508a2 0xd342a380dd0c52 0x18d4445875706a6))) (q (q (w 0x2a743368667074e 0x15841f38571094a 0x164c25f84df0a66 0x125404785950562) (w 0x9c04e89c10eda 0xda4019873b0e92 0x1b644908391071a 0x1504250803d072a)) (q (w 0x2d2c1a78357009e 0x13a017c02f0ee6 0x2d2c49083af17f2 0x13a41ab834f005e) (w 0x13c2a08a091302 0xbc5a58357070e 0x142019c027069e 0x6ec08580ef0b82)))) (q (q (q (w 0x374314870102ee 0x1cec1ca86d900ba 0xebc2c785330766 0xe1c490898107ba) (w 0xbc02785411412 0x2d2c1ab834f004e 0x6ea01ec0330ee6 0x2c44575817700a2)) (q (w 0xd440b1898880a3 0x17e43ff86330356 0x144380812d0dee 0xda408580990e2a) (w 0x93c1d9876d0e76 0xebc2c785330562 0x24844c083dd0a5a 0x28241c3849f071a))) (q (q (w 0x9c017804f0a82 0x1dcc5a58357069e 0x2c2019c03d0066 0x31dc2b8840701a2) (w 0x1504019897b03e2 0xd3c013802f009e 0xce5a583571242 0x2401ecac70e01)) (q (w 0x105406487150cd6 0x281425f876d1212 0xd6411582bd03ae 0x13c2a08a09140e) (w 0xf6c20380bb06ae 0x12441f38593049e 0xd3c0178b4b0066 0x1fc43b4051804e))))) (q (q (q (q (w 0x23e13a808d0246 0x15d4091807f03e9 0x23a046c08d0b26 0x28541b1808d082a) (w 0x242402880b50576 0x137c503835908d2 0x28240198491140a 0x2d2c0278541005e)) (q (w 0x9e1ab834f004e 0x2ea2017cbeb02f9 0x5ec0be800300ee 0xaec4c3897c8067) (w 0x1bea027c3851156 0x200a028c1bf103a 0x311413f874f188a 0x4b41038692811b))) (q (q (w 0x2661988220811f 0x27601f804d068d 0x1c02058c2070479 0x2d842c740b58fca) (w 0x3665a083c081af 0x1c0206ec4dd0a79 0x8044f340ef966a 0x5764a2894a828f)) (q (w 0xe9c1fc41678012 0x86637082a28333 0xfd2110c0050b61 0x8ae2e880250006) (w 0x91e00280cd13ed 0xa0629582010d11 0xb164bb82f50969 0xfe216ec17518c9)))) (q (q (q (w 0x7240a343378c82 0xd0657084ac8673 0x12c21a2c0270b05 0x245c258434d8c66) (w 0xd461148a6e869f 0x12c21abc271190d 0x740db438d8cf6 0xdf423d401d8372)) (q (w 0xeae1b784348723 0x13321e0c4590881 0x8d426843e782a2 0xfae12d8484846b) (w 0x27f2185c30b069d 0x72c0d5434f9156 0x25ac38f41cb8352 0x1834351893a87e3))) (q (q (w 0x10562d486ec87f3 0xf0221ec4130869 0xa2c2d243c181c6 0xa2c1a2444381c6) (w 0xea407b43458536 0x207a233c2c308cb 0x9a1bbc37706f6 0x10a41ac44698222)) (q (w 0x64016435992ca 0x12ec1b281570112 0x136416785950606 0x270c21f4019885e) (w 0x2260df8146805b 0x7f20abcad31091 0x19e5b181bd00ce 0x13c2167c40d1195)))))) (q (q (q (q (q (w 0x81c2644303871a 0x6960e481a4871b 0x2a92217c25b0dad 0x10fe03f89450092) (w 0x17bc23780331665 0x9a45e08003087e 0x10fe091812100fe 0xc5f5869d1501)) (q (w 0x14cc21b448580fe 0x121403f869d0376 0x10de03f8436891b 0x235c1b3844f1759) (w 0xe0429981bb16fa 0x1fc242848d086e 0x2a945be8a96886f 0x134c21f8437037a))) (q (q (w 0x10de091812100fe 0x484242c30109c5 0x13a246ccd70b22 0x95c11d44a78a1e) (w 0x13260ee81248957 0x2942266c8530eb1 0x662268c757194e 0x1bc438c41998586)) (q (w 0x68628981a089b3 0x3863a980e10e9d 0x13ae36784670d91 0x14b61b2848f10c1) (w 0x1d722a2c02701ed 0xea42a245c58bae 0x15241d380e08753 0x16ee2dd872c81c3)))) (q (q (q (w 0x173e3bc81c90e51 0x175e3698bb90eb9 0x1d6a310c3ff05c5 0x2782314c1f70b02) (w 0x48c0f6856b04ea 0xdcc1a941ed823e 0x9a42b689e08c5f 0x15b42198a108c63)) (q (w 0x10ca31bc269041a 0x248421844338b0e 0x31dc49c83e310be 0xadc07d463b93c2) (w 0x212207dc98d05c6 0x344449846f02ee 0x23f42ca446f80fe 0x26341f187b68c93))) (q (q (w 0xc021464b8b22 0x10fc32586b88087 0x9b45e0800300fe 0x24c4a2464b815e) (w 0x1544623464f8d86 0x92c1248bab158a 0x2a32333c0af04da 0x2072335c125026a)) (q (w 0x18dc335866d8326 0x8542cb8599093a 0x19c6057826d055e 0x32bc5d0822f19ad) (w 0x9b410a82af0ce2 0x3443254671815e 0x2bc136813d19ae 0x2fac0888bc48c97))))) (q (q (q (q (w 0x14b401182d50012 0x6c379452d837a 0x164424683010a5a 0x2d940518419044e) (w 0x2bc136864b169a 0x15b42ed41e583ca 0x7946678b4d1742 0x1cec33881df03b2)) (q (w 0x77e057826d0cce 0x7961b3833506c9 0x4440fbc1f70ec5 0x165c5b243018e02) (w 0x77e0ef83008a5b 0x2d32180c1110731 0x8346198357165a 0x77e18081de8c97))) (q (q (w 0x91c081862106c9 0x314410689f30a66 0x13744c789e10c43 0x92c051885d0b22) (w 0x199e0ef826d169a 0x33243ab819f0ac9 0x33406885b1060a 0xa141488b290206)) (q (w 0x165c2cc82af0222 0x199c0928b6503d6 0x92c051885d13c2 0x15960ef826d169a) (w 0x1594333c1111691 0x1a9c14286288acb 0x7ac2cb855913e6 0x263c0ff81250426)))) (q (q (q (w 0x188405780a310ba 0x27844c7859109ba 0x2d3412580a310ba 0x77c2b280af04da) (w 0x27842998a728acb 0x82c10682270966 0x10c2310c26d048a 0x40c06885770f9a)) (q (w 0x31c45581110012 0x8466989e10ae2 0x9b431082490412 0x8bc4f089668c43) (w 0x9b431089f3044a 0x18a663081248c43 0x165c2cc83810455 0x17445cb853b173e))) (q (q (w 0x49450c8c61033a 0x188464a826d13e6 0x188633380ae8457 0x77c38085650456) (w 0x15965a480ae8457 0x1594345859716dd 0x8ac45281ef022e 0x922115c73b03be)) (q (w 0x217c46646718206 0x246c272884b0892 0x14ec305813d0a22 0x9b41c38bed10a2) (w 0x79c133826b024a 0x2be13680af1692 0x854416843f06a1 0x99e2b281e7015e))))))))) (q (q (q (q (q (q (q (q (w 0x20b4133866d0249 0x19aa133c1e7015e 0x48408f81350a5a 0x99e0f380af04ce) (w 0xadc42f82f91715 0x2fb42878b8709ca 0x1672135c3870a76 0x2314040898f0866)) (q (w 0x30dc117826b093a 0x14ec0ce88a5024a 0x99c1c38bed022e 0x1cec057882d042a) (w 0x2060ef822b03ce 0x14f2057c4110889 0x72464d411789be 0x8ae15c8a0a83bf))) (q (q (w 0x199200cc3830031 0x16ac6084267800a 0xbe60b986c084d7 0xeaa1c8c5a90721) (w 0x16a419943ab8b52 0x10ce4db895c8667 0x183a21fc07f10d9 0x16b4291452d8b46)) (q (w 0x61e0c386b48a47 0x29322b2cbf1172d 0x12bc281459d8712 0x2a0c0238adb0a6e) (w 0x7740ba81b70a22 0xa6c01382a4895f 0xa9601385e08537 0x1ab22d1c5a90c01)))) (q (q (q (w 0x9b42b245a98196 0x16ae26988be8acb 0x1f8449c81ed10e1 0x16b640e870083db) (w 0xa9c2ae85e1837e 0x154e2a984028abb 0x2102300c10d0ebd 0x2a2a305c1bf0f9e)) (q (w 0x44e08984bd09fe 0xc040fbc1f70e01 0x8c089460f8222 0x2fa45628ab1173e) (w 0x44e310826d027a 0x176c42e848d0831 0x183c08985971656 0x9b45a6824b0146))) (q (q (w 0x12142c8448d8c42 0x335c3e182270832 0x2d34307811304da 0x6d44f944858c42) (w 0x9b45cf848d0bb6 0x183c08984850c96 0x92c05180090c42 0x6d6310826d169a)) (q (w 0x8bc4bf85510ce1 0x6d459781b113e6 0x1884307811304da 0x76434689f2890b) (w 0x4d4310864b024a 0x12143078113036a 0x25fc4978008826b 0x1884089826d026a))))) (q (q (q (q (w 0x44e30781b50276 0x92c46d8555165d 0x2041a480d10492 0x44c001862104da) (w 0x6d665384d4826b 0x2041a483010da6 0x4340888763026a 0x12f448a84a0826b)) (q (w 0x176c667841919a2 0x183c10a815903b2 0x2041a48b4d0496 0x4d4089862104da) (w 0x44c09e81f68227 0x44e0888301026a 0x4d6032810d0db1 0x9244b380d10c75))) (q (q (w 0x566310826d0226 0x1dcc63085970ac9 0x7fc112899b0532 0x68c08488a702b2) (w 0x9b409a89f3050a 0x56604086210226 0x15940fbcc610b55 0x27cc089826d0b2e)) (q (w 0x49c0ac42998c42 0x18c466888ee82b3 0x924104857319a6 0x188413680810692) (w 0x44c0f581ef024a 0x12fc5bc883a8413 0x91466784b30efa 0x68c28f87730412)))) (q (q (q (w 0x4d40d485e50b72 0x44c0f581ef024a 0x20409381bf0c42 0x42423986ea8413) (w 0x166c3be8757075a 0x3417582090b2e 0x18d404385bd06a6 0x178c2f486470b86)) (q (w 0x4d436c8b7f0352 0x5640df81f30ec6 0x2040898349024e 0x21e0688748801b) (w 0x2dfc3b681350dfa 0x7cc3ab89e1081a 0x166c42e80590efa 0x68c1a485970532))) (q (q (w 0x9b412580a30102 0x1884089800d169a 0x18d423a874880b3 0x1db436c85e901a2) (w 0x19a409a81f30c16 0x147c6578b65055e 0x1dcc136824b0102 0x333a051c6210226)) (q (w 0x56608981eb03de 0x18ec3a48b9b06a5 0x18cc08680d116fe 0xa1409a8c450c0a) (w 0x1dcc051815913e6 0x204089834900b2 0x341258b4d03fe 0x363b1862104da)))))) (q (q (q (q (q (w 0x140c190838f154d 0x14440ba84af0a76 0xd24534812509ba 0x127c345859b0102) (w 0x44c0f382150b2e 0x1884136800d0e02 0x25bc1078b0880b3 0x20f414140a38012)) (q (w 0x146c29d41598586 0x10c415c875f152a 0x92426e898f01a2 0x49461b8351045e) (w 0x2041a481b90d1a 0x424453810d105a 0x9b4006870103ce 0x28a104c1130c42))) (q (q (w 0x277455383970596 0x49402c819d0a76 0x4040398249186e 0x229c1048b9f0206) (w 0x79c416810d0212 0x2041a4800d0e02 0x444310811304da 0x1660e386cc801b)) (q (w 0x2132040cb7f09a9 0x28e1a0888b01c2 0x1d8c3bf86090e29 0x2a4c0af813681c3) (w 0x44e0aa896c8203 0x4de39d8b5b0ead 0x1c4439182590eed 0x8262d1877682bf)))) (q (q (q (w 0x1de2136c3690335 0x78c264429987f2 0xbae1c38bea8597 0x2a3c00c8a610921) (w 0x134c1c3822b0a3a 0xf843c18a628033 0x1c8c1b787168457 0x45e0f181168643)) (q (w 0x19a1c7c50f0835 0x1bec2c1406782ee 0xdc0c18170875b 0x26ba01bc27f04fa) (w 0xbb40c54171849e 0x22ac32888ea8307 0x1a44211418b859a 0x1e7c2c5855e85db))) (q (q (w 0x127410f8a31041e 0x28c410783bf0cb6 0x134c1158a06843f 0x1c7c52a87268457) (w 0xd521f0c0270e46 0x1c5a20dc4b10c66 0xd12211c6df0516 0x105c1fc4473838e)) (q (w 0x12160b685a488eb 0x9c151826b02bd 0xd94023873282bf 0x1b720ebc1d70ffa) (w 0x96c13286db001a 0x1ce41048760891b 0x12be0028b148413 0x24e2264c5411411))))) (q (q (q (q (w 0x129a281c7e1067e 0x22ac06e44a78572 0x135c64a40dd8576 0x154601384868a3b) (w 0x106a2aac31311f1 0xc1a20dc02715e2 0xe1c0454565857e 0x166c51c45738712)) (q (w 0x2a12230c46108be 0x3439445ab863a 0x170e066828c8b7b 0x255c29d85130649) (w 0x28c25645138006 0x176e37d81468147 0x4ec0018af70249 0x56c1cf460980fa))) (q (q (w 0x6ec00180050c12 0xe7a03ec07d0276 0xc03e8269000a 0x724083834a80fb) (w 0x9c2ed8219028e 0x6d21a5c701001a 0x1ec4af836506d2 0x18263b1800d004e)) (q (w 0x16f4304824f0695 0x19041f9407d80fa 0xc45685c28697 0x26844ab4609800a) (w 0x1bea305c609091e 0x160a307c1bf1842 0x34013860f109e 0x42c087807b0b7a)))) (q (q (q (w 0x183c23088cc8c1f 0x225a230c6090c16 0x113c2e1460b8036 0x22428945c392ae) (w 0x9a41378597024a 0x944af8247049e 0x34013807b06ca 0x29e2044c5c30b7a)) (q (w 0x14c2289c0d300f6 0x170e044838113fe 0x1d8a307cca70ec5 0xda42e1860f09aa) (w 0x118400680270112 0x118403d88608113 0x1f429882d70112 0x29e216bc08908c2))) (q (q (w 0x1f4035853181a6 0x1ae044846105ae 0x1c8a03ec00d0aa1 0x22638e86c508f2) (w 0x23e216bc0030f49 0x100c15883dd062a 0xc34e8b6288c3 0x740c9817d117e)) (q (w 0x154641681e716de 0x139a2e1c12111e5 0x1f8a307c4b702c2 0x154c4ec462180de) (w 0x276c4c182bb05ea 0x27fc4c9897b0576 0xaea2a9c4d30a06 0x75436c464b83ca))))))) (q (q (q (q (q (q (w 0x192e16a864a8ca3 0x2a2a332c2231919 0x1992336c00900f2 0x6b41cf824d0226) (w 0x1740d882da849b 0x41408489a285b7 0x18b451e4665819e 0xac1e880da8c5b)) (q (w 0x36e03d86648057 0x135422a836d0c45 0x1fb41b5825d03f2 0x9840a3436b81ee) (w 0x107c1ae41c38386 0xcbc3df426184ca 0x6ec5488ab286bb 0xf460d6887286db))) (q (q (w 0x19c60cd84d30589 0x21ba343c2231029 0x30a2346c367009a 0xbbc1f3469389a6) (w 0x6ec5be836485df 0xd6c25a43e78a7a 0x321225ac93909a6 0x12fc16d469d897e)) (q (w 0x31c575884885b7 0x5dc44946a7902a 0x18ba353c8150d4e 0xbd429c8723069a) (w 0x1b415e82df0d8a 0x13d40dd884700ba 0x44c0b08af30e2e 0x29c13c882b12e6)))) (q (q (q (w 0x2ac436a80090446 0x9c2bc89f9122a 0x44e00686a7027a 0x1a2431982db0a55) (w 0x6fc1b982010962 0xb6e03f871682c3 0x76c39186c502c2 0x5d457b81b70596)) (q (w 0x82c5b2826f024a 0x1a9c09e8027000e 0xb7e00681130e4e 0x9a43348067073d) (w 0xb7c10981210246 0x1a9c09e81130e4e 0x19e00686ef001a 0x1a9c092820b15d5))) (q (q (w 0x250c0b087168227 0x1c8c362831f0156 0x7740ed8b650426 0x9c42481130246) (w 0x197400686a7027a 0x33044fb40ab8b2e 0x2ac0bb8c8d0416 0x165c353813d0cba)) (q (w 0x49427f89728157 0x8540db822302ea 0x1a9c2cb80670156 0x19e00686ef027a) (w 0x1bbc10a822304f1 0x208c57440ab801a 0x4f438b8aef06aa 0x1bfc15e80670e42))))) (q (q (q (q (w 0x18cc03f800d0dde 0x9c055858d0962 0x1284569805d0fca 0x34377821500ce) (w 0x6bc0228ad30012 0x1bbc03384a10ee2 0x334420c40ab801a 0x1062089c6ff027a)) (q (w 0x2b3c38c8465081a 0x1bfc15e80270226 0x1bbc09e80670942 0x2bba089c0bb001a) (w 0x14cc0b0c3630bde 0x1344fb811309ce 0x323400180070092 0x1dc405581bb1516))) (q (q (w 0x19c25087e5027a 0x4ca055c00d0dde 0x1140b04113801a 0x44c5b1804d0a66) (w 0x2fa401187e50c1e 0x128437f80ab102a 0x34377813d00ce 0x32345b188928267)) (q (w 0x25cc40a813d04d2 0x19c25080ab17d2 0x4ca0b0c00d0dde 0x2fa40b081130092) (w 0x3437780670156 0x2ac03988488157 0x55c448800d0dde 0x1bbc05580670942)))) (q (q (q (w 0x18b43174113801a 0x76c39186c505b6 0x205411181250596 0x1740df8113158a) (w 0x2ac42481b70202 0x1f9437f84bf057a 0x1bbc09e80270942 0xfda055c00d00ce)) (q (w 0x83416541019766 0x2aa089cbe9042a 0x1bbc09e8133974e 0x56c45b4157801a) (w 0x64405581fd19b6 0x4f40ab81bb1092 0x20620b0c00d0dde 0x24641758369057a))) (q (q (w 0x238438c841711d2 0x6be02680bb004e 0x124c2cc8ae90605 0x6bc38b85ef15de) (w 0x1c8401380030092 0x18c4393806702c6 0x78c092820d102a 0x6ec424819102c2)) (q (w 0x1bbc055813d02ae 0x4f40ab8a8b001a 0x19e00680670dde 0x2ac10680d11029) (w 0x1bbc0ed81e1024a 0x4020abc067001a 0x105c07b85cb0c82 0x9a439381570e32)))))) (q (q (q (q (q (w 0x20545f480bb049e 0x76c0f08125041a 0x2ac00686ef004e 0x4cc0dd406780ce) (w 0x343778067027a 0x2ae20b83a880cf 0x1f3a080c0e30db9 0xe942a541338116)) (q (w 0x1a042d785f1040a 0x148428689d10cfe 0xd4009818d02a2 0x2de40d585a105d2) (w 0x12c43d484870bd6 0xc0c19584ad1116 0x165c3be4013892a 0x55e2cc877c806b))) (q (q (w 0x79c642827710e5 0xadc0c54161801a 0x63616a81d68317 0x126c3be4191870e) (w 0x115422b881e835f 0x75e1388230836f 0x323a102c8890479 0x1c52105c7c10f1a)) (q (w 0x82a10ac027001a 0x31410a42319246 0x1d242ad840a84ef 0x12fc25482bd04ee) (w 0x2ec118877d06ae 0x17943f985b9047a 0x1db410a87c1025a 0x494138822713c2)))) (q (q (q (w 0x7bc0df81ff1692 0x33243b9802703d6 0xc04013423188d2 0x2b62118c23105b7) (w 0x1c3ed42df857a 0x16640f28367064a 0x12a464782bd0efa 0x1ea4013800d097e)) (q (w 0x7fc09682370bf2 0x8843ed42e9849e 0x1df42b5858f13fe 0x13bc2768305092a) (w 0x215c29b80dd0a0a 0x8dc2fc867b05d2 0x854006876d025a 0xe641118273024a))) (q (q (w 0x43436c80650e76 0x93c23487731692 0x7fc0138231055e 0x109a06ec05d1992) (w 0x3406e82219732 0x11a45a483990346 0x8843b640dd804e 0x85406e8883025a)) (q (w 0x93c23483991692 0x68c013800d055e 0x37611881ff1992 0x18a2102c2051335) (w 0x8865a4802709ae 0x29c13e87f50409 0x7fc013800d0422 0x1db40968215050a))))) (q (q (q (q (w 0x1dcc1cc82150442 0x332406e822508d2 0x9c65b8b4881bb 0x2dfc2108756840b) (w 0x84639d876300ca 0x88e2a78a1f0b25 0x2d24032834f0e75 0x564455873a844b)) (q (w 0x674112853b06d2 0x157c2b6856b024a 0x4b406e87490446 0x12fc251849d042a) (w 0x5665a48c8509ba 0x161c092834f12a9 0x13742b6856b0a9e 0x18d40a0419d9692))) (q (q (w 0x22ac2f48763026e 0x332411289fd0356 0x1dca09bc6d91692 0x50659486d90422) (w 0x50406d88ab02cd 0xff41ec839d077e 0x5640ce85930abe 0x2d2406e8599190a)) (q (w 0xaac10284a3093a 0x43436c81090552 0x1a746474141804e 0x81c13e86050f52) (w 0x9c15581410efa 0x85414287731992 0x134c1a882208283 0x5065a481410eda)))) (q (q (q (w 0x134c21383570941 0x15840474159801a 0xd5c3be84950b22 0x68c0ac876d0ee6) (w 0x2d2413882af037e 0x332410a80270282 0xf6404f80b6811f 0x15b461981d70abe)) (q (w 0x23c25f820b0efa 0x6fc0ac849d0eda 0x68c1388109055e 0x2d243b980dd1992) (w 0x23e0a08027042a 0x190404fc6270ec5 0x1d24062823b0bf6 0x16641ce81370762))) (q (q (w 0x7ac10a80dd0abe 0x2f40bf40b7804e 0x8dc02fc06100be 0x17ac2fe81ab0476) (w 0x82c64781c50cde 0x93c2c480b70efa 0x7ac08682af0db2 0x1db4092812d0302)) (q (w 0x12fc26984df093a 0x8545a487731992 0x1860478141004e 0x17a06ecb190ee5) (w 0x6ac11d8237038a 0x19f42f585fd0f82 0xabc36c824f01ba 0x7ac086812d092a)))))))) (q (q (q (q (q (q (w 0x109c092876d0302 0x342a084a10d16 0x8543b98cc90346 0x23c0a080271692) (w 0x153c203405f80c2 0x85405d80c50e92 0x1ffc11281aa826f 0x162c09b823b0bf2)) (q (w 0x1b6412780b70ad6 0x4940f5810d055e 0x128c0968205093a 0x9c10a8b491992) (w 0x17c3be808f0282 0xaec61683f6816f 0x49c25d830d057a 0x3142fe863d0476))) (q (q (w 0x374127867d0cf2 0x124c28182af0e92 0x109c28e85530a7a 0x17c3be80b70eda) (w 0x2d2466481a3001a 0x23c0a08027042a 0xd8a02fc46900c2 0x155c2504061870e)) (q (w 0x2de0868026811f 0x17e013805f0601 0xaea06ec7f30161 0x4de61986611412) (w 0x1db463b88ff0975 0x50610a8127025a 0x15b43be80dd0429 0x1d2452b875681bb)))) (q (q (q (w 0x2ca418282bd059a 0x2d1c1b183650576 0x6a402e80650e76 0x11a408480dd0bca) (w 0x1df42b8805f0a1e 0x255206ec0270ada 0xabc0c98adb121e 0x14dc15d858907ba)) (q (w 0x14444ee87e10a76 0x18ac09b812503d6 0x566013805f13fe 0x166c3ab819f0141) (w 0x1df415782850522 0xaec092856b03d6 0x13742c484df026e 0x1d242b0821500be))) (q (q (w 0x2712050c02702b2 0x9a09bc02703d6 0x4dc2ca81678106 0x372050c05f0142) (w 0x267436c81250282 0x6fc0f981ef018a 0x10c409b88bf17ca 0x2842c583e30b0e)) (q (w 0x85402f81590e92 0x10c2050c469004e 0x28415c82b508d2 0x1cec3d48c8281bb) (w 0x81c11e804f0bf2 0x17c050850f0572 0x12fc10a812d0e92 0x9dc63b876d0b2a))))) (q (q (q (q (w 0x1df406e81670e92 0x18cc1e5404f8ada 0x151c34c86970bd6 0x17c49f8adb0926) (w 0x1db206ec7b506d2 0x58c5d885f717fa 0x1cec032820701ba 0x3429a85950702)) (q (w 0xae42b082150346 0x1df402f80a10a1e 0x7cc36c81bf0ada 0x4940b3822f055e) (w 0xa7c2544141804e 0x166c4eb82bd040e 0x161c269876d025a 0x85402f8141097e))) (q (q (w 0x15b43be80a10572 0x15220a0c125009e 0xaf41ce84a9111e 0x81c3be89d7080e) (w 0x134c3b6812d0b36 0x85402f84bf0b0e 0x1df405082b90ac2 0xc00383c682b3)) (q (w 0x3745d8817917fa 0x1cec032859b040e 0x56429a85950702 0x1b6402781410176) (w 0x1df415781bf03e6 0x59c092856d045e 0x9c10a81a3001a 0x28428782b90ac2)))) (q (q (q (w 0x165c2ba404f80be 0x24da06ec2b90246 0x143c06e804f09be 0x13e013805f0142) (w 0x28602781670b21 0x294432185fd0161 0x59c4f0876d025a 0x2c62068215009e)) (q (w 0x3d206ec59700bd 0x17c06e877d0162 0x2ca407183928163 0xb1c15f81090dd6) (w 0x17ec3268757004e 0x8540968207047a 0x155439d40dd88d2 0x1ea425482bd01ba))) (q (q (w 0x166c103823d0bf2 0x8544f0876d025a 0x13c0b380a1097e 0x27fc212803500be) (w 0x2c602f80b10e92 0x9fa06ec135004d 0x24fc14281631142 0x17c013853b055e)) (q (w 0x12a41d1856481eb 0x191c2dc84e10882 0x6fc0d485e30bca 0x81c09680dd01ea) (w 0xd1a06ec0e3042a 0xc4c1c0815d00ae 0x2ca405b80dd0e76 0x2f408486eb08da)))))) (q (w 0x127c2cd87570182 0xae428785970efa 0x27843b6821500be 0x11a425f804f02ce) (w 0x2c405d80a1004e 0xaf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21269980672137193424543189720009203790),(6,1581239),(7,9150620989088540393569),(8,6125540256393235927987932551790632),(9,2596433188423626103368691254378534),(10,10847144907794660253719),(11,846849518089030855946956030024),(12,9187564045425673248975),(14,8486322025807343861928),(19,1572993),(21,5679292591557396859962142167842833),(22,104580053358461655569883162),(23,1053956675906928811),(25,8634112172072002486443),(26,1925234),(27,777458383419282103826628591656),(28,1121515068766748853),(30,7933036814229268684846),(33,1035945575932190859),(39,1121531013563949103),(40,8855369493971603038257),(41,703177749821736581388625387526),(42,10478165015064549236755),(43,75264524579048024754364463),(44,8264789916149141086255),(47,15704530991),(48,1085491219147604110),(49,12322888955985366491143),(51,127005874454574),(53,136903090692231),(56,1013423729169260689),(62,3539127),(64,927820696666251352),(65,136902151184556),(67,12282159190),(68,106394327572154627270574144),(69,1080969473349263407),(70,94909310897845370985267247),(71,15705333971),(72,1121523865396904051),(75,33851841631294956146851856),(76,136352328237113),(77,777460801270943853281802534952),(78,8707854109071897878667),(79,1540354223702163511),(81,4908922549543367785345734207529010),(85,864757654747660310),(87,12987084355170791555159),(88,75264524579029879926153238),(90,1044962122311065646),(97,3394610777814605316125),(107,75264635318065312367788238),(108,599232500292505204447992463560),(109,981902930159870087),(112,1693489814367027316),(119,128655276974126),(123,3506304),(124,828762946549137454),(125,4665511347751915930953296146292870),(128,864776896469532699),(137,8966203114338980913327),(138,1089990971020664967),(139,1121528812326477993),(140,1089972277175771305),(142,222104838832168),(148,8892389088408227872910),(152,1058442681200550027),(153,91282754682830183748460558),(155,1085496718383227009),(159,1396217597028392982),(163,70373106712624),(166,74962330121229603585056975),(169,36271648864101102483046444),(171,1794162),(174,114363102052491),(175,792356587398761429513231892527),(176,9150670556728565178543),(179,136901614207105),(183,79169199677487),(184,118209782366265),(193,5760432135305891039584357900853274),(195,1639370192847233067),(196,133605160050835),(197,1085485721589457035),(198,1040450275608494287),(200,8892371098751481864399),(204,103367400792108542871592982),(205,1121528813870252205),(207,14631010331),(208,72845344643625127272333452),(210,11142342363015744405542),(215,1058472919313989746),(218,117656334901328),(219,1747449987975569480),(225,70373106638889),(229,91282754871981364071415822),(232,11806492703664235683857),(239,8855491033430806093867),(242,113813212414094),(246,5050921703014773378821449644900497),(248,9187568552323835429075),(251,9187564043223831085232),(252,70375254491224),(253,8265136760949810135184),(256,3383424),(260,9150666047629634240600),(266,1056822),(267,963856088674541596),(268,70373106745400),(270,10537361542),(271,8966171580347039801491),(277,9187568552323835470024),(282,59822521210098784730594229708680224808),(291,133053189243015),(294,55314887182995331025617034),(302,224306882355276),(304,38690090776627119984599057),(307,8486488680436113793171),(309,1441214007528095791),(310,1121528813869965393),(320,576522881690370096),(321,12322888959833724805134),(326,113809789468807),(330,12886450332),(331,4746653366473757432139193024839814),(332,15201053931987133988929),(333,175926223011888),(336,4722830383870988599310),(338,73148646198845033249505318),(342,1085494518890602715),(344,9187564034978970435768),(345,220457719136328),(352,6936839127603273488371326264623110),(354,8560329705974331482318),(357,132503232192687),(359,108208048162776981355307078),(360,132505044328583),(361,12766200861180407021594),(363,1053956124540526727),(364,127007553347719),(365,1966209),(366,1058442131310518414),(367,936862531476611143),(373,1085491219147350155),(374,616566985831266862540575596744),(375,33853797224876791600390188),(377,130567825837508035028238344),(379,118761685901447),(380,132502896615563),(381,136905439715529),(383,32342123342444149682331662),(384,16107708545),(385,576519582752784426),(387,27506161805062804009533446),(389,4722852930459380867114),(390,127007620407462),(391,1040432681274458250),(395,1121528812863414441),(400,8855365002463449587776),(404,1504253408134668358),(408,136351656190009),(409,1855545175393804336),(411,1932092074401251350),(412,576522879072927791),(414,70375254491216),(416,576524531696025650),(417,104580127104908852632109134),(418,4362469405),(421,1932092624492707862),(425,1504246261309030414),(427,1121529913448865973),(428,75264118786712700137881800),(430,4021867634162894471208),(431,8855473083357954695207),(437,1837539023221645391),(438,8892339546062943649934),(443,1747449987371507729),(450,1121528814205788361),(454,576523977913352218),(455,9187564045424129581225),(456,1585329197751697425),(460,16107962497),(461,8855446076609772716209),(469,1585329197751664719),(470,8855220860889174908988),(477,3440768),(480,1558298803491651613),(483,599232500292500697545736077446),(487,112443752355270242096021554),(488,72846414752939236207714471),(490,977397131509285006),(496,911198831170329078187952701488),(499,72845455409661261185933454),(501,576527280542253111),(504,886434588447054839993682411584),(505,1540279456911474710),(506,70730204160229230425260170),(507,1540279456911376406),(508,15201202598604197003329),(509,66524816007216),(514,75264524642109967430238414),(522,4169401058206027399182),(524,1121515066753458342),(525,69521130699039289364709390),(529,927847086824210493),(531,75264524655623515695136942),(535,1116971876250738704),(537,8486466158589753491595),(538,1585337444088873040),(539,9187564044324550647983),(540,1085468127255666827),(542,1585337444088864848),(543,579425459663930110099156189318),(545,576510784444907549),(546,1585337444088905816),(558,3431499767861029175324),(560,5050926654774266365506549070626955),(561,121510733349021),(563,4722830402015615115286),(564,1843329),(567,1058459724167897239),(568,968375087236817043),(569,35737282256913),(570,15201202598604196995137),(571,1585329197751697487),(572,1585329197751664657),(573,1585337444088905808),(574,1585320401323098192),(576,3579082729848245289008),(577,576491542320398358),(578,576519580202426394),(579,3539072),(580,117659959222411),(582,85770027606044),(588,1630427866859126826),(595,9187564045424532250829),(597,1396151622304055318),(598,3408000),(599,8966153565948462940307),(600,3473536),(601,1121523862846480534),(602,75264524642109966758838415),(604,120410416005259),(610,36573880323514957748928556),(611,1035943925054292115),(612,1121528812863561843),(613,100953275899619970961244239),(614,8634112177563386011744),(615,6125540257300004097690147737665578),(616,103371201321300480488038422),(618,70375254458448),(619,1085496168560468137),(620,846816881224440323224990384150),(621,1121529363625943209),(624,1558296054712647709),(627,9150666051479267508390),(629,569517100915863111478911614992),(637,4722884455657577693222),(638,53330676473904),(641,1121528813870227632),(644,972895731307700371),(649,118211393020039),(650,74962256293718160435437736),(652,1080994218401956011),(657,4464621025927824416824),(662,544997684231667760),(664,968387731620216967),(671,1085497259615461425),(674,3506368),(680,616566985978863318833126883503),(681,9187573055923462791344),(686,96721703286899162711859256),(689,70372771119130),(691,130305953980587),(692,162181455118376),(695,8966135550450710536373),(697,8301976199303757439023),(699,129206576603275),(701,66526963761232),(703,73148498539319109830754438),(704,576519580202450991),(705,70373106745392),(706,576514084724932637),(718,123708951314577),(719,4722884455657577725994),(720,576487143736950822),(721,62128917250127),(722,70372771053594),(723,53330676416541),(724,8486470661088258408595),(725,1058459725174530187),(726,113811266027566),(728,8486466158039661658246),(729,7504788693721075031186426613301288),(730,224853617901608),(731,62126769537071),(732,3449191),(733,6937153602761000305435512970862614),(734,1499200),(735,3547451),(736,100615649869962),(737,1080969475833340048),(738,1080987070233444441),(739,3514649),(740,3547417),(741,576527279736946744),(742,3514653),(743,131954280636463),(744,9187564044322335940742),(745,127008090284167),(746,220455571390504),(747,1080987069696835665),(748,3187015),(749,8855220860889174908984),(750,1121528813467541680),(751,576496490189807633),(752,113810862383150),(755,846824135369716858559388114966),(757,3547439),(758,112443752355270242096283730),(759,118209782169742),(761,963886330949066886),(766,3547447),(767,9150666050926625685601),(768,1008923428546789569),(769,8670983143871089336523),(772,1013429776818823303),(773,114363102060679),(776,4888640139939974774716667598012592),(777,96768432914478),(779,3547457),(780,222656742391880),(781,132502963167313),(782,911181903773496907051444265040),(783,64685206127272410331078795),(784,1040449725315334289),(785,224306009833544),(786,9187523502031762817175),(787,1540284404713799735),(789,1121528812863496361),(792,9187573055923462529205),(793,3481935),(794,3514703),(795,9187573047676252905653),(796,3383639),(797,9187564043225508806832),(799,8855486620552029077654),(800,3514711),(802,3383643),(804,1121523865665241272),(805,8523364152535823220878),(806,3514715),(807,932341340536184971),(808,79172421034033),(809,74962293200719307437859016),(811,13577348635934797389872),(812,103916131229846),(813,8966158069548157690003),(814,1089971727017304233),(818,981902929219928199),(819,16644579457),(820,9187564043223428407462),(821,8633900484195738050732),(822,1053938531213394058),(824,75264524642109967228846253),(826,69519950035413761118060678),(827,8486326530506415587462),(829,3481963),(835,8523229028602338467990),(837,1121529364297031849),(838,8634058125027579355278),(839,1094495120471548054),(840,75264524637605818181296335),(841,9187564044875917033643),(842,3449203),(848,1441222253865271325),(850,11806461178466844139537),(852,1072111387911986405949902807054),(853,11142315362309238030383),(855,13892706350),(856,9187564045425672847533),(857,132502963200105),(859,1540340479873966102),(861,38689869442725882091987023),(862,8486515704233438339277),(874,101167352037514),(883,576519579531337754),(890,1860035030454681622),(891,1396179110161997862),(892,1441214007528054831),(893,1080959577744744497),(895,1040455772025577647),(899,9187564043226247192749),(903,12765664862997775466522),(917,963883576465236046),(927,136354475982937),(928,1040449725315334283),(943,1008923428546789520),(952,1089998118584770729),(962,113813011112078),(963,1950089428668399638),(968,79172421296209),(969,1117019166458298457),(980,3481959),(984,9150666051479267770566),(990,954876934080757899),(992,11142297321521979711530),(997,113811266068646),(998,1085496166949920910),(999,1360145914559586318),(1000,11437526296992653131814),(1002,132506722082992),(1003,118211527385238),(1004,8892366588004559020166),(1007,176475643199530),(1008,1121528814205984944),(1009,1040449725315334286),(1010,1044962122311065775),(1011,559606930624056423382736355374),(1014,3514721),(1015,2892097),(1017,3449143),(1020,3099395317540793450536),(1022,1040449725382910154),(1026,123709286916303),(1027,14698111110),(1028,1121528813870399654),(1031,118211392954503),(1035,9150593984536427307062),(1038,113811266068650),(1043,96217603424395),(1045,113811198787734),(1046,1085473625686343855),(1047,3210003715043029729306),(1059,1044962120432017583),(1060,1040432130981970062),(1063,10469515325),(1066,8855495627750747005067),(1069,1089987120582672534),(1071,132505715417264),(1075,8265006132368071934102),(1076,1080987070167130256),(1077,11806492703664302841873),(1079,8634058125027579117706),(1082,8892384587557446713513),(1083,7084382987553988771984),(1086,14429642890),(1093,3416435),(1094,1360145914492403726),(1097,12282159242),(1100,4243021383170227748886),(1105,1035947771532460059),(1107,1085473625417785500),(1109,132505379938511),(1110,1013429773328859274),(1111,13208332681418425950255),(1112,3416427),(1113,15975673097583686287386),(1114,1058466322848465038),(1119,9187564043773251289260),(1120,8486466157489234174016),(1123,977399330801049742),(1126,1085491220020134095),(1127,113809252540554),(1128,69519986919880963575038067),(1133,8486470663288824971398),(1135,8302003220902328230038),(1136,1040449725315760270),(1139,995413729243398294),(1148,1085484072322023622),(1150,136904298930380),(1152,136352328261805),(1155,1121529363693240532),(1156,123709890977992),(1158,8634112159971199967296),(1160,9187577558973267247304),(1164,113813011087535),(1166,8043645193034236928064),(1168,132506252378321),(1172,1089971726882881671),(1174,136905573990569),(1177,1121520016703504534),(1178,130307833176236),(1180,1121528813870252208),(1181,113650834045464184061886529),(1182,1085496168627806416),(1184,584378731421040985658298343599),(1185,1040449725517127830),(1188,1035925232752582790),(1190,129206509420683),(1194,8486475169637500305608),(1195,114363102478471),(1196,8892389113150192607367),(1198,8486466158589753508040),(1203,8486331036855090659496),(1205,13208413754460270772294),(1207,116010826260627),(1210,1121523315976364201),(1213,1121530463808970968),(1218,1040450275608510671),(1219,1121528814205984976),(1222,1035947225669755014),(1225,9187573055923462799573),(1231,72846488431799447537066040),(1232,9187491979034602627275),(1233,119857237680263),(1234,133603012305043),(1236,100615380738099),(1245,1842034374364004401),(1248,75264524642109967228846280),(1256,4132561606655254822952),(1257,118761684885575),(1259,8929206035155875692742),(1262,132506990485680),(1263,118207567044679),(1264,1121530463808970936),(1265,127008761258150),(1266,8080642278821190549639),(1268,101167351947411),(1274,8560329705972183711912),(1275,1089971726278901906),(1276,133056410607751),(1277,1121523315238314134),(1278,9187564032779745624237),(1279,136903762043084),(1280,1121523315976560841),(1287,8966131047950527881366),(1289,7084346957107501006992),(1291,75264561576132710451806408),(1293,1085496168560664777),(1296,544757697290793402271590924428),(1297,8486475169637231820883),(1298,8302003220902327795859),(1299,1044962122311327951),(1305,1085496168627699915),(1306,9187564043225576104141),(1307,1058460275534569670),(1308,9187564044874642219212),(1311,133606837706953),(1313,544759813907237043329574289551),(1315,1089990971155439762),(1317,9150666051479267909830),(1320,12618090910408166268950),(1321,12618090910408166268998),(1324,1085491219147604039),(1330,1121528813870399686),(1336,116008611299462),(1339,1116992769656299574),(1341,175930450911285),(1347,981904030141407378),(1348,8486322025257252274310),(1349,1053938531213361290),(1351,9187564045425740357849),(1355,114363102445743),(1360,1396179110161997846),(1365,4722659249833994698778),(1370,130304208887976),(1371,1053938531213467790),(1376,6125438744705404038538038238920710),(1378,1040432681274695830),(1382,73148498413213370851410063),(1383,1040455773166624934),(1384,69823804979453883109982342),(1386,31131758528153741401669642),(1389,1062978720112394410),(1390,72543814313632103021019278),(1394,1085463729074913426),(1402,995415378779332754),(1403,788225053686874250),(1404,8486150848334338334799),(1405,119857237205085),(1407,1116978476005138460),(1408,1117012560865607769),(1415,833266548525547670),(1416,8486335539904828006570),(1419,118209245298823),(1421,968374537145409671),(1425,62266099870727869073277062),(1426,9187568539678377894089),(1428,123159933321309),(1429,96768768532615),(1433,576949579437753854169768378502),(1437,53332488683585),(1438,1085491220020134100),(1442,1630362445917470767),(1443,1058466322915647630),(1444,16644833409),(1448,118761685573767),(1457,96768768655499),(1459,8486443636193032790150),(1462,4746653365566915461945481910894726),(1463,1121528814071316649),(1467,9187564045974489211056),(1468,13208386729564038815782),(1471,113259362132049),(1474,66499000698579723998519450),(1476,72846082648518057325568156),(1479,13208337187767973437478),(1480,1058457524674879630),(1482,73148498417721920294600872),(1485,126457662332999),(1490,133602945056915),(1498,828762948294213779),(1501,828762948898177171),(1503,8671005660219421343883),(1504,932346290217803914),(1505,100615649910926),(1509,1008911880050311307),(1511,1058442681200779430),(1512,1085473625417834557),(1516,134706416476340),(1517,7859263338288086687922),(1518,1121502422705234089),(1521,279803768429039432424491483185),(1522,136903225057464),(1524,1040432681274720431),(1525,114363102224523),(1529,1040449723772100783),(1531,136901614297260),(1532,15705260147),(1536,1053942371987087403),(1541,1085481321462112361),(1545,828762948562706598),(1546,132502896590993),(1547,15975425339125202829350),(1548,828762948831068275),(1549,1914089222441812010),(1550,932341891634380939),(1553,932345739992227975),(1555,1058466322915647623),(1562,8633864439453518479495),(1564,1013430876934668495),(1569,1360184403841900582),(1573,1639371844329496620),(1579,11142189231282564972561),(1581,96768164479022),(1582,131951059804241),(1584,1121528813870096557),(1585,932341341542989959),(1587,8043428987816060264527),(1588,824254950418817166),(1590,7600923328665922953231),(1591,8265136755452319170704),(1595,1121528813870317752),(1596,6715263396914370322479),(1606,98967926169768),(1607,108203104088588605979025455),(1611,1117021358501781547),(1614,1117005963795832910),(1617,16643792985),(1619,14362091609),(1636,15703859243),(1637,1040450275608486038),(1644,1035937327380496551),(1645,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c4ff80c50e91 0x59c2c982150162 0x20bc3a44057809e 0x164c3ab89ff01c6) (w 0x165c3be859b040e 0x8543b6812d009e 0xcd414886eb050a 0x1f84157819315b6)) (q (w 0x7ac02f85110a76 0x27a027c02700ae 0x19042cd8757074e 0x165c3be86f70bf6) (w 0x7ac3f0876d025a 0x15c02f82150a22 0x13c1278469004e 0x36c4a68008813f))) (q (q (w 0x166c2048403014a 0x275a050c05f004e 0x11a4013843b0c02 0x1d242cd87570142) (w 0x1ea425482bd013e 0x165c3be86f70bf2 0x4b4027824f0b1a 0x1f8429d84bf0eda)) (q (w 0x15c0f58511026e 0xe6402f8027042a 0x13e2348b4908d2 0xc0202bc667004d) (w 0x13c380805f83ce 0x1534338409f804e 0x2f943eb858f02ce 0x24e41cb82fb10be)))) (q (q (q (w 0x28602b84d30a06 0x28400e8b11114d 0x4240868103103a 0x27c16d81b908d2) (w 0x9c0278701001a 0x18ac1178124813f 0x15c0b382af0b26 0x13c38082db03ce)) (q (w 0x28604f8193004e 0x152c1f7832b0055 0x222c25284f109da 0x17d43d4867b0b8e) (w 0x31411c85f90bf6 0x1b6408486eb02c6 0x12fc0c0824f021a 0x125410a82070a6e))) (q (q (w 0x9c455a87e10eda 0x5d43b981e717ba 0x9c050882d02ce 0xb6c04f804f0e02) (w 0x274c2a540b180ae 0x17d43d4888b094a 0x81c29b84bf0bf2 0x1f843b68495042a)) (q (w 0x79c5ee8271156a 0x20b40b381750ee6 0x27c02787010142 0xb6c01380b10e92) (w 0x7c5b340b780ae 0x2ec09384090376 0x1d2405b8aa1046e 0x93c10a82070162))))) (q (q (q (q (w 0x2ad43f089dd0a76 0x79c04f8bdd04e2 0x1c0416d80a1105a 0x7e02b8027009e) (w 0x6245728b510ce9 0x59c006801f0efa 0x20b41388ab50fc2 0x79c04f80a117ba)) (q (w 0xb6c013804f0e02 0xc2401540b180ae 0x18e432286270782 0x11f432f86550b92) (w 0x2c43a48ca7018a 0x16643ab8b290ec6 0x1dcc1b4801f0efa 0x2ad40c081750a76))) (q (q (w 0x2f74127827102ce 0x1bac36c80a1105a 0x11a410a8109021a 0x1c0401382db03ce) (w 0x7e04f8057009e 0x64c0ca8b771059 0x15c0278701004e 0x1542015c01f013e)) (q (w 0xac0b3863b0b2e 0x9c0278701001a 0x286013830100ae 0x165c0be85170139) (w 0xe6447e848b091e 0x13c38081e703b2 0x7c04f8057004e 0x59c2a8409d8142)))) (q (q (q (w 0x165c0f3802b0aa6 0x3404e84290732 0x15c013804f0e02 0xafc179409d803e) (w 0x18c02983070052 0x38c1d1873b0db2 0x138421b810d06d2 0x14ec3ab80550186)) (q (w 0x143c2cd86eb1652 0x12fc3b68551051e 0x1a2c45f81f7024a 0x7c206800d13fe) (w 0x173430286330b7e 0x81c13e86070c9a 0x58c10a809d0efa 0x59c1578285013e))) (q (q (w 0x9c02787010056 0x1cea014c05708d2 0x226416181270f96 0x18ec062876d07ee) (w 0x181c32080290e92 0xabc142820704fa 0x1c040158167042a 0x58c02b8027009e)) (q (w 0x1df400f840d013e 0x1c0402f82db013a 0x121c00fc027009e 0xa6257877c804f) (w 0xa02015c01f01ed 0xfc4391404f803e 0x81c128803680a7 0x7745e74037829e)))))) (q (q (q (q (q (w 0x15e2a0821280ab 0x1df202fc20d0ef9 0x157c3be40638ada 0x27e2a084a0813b) (w 0x1df2050c5590ef9 0x7c15340b18a9a 0x2f600f8434816f 0x1df2060c01f0889)) (q (w 0xed43be40c38762 0x3761dc877c81b7 0xf2207ac5410789 0x7c29440f78a82) (w 0x4d600f85248247 0x11ea09bc01f0a4d 0x15ac3be4141803e 0x59e107877c82b3))) (q (q (w 0x14aa0bac01f0545 0x150424f4179803e 0x6062a0890682ff 0x120a0c9c01f03f1) (w 0x264c3be419d803e 0x75e00f8200838b 0x12b20ecc01f0775 0x7c25841eb803e)) (q (w 0x7ce4d2877c83df 0xbea0fcc54113f1 0x7c35d42018a82 0x82e2a08b24840b) (w 0x1df2106c01f14f5 0x7c000420f947e 0x8462a089f68003 0x285a109c01f09a9)))) (q (q (q (w 0x150456642158a82 0x88e00f84fa8443 0x136a112c01f0679 0x7c2b1422f8a82) (w 0x8ee00f85808463 0x1612138c01f0b05 0x7c2cf4273803e 0x9fe00f85a084ef)) (q (w 0x1692140c01f10d5 0x7c0e8428f803e 0x5362a0814c83a3 0x172a148c5411729) (w 0x150408c429f803e 0xa8e00f85de8233 0x179a152c5410549 0x7c2ff42a78a82))) (q (q (w 0xaae2a0857e8553 0x216a08ac5410229 0x283c3be42af8a82 0xafe2a083c6856b) (w 0x1dc2007c01f001d 0x15bc3be42c78a82 0xa8600f82a0859b 0x7c20c4c1890ef9)) (q (w 0x150412341f18a82 0xb6e2a0865c848f 0x1aa20a3c01f028d 0x150406c42e9803e) (w 0xbce2a08bd881b3 0x1a8217ac01f0719 0x7c23342fb803e 0xc1e1ab877c8603))))) (q (q (q (q (w 0xc2a181c01f0605 0x7c057430b803e 0xc7e00f84ea815f 0x1df2195c01f0879) (w 0x7b43be43358c62 0x6d600f81b483db 0x291a19ec01f0ab9 0x7c04043478a82)) (q (w 0xd0600f83408103 0x1df21a6c6370ef9 0x7c1d6434f8cb6 0xd5600f844286a3) (w 0x1b9a10cc01f0431 0x7c1f54357803e 0x87e10f877c86e7 0x8aa0e1c01f0385))) (q (q (w 0x7c242422b8a82 0x98600f8260871b 0x176a19cc01f0671 0x7c0514393803e) (w 0x7c1b540a38a82 0xe662a0892886d7 0x1df21cfc68f0ef9 0x2e943be43a38aa6)) (q (w 0xea600f8aaa874b 0x4a089c1130ef9 0x5b40d24013803e 0x20b200fc7510e9e) (w 0x21d20fbc1e703ee 0x328c3b1411f823e 0xec61128762875b 0x4921dac2570431)))) (q (q (q (w 0x209a0edc1e103b6 0x22cc32f41e181ce 0xee624080c1037e 0xeee58b88270011) (w 0x2384004804d1039 0xcc40a343bf80fe 0x95c103819c8783 0x125460d43c58176)) (q (w 0x12543b643c783de 0x14140f7867b09da 0x3644aa43c982c6 0x114415c80f481b3) (w 0x65427c89350a36 0x1dca024c049000e 0x14521e4c4f90792 0xffc55a852f0832))) (q (q (w 0x1bfc16381bb0422 0x1c04f813d0fca 0x13e40ca817b008a 0xf2e2f58026808b) (w 0x2f42059c0b301f9 0x16fc37b827d049e 0x6b434943eb8bfa 0xf4425b41ad9012)) (q (w 0x81c60b802687a3 0x9a1f7c7150efe 0x1c54394820707d6 0x14bc5b1812707de) (w 0x12402281ad07a2 0x159c0b18bf90a2e 0x6540bd83c9013e 0x65427c817d09f2))))))) (q (q (q (q (q (q (w 0x1dcc185873a808b 0x1d5c27c81630a0a 0x1d5a022c04502ae 0x12741a6404982ae) (w 0x75c306417b866a 0x146c1c0802e82fb 0xc2e022819509f2 0xcd637282230dc5)) (q (w 0xc2c28c833f005d 0xbe27c8195008a 0x1c020cac4c116f1 0x3409e871b003e) (w 0x1904015401f824e 0xcfe1bc8be28617 0x1c421bcc40d0325 0x1e438043c98b46))) (q (q (w 0xf46088809880f3 0x2f2185c30b14a1 0x65c14943eb8caa 0xa4e03282fe832f) (w 0x7ba17fc24f0501 0x5cc60e43ef8f52 0x19cc11a83ce87e3 0x9542ea85b50d36)) (q (w 0x6fc3f0423584a2 0x406080871a87ff 0x8da201c3690449 0x5a00ac239002a) (w 0x7a42814239874e 0x1c141e4870a8833 0x10861b4832a8793 0x16ca1fbc0bb07ed)))) (q (q (q (w 0x1cac39744358512 0x10ee20986cc886f 0xba221ec2650545 0x8b4092444180ca) (w 0x78c0ee8c7712f6 0x8b61d3862683c7 0xaa221c25902e9 0x12ac38a4337866e)) (q (w 0x270420284c8888b 0x119e427872888cb 0xe62234c1bf04e1 0x754091446d81a6) (w 0x1ef447c412386fa 0x36c15d418b8316 0x182c0f2809f061a 0xc3600d84bd116a))) (q (q (w 0x2fe223dc6fb0535 0x10041d780090b56 0x11f640280a5019e 0x354244859b1869) (w 0x29423e80f700fe 0x120e34483e088fb 0x6f448c850110dd 0x35424480210046)) (q (w 0x1fc23e80c301b6 0xfd223ec805014a 0xdfc0818489006a 0x8c40280db0186) (w 0x201406180a501aa 0xf040eb848281b7 0x29406a8ad11222 0xc74004437f813e))))) (q (q (q (q (w 0x3dc067840106ce 0x40c06d80a50b36 0x24441e083e087eb 0x3dc0118021061a) (w 0x33c0eb8689014a 0xe0c1b483f506fe 0x4442b983dd070e 0x11f4380880507b2)) (q (w 0x40c1b240db81b6 0x36c30585f30802 0x12442238af481b7 0xc3606d80d1014a) (w 0x2a1c1ec80f502ad 0x36c06880a5061a 0x2ae055872681eb 0xc36085884f06a1))) (q (q (w 0xdfe01a859b01ed 0xe24006830d0e51 0x4f4019430d870e 0x6fc02881bb07e2) (w 0x3423382708067 0x242de80330216 0xe1c081837f061a 0x33406880f50712)) (q (w 0x1d8a019c0a501b6 0xcc0688369036a 0x36e31c83ea80a3 0xcda07ac4130425) (w 0xe7405d8365057a 0x240288075010e 0x1b62028c0cd014a 0xd41924087820e)))) (q (q (q (w 0x112c07b83c30572 0x14405283ed0912 0x5f60be833c861b 0x1d740c583c50185) (w 0x100443e804d02fa 0x1c7412b830d0e92 0x5f602880330e16 0x182c1f9836901b5)) (q (w 0x2ec3a480d50e7e 0x14401980a5073a 0x116407e8afe81b7 0x2f40a082851602) (w 0x75c306865502ea 0xebc192804b0082 0x22ac1c083df07b6 0x11c004414186d2))) (q (q (w 0x2940a0804786ca 0x50606d8401019e 0x8a407e8b290449 0xc9413a804b0082) (w 0xf6c1d782b1125a 0x22ac1c083df07ba 0xff4200804706d2 0x14401980a5019e)) (q (w 0xc92023c17d0282 0x8c0f2804b8896 0x50606a848900f6 0x11e02880a5008e) (w 0x50602880a50281 0x10042c984610011 0x2640a080cf07fa 0x1440528047049e)))))) (q (q (q (q (q (w 0x3dc01a40478e52 0x11c0a0c319014a 0x11e023831d10fa 0x1ca20c5c0cf14e1) (w 0x1c7a114c0bb088a 0x8a4096835f0df2 0x18340ec87f30e2a 0x2a24380422983ae)) (q (w 0x1d406780510452 0xe6c1df42298316 0x23c5138ad105fa 0xcc0528229031a) (w 0x1341fe80cf00a2 0x11c0c5831d062a 0x23c244804a811f 0xc441e140cf80a2))) (q (q (w 0x244406d418b8572 0xf0c0d782b707ba 0x33c18c83d501ee 0x8403d80230316) (w 0x5f4023808f01aa 0x12a010c051014a 0x294244818b0282 0xcc3b1404780a2)) (q (w 0x40c20183648097 0x12c0848b290802 0x84023844b0066 0x8c20085f28043) (w 0x40c1b3402380a2 0x272010c0210046 0x512011c035093a 0xce0068b6f0d26)))) (q (q (q (w 0x11e4c280211995 0x14651a804b93fe 0x79c0fb86b10105 0x23e01a821e8107) (w 0xc0a04ec6030ff9 0x412052c4e9121a 0xf6c473406980d2 0x317405e40cf88d6)) (q (w 0x10ea06ac1d70caa 0x35419585c506fa 0x2c8a06ac1d70caa 0x3940038005020e) (w 0x18340af40db818e 0x26419c40f783ae 0xdac0e185b48133 0x51615784508283))) (q (q (w 0x6d404083710875 0x24e43af818082bf 0x62e1b8832a82fb 0x292a0c6cbbb1831) (w 0x68c33b41af85aa 0x9d612782188453 0xe92158c3cb0f9d 0x8340a042fd827a)) (q (w 0x11c1a389428283 0x3416d81fc861b 0x12cc134862485b7 0xc6601084b88623) (w 0xc9622884530761 0x117c18cc31908a1 0x20141b143378636 0x118c08d831b066e))))) (q (q (q (q (w 0xc6c18c831b0f0a 0x44401083248633 0xc641b183690972 0x100c3b143198636) (w 0x84228845306c6 0xc6418d84b90b3a 0x47c453431980ea 0xc660768318823f)) (q (w 0x1c02192c9df06a5 0x71c62b43379516 0xd5408386ea867b 0x4f433443538eae) (w 0xd7e1f78b7886ab 0xd2a1b3c3710369 0xdcc0ce802b0a86 0x119a0cec25b018a))) (q (q (w 0x1fbc05b425b81ce 0x5f205ecb7f017a 0xa20bec4d303c6 0xe621a5c0c7011e) (w 0x49200dc0350036 0xdce0dd824b02b6 0xdcc587813b0495 0x4ec00d800315ee)) (q (w 0x5b4390401b819a 0xe26206821286ff 0xeac10d82f102a5 0x183432a829b016e) (w 0x140c4ff897a85e3 0xe963438ac48737 0x8de1278127046d 0x25a1d5c8470e01)))) (q (q (q (w 0x1f4414382890292 0x1d6a04bc44307f6 0xd1c20542b18562 0x56c64643478812) (w 0x11a0adc1bb037a 0x305438041bb881a 0xefe0ac80228763 0x7a438043c18186)) (q (w 0x75c306814083d3 0xc8419285a28283 0xac31a871d0e2e 0x1024463840a8643) (w 0xef40648406864b 0x6b425a81b88787 0x186c14f41ad83ce 0x77438041b98426))) (q (q (w 0xf16102875883bb 0xa6a1e5c289099d 0x17640db43d58512 0x190452982e70472) (w 0x6de01581930426 0x8e61b481bf1271 0x1c02173c30b0b75 0xa7401b4117822e)) (q (w 0xc2e1638514806f 0x6e21edc4350535 0xf143a541b9837e 0xf7e1028c66878b) (w 0xf8639885a30ecd 0xb4a1f5c15b1589 0x15a400a42d3833e 0x6ac0ef81a8802b)))))))) (q (q (q (q (q (q (q (w 0x4f41d283ea8357 0xe9613282fa83bf 0xfae12784670431 0x64204bc207012d) (w 0x1d2204ec387013a 0x1a3442441918376 0x1de16b800900ee 0xd94093805d1119)) (q (w 0xd3c03b41bb897a 0x11c3a4407785aa 0x5e21a7c40d0822 0x1862178c36f05e2) (w 0x11a08ec11d08aa 0x205c29141af835e 0xfec38a43ed8e16 0xbc634482f087df))) (q (q (w 0x1cd464e82650a45 0xc2c38043f58e72 0x18341ea82f08617 0x1c9c20f85a287ab) (w 0xa2c198821887f7 0xaba1fec10b0db6 0x13454544018802 0x25c38a44119092)) (q (w 0x5a60b4827c812f 0x63609e818d0011 0x6f21ccc3990e01 0x1b6220fc7010d1a) (w 0x312c181436786ce 0x1a7c1e7827b09da 0xa1c14485b50d0a 0xd7a181c1d90d2a)))) (q (q (q (w 0x51c18181510292 0xd720a8c4950432 0xa7432b8179031e 0x5e6260825f04c6) (w 0x1c020c7c6190d05 0x5e419c41bd837a 0x17c0ad425f8b6e 0x34c09d8b1b0496)) (q (w 0x34e16b870080bf 0x18216bcc230e01 0xd761c387cd0ca6 0x4d6283832d0269) (w 0x24e463b81e310ed 0x134c1628671080a 0x12040b2811c858b 0x74c05b411d8752))) (q (q (w 0x9a4238416584aa 0xa6065802883a7 0xb7616e8c690249 0x101a017c02f0a75) (w 0x140c1cd89ff05e6 0xd7e20084bc85e7 0x4621cdc42b0991 0x1094325411984de)) (q (w 0x6b421343a9808e 0x8920d6c00d013e 0x2bc0c843cf88a6 0x2be01587ed0326) (w 0xa82009c013115d 0x2160b686ab010a 0x19920c8c73f0b45 0xe742f64115822a))))) (q (q (q (q (w 0x2d1206bc57901ae 0x11dc3bc40138026 0xa8601587ed15f6 0x8921e4ca770791) (w 0x1e4a200cafb18ba 0xea2202c40d008e 0x166c20043a98416 0x10ae3b18109021a)) (q (w 0xc641e182f70011 0x103423c86d8888b 0x1de401587ed088a 0x111e62e81b4888b) (w 0x4240868401088a 0xadc0c044458ec6 0x1a6c2b080d688a7 0x107424a82b30a8e))) (q (q (w 0x1a54375845b0eda 0x6d420683d303b2 0x35e11282131946 0x73c12e82530b69) (w 0x12fc02781350db2 0x8f4127814b0b2a 0x3b426580bb1542 0xf0c06b85d30012)) (q (w 0x1cec3bc82071946 0x84c20681b50802 0x4342eb8109044a 0x17f401586350ee6) (w 0x11140eb8689004e 0x12206bc7630856 0x1de4375879104e6 0x1d8c06b810d0212)))) (q (q (q (w 0x3042cd8b288093 0x328c06bc02b0fda 0x21f401640ed8212 0xda42bb8757033e) (w 0x19342cd8afb044a 0x35c653840d0056 0x1fc1b640d78212 0x52e1168756826b)) (q (w 0xf7405d813f0b25 0x10344aa80d90812 0x43401380810bfa 0xe6c2cd811505c2) (w 0x36606b804901da 0x1d24040815f086d 0xd408680d701b2 0x13cc201898681af))) (q (q (w 0x8bc2cd89f515f6 0xd407684d30106 0x124006810901ae 0x35e0f3881c8107) (w 0x340f3807f07cd 0x10bc0dc86d681b3 0x84c0b680850f82 0x1392076c0270bd6)) (q (w 0x1fc0b0811f0f9a 0x328c076407f83ce 0x1fe03f87010eda 0x940da84250811) (w 0xcc1b488ab1656 0x79c09a80d701b2 0x6fc35940338212 0x5b43558c8f078e)))))) (q (q (q (q (q (w 0x1fc01987010eda 0x42408680490ee6 0x7642dc80270bd6 0x1fc3b940d78106) (w 0x20c084810d0092 0x1b64042876c80ff 0xcc57d8701044a 0x17ac06b807f02ae)) (q (w 0x4340248773004e 0x202019c0830212 0x288c2a5407f9946 0x1b8c10b84950736) (w 0x2dfc1124085881a 0xbd413e80f301af 0x3b610380270b7e 0x79c006811f0039))) (q (q (w 0x3ce0b1816d0e02 0x20410380ed0109 0x35a040c1d90d2a 0x2040ab808595f6) (w 0x434084807f01e6 0x20c3b980490066 0x206202873e8067 0x109c404823703ed)) (q (w 0x35e006809f040e 0x27c568819d0e91 0xda40ab82d901b2 0x64c1098b290efe) (w 0xcc251800d0102 0x36608480490106 0x2bec092826d0449 0x6b42698157060e)))) (q (q (q (w 0xcc02484d701b2 0x55a06cc1090106 0x9c2fe808501ae 0xcc02480d900fe) (w 0x1d8c084810d0106 0x1260bb87008067 0x7d2041c13b0e01 0x4f438040858346)) (q (w 0x1ce039870081af 0x1c02036c06d0e01 0x6c438040d98366 0x3ce0d1861c81db) (w 0x50a084c1730e01 0x187c380410d8346 0x47e0d18876822b 0x131a09ac9190e01))) (q (q (w 0x68c468413b8346 0x4fe4078700827b 0x1c020a1c1a30441 0x1c4380416195ee) (w 0x5ce5b1870080e3 0x1c020bbc82b0e01 0x68c2e8419d9782 0x6b654b8700833f)) (q (w 0x1c020d8c8490e01 0x2ccc38041b3887e 0x73e5f987008373 0x259a0f3cc130e01) (w 0x318c38041f58346 0x85e0d1829083ef 0xaaa110c9410e01 0x2154380422d8346))))) (q (q (q (q (w 0x8de5c88700845f 0x1c0211ec8270e01 0x4c438042538872 0x9b60d189488263) (w 0x1c02148c1a3084d 0x68c50942ab90ce 0x4a609487008567 0x16a217ac1a319b1)) (q (w 0xbe438043078346 0x7600e870085f3 0x1c021b6c64f0e01 0x2fa438043c38cd6) (w 0xf9e237870087bb 0x1c021a8c1a306a1 0x68c1c942cb8596 0x93612687008727))) (q (q (w 0x1c02200c66d0e01 0x15438041138226 0xeee1dd870080ab 0x11ea1dcc3b90e01) (w 0x78c38044038346 0x76e0ed870083c7 0x1c02202c4190e01 0x78438043f187e2)) (q (w 0x106655b870083c3 0x1c0206dc1a301b5 0xb6c38041a385fa 0x5f60be870085b7) (w 0x1c0217ec3550e01 0x56c380435586e6 0x6e00d870082b7 0x1c0216ec2dd0e01)))) (q (q (q (w 0x104438041198232 0x77e0ef870086e7 0x1c020c6c18d0e01 0x11b4380407780ee) (w 0x17e02f87008823 0x1c52212c075177d 0x36088800d0066 0x51c09381bf18b5)) (q (w 0xce01385fd0dee 0x1782088c6af04ae 0x34394442782c6 0x2ca420683b88857) (w 0x3940758189109e 0x4fc0bb800901be 0x15ea09fc6af10fa 0x8cc04b8371075a))) (q (q (w 0x9c2fe81d70c1a 0x21e0438466812f 0x62610c810b08cd 0xcc0ea806d0db1) (w 0x183437c4033828e 0x34394877903ae 0x32415c8a2486e3 0xbdc1058009042a)) (q (w 0x119c1da40c98852 0xca105c00d0216 0xdc4215877904ae 0x4b412b86f68067) (w 0x44401385fd0eda 0x14ea10ac0350856 0x143c1c083130442 0x95c06287868443))))))) (q (q (q (q (q (q (w 0x3163b1814b0c86 0x81c006814b8e52 0x182c4d1828c8573 0xa2409585b485ef) (w 0x95c1da820d0dee 0x17f40eb860d06d6 0x1d8c3b68757004e 0x342cd873b0e52)) (q (w 0x10ac1058035042a 0x85615186d88257 0xa2414381490029 0x17f410c81470dee) (w 0xf6a00ac207004e 0x96412a8251006e 0x18342df8695002a 0x81c0eb802703b2))) (q (q (w 0x10ac09584e90946 0x110c35280868293 0x340eb860d0292 0x21e01a842b0efe) (w 0x5da09bc1c9026d 0xae43a4436b81d6 0x166c04386af0752 0xf543bc42b98256)) (q (w 0x542df80370ec6 0x1ca40eb80270e76 0x4ac25184e9001a 0xde15c80870af2) (w 0x16dc0b282510869 0xdc610387790672 0x76430686950e52 0x15e425184e903ae)))) (q (q (q (w 0xdc043812b001a 0x101c098887c806f 0x4c60f181f102fa 0x101412b81bf0179) (w 0x4c420689ff0a06 0x3143a440bd8ec6 0xae43948207017a 0x4ac043859b006e)) (q (w 0x81c0a540bd801a 0x166c00680510e92 0xde0958087006e 0x1d5c27e81c10281) (w 0x3439487630e76 0xde01b80bd0b36 0xdc205ec2570029 0x75c0ec860d0d2a))) (q (q (w 0x128c274842b017a 0x316043812b0af2 0xe5412782150291 0x2a3c63b80910922) (w 0x314043803709a6 0xde01a842b0256 0x21e006820b0e51 0x4b4355829d0ded)) (q (w 0x3163b682070476 0x128c00680bd0e51 0xb540f2804a817b 0xcb41eb84c48097) (w 0x83420e87f88257 0x13f41e98457039a 0x1d5c1b482250426 0x8cc09f8157007a))))) (q (q (q (q (w 0x10ac3bc81650066 0xcfa01ec1d70c1a 0x834313832b079a 0x1d2427e8ca71676) (w 0x1954306842b007a 0x1de4015864103ae 0x41c32884fc807b 0x10ac01981570542)) (q (w 0x1d8c01e873b0ef2 0x10ac0e484fc8067 0x82c3b187790066 0x10640bb40338856) (w 0x42c374403d8d5e 0x84c11c81468263 0xc0c0b48234827f 0x16e401385bf092a))) (q (q (w 0x1a5410381eb1162 0x4a0a0c25503b2 0x1c7c486816d025a 0x7ac45885b90e42) (w 0x44439d401383b2 0x1ca43b1877f012e 0x25e00680330a3e 0x1dcc04b80c50e51)) (q (w 0x9c2fe85eb001a 0x5043b64097806e 0x22c40a880148223 0x10ac3b9811103d6) (w 0x15e401b80330a3e 0x3143b94015812e 0x17ac2fe80150026 0x82c01b800d004e)))) (q (q (q (w 0x7744fe40138856 0x45c017801c802b 0xbe0098156803b 0xa7c2bd812b0325) (w 0xa241438ca301c2 0x1db43bf82590886 0x1a8c30682330ec6 0x1b6204bc42b03ae)) (q (w 0x97408385b503a2 0xda4112821308ae 0x119c14381bf003a 0x340ba81470512) (w 0x10ac0eb860d0466 0x25c0ab87570ec6 0x10ac12b80330026 0x4041c64013810e))) (q (q (w 0x1b640178352803b 0x33243b686ab038e 0xdc01385eb0ee6 0xa7a009c42b0026) (w 0xa1c651857b05de 0x96422183ef0512 0x147c11987630efe 0x75c30680130946)) (q (w 0x10ac105842b0066 0x25e05e8012805f 0x6fc09f83a3194d 0x4c01981470ec6) (w 0x2f604b842b005e 0x18c15d82cb0a05 0x31dc4f08a1b02b2 0xbc01b80bd049e)))))) (q (q (q (q (q (w 0x18e04b80130066 0xa040df81ed0db1 0x1834148809f028e 0x27445a2409783ae) (w 0x6fc13887730512 0x56415d83270a06 0x95463b89e11436 0x22c404b824f04a2)) (q (w 0x10ac28f800d03d6 0x18c148809f0926 0xbc11980130066 0x2e12009c087006e) (w 0x1c52017c8ab076e 0x170c1aa40338026 0x2404182d702c2 0x1abc006810701ca))) (q (q (w 0xaa43b1403782ee 0xc6c20f40638066 0x7da043c337026a 0x1404182d7049a) (w 0x78401b40838006 0x25e1f381de806f 0x18c05ec6af0066 0x1c4c19883ec818b)) (q (w 0xc2c0a687030e22 0x3400980c5013e 0x1f7c14d40c580c6 0xf7407e81ff050a) (w 0x170c434815b0172 0x6fc049811b15ba 0x316c0b1803f17d6 0x6c419b841906e6)))) (q (q (q (w 0xcc06b80670346 0x31401fc0350d5e 0x46a031c00d00c6 0x8bc0ce826905ba) (w 0x1abc01983e7006e 0xa9205cc063001a 0xf41928127057a 0x316357800d01a2)) (q (w 0x119c1388427051d 0x17bc062803701be 0x316357800d01a2 0xc64449836b0011) (w 0x5dc05d84d081c3 0x1d243b181b30086 0x2e40158641018a 0xcc031806b01c2))) (q (q (w 0x3161f883c28173 0x2401b836d0235 0x3404780d10bde 0x288201bc06b0d5e) (w 0x8c08d815908d6 0x76c0de8021048a 0x10418a8177032e 0x1c02180c5009a)) (q (w 0xd3401b85b10366 0x1ac0708035093a 0x3405c86af0066 0x9a40c6400780c6) (w 0x6c462d8049191a 0xb6a011c0d70232 0xcdc0848beb0126 0x35c0d8802318b6))))) (q (q (q (q (w 0x1c357803300d6 0x34003803f00c6 0x1bac1d2877e800f 0x42c01386170856) (w 0x9c42154037800e 0x3242d88237037e 0x3401b822f08ce 0x1abc085801b01c2)) (q (w 0xde01a8033000e 0xfe06583bd1265 0xfa411f82430159 0x80427189110c92) (w 0x112c22484911872 0x16c435e89a1089e 0xc6419b8009007e 0x46401b80d317f2))) (q (q (w 0x9943bf403f800e 0x10623387290432 0x34357810b007e 0x21ba01fc033000e) (w 0xad40ae406396da 0x24e04780d10012 0x16b40df82710e51 0x24c2d881b3009a)) (q (w 0x1abc08580e108ce 0x3401980d3007e 0x1c0a01bc037000e 0xfe009800d07fa) (w 0xcc01b86af012d 0x3bc05083dc8127 0x1c416d81fd19b6 0xcdc62d83730212)))) (q (q (q (w 0x35c04986af037a 0xdc003800d0066 0xf4417d86da800f 0xaea01bc70b0216) (w 0xe61cd89ff0072 0xe6c4ff85090575 0x16541f182ba80e3 0x13dc0dc83850b22)) (q (w 0x9a401c85b10a02 0xe6110806b0252 0x1abc2f7836d1795 0x25e00787628127) (w 0xcc1f380830066 0xc4c46f80fa8107 0xe1c00d8061035a 0xf9c0bb859b0106))) (q (q (w 0x6e3578033000e 0x6c06980e117f1 0xe45fc401b8066 0x6c035811901c2) (w 0x6e01980070d5e 0x94c09281dd0189 0x87c0044039800e 0x3741df406180c6)) (q (w 0x5408b812480c7 0x5ec0b380631156 0xaea031c03502ae 0xc541078021059a) (w 0x24c02185b102ee 0xd7407080610072 0x3401a80d3093a 0xe2010c6af000e))))))))) (q (q (q (q (q (q (q (q (w 0xd40ab800902f6 0x6c010806b00c6 0x2f400dc033000e 0x5cc29981148043) (w 0xe435783368073 0x27c05a8acf13c6 0x6c06b80070042 0x1bd430640218066)) (q (w 0x6fc15e873f016e 0x21c19b82eb0176 0x1abc0de803d18b6 0xd40ab80770e92) (w 0x44c12780d700ce 0xcc003801b0042 0x56c1ad819a8073 0x134c17e8bf70756))) (q (q (w 0x35c01081130072 0x1e00380330036 0xce40eb868902f1 0x1c44389870d01ee) (w 0x1c00680130e06 0x41c4d1401b89d2 0x1c72010c0cd00d2 0x1d6201cc00d0552)) (q (w 0x75c344875d04be 0x1c27480390552 0xaa43b0403d8036 0x4f201ec01b007a) (w 0x3442f78229014e 0x1862de801a8087 0x18e3bc82650671 0x37c5e14067800e)))) (q (q (q (w 0x19c3aa80090e1e 0x1d2421285b1060a 0xac326859b0086 0x1824003801b00c2) (w 0x6e01e859b0036 0x240b5809515a9 0x86c0c282650ed6 0xe4c1a881a9034e)) (q (w 0x1ec03780750116 0x17ac030801b00ba 0x6e003800d004e 0xf606381670451) (w 0x1c4200dc01b0069 0x3400987030132 0xda416f4061800e 0x14b44b5816d04ee))) (q (q (w 0x1d64266875b0392 0x3438e875d0ec2 0x1c0ec85b90036 0xd841b480f280cf) (w 0x14c18282bd0b3a 0x1c9c486816d04ee 0x3439187210e3e 0x16e40eb86890036)) (q (w 0x1d92029c00703b2 0x75c344876f04be 0xe4c1a2848c80d3 0x34085810f0116) (w 0x184154806700a6 0xd140984077800e 0x14c03b87770392 0x184154800700ce))))) (q (q (q (q (w 0x19e006837e80a7 0x325c03387cf00d1 0x174037808b034e 0x17ac00d800d00a6) (w 0xd5a029c007004e 0x1a611480df03fe 0x41203bc0d10bde 0xc24277406980d2)) (q (w 0x105c38d82c10a0e 0x2416480310632 0x1a405d80c70156 0x1c8439180770e92) (w 0x6c03387270e3e 0x7ac458802b0c82 0x20e0308007001a 0x21e02e806f0265))) (q (q (w 0xa340ab88ad0071 0x20c0018005019a 0x1c8401385eb010e 0x18400d8007001a) (w 0x1dfc003806300a6 0x9cc0c180c08007 0x169c17d845901c6 0xac3f685cd0516)) (q (w 0xfe2002c1d70c1a 0x1c4c53b857b06d2 0x1c0c001803703ae 0x4c0eb860d001a) (w 0x2e2201bc0970037 0x10c171898d056e 0xe1c01a83650216 0xc003859b006e)))) (q (q (q (w 0x71c17440378036 0x14e007801a8073 0x240e380c705d1 0x99410c40618d9a) (w 0x34085806388ce 0x1bc03a805300c2 0x10ac013803700ba 0xde3bf80070036)) (q (w 0xc029c35d0ec5 0x18600d8037001e 0x1afa02cc0590561 0x183413283a50546) (w 0x71c0d3408383ae 0x20a049cc970dae 0x1bc02c80930216 0x17ac007806100ba))) (q (q (w 0xdc215801b004e 0x25644d1400f800e 0x1fb421040378216 0x10f436c40618056) (w 0x309c17b81070efe 0x6c00785bd000e 0x20c03087628107 0xa3401b85130e92)) (q (w 0xc007801b019a 0x255c1688652806f 0x14c401b874900c2 0x3c00d800300f6) (w 0xc03d803700a6 0xcbc0c34003801e 0x151c2be8137009e 0x9ec3318685092e)))))) (q (q (q (q (q (w 0x17ac34a80110b6a 0xa1c14482630d12 0xce40eb802703b2 0xf2a007c1c90b6e) (w 0x16dc19c85eb050e 0x1262008c1c9004e 0xb543fe81bb060a 0x2d1c48e401b82da)) (q (w 0x84c037810706d2 0xac1a787ed0112 0xc006871d015e 0x3e0078778806f) (w 0x128c003801309d2 0x16ca01bc0370006 0xa2434a827b0386 0x16dc0ec8011050e))) (q (q (w 0x3401b87270eee 0x13a425180070026 0x2ca01bc003006a 0x240413c805b0cb2) (w 0x4e451b80cf0236 0xabc4b780a91156 0xf643a08621061a 0xb5402380d11286)) (q (w 0x11e2cd8003001a 0x18342ec8639002d 0x98405b837b06ee 0x41c36c81c704ca) (w 0x41d384551652 0x128c00383490eae 0x11c3a4859b09d2 0xcc2158003069e)))) (q (q (q (w 0xd43bf8763006e 0x17403781ca8003 0x49c4038bc30bd6 0x1c2738009004e) (w 0xc04f82c703f2 0x5bc17440178632 0x3ac5e1805d00de 0x9c0048037818e)) (q (w 0xc0fc80070856 0x7a023c3190066 0x9c3a485eb036e 0x128c1a481af09ce) (w 0xcc000809f058e 0x14e001834f008e 0x17ac45883690035 0x9c0f582130e92))) (q (q (w 0x34390871b036e 0xd3c25180070692 0x16c49d805280b7 0x40138617008e) (w 0x75c351821306d2 0x1d22029c003069e 0x24c0db805d0bde 0x17ac10e81070102)) (q (w 0x1d5400280270dd2 0x3402380530e4e 0x425180070692 0x11e019800303f2) (w 0xa7c36681bf1815 0x20413282a3028e 0x1c740b680110eba 0x3402387610eb6))))) (q (q (q (q (w 0x425180070026 0x14e0ab80478006 0x1ada02dc16d0021 0x1d40ae83650176) (w 0x41c127821480c3 0x1d24030800903e6 0x2ca41b482d90036 0x84c32085eb1162)) (q (w 0xac01381eb015e 0x341a787290ee6 0xcc0018001000e 0x1d8c3bf8053008e) (w 0x1d0446787e28003 0x200dc0d1043e 0x3c215403f807e 0x13a425180070026))) (q (q (w 0x2964529400f8006 0x267c31c84f70eae 0x1ca4132841708ea 0x166c1c3809d0e92) (w 0xc000800d001e 0x43c045400f806a 0x1c006806704fe 0x27c16384e7024e)) (q (w 0xe0c1b240478006 0x105c52940538f62 0x6ac02e8053057a 0x19042f5801f008e) (w 0xac0138749024e 0x1c00b81af09ce 0x3c04f82c70002 0xa6200bc03f0006)))) (q (q (q (w 0xab4466840d03ae 0x10ac00183870a3e 0x3c5fc8001002e 0x1de402d8772802f) (w 0x128c00380130856 0x1c8200fc003001e 0x75c23a401d803a 0x55c0858467003a)) (q (w 0x6c3a4801f070e 0x3401f800f002e 0x1dfc0008003000e 0xe04f82908003) (w 0xf040618241080d 0x28e44ff81590b26 0x5e5198362801f 0xe1c34884c905d9))) (q (q (w 0xc141c2895c8037 0x761e382770a0a 0x142c22a84c3031d 0xdf40918391009e) (w 0xa2423381070db2 0x1d5c3b6826b0666 0x1fb400687790b9e 0x75c344860d0056)) (q (w 0x13a43b1842b000e 0x104c26c401f8b36 0x2ec06380090632 0x21c03b80690e92) (w 0x1ac00687210e3a 0x9c2f5802b0c82 0xb0201fc001000e 0xdd43ab8ca7025e))))))) (q (q (q (q (q (q (w 0x17ac32081a50022 0xac3f6832b004e 0x2401883190ef2 0x1a43a480bb018e) (w 0x1dcc043816d00ee 0x9c3b1803f0bd6 0x1ac0038013001a 0xc6000801f0066)) (q (w 0x1d40838077088d 0x119c03580090ee6 0x421587790b6e 0x7c01980070ec6) (w 0xce412781f3001a 0xcc003842b0ef2 0x103c0a9401f8062 0x84c027821b0512))) (q (q (w 0x1de40e483390b6e 0x1d447083690e92 0x10ac004831d0aee 0x1d8c03584a30af2) (w 0x7c0008033000e 0x1744f48bc28063 0xfe19c82e9049e 0x1de4013842b0392)) (q (w 0xcc0038031018e 0x1c4460080108063 0x128c009800d0e06 0x460038031003e) (w 0x16dc233810701a9 0x2403a804b0e92 0x4215801f00d6 0x4400680070ec6)))) (q (q (q (w 0xfc013401f8ef2 0x1c21581c9018e 0x46008801f0ef2 0xe3c29d82b315b5) (w 0x1c4189850f0702 0x344021813d00de 0x1ac003800d00a2 0xe200fc001006a)) (q (w 0x41c5e186d900ba 0x1411486eb014e 0x1d5c00480c700fa 0x166c00f842500d6) (w 0x1c00080110066 0x329c0db40318856 0xc425183490eae 0xd400f87490b36))) (q (q (w 0xc63b180110066 0x1bc03881fb1485 0x10c4038009045a 0x1ac003800d01a2) (w 0x114201fc3190002 0x4ec1828369079e 0x201c00480a5003a 0x3439080670e3e)) (q (w 0xfc003831900d6 0xcc018800117f2 0x1ac004401d8022 0xc40008bf90632) (w 0x9c00e80370066 0xc40198bf9000e 0x12d40cd8084803b 0x8ac5e1802f00de))))) (q (q (q (q (w 0x299450088070012 0x2fe418c801d12ea 0x1ac003800d013e 0xc400080110066) (w 0x3c1c0815c803b 0x1ac068808f0012 0x242108432801f 0x74107800f0e92)) (q (w 0x1fb4008803300d6 0xf401880010056 0x4019806b000e 0x185c17f402f803a) (w 0x1b640ac865f13c2 0x5c1c588ab0842 0x1c215800900ea 0xcc00e803100d6))) (q (q (w 0xbc028874909a6 0x1ca200bc0010022 0x185c072846702ea 0x7141f2865f015a) (w 0x66c455842101ba 0x59c127826f024a 0x1d2400b80c703e6 0x55c0bd802f00a2)) (q (w 0xcc008800d003a 0x463b180310002 0x42c233810f0805 0x1c00681d70c1a) (w 0x31e200bc0110856 0x1b6c1458271021e 0x1c009800d0e06 0x1b5200ec0110216)))) (q (q (q (w 0x23f418b810d04ea 0x15dc00f8467094e 0x42c1c38007001a 0x400e842b00d6) (w 0x6c5fc8011002e 0x6e00880170002 0x2334136858d0da9 0x10cc14b86111466)) (q (w 0x55c107800f12ba 0x6c00e806b006a 0x440038017070e 0x43c042400f8002) (w 0x3404f800312ea 0x24e400c8707000e 0x40078011070e 0x2c44044003802e))) (q (q (w 0x47c04289e102aa 0x1c1c49c8003021e 0x440078017070e 0x60008007001a) (w 0xe00080130791 0x103415e841507e9 0x174203840b0ef2 0x34406b81df055e)) (q (w 0xfd2003c0010552 0x1c0c8842b0002 0xe3bc842b0006 0x1034204845305c1) (w 0x18fc06880010426 0x34420880030232 0x105439d40078066 0x101c205840d057a)))))) (q (q (q (q (q (w 0x35c01182af00ba 0x10440018001000e 0x1cea003c03301a2 0x4003800f86de) (w 0x3e000800e800f 0x1c008c74901ea 0x41c19486c6800f 0x7544dd83350c46)) (q (w 0x51c17282030516 0xaf417083410432 0x16542048561049e 0x18d420683d30b1e) (w 0xe740158213044a 0x5e068800111b6 0x34413388070775 0x1b42eb80168033))) (q (q (w 0x6415f80a90bde 0x236c31f82af024e 0x1c00181190856 0xcc06884110002) (w 0xd7c2c68406802f 0x5c06b81cf016a 0x27c001803301a2 0x1cac1094003800e)) (q (w 0x1e001800f0002 0x1c00bc36f0655 0xc3a481d70caa 0x35c00c82be8007) (w 0x420880d10422 0x1cc0248612800f 0x660df824f01f2 0xe3b180030ef1)))) (q (q (q (w 0x400683fb0e2d 0xf840ca81788037 0xbd4204840d0412 0x1a240ec85b90b6e) (w 0x93c125812703ae 0xc3a00ec0d10672 0x15c090801d04b6 0xba402e85ef13d2)) (q (w 0x16dc013824f02e2 0x344000800d0672 0xc00d81c90066 0x101c226891c8037) (w 0x31b420685ef020e 0xc842d1847700ba 0x1fb401980d10e2e 0x4001800d0a8a))) (q (q (w 0xd1c0748466803b 0x484068800d05ea 0xbc40738422803f 0x61400f84a3061e) (w 0x49c05381a500ae 0x17412582490bde 0xce42db82e9049e 0x9c2f5801d0392)) (q (w 0x4001800d03ae 0x6c2bc803301a2 0x11dc1ce83428007 0x103432287ed080e) (w 0x9ac240860d0c2a 0x40068b2908ce 0x439d401b8392 0x15143f68017003b))))) (q (q (q (q (w 0x1de400680030e92 0x1e402f40038ec6 0x77c0398400802f 0x7e01a80d70346) (w 0x3441cf800f0711 0x22011c0030066 0x2ca40f08017802e 0x344011800f044a)) (q (w 0x7c00180330696 0x44001803301a2 0x9c220873a801f 0x34400d81070db2) (w 0xc01981570002 0x44007842b0392 0x1a001c7630ef2 0x92a007c00104ce))) (q (q (w 0xe62008c00d07d6 0x194414d401b819a 0x9c30b800d08ce 0x8e0858002803f) (w 0x1ca4087801f0ef1 0xe001800d0046 0xd1c15f80250421 0x7e00080d1060e)) (q (w 0x2cf41ac84dd0121 0xc00083af1242 0x1f5432440238852 0x27c02a8124804b) (w 0x2d417e80d70232 0xc26980130e2a 0x1b4423986e4805f 0x1b1c23986de8063)))) (q (q (q (w 0xbec4d4827c806f 0xdc19e86bf0516 0x75c306803102da 0x401385bf0bd6) (w 0xf61ef8af8806f 0xfe00681070081 0x1d8c01f800100fd 0x50c4f28210807f)) (q (w 0x18a020c0d1027a 0xfc085842b001a 0x62c362403f8efe 0x400687170e3a) (w 0x1d8c5bf832a8087 0x1d240eb86550002 0x42c019802f001e 0x1f52007c107007e))) (q (q (w 0x1f5c1cb84090b1a 0x170407680150fb2 0x25bc1d982af024a 0x78446d81d301ca) (w 0xbc00080d1000e 0x42c019801b0232 0x11e083803f0006 0x104c195803d0e75)) (q (w 0x1d2408380010ec6 0xbc00781d70caa 0x3e023803f0216 0xf6015864105cd) (w 0x31843af8c6f1441 0x12cc01d81250336 0x134c4fd8139020a 0x2409e821101ce)))))))) (q (q (q (q (q (q (w 0x36c001810701a2 0xe8422e403b8002 0xa9c1f9837b065a 0x10dc36381930426) (w 0x1d24000802b0c82 0x62c21d831e808f 0x19540788107008e 0x162024c74903ae)) (q (w 0x10ec3a580650b36 0x1d641808199020e 0x1904024871d0e5e 0x3409e802b0176) (w 0xec3a4800101b6 0x1d7c21881808093 0x27c27989870402 0x1242698107058a))) (q (q (w 0xc085800d0076 0x3c0008033007e 0x115c560811c8077 0x8340e3837b017e) (w 0x1cb40c982130386 0x183421b86c7008e 0x195402180270bd6 0x11e000874903ae)) (q (w 0x1b3c21d82050d95 0x12403280388093 0xe4023872e8073 0x9c3a486550086) (w 0x37c074801f03ae 0x91c0a18127020a 0x2c0fc80cd020e 0x3c01980db0076)))) (q (q (q (w 0x2e00080f10216 0x1c46d80a90555 0x6c000800d01a2 0xcc00d8806801f) (w 0x7a4022853a8073 0x6d40af83690762 0x1d2423f80030002 0xcc23f800f003a)) (q (w 0x52007c7630016 0x74c28481251242 0x46400180070852 0x512003c03f0066) (w 0xda409384bf127a 0xa0c18282a5094a 0x1f9c20d88c1121a 0x147c0008013001a))) (q (q (w 0x18cc3a4817f0006 0x68200ac1ef0f52 0x242422883230676 0x3642ee8bb512de) (w 0x86400881bf049e 0x2402e801504e2 0x401c823d020a 0x1c00d81190af2)) (q (w 0xa542cd801d001e 0xfc019800308ce 0xc02004c00d0016 0x1f9c460890d059e) (w 0x147c0008013001a 0x1d240bf80030af2 0x2482008c1ef0f52 0x13429d845117b6))))) (q (q (q (q (w 0x184c1228909008a 0x9c40df81e70bba 0xbe409282690022 0x2ec44980ff0206) (w 0x166c14a84670012 0x4640018001001a 0x1c01f800b0066 0x228a004c01d001e)) (q (w 0x12fc0ff8231171e 0x79c0128249024e 0x9c410c81bf049e 0xcc00684670856) (w 0x1ea43a480030016 0x3c003803f03de 0x862003c009003a 0x119c21582710032))) (q (q (w 0xcc00380c7001a 0xbc0048bf90016 0x143964007807e 0x16000872f0dbe) (w 0x164c0fa8227042d 0xf12004c003062e 0x14004840d0326 0x1d242158219049e)) (q (w 0x166c5948467003e 0xc1c020400f801a 0x4600080070066 0x92c05d83010ed9) (w 0x2e6c1114015849e 0xcd200cc76d0ee6 0x6200dc6e30586 0x103439d8015024e)))) (q (q (q (w 0x119c10c824f0012 0x400680110e92 0x1c019800f0856 0xf2008c03f0016) (w 0x24125840d0176 0x7fc04640158002 0x6c05d828b0492 0x542068127007a)) (q (w 0x401385bf0012 0x7c3a4800507d6 0x34007842b0022 0xcc01f80070016) (w 0x3440118932800b 0x14fa007c033007e 0x129414181a70a0a 0x1c8463688c1078e))) (q (q (w 0x1c5c38f8067121a 0x9c2f58003001a 0x40f787a90c66 0x10341fb40118e92) (w 0x1b1c00482c3006e 0x8640e3824f0d9e 0x1d24008846704e2 0x34087859b001e)) (q (w 0x190400280330016 0x4003803f0056 0x46287853a801f 0x16440cf8021006d) (w 0x7fc00880a30ac2 0xf449080bb0492 0x54206842d11fa 0x8640df824f0012)))))) (q (q (q (q (w 0x1d24215846704e2 0xc006800f003e 0xfc00080070016 0xbca002c0050066) (w 0x3442f585ef1886 0x9c09388070622 0x27c4048a6508ca 0x134c00380010b36)) (q (w 0xc002803f03f2 0x24741bc802c800f 0x3438e871b0202 0xbca004c02b0c9a) (w 0x12cc004846708d2 0xc269800d01a2 0x2c0028033000e 0x13cc1ff4009807e))) (q (q (w 0x119c5fc846504e2 0xc000800d0856 0x24cc21481f0801f 0xc00780d10012) (w 0x2c0028033000e 0x1e0ab8005807e 0x1b645bf81c70525 0xca004c7570ee6)) (q (w 0xa2005c005002e 0x3440f0800b0346 0x2e01980050002 0x1cec3b1810706cd) (w 0x22005c00b0002 0x10ac0028035020e 0x1cec3b18001000e 0xb4a004c0010016)))) (q (q (w 0xd4000802b0c9a 0x1400380091652 0xbe412981248003 0x260f980f8800f) (w 0x24127800d0311 0x401a817b000e 0x1401981570856 0x26a001c003007e)) (q (w 0x53c0e085bf02da 0x86413880270062 0xd42158013021e 0x42c23380050006) (w 0xd0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h95 h97 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2399986 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1239,Z2211,Z3591⟩,⟨Z349,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2457 u16 16),Z3813⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1839 98),(R u125 Z2746 125),(R (R Z4033 u62 62) u126 126)⟩,⟨Z1076,Z2040,(R Z3093 u59 59),Z1076⟩⟩,⟨⟨(R u65 Z128 65),Z1311,(R u12 Z2243 12),Z3639⟩,⟨(R u65 Z443 65),(R Z1628 u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3854⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2872,Z4074⟩,⟨Z1126,Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1126⟩⟩,⟨⟨(R u65 Z227 65),Z1370,(R Z2300 u61 61),Z3722⟩,⟨(R u12 Z520 12),Z1754,Z2652,Z3900⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),Z2912,Z4119⟩,⟨Z1184,(R Z2111 u97 97),Z3341,Z1184⟩⟩,⟨⟨Z306,(R u12 Z1411 12),Z2357,Z3765⟩,⟨Z625,(R Z1795 u97 97),Z2693,Z3950⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),Z2965,Z4139⟩,⟨Z1214,(R u98 Z2154 98),Z3536,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1259 u17 17),(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R u80 Z384 80),(R u29 Z1502 29),(R Z2461 u16 16),Z3826⟩,⟨(R u80 (R u79 Z806 79) 80),Z1860,Z2757,Z4040⟩,⟨(R u18 Z1087 18),Z2046,Z3112,(R u18 Z1087 18)⟩⟩,⟨⟨(R u12 Z158 12),(R u82 Z1325 82),Z2255,Z3660⟩,⟨(R u65 Z450 65),(R u80 Z1644 80),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z924,(R u34 Z1910 34),(R Z2883 u55 55),(R (R Z4078 u62 62) u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2077,(R u63 Z3272 63),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R u125 Z2310 125),Z3737⟩,⟨(R u79 Z551 79),Z1766,Z2664,Z3907⟩,⟨(R u18 Z971 18),Z1958,(R (R Z2935 u59 59) u61 61),(R (R Z4123 u62 62) u126 126)⟩,⟨Z1191,(R Z2116 u97 97),Z3439,Z1191⟩⟩,⟨⟨(R u79 Z331 79),Z1424,Z2370,Z3787⟩,⟨(R u79 Z648 79),(R u34 Z1802 34),Z2700,Z3959⟩,⟨(R u29 Z1032 29),Z2011,(R (R Z2991 u50 50) u62 62),Z4155⟩,⟨Z1218,(R u98 Z2163 98),Z3542,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1282 u81 81) u93 93),Z2229,Z3616⟩,⟨(R u80 Z393 80),Z1540,(R (R Z2482 u111 111) u128 128),Z3833⟩,⟨(R u80 (R u79 Z813 79) 80),Z1880,Z2783,Z4046⟩,⟨(R u82 Z1103 82),Z2054,(R (R Z3119 u123 123) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1337,(R Z2271 u76 76),Z3683⟩,⟨(R u12 Z471 12),(R u34 Z1719 34),Z2630,Z3880⟩,⟨(R Z940 u17 17),(R u34 Z1918 34),Z2901,Z4108⟩,⟨Z1161,Z2093,Z3318,Z1161⟩⟩,⟨⟨Z247,Z1395,(R Z2324 u111 111),Z3745⟩,⟨(R u79 Z557 79),Z1779,(R Z2673 u50 50),Z3913⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R u125 Z2945 125),Z4129⟩,⟨Z1199,(R u34 Z2126 34),Z3488,Z1199⟩⟩,⟨⟨Z336,Z1433,(R Z2380 u126 126),Z3794⟩,⟨Z671,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z4022⟩,⟨(R Z1046 u17 17),Z2020,Z3007,Z4160⟩,⟨Z1227,(R Z2191 u59 59),Z3564,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1297 18),(R u12 Z2236 12),Z3620⟩,⟨(R u1 Z420 1),(R (R Z1551 u93 93) u126 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3841⟩,⟨(R u80 Z823 80),Z1892,(R Z2802 u114 114),Z4068⟩,⟨(R u82 Z1114 82),Z2060,(R u127 (R u125 Z3162 125) 127),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R Z2275 u76 76),Z3716⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1739 98),(R Z2644 u123 123),Z3884⟩,⟨Z952,(R u98 Z1937 98),(R Z2908 u119 119),Z4112⟩,⟨(R (R Z1179 u95 95) u119 119),Z2100,Z3333,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1401,Z2333,Z3761⟩,⟨(R u12 Z574 12),Z1791,Z2681,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u82 Z1000 82),Z1988,(R u125 Z2956 125),Z4135⟩,⟨Z1210,(R u98 Z2145 98),Z3495,Z1210⟩⟩,⟨⟨(R u79 Z343 79),(R Z1446 u76 76),(R u63 Z2394 63),Z3805⟩,⟨(R u80 Z699 80),(R u98 Z1828 98),(R u125 Z2735 125),Z4028⟩,⟨(R (R Z1070 u81 81) u93 93),Z2028,Z3071,(R (R Z4164 u62 62) u126 126)⟩,⟨Z1232,(R Z2196 u59 59),Z3577,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1242 29),(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨Z360,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2458 u16 16),Z3816⟩,⟨(R u80 (R u79 Z755 79) 80),Z1850,(R Z2749 u119 119),Z4035⟩,⟨(R u18 Z1077 18),Z2042,(R Z3094 u59 59),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),Z2250,Z3641⟩,⟨(R u65 Z446 65),(R (R Z1629 u16 16) u31 31),Z2594,Z3858⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2878,Z4075⟩,⟨Z1129,Z2070,(R u63 Z3269 63),Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1375,(R Z2302 u61 61),Z3724⟩,⟨(R u12 Z521 12),Z1763,Z2653,Z3901⟩,⟨(R Z966 u81 81),(R u98 Z1949 98),Z2922,Z4120⟩,⟨Z1187,(R Z2112 u97 97),Z3397,Z1187⟩⟩,⟨⟨Z307,Z1412,Z2362,Z3774⟩,⟨(R u29 Z628 29),(R Z1796 u97 97),(R Z2696 u114 114),Z3955⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),Z2968,(R (R Z4140 u62 62) u126 126)⟩,⟨Z1215,(R u98 Z2157 98),Z3538,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1264,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z386,(R u29 Z1503 29),(R u80 Z2474 80),Z3829⟩,⟨(R u80 (R u79 Z807 79) 80),Z1866,(R (R Z2778 u50 50) u62 62),Z4041⟩,⟨(R u18 Z1088 18),Z2047,Z3113,(R u18 Z1088 18)⟩⟩,⟨⟨(R u12 Z159 12),(R u82 Z1328 82),Z2257,Z3670⟩,⟨(R u65 Z452 65),(R u80 Z1646 80),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z926,(R u34 Z1911 34),(R Z2884 u55 55),Z4103⟩,⟨(R (R Z1155 u31 31) u55 55),Z2080,(R u63 Z3273 63),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3738⟩,⟨Z554,(R Z1769 u33 33),Z2665,Z3908⟩,⟨(R u18 Z972 18),Z1969,(R (R Z2938 u59 59) u61 61),Z4124⟩,⟨Z1192,Z2117,Z3452,Z1192⟩⟩,⟨⟨Z333,Z1425,(R Z2376 u126 126),Z3789⟩,⟨(R u79 Z657 79),(R u34 Z1803 34),(R (R Z2721 u55 55) u61 61),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u29 Z1037 29),Z2013,Z2994,Z4156⟩,⟨Z1223,Z2166,Z3543,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1286 u81 81) u93 93),(R u12 Z2230 12),Z3617⟩,⟨(R u80 Z399 80),(R (R Z1548 u93 93) u126 126),Z2488,Z3835⟩,⟨(R u80 Z817 80),Z1881,Z2795,Z4048⟩,⟨(R u82 Z1107 82),Z2056,(R (R Z3120 u123 123) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R Z2272 u76 76),Z3684⟩,⟨Z491,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3881⟩,⟨(R Z941 u17 17),(R u34 Z1922 34),Z2904,Z4109⟩,⟨Z1167,Z2094,Z3327,Z1167⟩⟩,⟨⟨Z249,(R u12 Z1397 12),Z2329,Z3756⟩,⟨Z558,Z1780,Z2678,Z3914⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z2946,Z4130⟩,⟨Z1200,(R u34 Z2128 34),Z3489,Z1200⟩⟩,⟨⟨(R u79 Z340 79),Z1438,(R u63 Z2385 63),Z3800⟩,⟨Z681,Z1824,(R u125 Z2731 125),Z4023⟩,⟨Z1052,Z2021,(R (R Z3013 u114 114) u126 126),(R (R Z4161 u62 62) u126 126)⟩,⟨Z1228,(R Z2193 u59 59),Z3572,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1299 18),(R u12 Z2239 12),Z3632⟩,⟨(R u1 Z423 1),Z1606,Z2525,Z3847⟩,⟨(R u80 (R Z829 u76 76) 80),Z1893,(R (R Z2804 u114 114) u126 126),Z4069⟩,⟨(R u82 Z1115 82),Z2063,(R u127 (R u125 Z3164 125) 127),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u59 59),Z2276,Z3718⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨Z960,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),(R (R Z4113 u62 62) u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2102,Z3335,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R u12 Z1404 12),Z2344,Z3762⟩,⟨(R (R u12 Z588 12) u16 16),Z1792,Z2682,Z3944⟩,⟨(R u82 Z1007 82),Z1991,(R u125 Z2957 125),Z4136⟩,⟨Z1211,(R u98 Z2148 98),Z3496,Z1211⟩⟩,⟨⟨(R u79 Z344 79),(R u29 Z1452 29),(R u63 Z2396 63),Z3806⟩,⟨(R u80 Z701 80),(R u98 Z1836 98),Z2736,Z4030⟩,⟨(R (R Z1071 u81 81) u93 93),Z2029,Z3085,Z4165⟩,⟨Z1233,Z2198,Z3578,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,(R Z2218 u111 111),Z3594⟩,⟨Z363,Z1500,(R Z2459 u16 16),Z3817⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1852,Z2753,Z4038⟩,⟨(R u18 Z1081 18),Z2043,(R Z3096 u59 59),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2252,Z3642⟩,⟨(R u65 Z447 65),(R (R Z1630 u16 16) u31 31),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1903 u97 97),(R Z2880 u55 55),Z4076⟩,⟨(R (R Z1151 u31 31) u55 55),Z2074,(R u63 Z3270 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2307,Z3733⟩,⟨(R u12 Z522 12),Z1764,Z2655,Z3903⟩,⟨(R Z967 u81 81),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z4121⟩,⟨Z1188,(R Z2114 u97 97),Z3399,Z1188⟩⟩,⟨⟨Z310,(R u12 Z1413 12),Z2364,Z3784⟩,⟨(R u79 Z645 79),Z1799,(R Z2697 u114 114),Z3956⟩,⟨(R u29 Z1025 29),(R (R Z2009 u111 111) u119 119),Z2969,Z4153⟩,⟨Z1216,(R u98 Z2158 98),Z3539,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1265,Z2223,Z3614⟩,⟨(R u80 Z387 80),Z1512,(R u80 Z2476 80),Z3830⟩,⟨(R u80 (R u79 Z811 79) 80),Z1867,(R (R Z2779 u50 50) u62 62),Z4044⟩,⟨(R u18 Z1089 18),Z2051,Z3117,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u82 Z1329 82),Z2261,Z3680⟩,⟨Z455,(R u80 Z1649 80),Z2623,Z3868⟩,⟨Z935,(R u34 Z1916 34),Z2897,Z4104⟩,⟨Z1156,Z2083,(R u63 Z3274 63),Z1156⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R u125 Z2321 125),Z3739⟩,⟨(R u79 Z555 79),Z1777,(R Z2670 u50 50),Z3909⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R u125 Z2943 125),Z4127⟩,⟨Z1197,(R u34 Z2122 34),Z3456,Z1197⟩⟩,⟨⟨(R u79 Z334 79),Z1427,(R Z2378 u126 126),Z3791⟩,⟨(R u79 Z659 79),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z4017⟩,⟨(R u29 Z1038 29),Z2016,Z2995,(R (R Z4157 u62 62) u126 126)⟩,⟨Z1224,Z2170,Z3546,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1290 18),(R u12 Z2232 12),Z3618⟩,⟨Z406,(R (R Z1549 u93 93) u126 126),Z2499,Z3837⟩,⟨(R u80 Z818 80),Z1882,(R (R Z2800 u114 114) u126 126),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u82 Z1109 82),Z2057,(R (R Z3122 u123 123) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1343,(R Z2273 u76 76),Z3686⟩,⟨(R (R Z506 u66 66) u76 76),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨Z948,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z4110⟩,⟨(R Z1176 u95 95),Z2096,Z3328,(R Z1176 u95 95)⟩⟩,⟨⟨Z261,Z1399,Z2330,Z3758⟩,⟨(R Z562 u76 76),Z1789,Z2679,Z3915⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z2948,Z4131⟩,⟨Z1202,(R u34 Z2132 34),Z3491,Z1202⟩⟩,⟨⟨(R u79 Z341 79),(R Z1441 u76 76),(R u63 Z2388 63),Z3801⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),Z2733,Z4024⟩,⟨Z1053,Z2025,(R (R Z3016 u114 114) u126 126),Z4162⟩,⟨Z1229,(R Z2194 u59 59),Z3574,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1302 18),(R u12 Z2241 12),Z3635⟩,⟨(R u65 Z440 65),Z1617,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3848⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,(R (R Z2805 u114 114) u126 126),Z4070⟩,⟨(R u82 Z1120 82),Z2064,(R (R u125 (R Z3175 u93 93) 125) u126 126),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3719⟩,⟨(R u12 Z515 12),Z1746,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z961,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z4114⟩,⟨(R (R Z1181 u95 95) u119 119),Z2103,Z3337,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u12 Z1406 12),(R Z2354 u62 62),Z3763⟩,⟨(R (R u12 Z590 12) u16 16),(R Z1793 u97 97),Z2690,Z3946⟩,⟨(R u82 Z1008 82),Z1997,Z2958,Z4137⟩,⟨Z1212,(R u98 Z2151 98),Z3498,Z1212⟩⟩,⟨⟨Z345,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u63 Z2399 63),Z3809⟩,⟨Z722,(R u98 Z1837 98),(R u125 Z2743 125),Z4031⟩,⟨(R (R Z1074 u81 81) u93 93),Z2031,Z3086,(R (R Z4166 u62 62) u126 126)⟩,⟨Z1234,Z2200,Z3579,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u29 Z1248 29),(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨(R Z378 u16 16),(R u29 Z1501 29),(R Z2460 u16 16),Z3823⟩,⟨(R u80 (R u79 Z805 79) 80),Z1854,Z2756,Z4039⟩,⟨(R u18 Z1083 18),Z2045,Z3111,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2254,Z3651⟩,⟨(R u65 Z449 65),(R (R Z1631 u16 16) u31 31),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z917,Z1905,(R Z2881 u55 55),Z4077⟩,⟨(R (R Z1153 u31 31) u55 55),Z2076,(R u63 Z3271 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R u125 Z2308 125),Z3735⟩,⟨(R u79 Z550 79),Z1765,Z2656,Z3906⟩,⟨(R Z969 u81 81),Z1955,(R (R Z2934 u59 59) u61 61),Z4122⟩,⟨Z1190,(R Z2115 u97 97),Z3437,Z1190⟩⟩,⟨⟨Z329,Z1421,Z2368,Z3786⟩,⟨(R u79 Z646 79),(R u34 Z1800 34),(R Z2699 u114 114),Z3957⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),(R (R Z2990 u50 50) u62 62),Z4154⟩,⟨Z1217,(R u98 Z2160 98),Z3540,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,Z2228,Z3615⟩,⟨(R u80 Z388 80),Z1538,(R u80 Z2479 80),Z3831⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1875 u33 33),Z2782,Z4045⟩,⟨(R u18 Z1094 18),Z2053,(R (R Z3118 u123 123) u128 128),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1332 82),Z2266,Z3682⟩,⟨(R u12 Z460 12),(R (R Z1654 u95 95) u128 128),Z2624,Z3875⟩,⟨Z936,(R u34 Z1917 34),Z2898,Z4105⟩,⟨Z1158,Z2091,Z3317,Z1158⟩⟩,⟨⟨Z244,Z1394,(R u125 Z2322 125),Z3741⟩,⟨(R u79 Z556 79),Z1778,(R Z2671 u50 50),Z3912⟩,⟨(R u18 Z981 18),(R Z1981 u55 55),(R u125 Z2944 125),Z4128⟩,⟨Z1198,(R u34 Z2125 34),Z3458,Z1198⟩⟩,⟨⟨(R u79 Z335 79),Z1429,(R Z2379 u126 126),Z3792⟩,⟨(R Z669 u93 93),(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z4019⟩,⟨Z1039,Z2019,Z3001,Z4158⟩,⟨Z1226,Z2172,Z3553,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1293 18),(R u12 Z2233 12),Z3619⟩,⟨(R u1 Z417 1),(R (R Z1550 u93 93) u126 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3839⟩,⟨(R u80 Z819 80),Z1887,(R (R Z2801 u114 114) u126 126),Z4067⟩,⟨(R u82 Z1113 82),Z2059,(R u127 (R u125 Z3161 125) 127),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R Z2274 u76 76),Z3688⟩,⟨(R (R Z507 u66 66) u76 76),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨Z950,(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z4111⟩,⟨(R (R Z1177 u95 95) u119 119),Z2097,Z3331,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z294 u66 66),(R u12 Z1400 12),Z2331,Z3760⟩,⟨(R u12 Z569 12),Z1790,Z2680,Z3916⟩,⟨(R u82 Z998 82),Z1985,(R u125 Z2955 125),(R (R Z4132 u62 62) u126 126)⟩,⟨Z1205,(R u34 Z2134 34),Z3493,Z1205⟩⟩,⟨⟨Z342,(R Z1444 u76 76),(R u63 Z2390 63),Z3803⟩,⟨(R Z695 u16 16),(R u98 Z1827 98),(R u125 Z2734 125),Z4025⟩,⟨Z1065,Z2026,(R (R Z3017 u114 114) u126 126),Z4163⟩,⟨Z1231,(R Z2195 u59 59),Z3575,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R u12 Z2242 12),Z3637⟩,⟨(R u65 Z441 65),(R (R Z1627 u16 16) u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3849⟩,⟨(R u82 Z906 82),(R Z1899 u97 97),Z2859,Z4073⟩,⟨(R u82 Z1121 82),Z2065,(R u63 Z3235 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,(R Z2299 u61 61),Z3721⟩,⟨(R u12 Z516 12),Z1752,Z2647,Z3896⟩,⟨Z963,(R u98 Z1943 98),(R Z2911 u128 128),Z4115⟩,⟨Z1182,Z2106,Z3339,Z1182⟩⟩,⟨⟨Z303,Z1407,Z2356,Z3764⟩,⟨Z618,(R Z1794 u97 97),Z2691,Z3949⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),(R Z2962 u123 123),Z4138⟩,⟨Z1213,(R u98 Z2152 98),Z3521,Z1213⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2435,Z3810⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1838 98),(R u125 Z2744 125),Z4032⟩,⟨(R (R Z1075 u81 81) u93 93),Z2039,(R Z3092 u59 59),(R (R Z4167 u62 62) u126 126)⟩,⟨Z1235,Z2205,Z3589,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
