import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 126457662455886) (lf 548871) (lf 548871)) (lf 7046897705) (lf 132505178579089) (lf 139104127525053)) (node (lf 2080497675) (lf 7852236853) (lf 51133398278171) (lf 3277117)) (node (lf 87421443301511) (lf 139100906021037) (lf 196819561537574) (lf 3482023)) (node (lf 121508719730837) (lf 99739700883462732043010058) (lf 132507057856721) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 128657491050586) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 118211795902611) (lf 3350935)) (node (lf 927828394254614662) (lf 1396146674501730326) (lf 6241869901) (lf 3211591)) (node (lf 1253401) (lf 614467) (lf 136905372803303) (lf 3375485)) (node (lf 10805829783) (lf 1053962173263995018) (lf 16309182643) (lf 136350046027806))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 7852466261) (lf 3359007)) (node (lf 3422740499) (lf 3825541145) (lf 1135028616763703500) (lf 3178841)) (node (lf 17044376608779) (lf 98530627489893313900199942) (lf 15906726091) (lf 9664225296)) (node (lf 2214830097) (lf 15906480269) (lf 139104933028021) (lf 117659958689846))) (node (node (lf 13624500363) (lf 11289920812058490978322) (lf 14430126278) (lf 3326251)) (node (lf 954862087519248530) (lf 12685107371) (lf 6241853473) (lf 3359079)) (node (lf 102815008776331) (lf 7047028807) (lf 139104127639725) (lf 117657945423896)) (node (lf 1482925) (lf 1712209) (lf 136905574121656) (lf 16107651184)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 1080978823225868432) (lf 139104060407996)) (node (lf 5301723143) (lf 12685090997) (lf 12765570287955624935450) (lf 3408193)) (node (lf 118209782161559) (lf 851282596235411612) (lf 15503777959) (lf 3424627)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 132506990543024) (lf 10603487262))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 128655344107691) (lf 120410953375891) (lf 3547567)) (node (lf 79724190736521) (lf 12282388631) (lf 6241820701) (lf 3342667)) (node (lf 84122774184073) (lf 630857) (lf 136904835915945) (lf 3359103)) (node (lf 720663361889681550) (lf 6241787981) (lf 66528306159701) (lf 13825064995))) (node (node (node (lf 2885804043) (lf 133057014022256) (lf 2885804043) (lf 2885804043)) (lf 20267221030) (lf 14295916693) (lf 3490079)) (node (lf 14161191059) (lf 101717107974297) (lf 1135028616360984732) (lf 3473755)) (node (lf 10404098780955983101962) (lf 113812943986823) (lf 1941613) (lf 126453501706256)) (node (lf 270353) (lf 44535523106831) (lf 1135041812513849524) (lf 128655075131446))) (node (node (lf 95117487743115) (lf 133602945163411) (lf 118211594469526) (lf 3506479)) (node (lf 47832447000599) (lf 846779546229620890) (lf 1585318752055656480) (lf 3539303)) (node (lf 6862900449933387776138) (lf 5973286921) (lf 132507057627309) (lf 128653061865496)) (node (lf 6912548903) (lf 7583965263) (lf 136905574121656) (lf 13825065027)))) (node (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 63228026216531) (lf 3162371)) (node (lf 113809185431691) (lf 16443220149) (lf 120410684874907) (lf 3522881)) (node (lf 118209782210711) (lf 1499295) (lf 62129454243913) (lf 3342709)) (node (lf 1302559) (lf 129206375243915) (lf 64329148424243) (lf 113260301500446))) (node (node (node (lf 9740205152083657170950) (lf 16241279077) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 1089988771796639890) (lf 3244301)) (node (lf 6493974569610265067656) (lf 3825655861) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 6789122479188201341064) (lf 1679561) (lf 136904835670185) (lf 3473791)) (node (lf 2214846493) (lf 14832738507) (lf 112434676543674628493180980) (lf 15704342563))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 132503030833297) (lf 1098999269653364884) (lf 3227941)) (node (lf 12013756563) (lf 136901614297241) (lf 778271) (lf 3318163)) (node (lf 120407194837147) (lf 118211393151111) (lf 68727060930637) (lf 136349106503696)) (node (lf 88521290514576) (lf 12322848423038629232654) (lf 66528305946681) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 1089971177462849682) (lf 5973401625) (lf 3309875)) (node (lf 30238650327047) (lf 4094009373) (lf 1917158) (lf 3391851)) (node (lf 51131384569883) (lf 15638077641) (lf 1135039063399170220) (lf 138548666662936)) (node (lf 88859811120682653817520134) (lf 7583965257) (lf 68727329235005) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 102158438002440724053245970) (lf 3260675)) (node (lf 113810124955787) (lf 31339772698647) (lf 120960977551514) (lf 3227973)) (node (lf 7896026205551489900690) (lf 175925887434784) (lf 66528037642281) (lf 3449251)) (node (lf 10551960966121102983190) (lf 129207314768011) (lf 203417369329714) (lf 126454441230366))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 5973385299) (lf 3522833)) (node (lf 7674638256168252850312) (lf 8120639543) (lf 121510733389981) (lf 3342675)) (node (lf 828750302635278472) (lf 1630279) (lf 1925227) (lf 85771570872336)) (node (lf 2214846481) (lf 15906513101) (lf 136905641320629) (lf 16912449571))) (node (node (lf 11476787339) (lf 131953275011216) (lf 12617996333166656897046) (lf 3162407)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 6376054863) (lf 3473761)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 139104396091627) (lf 10200834072)) (node (lf 368681) (lf 936862535504150670) (lf 1693419988130136120) (lf 14631256154))) (node (node (lf 43431850270727) (lf 4094074931) (lf 5973286937) (lf 3473719)) (node (lf 84023517546404981246148614) (lf 11658900734476825231388) (lf 893029) (lf 3285391)) (node (lf 121506572230805) (lf 1663051) (lf 202317723697256) (lf 113260167282716)) (node (lf 126455112851590) (lf 114912858316945) (lf 1711436585662906428) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128656685744206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766601) (lf 132505178546321) (lf 139104597410012)) (node (lf 43432789794827) (lf 12416622771) (lf 51133398212635) (lf 3309885)) (node (lf 118208171548823) (lf 139100906021021) (lf 1612345848116068390) (lf 3506545)) (node (lf 121508719730829) (lf 99740291179273090748661770) (lf 132507057856689) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 133605361361107) (lf 3449251)) (node (lf 1187857) (lf 1396146124410372118) (lf 8389369947) (lf 3293511)) (node (lf 48929945346057) (lf 680003) (lf 132506789404873) (lf 3391869)) (node (lf 10805829775) (lf 1679437) (lf 134156727763122) (lf 138549069316126))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 7852499029) (lf 3408159)) (node (lf 5570224147) (lf 8120639529) (lf 995415378645057692) (lf 3211609)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 15906726059) (lf 113259361976336)) (node (lf 270365) (lf 8707854109071898132620) (lf 136905641074869) (lf 119858981978166))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 14430126230) (lf 3359023)) (node (lf 1237015) (lf 12685107355) (lf 6241787937) (lf 3424615)) (node (lf 120407194820747) (lf 5973352521) (lf 130307900154029) (lf 119856968712216)) (node (lf 12081004712) (lf 5436465229) (lf 16712106168) (lf 16241868914)))) (node (node (node (node (lf 9799024774) (lf 138552290541646) (lf 9799024774) (lf 9799024774)) (lf 12416589993) (lf 1728595) (lf 1139544861982818492)) (node (lf 5301854223) (lf 12416622741) (lf 12765570287405265141786) (lf 3440961)) (node (lf 118208171532435) (lf 1135011022429913260) (lf 127558852591782) (lf 3506547)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 132506722107568) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 128654404575370) (lf 133605092909203) (lf 3383707)) (node (lf 97316511015053) (lf 12282290327) (lf 8389369933) (lf 3359055)) (node (lf 101715094462613) (lf 696393) (lf 136905372803273) (lf 3383707)) (node (lf 1318945) (lf 7315529805) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 5033287691) (lf 136355548954736) (lf 5033287691) (lf 5033287691)) (lf 20267221006) (lf 16443482325) (lf 3522847)) (node (lf 10403111059) (lf 136901614297269) (lf 778331) (lf 3490139)) (node (lf 10404368996933625331722) (lf 127008023060679) (lf 68727060930667) (lf 128652524994576)) (node (lf 88521357631633) (lf 12322848423588720623686) (lf 1135043461982617780) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 133603213598867) (lf 5973401685) (lf 3522863)) (node (lf 30238650327059) (lf 1548349) (lf 1585318752055590944) (lf 3309929)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 1135039063399415980) (lf 131951596797976)) (node (lf 56628540153895) (lf 5436465169) (lf 2072701) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 128657222615126) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 50033618214931) (lf 3187075)) (node (lf 87420906365063) (lf 9002857885867424759956) (lf 120960977617098) (lf 3547567)) (node (lf 118209782145159) (lf 12483739806) (lf 66527500755017) (lf 3252619)) (node (lf 18144022454295) (lf 129207314800843) (lf 203417436708946) (lf 117658348077086))) (node (node (node (lf 84122371432583) (lf 16643981413) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 1089990970819895442) (lf 3326221)) (node (lf 7674566190327676371080) (lf 66524279136309) (lf 139103053766869) (lf 3178833)) (node (lf 720660063086346376) (lf 1745097) (lf 1080992019110232232) (lf 3506559)) (node (lf 18144022437905) (lf 15906480331) (lf 112434676557187076642734132) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 1761367) (lf 3260709)) (node (lf 14161240211) (lf 136901614280857) (lf 6376087639) (lf 3375457)) (node (lf 102814874558611) (lf 127007486173319) (lf 68727060930605) (lf 138548129792016)) (node (lf 319523) (lf 114912858267791) (lf 66527500640313) (lf 1523779))) (node (node (lf 918828891648401546) (lf 1089973376486105234) (lf 8120901717) (lf 3359031)) (node (lf 47830836371463) (lf 8389107757) (lf 1982694) (lf 3506539)) (node (lf 121506840682651) (lf 14027399305) (lf 1974385) (lf 86871887822876)) (node (lf 100616656707719) (lf 7583965201) (lf 68726792364093) (lf 16107044931)))) (node (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 7181017131) (lf 102158438020455122562727954) (lf 3285391)) (node (lf 113810124955783) (lf 30239992635415) (lf 120410617757850) (lf 3293509)) (node (lf 7896026202252887867526) (lf 21475328032) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 10551960966121102983182) (lf 1053962173398221003) (lf 16443662547) (lf 128653464518686))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 6241820755) (lf 3211543)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 139103053766813) (lf 3359063)) (node (lf 828750302635262088) (lf 47834058006599) (lf 59930564976683) (lf 86871082516496)) (node (lf 2214846481) (lf 14027432077) (lf 139104664576213) (lf 12483739702))) (node (node (lf 13624270987) (lf 131953274978448) (lf 12617996333166656798742) (lf 3309863)) (node (lf 117108257235091) (lf 1116994424628740248) (lf 6376054815) (lf 3490145)) (node (lf 120409073885339) (lf 1646665) (lf 132507057873101) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 1693419987324829752) (lf 1523813))) (node (node (lf 2080514063) (lf 7852171315) (lf 8120901657) (lf 3506487)) (node (lf 87421443301523) (lf 103916399665309) (lf 958565) (lf 3375473)) (node (lf 121506572230797) (lf 50033081294923) (lf 1657386792527921232) (lf 117658213859356)) (node (lf 1384489) (lf 132505178595529) (lf 1711436585126035516) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 1080978823360118984) (lf 139104597409980)) (node (lf 5301723147) (lf 12685058227) (lf 12765570287955625001034) (lf 3350935)) (node (lf 100615582834823) (lf 139100905971869) (lf 196819494158374) (lf 3539313)) (node (lf 6936696433977169445004) (lf 99740291233316286277107722) (lf 132506990739664) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 120410819158163) (lf 3482023)) (node (lf 10035389081661512728588) (lf 12416639155) (lf 6241869853) (lf 3342663)) (node (lf 48932092846103) (lf 598083) (lf 132506789404841) (lf 3416479)) (node (lf 10671579287) (lf 5436448843) (lf 2007157) (lf 12214255651))) (node (node (node (lf 1812045835) (lf 136355146301546) (lf 1812045835) (lf 1812045835)) (lf 15906218125) (lf 14832804051) (lf 3440927)) (node (lf 3422773267) (lf 8120639513) (lf 1135028616763703452) (lf 3359067)) (node (lf 50029859659795) (lf 118211393167559) (lf 15772246187) (lf 117657408552976)) (node (lf 2214797329) (lf 1695823) (lf 1135043461982863540) (lf 12214640694))) (node (node (lf 9887797121271134789642) (lf 133603213615283) (lf 118211594469526) (lf 3440943)) (node (lf 30238650343447) (lf 12550824091) (lf 5973352481) (lf 3457383)) (node (lf 120409073868947) (lf 7047094345) (lf 139104396091597) (lf 10201374744)) (node (lf 1368103) (lf 5436465225) (lf 136905574121656) (lf 16644522104)))) (node (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 50033618231379) (lf 1139544861982818492)) (node (lf 81605370651179753903570950) (lf 16443187381) (lf 121510733439179) (lf 3473729)) (node (lf 118209782145171) (lf 1532087) (lf 1908841) (lf 3277173)) (node (lf 8117414155484147122316) (lf 129207314784459) (lf 1085497268139327664) (lf 12483543070))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 128655344099466) (lf 133605361344659) (lf 3211529)) (node (lf 114908697059469) (lf 828762948696850582) (lf 6241755165) (lf 3457359)) (node (lf 101715631349911) (lf 696397) (lf 136905372803241) (lf 3408255)) (node (lf 18144022470681) (lf 7315628109) (lf 68727597867061) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (lf 20267188238) (lf 14832803989) (lf 3178789)) (node (lf 12013723795) (lf 101717107875993) (lf 778327) (lf 3539291)) (node (lf 87421711769747) (lf 118210990497927) (lf 62129722712141) (lf 131951059927056)) (node (lf 88521357598865) (lf 12322848423588720623630) (lf 2039929) (lf 133053121708086))) (node (node (lf 112710479093899) (lf 837769598330101906) (lf 5973401673) (lf 3162419)) (node (lf 47830836371475) (lf 4094074909) (lf 1585318751787155488) (lf 3342697)) (node (lf 1286173) (lf 15638012103) (lf 1080994218401956012) (lf 133051108442136)) (node (lf 6912663591) (lf 7583965261) (lf 68727329366109) (lf 14630469699)))) (node (node (node (node (lf 4764852231) (lf 131955757547606) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 63227757748243) (lf 3195139)) (node (lf 113809185431687) (lf 1499191) (lf 990912328639266970) (lf 3178821)) (node (lf 6715326495144419672198) (lf 4094107681) (lf 66527500754985) (lf 3375481)) (node (lf 17044242358287) (lf 120410416439435) (lf 203417436708914) (lf 119857371365406))) (node (node (node (lf 92919001325703) (lf 16912449637) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 1089990970954113170) (lf 3211535)) (node (lf 7674638247921714299016) (lf 3825655849) (lf 121510733455517) (lf 3162451)) (node (lf 828750302635278484) (lf 1745101) (lf 1117020816129196200) (lf 3539327)) (node (lf 2214846489) (lf 13758980237) (lf 139104933028083) (lf 16241279011))) (node (node (lf 13624254603) (lf 97318323159184) (lf 48934106587159) (lf 3309861)) (node (lf 14161436819) (lf 136901614182553) (lf 6376087631) (lf 3408225)) (node (lf 120407060603027) (lf 127008023044231) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 352291) (lf 113813078204559) (lf 1693419988130267224) (lf 13825949774))) (node (node (lf 918828892453707914) (lf 1482805) (lf 5973385241) (lf 3408183)) (node (lf 47832447049751) (lf 8389107741) (lf 1982698) (lf 3244397)) (node (lf 86322065875085) (lf 15638012041) (lf 62129722695761) (lf 100066027552796)) (node (lf 127005875298439) (lf 101553901283135817486237712) (lf 1711436585663037532) (lf 16241279043)))) (node (node (node (node (lf 10134560903) (lf 14630559834) (lf 10134560903) (lf 10134560903)) (lf 7181000715) (lf 120410953392339) (lf 3293443)) (node (lf 711647915559436422) (lf 1396146674501828646) (lf 1810525) (lf 3342661)) (node (lf 7896026205551489900678) (lf 21475295264) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 10551960966121102950414) (lf 981897982156300426) (lf 16443662515) (lf 131951999451166))) (node (node (node (lf 110512261177481) (lf 136354877866086) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 7852433491) (lf 3244315)) (node (lf 1204243) (lf 66524279136281) (lf 139103053717661) (lf 3424599)) (node (lf 1269787) (lf 56630687948871) (lf 199018853261386) (lf 100065222246416)) (node (lf 270367) (lf 15906611405) (lf 139104664576181) (lf 12214362166))) (node (node (lf 11476885643) (lf 1466419) (lf 12617996332616565440534) (lf 3162411)) (node (lf 99516339658901) (lf 1116994424628641944) (lf 6375989279) (lf 3514795)) (node (lf 102815008776339) (lf 5436416071) (lf 132507057873069) (lf 12483493912)) (node (lf 1417385) (lf 114363102445710) (lf 136905641238713) (lf 15436562534))) (node (node (lf 43432789811215) (lf 4094107701) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 100615582834835) (lf 139100906021045) (lf 1892455) (lf 3408241)) (node (lf 121508719763613) (lf 58829979639883) (lf 202317723697232) (lf 119857237147676)) (node (lf 3825541159) (lf 114912858284177) (lf 139104664527069) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 941365585509941392) (lf 139104597278908)) (node (lf 2080497671) (lf 16443154611) (lf 12765570287955625000986) (lf 3375425)) (node (lf 118207768879239) (lf 139100905906333) (lf 15638257863) (lf 3391859)) (node (lf 8117288054694580748428) (lf 120410416455883) (lf 132506990739632) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 102266125508746) (lf 133605361377491) (lf 3514795)) (node (lf 10035389081661512728584) (lf 12416639127) (lf 8389369941) (lf 3162443)) (node (lf 88520954929301) (lf 630851) (lf 136904835915977) (lf 3539325)) (node (lf 10671546511) (lf 6241755211) (lf 68727597867123) (lf 1523747))) (node (node (node (lf 1812062219) (lf 138554169589866) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 16443416787) (lf 3473695)) (node (lf 5570256915) (lf 94300641405253634983526424) (lf 1135028616763637916) (lf 3391835)) (node (lf 50029859659787) (lf 127007486189767) (lf 129758144315562) (lf 119856431841296)) (node (lf 270361) (lf 44535523139599) (lf 1117027414004367540) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 133602810945683) (lf 14430027926) (lf 3457327)) (node (lf 47830836387863) (lf 12550758555) (lf 1585318752055656528) (lf 3506535)) (node (lf 120409073868939) (lf 7047159881) (lf 139104396091565) (lf 126454038577176)) (node (lf 3691323431) (lf 62127843434569) (lf 16712007864) (lf 16912957564)))) (node (node (node (node (lf 2617319431) (lf 14362124374) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 63227757764691) (lf 3129438)) (node (lf 87420906365067) (lf 12685058197) (lf 121510733439131) (lf 3506497)) (node (lf 118208171532423) (lf 1532063) (lf 66528037642343) (lf 3309941)) (node (lf 8117414157133615890572) (lf 120410282221707) (lf 1990771) (lf 10603749406))) (node (node (node (lf 7305658333200028598407) (lf 16107044965) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 981902380739747986) (lf 3227913)) (node (lf 97316511015049) (lf 1515577) (lf 8389369885) (lf 3490127)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 132506789159081) (lf 3441023)) (node (lf 2214846493) (lf 14027432139) (lf 112434528969722038816768052) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 136355683172466) (lf 5033385995) (lf 5033385995)) (lf 166029074677774) (lf 16443416725) (lf 3195173)) (node (lf 14161207443) (lf 136901614297257) (lf 778319) (lf 3244381)) (node (lf 87421711769739) (lf 127008023109831) (lf 62129722712109) (lf 133050571571216)) (node (lf 88521223381137) (lf 12322848423588720590862) (lf 66528306077785) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 1089973376620331187) (lf 8120901719) (lf 3277107)) (node (lf 47832446984211) (lf 8389107765) (lf 16309379303) (lf 3359083)) (node (lf 51129237069837) (lf 13490512009) (lf 1135037413930401964) (lf 136349643374616)) (node (lf 6912532487) (lf 5436448785) (lf 68727329366077) (lf 15435874371)))) (node (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 63228026183699) (lf 3227907)) (node (lf 113810124972175) (lf 31339772796967) (lf 120960977617050) (lf 3195205)) (node (lf 7895918115861830975622) (lf 21475328056) (lf 66528037642313) (lf 3424633)) (node (lf 86441664234464075638292494) (lf 129206509461643) (lf 1666395641519685682) (lf 10604027934))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 1744981) (lf 3490065)) (node (lf 7674638256168252850316) (lf 3825655833) (lf 139103053766861) (lf 3277139)) (node (lf 828746454143238280) (lf 14228750536) (lf 1117024664621220008) (lf 83572547584016)) (node (lf 2214846489) (lf 14832771277) (lf 136905641320661) (lf 16643981347))) (node (node (lf 10403045515) (lf 131953275011240) (lf 12617996333166656897094) (lf 3326245)) (node (lf 7748434236364146507923) (lf 833265998702641304) (lf 6376087583) (lf 3440993)) (node (lf 102814874558603) (lf 1035941177416278150) (lf 110016824868412175078228012) (lf 86871619387416)) (node (lf 417827) (lf 114363102478534) (lf 1693419988130267192) (lf 14362820694))) (node (node (lf 1171471) (lf 3825639475) (lf 8120901705) (lf 3424567)) (node (lf 47832446984199) (lf 68723570745373) (lf 860261) (lf 3309933)) (node (lf 103914386186389) (lf 1044949476249747592) (lf 1657386792527921232) (lf 12483526684)) (node (lf 100066833784966) (lf 132505178595533) (lf 1711436585663037500) (lf 16643981379)))) (node (node (node (node (lf 11208302727) (lf 126458467762266) (lf 11208302727) (lf 11208302727)) (lf 10994736873683535806474) (lf 133605092925651) (lf 3326211)) (node (lf 927820697673220230) (lf 1396146674501828630) (lf 6241869909) (lf 3162439)) (node (lf 7896026205551422750854) (lf 581699) (lf 108807751488355205353373736) (lf 3219847)) (node (lf 10805829787) (lf 1053955576194228362) (lf 134706483585203) (lf 133051511095326))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 6241853525) (lf 3326235)) (node (lf 1812127763) (lf 8120639541) (lf 139103053652125) (lf 3490135)) (node (lf 17044376608787) (lf 47834057990151) (lf 199018853261354) (lf 12483428368)) (node (lf 2214830105) (lf 14832738445) (lf 139104933028053) (lf 113261912113206))) (node (node (lf 13624369291) (lf 63225610002451) (lf 118211661586583) (lf 3309867)) (node (lf 117108525703317) (lf 12685107379) (lf 6241853521) (lf 3539297)) (node (lf 120407194820755) (lf 5973286983) (lf 139104127639757) (lf 113259898847256)) (node (lf 1482921) (lf 113813011087502) (lf 16712106216) (lf 15704997994))) (node (node (lf 5301739535) (lf 7852204085) (lf 1794139) (lf 3211577)) (node (lf 118207768879251) (lf 103916399599773) (lf 196819561537606) (lf 3457393)) (node (lf 121506572181645) (lf 50033081278475) (lf 202317723664464) (lf 126454307012636)) (node (lf 2751782921) (lf 132505178595473) (lf 139104664395965) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf2a42ac42708c1 0x21661f48857899e 0x140242dc31f09fd 0xf841ed485d83a6) (w 0xf7c1b583da90bf 0x218e19c846090c3 0x1b82432c07b0495 0x1cac32048678e56)) (q (w 0x1992434c6870c83 0x141412486e30e32 0x21ae41e87cf03da 0x1a1a436c47b0ecd) (w 0x21a418d486f8e56 0x212c23d876a90e3 0x21d602c809c90e7 0x1a4243bc3f907b5))) (q (q (w 0x21e618e86918c52 0x1a3a436c86d1079 0x21ee324831d0c4e 0x1a2c43ec7190e2d) (w 0x220618e85d710ff 0x1b5a441c72b0cc5 0x1c5e38b88858e32 0x1344276488789da)) (q (w 0x143c2ea4889837a 0x223632086d29117 0x1ccc307488f833a 0x1924449c6271123) (w 0x183a44bc19d112b 0x1c54315c62b0e52 0x226e39587149133 0x2276369872b0e51)))) (q (q (q (w 0x2286276889f8c1e 0x1cea451c8670e29 0x1952452c79d07e6 0xcbc0ed869b0da2) (w 0x22a644c85d8914f 0x22ae28286250dc9 0x198a445c8991115 0x226c339466390de)) (q (w 0x22b61c984929137 0x1bea457c02307b9 0x15fc39488b18e56 0xcda459c50f0c1e) (w 0xcda45ac3f907fa 0xe2c19b48b78786 0x192e314864a9173 0x155c32887130de9))) (q (q (w 0x1b7431b455783b6 0x92245dc7030c6f 0x220c37d48bd83da 0x183c3148734917f) (w 0x199c38086469183 0x231619c83dc9187 0x15fa463c10708cd 0x13443ca48c98a1e)) (q (w 0x11bc45048cb8996 0x15fa466c7d70fca 0xc7427688cf8ba6 0x234634386d30df6) (w 0x19b2469c26b0015 0xae414e466d8e3a 0x235e1b5846691ab 0xcda370c8b10dc1))))) (q (q (q (q (w 0x23661b5835707ee 0x67246dc8c30335 0x161246ec1b701ca 0x16d42d148df8ab2) (w 0xc6c434819c91c3 0x1c8c39286d491c7 0x239e36e86da91cb 0x1c0435648e98d1e)) (q (w 0x1abe36e86ae91d7 0x188c33b48ed8cd2 0x19de44684ea8c47 0x1a220cbc4d1032e) (w 0x2a477c7230e4a 0x1b12478c15502b2 0x23ce36986c58e56 0x2a478c8f10fb1))) (q (q (w 0x23de0a988f582ae 0x53c00548f191e2 0xd3c1eb48f9829a 0x1cbe397860e91f7) (w 0x1262460c8c10cf9 0xc6a47ec4b7070e 0x189433348ff91d2 0x240e346824d1203)) (q (w 0x19ca482c0990015 0x241e34386738e56 0x189c33d49098542 0x242e32482a10cf7) (w 0x1914486c7190d79 0x1aee39586ba921f 0x18a438249118e2a 0x1c0439849138afe)))) (q (q (q (w 0x934333c60f0cce 0x18a6314866a922b 0x245e3e082b91031 0x1f3a48cc4b7066d) (w 0x1b4a48dc7c108de 0x1c94391491d8d76 0x19263138648923f 0x76c33f871f0c9d)) (q (w 0x189c36d84ea8c9f 0x98430d866e8c4f 0x1a54197461b8ca6 0x76c31086568cdf) (w 0x195e06784968c43 0xf7a33fc5b50bc5 0x220c369492188be 0xc3c3dd4923849a))) (q (q (w 0x249e26687d6924b 0xc6a494c42908c5 0x1cac35549039206 0x1b1a496c6d31257) (w 0xd141ee492f8e4a 0x24ce2da85de9263 0x162249ac8eb0c8d 0x60407049378aca)) (q (w 0x27249cc28f089a 0x24ee1ee83d700b6 0x1ca249ec3950925 0x21be307831b10de) (w 0x21ec0ce493f85ea 0x1b86370857e90f7 0xb1e419864f058d 0x193e26684d10f25)))))) (q (q (q (q (q (w 0x230e12688c30339 0x250610282090b15 0x1bfa399c6dd0e65 0x148c1bb49438c4a) (w 0x90c2a3494587f6 0xee42b8423b8476 0xccc19a8408928f 0x1bbe39586ee9293)) (q (w 0xb6a4a5c35307b9 0x1c2216dc2dd03be 0xebc1d042dd8e32 0x14c02c80b08e13) (w 0x126c1d8839e80a7 0x82c12a494d892e 0x1f0c0f6881e929f 0x1c1c392867492a3))) (q (q (w 0x254e10983768ceb 0xf724aac7150bb5 0x1c74308495787c2 0x76c001864d12b3) (w 0x257610d821d12b7 0x1cfa2d4c5a90bb1 0x257e3ea878d012e 0x1c1a4b0c5a70f41)) (q (w 0x25843d147078e4a 0x92c331831a92c3 0x184c30880028cc7 0x184e1b583588c23) (w 0xf7237ec91f0df9 0x226c2ed49638056 0x184c1ed489b8542 0xae43b7461387be)))) (q (q (q (w 0xfec19b4965856e 0x25a62d385f892cf 0x19e24b5c1ed0a09 0xe4c1ef496d8c4a) (w 0x25c615c831c92df 0x15fa4aac50f12a9 0x22c4355497387e6 0x1896312868c8d57)) (q (w 0x1a3626784d10f21 0x1bfa458c8cb0726 0xbac30346258c4a 0x156430149758b4a) (w 0x2466259891892ef 0x10a424d49798926 0x59424b497b82ca 0x1b964b686e492fb))) (q (q (w 0x10c2378c7250de1 0xfec1ee496d888e 0x2606291858492ff 0x22fe4b988bf0495) (w 0x18224b9c4cb103d 0x1c7435a49838896 0x1c7435346b58d2a 0x26161c9849a8d4f)) (q (w 0x17ea4c3c5bf0c0d 0x14342ef49898a96 0x26361a383dc9317 0x126a4c7c34508cd) (w 0x152c2be4991884e 0x1b8e38c86e29327 0xf6a38cc34f07bd 0xd141eb499580ae))))) (q (q (q (q (w 0x16241078534932f 0xd4423449998b0a 0x267622283369337 0x177c2f3828d0b91) (w 0x96c0ee8258933f 0xedc4ce846284b3 0x179a12dc3450932 0x14ca4d0c2af0a1a)) (q (w 0x268e2ef85e30426 0x92a4d2c1a707b9 0x244c33549a79202 0xc4ac86948cd7) (w 0x1b842804695865e 0x244e28781ed0dc3 0x172e2ff82910b95 0x1d9a4acc371066d))) (q (q (w 0xf419b49a983da 0x23fe47f84e8807b 0x13162628335098d 0xf7a263c3f309d9) (w 0x1b7438149ab80be 0x26b621384628e07 0x26be25b838d0931 0x177a4d8c39307ad)) (q (w 0x84c2f149b38a62 0x1ec39e42138bbe 0x186e30d81da936b 0x26de0cc888d09d1) (w 0x22a24dcc7250c85 0x227c27449bb8b4e 0x26fe497872c937b 0x128c4e0c60f090a)))) (q (q (q (w 0xdfc34a49c38996 0xdac28549c586f6 0x17c1cf49c786e2 0xc621cfc4970926) (w 0xef42b749c985ea 0x27362a5853c9397 0x1b1a4e7c5210b15 0x103434a46c79372)) (q (w 0x1cc4307440d8826 0x1222380c7010827 0x272a398c37d0286 0x26e62c585850482) (w 0x176a449c8930d95 0x221e287847b110e 0x2ec05b801b0081 0x272e1a784688037))) (q (q (w 0x183a4cac05f1329 0x1b74385472d8e5a 0xfa385c6cb0b26 0x1a14354403f8422) (w 0x274600183830c3e 0xa7a36dc7030db5 0x19ec35f47039182 0x1ab638086ac8cf7)) (q (w 0x13a244ac8950331 0x15da35ec6bd110a 0xf94276488587d2 0x183c39986be9183) (w 0x1c94396473388b6 0x1c962fa87238e46 0xcba4e9c4a31379 0xaa4231469d8d3a))))))) (q (q (q (q (q (q (w 0x275e47785fa93ab 0x1bfa4ecc5810bbd 0x262c27f46ff8e02 0x1afe36e86be8e03) (w 0x19f2399c0f50e65 0xac231467d8d26 0x71c4de49db88c2 0xf6c01383d693bb)) (q (w 0xd4401183de93bf 0xd5c23049e19336 0x277c1ac49e393b6 0xb3c2f349e587ae) (w 0x279e1f4857c859f 0x13fa4f4c0f50331 0x243422c49eb8a1e 0x1a6419749ed8dae))) (q (q (w 0x27be29085de8d33 0x180a4f8c02507b9 0xce423249f38b6a 0x1b4c0de84ea88cb) (w 0x1ca630787290e56 0x2792395c0330165 0x82429949f58712 0x1a6e34d832e8413)) (q (w 0x17524fbc4d70c1d 0x24b427549f98e2e 0xcba03ec07d079a 0x1b7436546b58d6a) (w 0x1b760b3849a8d97 0x180a228c0df08a1 0x227427549fb8966 0x13aa44ec4a313ee)))) (q (q (q (w 0x26fc243489f913e 0xd3c23049bf8c1e 0x27f6290858493ef 0x172a4ffc2b70639) (w 0x13dc28d45cb8896 0x16c627d85b08a37 0xe0a1c2c3210709 0xc841c043838642)) (q (w 0x87e0ea821e8703 0x147a28ec4f70a39 0x13ec2d9451f89ee 0x16be27d85ae8b67) (w 0x1552130c1d704c1 0xc8c20d455589f2 0x106619184188837 0xd0a0f8c1d303e1))) (q (q (w 0xc7c1a04343863e 0x237626888dc8683 0xb1a4a2c3471289 0xc844e842c78f6e) (w 0x25760ea895c93a3 0x274a4e2c3211389 0xc8c20649d38996 0x2276268889c881b)) (q (w 0xa30ec61d0005 0x1854001461f8c3e 0x185e30b80028c2b 0x76a001c6190005) (w 0x19440ed46198c9a 0x194632981da8c9b 0xcba0edc65503b5 0x1cd4307432f8d2e))))) (q (q (q (q (w 0x18e634986388c1f 0x1962329c71d0d3d 0x1c7432e46558e3a 0x185638f86148cb3) (w 0x18ba197c71f065d 0x1c4c30b462f8e26 0x1936389864c8c2f 0xa32ec7130d31)) (q (w 0x1be432840038df2 0x1a4e36886a28ca3 0x1a6a30ec6d10c39 0x1a1431946978da2) (w 0x18fe342863e8c67 0x187a330c6850cc1 0x136c4f4461f8d0a 0x1a6626d87328d0b))) (q (q (w 0xf6a34dc9271199 0xef42c4469f8762 0x1b462b289988d47 0x15f237cc62b0d0d) (w 0x187433846ff8dfe 0xe3e1c784988e27 0x1a1238ec38713c9 0x24d40cd471f8286)) (q (w 0x16c1d0473387a2 0x15ba39ac3dd07ae 0x23362c2858b0482 0x27a630382430ad9) (w 0x27ba500c2f30c41 0xcec34a4a038b6e 0x107c4fb4a05867e 0x28264a1857c940f)))) (q (q (q (w 0xc6a505c6f90639 0x224c39849d793ae 0x1ab635683cc9127 0x21fe18e887f0bb5) (w 0x6a2506c5850a1a 0x14844dc4a0f81c6 0x16142a489d69373 0x152c37f49d78a42)) (q (w 0x28461aa84688dff 0xf4237cc6f90631 0xd641ee4a1391d6 0xe8450ac05b000a) (w 0x111c3034a1793ca 0x286e175886e9433 0x119a50ec3030c0d 0x940054a1f81c6))) (q (q (w 0xcfc19d89c49443 0x27162d28592867f 0x1bda511c6970dd5 0x1bde11a85550d2e) (w 0x2312512c3930931 0x15444534a2780ee 0x152c2bb4a298aa6 0x187c35283428aef)) (q (w 0x27a64f486029457 0x1a12516c5bf0c05 0x102c2314a2f827a 0xabc2d285e29463) (w 0x28d614886089467 0x121251bc2910b8d 0xdf44e0470b8e16 0x180c51b86089383)))))) (q (q (q (q (q (w 0x28e62058460946f 0x106251dc4850672 0x80428d46b58d6a 0x28fe0818462947b) (w 0x290625e84bf066d 0x107c2284a438c12 0x152c2fa4a458b76 0x28ee51d8858948f)) (q (w 0x119c23080cf0865 0x1552525c34b1493 0xdac2c245558dea 0xdc42c346f586da) (w 0x40c2334a4d8b12 0x294617981da949f 0x16c2529c355118d 0x29562ea85db04fe))) (q (q (w 0x106a52bc10908cd 0x296622b845b0186 0x28f62ea8a3d0bb1 0x12c632e86cf0961) (w 0xf3c1e5804b0709 0x19761da80b2870b 0x1bb2367c1131421 0xd2c2304a118c42)) (q (w 0x297647484e894b7 0x148c23182ab0a15 0xe6424c4a5f8696 0x298e171860894c3) (w 0x8aa4f6c9ed09d1 0xd542334a6580c2 0x29a637a846094cf 0x29a2535c6770331)))) (q (q (q (w 0x166c3024a698ab2 0x29be06c80d694db 0x29c624c80d30861 0x17e2539c40b08ad) (w 0xccc5254a758ba2 0x28c60718a309497 0x25d645489750631 0x29de25c84b5066d)) (q (w 0xabc53cc5a50bc1 0x1a4448f83190bf2 0xf8427586df0daa 0x43c53349d793ae) (w 0x275e29089d694f7 0x179a53ec3e9113d 0x1a9c3374a7f8416 0xd342334385870a))) (q (q (w 0x288e511851c9503 0x2a0e20a80ed08b9 0x139a542c52b066d 0x267a543c4a708d6) (w 0x14844f78a898896 0x27164e285de9517 0x672538ca710925 0x125a546c0a70246)) (q (w 0xbf43034a8f82aa 0x157c5314a918b82 0xdc44cf49af935e 0xb742c94a938666) (w 0x102c51f4a958e5e 0x2a662868502952f 0x172254dc2cb0bc5 0xc1c30442918522))))) (q (q (q (q (w 0x161a54fc561153b 0x29fe2ac852d14fe 0xb54550c0390271 0x2a9611c82549547) (w 0x2a6a313c3e10c4d 0x9442c64a9b8b72 0x2a9e12186068b1b 0x28ee49586c51475)) (q (w 0x34415282e504d9 0x3940cc42838506 0x2aa61db8336854b 0x168a2bbc3e90aed) (w 0x2c2555c5b904ca 0xc0c2614aad80de 0x2abe2da89f30c0a 0xd0a558c5670c09))) (q (q (w 0x187c4e886a50652 0x121c00c804f017e 0x2ace22c8457090a 0x22be1a888af08cd) (w 0xcda55ac09107bd 0x1a9c1c14ab7888e 0x111c45643838cde 0x28b419b46a78896)) (q (w 0x8409b4a2d9232 0x15f255cc3590056 0x29dc24c4abb8db6 0x115c00c8342957b) (w 0x1044559401988b2 0x2afe02c83da9567 0x35a560c41d13ed 0x1c5c27440db81b6)))) (q (q (q (w 0x2b0e19984c28e2f 0x16ba562c0f50339 0x177a563c6970e1e 0x11045634ac98a0e) (w 0xe5c1ed4ac78502 0x17ec56385f49597 0x2b362db89a2958f 0x2b3e21681650935)) (q (w 0x161243bc38910ed 0xfdc4b34ad18766 0xfec29588cc92cf 0xfec4cb4ad3866e) (w 0x27d619889f4932f 0x162a43cc8790dbd 0xa141364ad58416 0x233656888cc95af))) (q (q (w 0x176a4cec3b11339 0x1b1455948999132 0x1aee27486d30d76 0x1c3a559c5270bbd) (w 0x1b6c2764ad18d2e 0x2a3e2168a8e95b3 0x2b6e0fa83530a15 0xd3c23380cf13ed)) (q (w 0x34c06589ca95bb 0x27e64fc84ec95bf 0x28da570c2eb0635 0x179a571c3350aca) (w 0x2b9e2948ae585aa 0x15fa574c3b9066d 0x37c0994aeb8db6 0x2bbe208845895db)))))))) (q (q (q (q (q (q (q (w 0x115a578c14d0351 0x18ac4aa4af38822 0x2bd61a2846092ab 0x17f42ef4af7884e) (w 0x19b6336826095f3 0x181257dc5c10bc5 0x16ac5144afd8b7a 0xed40394aff8b5a)) (q (w 0x2c06067800a80e7 0xd442334b038052 0x186432c821e960b 0x1f441818774960f) (w 0x2342584c4a3094a 0xf5424d4b0b8c56 0x1f3a1eac42908d2 0xfe41d04469858a))) (q (q (w 0x12441ef43f987be 0x1f3a586c99b06a2 0x11ec4de4b0f88f6 0xafc17783189623) (w 0xc6413f85f89627 0x51c30e427f85de 0x12f44c34b15828a 0x24de2008936930f)) (q (w 0x274258bc91d1111 0x34c2494b198096 0x2b4452a4b1b8932 0x21fe287887e95a3) (w 0x140e2ed88a30a05 0x2ec10a83750035 0x8f412086088037 0x173e2e785f49147)))) (q (q (q (w 0x2a58ec23d0b11 0x66a58fc0cb132a 0xcda26bc14309ae 0x2c8e47e8b21868e) (w 0x151c3ce8219117d 0x13d428683f70772 0x235c285873b066e 0x9404a8427083a)) (q (w 0x15c00589e10046 0x23ec1a783df00ee 0x232c346864f15be 0x7043b948bf89a2) (w 0x1a34582864e8383 0x2c960b3878c95bf 0x2541ee4b278016 0x125a595c3511653))) (q (q (w 0x2a242ef4b2d9232 0x2cbe27e84f09513 0x2b7a598c3fb07ad 0xe540054adf8046) (w 0x193c21384f29667 0x32c5934b359196 0x22c424d89e108c6 0x2cd4465868d0c9e)) (q (w 0x15f2593c4fd165e 0x19d41504b2f8a92 0x179c2d282af0b26 0x2bd448c46758bbe) (w 0x2c9c4fb8798966b 0x2cba59bc64f0d1a 0x13d444185470df6 0x794597c79d049a))))) (q (q (q (q (w 0xcdc02c89c7132e 0xf8403b88fd0016 0x23ec1ef88bf15be 0x1a345938799069e) (w 0x2cdc20e84270852 0x13d259cc8cb0c9e 0x109c59c88b19162 0x2cde32788cb166e)) (q (w 0xd3c46588551161 0x193c3468b270f32 0x2b7c214800a9163 0x1a341a783df08c2) (w 0x232c4588b270f32 0x29dc2644adf8c9e 0x151c24c841d077a 0x2cdc4e384f508c2))) (q (q (w 0x232c45f899111f6 0x22c41ef8adf00b2 0x2c9c3cc864f069e 0x265c5974b378d1a) (w 0xf8424c83b7066e 0xd3c1ef807711f6 0x16446588bf1322 0xd3c45883df15be)) (q (w 0x1a3459387990c9e 0x1e645608b3703ca 0x232c346864f164e 0x1b94282464f89a2) (w 0x19ae335824c8d1b 0xc72372c3af080d 0x111455448b19212 0xf7245fc49b0932)))) (q (q (q (w 0x8c44ad47098e12 0x22c615b88b09197 0x1f62484c34f08cd 0x4d2554c64f061e) (w 0x112409a4ac181b2 0x132c5544adf947e 0x2c9e04d894a9553 0x283a597c3710bcd)) (q (w 0x283e12682a100ee 0xc5a59bc027118d 0xef42b84b398d22 0x2cf618787d49677) (w 0x241259fc4cf0c9e 0x69c32749058136 0x193c4828b3e9683 0x2d0e1b98132920b))) (q (q (w 0x57c18783d5124d 0x193c59f8aa9120a 0xc3c49343d59682 0x2c58687d4920b) (w 0x6a40b1830f099e 0x249c32783d51552 0x193a586c64f061e 0xdac45f4905920a)) (q (w 0x58c5a0c3df07b6 0x2d16087800b072a 0xcda490c9210935 0x2d1459e4b478696) (w 0x2aa43278b0d120a 0x249a586c3d5099e 0x57c0d4830f0216 0x2aa432783d5161a)))))) (q (q (q (q (q (w 0x7bc0f4895a87ab 0xf540cf864e83df 0x18141de84c2833f 0x15242a349278c0e) (w 0x193c0d083d492b7 0xf6c12d83de961b 0x2cf632c861884b7 0x2cca5a2c1ed1161)) (q (w 0x118c582825b0852 0x1f0c5a4c1a104b7 0x67c18883d50996 0x1c1c2cb4b4b8c9e) (w 0x2d360d588b08b2f 0x24860cf83951241 0x7b41ea80e31699 0x132c3b14b4b9696))) (q (q (w 0x193c08189211696 0x193c085810f0016 0x248412d8aa89243 0x2d241ea425b833e) (w 0x119a0cfc64f033e 0x67c4b9834f161a 0xdb4233419f84b6 0x67e0cf8b3e84b7)) (q (w 0x67a148c5ff0521 0x67e1ea864f0346 0x68e00280090235 0xc6a1eac4450861) (w 0xd244bf464f8d0e 0x67e0cf89049243 0x241619b84231659 0xccc2598a191659)))) (q (q (q (w 0x25fe1b6835892e7 0x1cea50cc52b0b09 0x1d0a554c07f0116 0x2aa6554879100f6) (w 0x225a586c33d079d 0x3d422c4b3f8116 0x2d2e1f483cc9693 0x10ca5a6c3710bc9)) (q (w 0x15ba5a7c48f088a 0x1c5c2ec456f8772 0x2d461a9802e8e2f 0x171a5a9c445085d) (w 0x2a9c30145c79306 0x17162e385c49307 0x171e1f583f31009 0x2a9e25184a50f0d))) (q (q (w 0x221e0e283f3110d 0xf325aac4a50eed 0x15642c34b579256 0xf2e1be83ca96b3) (w 0x121419c8a130d91 0x1df425788288d93 0x16d43024a13954e 0x1af635e8aee954f)) (q (w 0x1e6a2b6c3bd0ad9 0x15b43034b5b8a96 0x276c08a456d8c0a 0x16042024b5d88c6) (w 0x130a202c3b906e2 0x112c52083b71232 0x2d7e2ae85468b03 0x2d861cc81590931))))) (q (q (q (q (w 0x3e1b4800f0061 0x101a5b1c3070c09 0x82c2c34b65866a 0x24404a800a96cf) (w 0x2dae1f484ea96d3 0x78a5b6c50f0af1 0x4ca5b7c25104a6 0x28d44bb4b718076)) (q (w 0x16043044a358ab2 0x14842c345818c0a 0x2dd60cf889e96e7 0x1ab626a837d0d59) (w 0x18125bbc05f02d1 0x282a5bcc5c105fa 0x67c2f182af0386 0x162c2958a410ee6))) (q (q (w 0x177a5bdca910b82 0x2de44ec8b7b0b06 0x14b456a4b798b82 0x84c2da84f495ab) (w 0x2de40f18a7f94fe 0x2dee2ac860496f3 0x12225bccb790f19 0x100c19b4b7d86fa)) (q (w 0x2e060ad849696ff 0x1cea5c1c3050c0d 0xc343c64b858392 0x2e262518794970f) (w 0x9225c5c8ed0499 0x12743044b8d8cce 0x2e461558466971f 0x1e825c9c39307b5)))) (q (q (q (w 0xc1c3064b958bce 0xadc5054b979482 0x22ac2094b99838e 0x14de1b885369157) (w 0x2e6e23784710edd 0x9ca5cec47b0ec1 0x356143859f01aa 0x167e5cd8b9d1031)) (q (w 0x1e7a5cec4710ed1 0x6b41524b9f89de 0xc7c19d8a22835b 0xc443c642a589ee) (w 0x2e125d0c30d1447 0xfa43df4b85837a 0xee42a34ba38f96 0x37409d4ba5875e))) (q (q (w 0x2ea604587be974f 0x2eae34e80810c3d 0x2a5d6c2d3174d 0x4ea5d7c0fb0202) (w 0xa425d8c53506ea 0x34c5a742918896 0x1ce02a8072969f 0x27ea007c1ff001d)) (q (w 0xfec50c41ff8b76 0x2d2626d8b4893f7 0x1cc2577c4d315dd 0x1334543473189aa) (w 0x2a0e26d8a82950f 0x224226dc4db1589 0xc8c35a4ac589a2 0xe0e19083828d6b))))))) (q (q (q (q (q (q (w 0x1c72152c33d0549 0x13e4514471d8662 0x2bfe27c8afe9453 0x1aea0f7c1d303dd) (w 0x1c08e46bb8996 0x12f452241198232 0x134e2698af2823b 0x2daa522c4cf1695)) (q (w 0x13544e04af3899e 0x26be25b89ae9383 0x2d2e002800702d1 0x229a5b5c49d092d) (w 0xe4c5a04bb3846a 0x2ede1ab8466976b 0x2ee641f850f10a5 0xe3e4828919071d))) (q (q (w 0x2482508ca110a39 0x143c4274bbb8136 0xc243034bbd9076 0x141cb8612977f) (w 0x1061ba80409783 0x164a03ac3c100e9 0x171455843c18822 0x22ec0534ab18ace)) (q (w 0x2f0e22385c89177 0x175a328c6510d01 0x109c4ed46818a1e 0x2f1e0ad8498978b) (w 0x151a5e4c3990db9 0x1bf44c94b3b9676 0x171430246fd9312 0x2f362df85e29797)))) (q (q (q (w 0x25a25b5c40b16d5 0x23944b447238e46 0xcf43c848e589d2 0x2f3e16b85e292d3) (w 0x2f4640081ed0f7d 0x2f4e07a80e50ec1 0x1d725eac0e308c5 0x1f5a588c19f1622)) (q (w 0x2f5e3ae878d01ce 0x2f4c3ad80e70f81 0x7b4072876697a7 0x1ec0f688c297b3) (w 0x1cfc3ee878d01ca 0x23b41e64bdb8eba 0x7b441e48ed8496 0xffc2c54bdd8f9e))) (q (q (w 0x2f861b5885497bf 0x223e579808b111d 0xf42399c4dd0e65 0xa825f1c33d0116) (w 0x1244654be581ea 0x14025f3c24d0492 0x8641244be98dc6 0x2fb6083800a97d7)) (q (w 0xb2c08a4bef81fe 0x2fc6004800505a6 0x13025f9c08b1185 0x2fd60c4818500e2) (w 0x95a5fbc07b10f5 0x83412b4bf98416 0x282a5fdc0b70166 0xb540f14bfd8572))))) (q (q (q (q (w 0x3342314bff85a6 0x300e03d87929803 0x87a500c2ef1401 0x129c34e4c058092) (w 0x301412644a78956 0x11dc4604c058492 0x92c00981f09183 0x173c2734c078492)) (q (w 0xaec15986208b9f 0x30260a9800a8567 0x2892605c0c70d69 0x19546034a2582b6) (w 0x1dc1ee46558c32 0x25f6216897c980f 0x2c6a606c0951295 0xf844ef4c0f8726))) (q (q (w 0x304e1c989de9823 0x3056048839507b5 0x155260bc5210bc1 0xb4c2f145558c9a) (w 0x13440de86f88c9b 0x306e1c485469833 0x30762ad838d0a8d 0x307e4cc836d0b09)) (q (w 0x121a610c0f10c21 0x14945ac4c238d6a 0x309e5268918984b 0x21ba614c5b50425) (w 0x10f42d94c2b833e 0x16ce2da8606887b 0x140428283610a3d 0xaec0f3829c86c3)))) (q (q (q (w 0x30860758c208a3f 0x17e2616c47709cd 0x2ce43074c2f84f6 0x16fc4b34b39833e) (w 0x165421e85989863 0x290221ec6210e22 0x271c4c047119566 0x21c040861c9567)) (q (w 0x30d62dd86069867 0x15f42bc83650a39 0x15642c44c37846a 0x30ee5e987929873) (w 0x1b0e19786c308f9 0x30f611c82410a8d 0x16242c585691509 0x2dfe2008b7e8ad3))) (q (q (w 0x9440f145698ad2 0x310603780b6987f 0x310e14682890c09 0x282a622c0fd0015) (w 0x286a623c19f055e 0x100c4c04a1b833e 0x176c22085b09303 0x100c2c545b18bae)) (q (w 0xabc43c45d78a46 0x312e2e0856c9893 0xd82521c9811485 0x2e9a1b0c6210dda) (w 0x1c4c1304c4d8592 0x214c25188268e27 0x314619c850a989f 0x52a629c52517bd)))))) (q (q (q (q (q (w 0x1ae262ac6170c7a 0x31c20d814b0c7e 0xc7c191845c8297 0x75c06287128837) (w 0x1c4e15a831c8d73 0x17e2328c65105f1 0x1ec4714c578946 0x158e2b1854691c7)) (q (w 0x25aa62cc2f50ef1 0x14c42f34c5b867a 0x90c11e8b7298bb 0x158e111856298bf) (w 0x171c3a183e90e99 0x26de0a189b68b8f 0x13a41f9846f1095 0x21c58a4c6189d6))) (q (q (w 0x14b4129858a98c7 0x1c419b4c6587fe 0x2ea65d4878a98cf 0x11a64b284690eb5) (w 0x3152634c1e518a1 0x3a43ab4c6b8f5a 0x672636c45317a6 0x17043264c6f8116)) (q (w 0x306e2af8c1a8c9b 0x2eaa48ac1ed1229 0x105c21c83a5010e 0x192c243848909ae) (w 0x183c4de892f06c6 0x50c252872d113e 0x2eae19c84d2882f 0x26da638c2f10c41)))) (q (q (q (w 0x120422c49b7894a 0x22444de88950d7e 0x31ce1f488a08903 0x31d63a882b90e79) (w 0x2bca612c2531849 0x221263bc9e70db6 0x2bca36dcaf30db6 0x1d1a575c3e915d6)) (q (w 0x1e8a63cc7530946 0xbd44264b899712 0x21e45794c7b8f02 0x12b4254869c98fb) (w 0x1fb44e087f0895b 0xbb43104c7f8646 0x320e32584d69903 0x2c32642c2c31401))) (q (q (w 0x1752586c1ed1716 0x18c25c5c4fb09ee 0x14842f3462f8c5e 0x17e41d586f68c63) (w 0x241c5f246f78bea 0x31061288c40920f 0xc72643c35f0685 0x1222644c1bd120e)) (q (w 0x1cb444f892f074a 0x7d45a84c8b8942 0x2d460198105012a 0x62a646c3e10165) (w 0x28042534c8f80de 0x324e4e987d09923 0x61a647c307191d 0x4c264ac4b501be))))) (q (q (q (q (w 0xc140c44c9781ba 0xb345504c9981ba 0x15841838aa6859b 0x326e06e81349543) (w 0x2f7a629c25318a5 0x2ca5efc2530a5e 0x15741234c9d80ce 0x52264fc06f0446)) (q (w 0x31c30bc6170c7a 0x70c0e487388c7b 0x30b61f28c2c9943 0x328e16985b90bc5) (w 0x329615c846f0bb5 0x329e401854b1009 0x2022654c2fb03c5 0x4ea655c7bf0572))) (q (q (w 0x14a42f04cad81be 0xc140f145e185aa 0x63a658c307195f 0xec64e4cb381be) (w 0x32de12080b0996b 0x18c265cc40f0d29 0x12943984cbb85a2 0x32fe11c81e2997b)) (q (w 0x1b32660c1ed0a01 0x320e65e81b11906 0x19de252867709ad 0x1ce60d881bb0e71) (w 0x70639c81c10e75 0x1ce63ea808b0f19 0x1d5a33bc3e90ced 0x120265ec1bd038e)))) (q (q (q (w 0x2022240c47101ce 0x19da661c75f08f6 0x11ec3f246778116 0x192c31c8a8c88f7) (w 0x11ee23d875c951b 0x202a662c4af0f09 0x206a663c779095e 0x214a664c77108e2)) (q (w 0xfa44394cc5998a 0x21ce27484eb1986 0x7160dd81c50ead 0x71439d81b70e6d) (w 0x1ff403f8746838b 0x202c65385fa9987 0x66c3638b7c9997 0x110e2218ad08d8f))) (q (q (w 0x18a666c5a10935 0xedc2604ccf8762 0x67403d873e99a3 0x434089800a99a7) (w 0x12560ac8494821b 0x66a55ac3971569 0x1924314824f009a 0x335604088910c1e)) (q (w 0x2d5e36983eb16ad 0x1e1266bc7390339 0x202442588270cee 0x2d565aa87d88cef) (w 0x1c541f683f10885 0x18ac45089bd1116 0x50c3ec44438a1e 0xb40fc4cd98eee))))))))) (q (q (q (q (q (q (q (q (w 0x33762a5872499b7 0x205246dc8db0495 0x1f5a66fc76b08e2 0x222a670c75d08e2) (w 0x2c443f24ce38b4e 0x10610a804099cb 0x31b203ac24500e9 0x13541e54245852a)) (q (w 0x136626c8be28797 0x23025f1c4dd17e5 0x94464f48c1899e 0x284627b8a1097e7) (w 0x1552558c1e11561 0x1fb4635455589f2 0x238e0dc88e298d7 0x29aa5fbc1b917ed))) (q (q (w 0x133c44744d189a2 0x7660ec8c36911f 0x2cfa4dbc4cb136d 0x133463044dd89ba) (w 0x1af626586bc899b 0x2b420d9c1b31519 0x132c20b4a6b9716 0x132e2678c2c882f)) (q (w 0x2df2267c2ff17e5 0x9442b444d589aa 0x26de0d889b68ad3 0x2d920d8c1b1082d) (w 0x25a43cc44178666 0x106e20d87ea92d3 0x206a546c46f0fad 0x110c41f4ad188de)))) (q (q (q (w 0x287e19c8a1e967f 0xcda5b2c4270925 0x1ec26b4a5b94b6 0x2df63ec87770e7e) (w 0x2fce425846f1029 0x1e32616ca8d0fc9 0x338c3f14b7d96fa 0x30de3f387e10fba)) (q (w 0x1d72630c3111979 0x1fe459f4c6d838e 0x327e22585a2967f 0x229e3dc87f9114d) (w 0x1ebc3f78a010d39 0x2ee428c85510e46 0x15f427b8bbd0a1e 0x138627084e50afe))) (q (q (w 0x28a25dec30d186d 0x8d445387d30f4e 0x23442bc83ed09f2 0x21bc2e982c3057e) (w 0x18ac37d8687063a 0x13842e9c47708e6 0x11dc239862b0df6 0x13861868bbd0fc2)) (q (w 0x2cfc2f98b6d0fb9 0x26f437d87151716 0x229e2c7862b10de 0x2db42bf83f115fd) (w 0x143c42d885d1116 0x1cbc371862b0df6 0x2bfe18887989453 0xb0c51483110f45))))) (q (q (q (q (w 0x229c0de8aff12aa 0x2af2270c30d09c2 0x13843f048a782b2 0x22cc57f44e1861a) (w 0x13842e984e5037a 0x138618687e1061a 0xbac5b685490c15 0x21bc37d85a5093a)) (q (w 0x174e315888b137a 0x182e1a288fd066d 0x27b20aec15d0015 0x126c24c840b093a) (w 0x255656c857e9117 0x2eca4f6c0911595 0x217416182bf09f2 0xc745b683ed10b6))) (q (q (w 0x1a1c37d88d10dc6 0x143c315872f10de 0x1f742e9847308ee 0x2c2a270c4e1061a) (w 0xfa445945d387d2 0x3640e7813090b7 0x323c657818890bb 0x36401c803b1482)) (q (w 0x11bc23187d690df 0x13840de8a229453 0xc343f044e1861a 0x42423d44e189c2) (w 0x2b6620f85a29447 0x1dca57fc1cf0309 0x1e42585c1c3037a 0x12ec24b4b3f837a)))) (q (q (q (w 0x2ef60de87989767 0x2ca604cc091615 0xc343f24c378076 0x2eda270c4e1195f) (w 0x1a725dbc4330666 0x75c2cc4ce38942 0x2afe0308abe99cf 0xcda5dbcbb708c5)) (q (w 0x14bc0f14ce98da2 0x28d446f8a9f1332 0x12745aa83e10ab2 0x274c4de88a10fce) (w 0x1bdc2e8831c953f 0x1c8434384a3113e 0x1bde23b84730c56 0x1f9c60fc559183d))) (q (q (w 0x119c20f88d90dee 0x2a7c6168a231452 0x14e42b987db0fa6 0xc3427984f109c2) (w 0xcc41d9899891b3 0x33a254fc73507ae 0x1f621fbc33507ee 0x25d246cc30d11b2)) (q (w 0x309a4bac62b0d0e 0x25040fc4c278c02 0x1f5c19e87dc99d3 0x33ac59987d499d7) (w 0x11bc44886bf08ae 0x10b4213830d0fae 0x13cc24b84990816 0x288c2314ced91b2)))))) (q (q (q (q (q (w 0x26f423787d7084e 0x127446c84f3061a 0xf41bb4a2399da 0x259c1eb403d8a5e) (w 0xabc67482ac99db 0x17c02b861299d3 0x22a41f08ce899df 0x33ac5394ce99142)) (q (w 0x243424e8cc70926 0x1f5c237872f137a 0xaa42d14a739782 0x124c26484630896) (w 0x15642ad8a73084e 0x15c02e81590a8e 0x288c186800b00be 0x236427984f109c2))) (q (q (w 0x28a42d28ce88553 0x32c06981650b46 0x288c27082a901a2 0x1cda154c8d909e6) (w 0x1e42264c1c9038e 0x2e2446cc79b09aa 0x6f43c64a238f2a 0xaa4188830d1453)) (q (w 0x5760b0815c8553 0x58658581571811 0x28a2539c3ff13d9 0x105465c4c0982c2) (w 0x32be1548cae9973 0x2efa60ac3ff1829 0xd4c2794bbf9306 0x44c5824ce992de)))) (q (q (q (w 0x151c61e822699d7 0x16ec56c4cf18b12 0x33ce02d83dc95b3 0x4ca67ac41f08c5) (w 0xecc5384cf78892 0x26456543b3866a 0x33e656e800a9597 0x142a67dc3dd00b6)) (q (w 0x33f6291834b1722 0x33fe1cf83990925 0x7da122c2451875 0x142c1bb8941003e) (w 0x7b446a49418a46 0xcd4211839e9877 0x340604c81a8873f 0x30ee3e58c3b1071))) (q (q (w 0x2982681c30f0fad 0x2d1c42a4a6182c6 0x341e2a083d69a0b 0xf7a684c41f13c5) (w 0xd4c4b74d0b8742 0x343e2228a3e9a1b 0x4cc09c828b01c1 0x344e0cf862a9a23)) (q (w 0x9e013802308cd 0x1e543c889c10f35 0x345e0e487429a2b 0x1e6a68cc1bd0f29) (w 0x6d43aa4d1b837a 0x347e0cf89bc9a3b 0x348619883330981 0x13aa691c1c918e9))))) (q (q (q (q (w 0x67c1f5807f16ae 0x34962dc89ee96af 0x26f460c891f14e9 0x78a53ac19f0e5a) (w 0x162c2c4852d0aba 0x1a8e1db86a29833 0x33464dc8a0319a1 0x349e1db83bd1331)) (q (w 0x296a167c52d059d 0x7ac1504a5b8816 0x6dc43941eb8576 0xaee0cf87910ebe) (w 0x10e41f183e50d69 0x2d6e5ad879c90e7 0x1caa564cac908c1 0x67c51d472b804e))) (q (q (w 0x1e8c1f487289477 0x34760d78d1c8e53 0x208a694c2270a8d 0x2732695c7fd07d2) (w 0x2e444a04d2d86fa 0x2e46291834b0a16 0x1f0a463c34d118d 0x1df2697c82717fa)) (q (w 0x2e44520477d8386 0x67c48581989723 0x36407f81329a63 0x34d62ac8a4c9a67) (w 0x1e72561c3311585 0x2a0269bc79107d2 0xfa44644a818226 0x94c09d84c89193)))) (q (q (q (w 0xc1c0f1820b041a 0x34d453683050302 0x6ac2ac833714d2 0x15e20c0c4bd097e) (w 0xcda106c31d0c4a 0x18962ac8a6d14d2 0x1e843ce89eb0f31 0x2b0c2778d2693d7)) (q (w 0x34e6234831c94db 0x1dca37cc19f0df1 0x6fe68e8757037e 0x273262ccc591015) (w 0x34761be872d0de2 0x347269dc44513c5 0x50c0d64d1d833e 0x1dbc3c287a10f9e))) (q (q (w 0xadc3b141ad833e 0x34fe477831a9a7b 0x35063a481ed0e79 0x1f26a1c59b1345) (w 0x30045ae407d87d6 0x327e2228c9e9803 0x18f2333c19f0ccd 0x121426a804700f2)) (q (w 0x1b4c49586c5079a 0x67c1be83eb09d6 0x1f60cf807c80f3 0xf8c35a814509a9) (w 0x270423984770d96 0x67c4e98ac5113e 0x1e2403c873a8c7b 0x302a03cc79b0f1e))))))) (q (q (q (q (q (q (w 0x1e5c68a8a2308e6 0x2a5c4e0492b8f42 0x1f543ef8ce51447 0x1b1e0cf86c6952f) (w 0x1f9454b863d0f19 0x1f6c2c7849d08a6 0x33443f387d50fbe 0x20245fe87be8c7b)) (q (w 0x24bc4954a97833e 0xf8c1f289bd0e5a 0x1192495c19f16ea 0xdf44e083d10816) (w 0x11cc35a4465833e 0x20b437b88449817 0x31fc47580e308ca 0x22c4de841309ba))) (q (q (w 0x21cc2744ce5833e 0x23ac3698485079a 0x190c3238641125e 0x102c3644643833e) (w 0x1b260cf846308ce 0x114c54b8ce51255 0x18f418785730b1e 0xf8c35a4873893a)) (q (w 0x137421c80c308ee 0x214c4e089bd113e 0x20d440588470f46 0x163c24e845310e6) (w 0xc340cf863d061e 0x34ba31eccd10c7a 0x33443ec830d033e 0x288c3c6463d8c7a)))) (q (q (q (w 0x1f543ef81bd18da 0xc3c59f46b5893a 0xf440098616908f 0x2c19c82a10086) (w 0x276c23080e301fe 0x1e243c78cbd08c6 0x102c26a80c7033e 0x2704497862311d6)) (q (w 0xae4396872f0826 0x1e6c3d0878b06fa 0xc3c439c19f037a 0x1ad4423816d093a) (w 0x1ad418684c50c7a 0xc3c68c46b58c7a 0x334435a87d91447 0x27043ef463d8c7a))) (q (q (w 0x33460de8d148d6b 0x245231ec63d09e1 0x3c462a4915833e 0x335426e819b01d6) (w 0xc3c3ca8d190116 0x5b40f688910c92 0x67c3ec87ad0fda 0x1c842e785768f5b)) (q (w 0x1bcc37788e70df6 0x34b40cf83e90a96 0x1f7c3f387e10fca 0x2a5a2bbc49d0faa) (w 0x137449545cf967e 0x2102377c58f08a6 0x22c47583e908ca 0x24ac209889f01c6))))) (q (q (q (q (w 0xc3c2e788730dde 0x5b42c7849d08a6 0x67c262863d0aee 0x119631e8577061a) (w 0x1f822bbc3e91081 0x1f543ef87e71a3a 0x54c11582e88b9f 0x78c5738b5d0012)) (q (w 0x3fc47a81848ddf 0x77416b812d0256 0x167426083bf0dde 0xc3c56485e70896) (w 0x276c230830d0a0e 0x13142e78aab08c6 0x27fa096c4650c7a 0x1efc3af81c714ba))) (q (q (w 0xdf42bb46ef833e 0x15de0cf83d1079e 0x141c0f18bf108cd 0x8842ef82130bc6) (w 0x23dc00582e9061e 0x1a2448f8ac68de7 0x1bbc59f89ff08f2 0x202c65387bf0ebe)) (q (w 0x1e2344c7ff0fd2 0x2e14554864b0336 0x5cc24380b30d9a 0x67c0b6849d027a) (w 0x178c0f082d68d9b 0x1b34174822b0426 0x9c083801d0d12 0x173424e8a7b14ce)))) (q (q (q (w 0xefc379830d000a 0x166c26083a3076e 0x102c21584450b42 0x11942e7858f025a) (w 0xc6a096c63d098a 0x332c3938691108e 0x2aa443d80788457 0x118c1db80e30176)) (q (w 0xabc5fc82110982 0x84c2f3844b0b36 0x2b9c0cf849d197a 0x8ac294816d061e) (w 0x60c175849d0b9e 0xbfc17d81e302fa 0x18f426285cf025a 0x34fc4c4407988ca))) (q (q (w 0x1dac0728c6e825b 0x5f60cf87cb0f3a 0x208c2a58a2318ed 0x1ff441487d91042) (w 0x1e631e849d00f2 0x60e39e80e50e6d 0x213203ec1bb00f9 0x13c2108c19f0e52)) (q (w 0xce4282407980f2 0x1302232c4670457 0x1b8c23245cf9a4e 0x1f740f682a101c6) (w 0x13bc39786230572 0x1eec0cf87e500f2 0x6f437b89bc88cb 0x1f4c3ed83110f1a)))))) (q (q (q (q (q (w 0x67c3f2849d0fce 0x1a266368b108c7b 0x14e42b9863d08c9 0x216c3f0446580f2) (w 0x1e427787dd08ca 0x11960cf87d50fca 0x173a31ec1bd15e5 0x1e42778d211a76)) (q (w 0x7b45ec87988b9f 0x1cbc3118703053a 0x2c3c4ee46cd833e 0x67c23486cd0eb6) (w 0x1f2c31e878a8d9b 0xbbc617463d8f7e 0xaec36682110d72 0x2244473872d123e))) (q (q (w 0x17e410842bb833e 0x1ae44e8827904f6 0x75e027832103ae 0x1a1c38181930639) (w 0x75c15c819f0c56 0xce44f5886b028a 0x3415d8bef08ce 0x121c0058321009e)) (q (w 0x278c205842b090a 0x247c49785390b1e 0x18f439786e30e5a 0x67c10c889111ce) (w 0xc3c24e8547044a 0x13041d183bd0762 0x13bc69084651a76 0x119418685cf00f2)))) (q (q (q (w 0xef45f585468327 0x350c4f141d78762 0x1f740f681d68423 0x13043dd860f0c52) (w 0x348403c84ef1a76 0x6ac50541d7833e 0x67c157828b17ea 0x2a940f185b90bc6)) (q (w 0x151c29682e105ce 0xedc35185850ac6 0xaee26083b1077a 0xb9e41c81ed0f95) (w 0x64c26282bb0421 0x34842778d3b03ae 0x84c5e741d780f2 0xaee222844b1556))) (q (q (w 0x14b4232ca9b03c5 0xec43518585187a 0x34ec26083b7077a 0x75c2778d210326) (w 0x34840c9821100f2 0x207a0c9c07909de 0x1e426284ef0f5a 0xc340c987c30ffa)) (q (w 0x302a03cc1930fb2 0x6f427584e907c6 0x13540638a3f0f1a 0x102c36986cb0996) (w 0x270431588910d12 0x1f6c24e84530fca 0x64e0cf87d50fbe 0x1f543c687391905))))) (q (q (q (q (w 0xabc63e87e083af 0x1ddc0e1867f13de 0x13c438885b5093a 0x1e42c781930b6a) (w 0x2baa0c9c7d50fb2 0x29b43f082118a1e 0x70c3f287d5093a 0x131627787dd0eee)) (q (w 0x13bc2628d3b0985 0x23fa262c1931586 0x6041758a4f08f6 0x12742ac86250dea) (w 0x1e452084bd097e 0x143c3704181833e 0x7b40c087e107d2 0x13bc3ee87e50faa))) (q (q (w 0x64c26287bb0626 0x132e09581848303 0x8f434786271871 0x310c17583090632) (w 0x268c1578559154e 0x2b0c3bb81c30cfe 0xc260cf85b5093a 0x152463686db0fc1)) (q (w 0x310c169850d0a56 0x26cc0f1867f0bbe 0x12741848a411542 0x64c0c084ef0b6a) (w 0x1cba0c0c0790faa 0x242c6374309833e 0x224c3d044d5833e 0x173e0cf8785108a)))) (q (q (q (w 0x308a2fcc19f17f9 0xd8c239892f01d6 0x26f439688951916 0x1e440a1819f113e) (w 0x1ffc3fe88090ef2 0x12742c784530c4f 0x18ae0c0830f1616 0xc3c24e85f90b9d)) (q (w 0x18ac0c0830f1616 0xfac5b787468c7b 0x239c2d884eb04ea 0x1a2c347870f10fa) (w 0x11dc239831d0d2e 0x1a8c2c28a0d0a1a 0x12741d183b7077a 0x9d60cf881d0fda))) (q (q (w 0x1a1c3398bd5053d 0xc7412e88270572 0x9d4261844515b2 0x18ac31e88270572) (w 0x17ac2c7830f1616 0x60213ac18100f2 0x1cc43c045b1861e 0x227c49783e91a6e)) (q (w 0x2102315c19f0e5a 0x173c15c862b18fa 0xae463e45cf9616 0x2c2c41388230c57) (w 0x16c458586270b9e 0x163c24e845304ea 0x1e2c0458c8284eb 0x1f243e18775061e)))))))) (q (q (q (q (q (q (q (w 0x9d60c082750f7e 0x21406084730d29 0xa8428984e90112 0x2fa4473824d11aa) (w 0x1a2c34788830ce6 0xae40f6831d0d0e 0xc3c58545b1833e 0x189e5f4868a8b9f)) (q (w 0x20042878bd1063a 0x18f64048cab100a 0x1ecc3f985b11071 0xe8c24e884b105e) (w 0x19dc3d045b18c7a 0x12742d8862b061e 0x1f2a2d8c19f0c7a 0x1f3c108c7c70422))) (q (q (w 0x130c536863d0b62 0x13bc0c0849d1a76 0x6042e78ac304ea 0x67c5fe880884eb) (w 0x1e5430b88d88b63 0x12404580890182 0x93446a82a103aa 0x220c33986c50492)) (q (w 0x31fc15c831d0d0e 0xd2c291850b03ca 0x2374463876e8b9f 0x175c129864303ee) (w 0x2d5c3638751028a 0x21143d0837d0116 0x142c2e78833104e 0x163c229830f0a46)))) (q (q (q (w 0x114e24e85b10696 0x208c4208a391381 0x212a291c2b918fa 0x16c4229852314fa) (w 0x29041a5816d093a 0x67c0c0807904ea 0x29042018b9088a7 0x148e24e8b570e7a)) (q (w 0xdf429185d30f95 0x1f0c3df87cf0f92 0x67c03c827508a6 0x1a3461d445389e2) (w 0x8940ab82e904ba 0x231c233800b0672 0x394231876b0856 0x1e740f684d501c6))) (q (q (w 0x127415c862b1072 0x2bcc04589228a47 0x173e4258bdd0f42 0xc3c2e785230421) (w 0x114c31284ef0c7a 0x290425e84bf093a 0x1e413a81810606 0x6f452d8d148423)) (q (w 0x6f43d04453893a 0x173e0de878a8a47 0xc3c25e84bf08a5 0x1e413a82110302) (w 0x244c3ce445389e2 0x13bc0de8bbd1a6e 0x148c2e784530c4a 0x12f425f8211061e))))) (q (q (q (q (w 0x1e413a81810606 0x9d60cf89be8423 0x114e2ac85811331 0x174e18082fd03c5) (w 0x60415d89271852 0xaee03c82110b6a 0x1114493830103c5 0x84c16984f11592)) (q (w 0x16d40c082bb0cfe 0x78a15dc0790422 0x185e17e83010426 0x6045618d3b124e) (w 0x84415d84ef0b6a 0x149c27842bb80f2 0x1e72312c5b50bbe 0x2aa42e3820d032e))) (q (q (w 0x96c00d80e3170a 0xc3c09e817302f6 0x9941698bf905d2 0x18942b0854303c6) (w 0xabc4d98549093a 0x14ac202850d0cfe 0xc0c52085b50bbe 0xaec25f84bd155e)) (q (w 0x6e03c81810422 0x6c3bb831103ad 0xaa20b9c7df0fb2 0x1f940cf8a8119fa) (w 0xd2c52b8c6c82f7 0x2a0436982a909d6 0x67c1f487e51476 0x1f7c1be817b0fc2)))) (q (q (q (w 0x1f643ea81731482 0x5ce00d8079093a 0x5ce0b9830d0035 0x29042778a810551) (w 0x5cc00d8079098a 0x6c186819f0fca 0x1ce410c866282e7 0x18041d883110a8e)) (q (w 0x34ec49384c305d6 0x1ddc56184ef0386 0x5cc00d81930b6a 0x26cc232417b80f2) (w 0x5ec2da8aa11482 0x1e40b9801b0326 0x1c5a00dc01b061a 0x67c0cc4079833e))) (q (q (w 0x5ee0cf819c82e7 0x13b20c0c19f08ad 0x67c2744193833e 0x6660cf819a832f) (w 0x121a0cdc19f0911 0x67c242419d833e 0x8460cf84ea83af 0x116a15dc19f09cd)) (q (w 0x67c22e4405833e 0x11660cf845888af 0x234222dc19f0915 0x67c1e6445d833e) (w 0xf3e0cf83ce879b 0x225a1e8c19f07a1 0x67c4614465833e 0x121e0cf887a890b)))))) (q (q (q (q (q (w 0x23fa244c19f127d 0x67c263448b833e 0x131e0cf89ba898b 0x22a2273c19f0e05) (w 0x67c30744e9833e 0x13b60cf872c89d7 0x104a307c19f1121 0x67c3854413833e)) (q (w 0x18ae0cf8a588c4b 0x275a31ec19f1129 0x67c1c24643833e 0x660cf8018870b) (w 0x22aa331c19f1141 0x67c54a4677833e 0x1a360cf89f88d13 0x2e6234ac19f110d))) (q (q (w 0x67c47646c5833e 0x1b6e0cf87248d9b 0x1c8a370c19f17b5 0x67c37f46ef833e) (w 0x1bde0cf8b8c8de7 0x322a37fc19f1619 0x67c4714703833e 0x1c460cf8bf68e17)) (q (w 0x12020d9c19f0365 0x67c2214481833e 0x1c5e0cf88da8887 0x334a391c19f19b9) (w 0x67c44c4725833e 0x1ca60cf8cd68e4f 0x255220dc19f0835 0x67c472472d833e)))) (q (q (q (w 0xaa60cf82a88e5f 0x1382398c19f1415 0x67c63944e1833e 0x1eb60cf88b28f03) (w 0x222a3f6c19f18dd 0x67c4ba4847833e 0x67e0cf8cae90b7 0x2be2435c1ed0909)) (q (w 0x276430148738a56 0x221e35f840490f7 0x9165e982450f15 0x115a370c6e10f75) (w 0x1a8c19b488b921e 0xe840048b5c9123 0x224e1ee83db06b2 0x5ea3a2cc030e89))) (q (q (w 0xe1c47d489580f6 0x22660138cf8912f 0x27bc318828d1785 0x22860338186913f) (w 0x11d623a84790d39 0xf7223cc339079d 0x252c59948a98122 0xeb42be48ab87b6)) (q (w 0xfb436986fb0422 0x178c2958ab69167 0x22c1e748c38bce 0xab418680d491a3) (w 0x128410840d58bc6 0x96c29948d987c6 0x14004811691b7 0x1904369819291bb))))) (q (q (q (q (w 0x23960fe824891c7 0x13400b81fd1195 0x664126824b017e 0x9f4325862902f6) (w 0x232e2b381e2809b 0x27ba476c5671639 0x24b410848f58b7e 0x27f412089ce91ff)) (q (w 0x242e2ae8b728483 0x1952487c2011421 0x13418d465591ca 0x352026c691063a) (w 0x118c2f3836d0412 0x1b4a06ac2d108ce 0x239615d82099a26 0x1f8a489cb7f0165))) (q (q (w 0x6f43cfc79f061e 0x4a406f89129257 0x239623788e49227 0x3272496c64b09d5) (w 0x178c427492f8122 0x252e48f84ec927f 0x2556033814f030d 0x2f924bac2f50635)) (q (w 0xf7a4d9c6450c46 0x33c4a649bb8e12 0x1aac1e649bd82ca 0x104413a46ab9326) (w 0x274635f84d2937f 0x1e824ebc41108b5 0xec41ce49dd96f2 0x1ac4325819893c7)))) (q (q (q (w 0x2d402a80748d63 0x27f44fa407587b6 0x27ae4fd8967066e 0x162c2b2852b142d) (w 0x27d661c8589139e 0x27d42c185dd0c09 0x246443989fa8bbb 0x27e656a85e690e7)) (q (w 0x5f2505c2d30bd1 0x81c0fb417d836a 0x27e04f81a8942f 0xf32511c1430f09) (w 0x159c50c46b18d62 0x27662df89d89473 0x2cb41bc813d0e65 0x159c54e47338926))) (q (q (w 0x295e2968ae49477 0x1a3c4738b8f0421 0x317c1f08d17063a 0x78c2b382410ad2) (w 0x27bc2e08a7f11ea 0x78a52cc631055e 0x170452c89670482 0x23d64f788f514fe)) (q (w 0x159c56a85c103c5 0x29662c285e70bbe 0x296e52c852d1195 0x297652c852d03c5) (w 0x178c3068d0f05ad 0xe2c18883370b7e 0x183604c83db142a 0x28561578b850e61))))))) (q (q (q (q (q (q (w 0x183c174864916f9 0x2e144ca8a6d91fa 0xcdc1c583c31482 0x9c450a85e30b7e) (w 0x8e4553823f04a2 0x2974476860d0b12 0x2964295852d14b6 0xc341398a6c94fb)) (q (w 0xf0c5208b85132a 0x2a9c2df83370716 0x2a0603d819894db 0x29f45368a150bc5) (w 0x162411c823f04a2 0x2974476800b0c1a 0x2964295852d14b6 0xec404e83da8c1b))) (q (q (w 0x16fc19b8311142b 0x2429586050c12 0x1f7448a87ba94db 0x16fc34f833694fb) (w 0x29f403b86050c12 0x9443068a6d0a56 0x162452e88ed14b2 0x285419b469f94b6)) (q (w 0x181430485bf061e 0x14ac30680090d3e 0x23b42c4825114b2 0x277a306ca5b14ba) (w 0x18242df83370762 0x183452c852b0c0a 0x183652d8a5d11da 0x119234fc4110339)))) (q (q (q (w 0x6fc4498a1580ee 0x132418e41bf96f2 0x69c03a8d130d0e 0x27d423180e3037e) (w 0x181c4398a41088a 0xb2c14482af03c2 0xcdc2c185c10bc6 0x1042ac852b0aca)) (q (w 0x10652c860d0c9a 0x310a03ac9190c0d 0x1d42ee88af0082 0x18342e085e30512) (w 0x10647a8a590a56 0x1d61758b850df1 0x2e140dfc3e116e9 0x259a165c04107fe))) (q (q (w 0x17061fd858113b2 0x1be22eec2890bc5 0xabc03a460d85d6 0x30c430385e307fe) (w 0x1d602082cb093a 0xb2e2968b670bd1 0x17fc16585dd03c5 0x32845ba42cb8c02)) (q (w 0xf841ff82cb060e 0x15642c042cb8b82 0x1776618887a8b83 0x12742ee42cb8596) (w 0x1468542cb8596 0x10616580408bbb 0x22c2165c49d0421 0x5ca2f4c0e5036a))))) (q (q (q (q (w 0x6be0d780811842 0x21ce2bf8d130df5 0x104c3988943119d 0x224e35f845690f7) (w 0x183a2fbc94b0bed 0x165c27648b18d7e 0x1aae1be86aa8b2f 0x1e4a467c8eb0825)) (q (w 0xffc2c448f5861e 0x1e4c3a2819893b3 0x6f447a87d693eb 0x2966251819691eb) (w 0x1e4c47a80e30c79 0x27d252dc13d1a06 0x5d409949f591ea 0x66403b89f50162))) (q (q (w 0x340c09e879311ea 0x82c3eb88f7006a 0x2ea4faca5b125a 0x4e252ec81516de) (w 0x23dc01a8a5b13ea 0x32dc0f140358fae 0x4cc4fac0dd02ea 0x6640b9807701c6)) (q (w 0x4ca52dc13d11ea 0x8c4fa4a6d8046 0xc7415781390276 0x23d452d86410d0e) (w 0xcc01a8d030f26 0x134201ac7d711ee 0x27d60718023191a 0x66410880771919)))) (q (q (q (w 0x1a1c347864111ce 0x27d409c82af063a 0x5e4304881b0946 0x203409e88f502ea) (w 0x27d647b803302b6 0xc74434c86902e5 0x4ec09982af01c6 0xcc09e88f513ea)) (q (w 0xad430c49f591ee 0x27d43c94a5b9842 0xd43eb8d0305c6 0x1f61be807c806b) (w 0x32a24fac04d09d5 0x73c01a4a9585fe 0xabc0718486953b 0x1e4c47a813b0266))) (q (q (w 0x17e440c4aa580ee 0x2ade09c82d5155f 0x3643e088f5023e 0x2a960e78039154a) (w 0x2ada56ac37718cd 0x1f0447a8aa50046 0x162a552c039039e 0x100405d45258a4a)) (q (w 0x3640c3440180e2 0xc742f38916956f 0x2b540594ae591ea 0x1a3c473819307c2) (w 0x36408f802b15ca 0x83c09d813901be 0xe40e788f50416 0x14345724ad5954a)))))) (q (q (q (q (q (w 0x23d418e857f055e 0x1b644a186df0d22 0x2b5405c83e11112 0x2a943c98039039e) (w 0x4cc07187ec95ab 0x37c3fd86df0c96 0xf845bf83ff1112 0x2b5440a8b6f0172)) (q (w 0xe40ef81cf11ea 0x338a444caa50f26 0x11c0628c550c3e 0xa7c15082110026) (w 0x19cc473817b02e6 0xc74343868f0c82 0x2e423b847307c2 0xb5410580e31032))) (q (q (w 0x203c09d8133055e 0x1f0447a87eb0f56 0x1e4c01c81cf02da 0xba009c889154a) (w 0x1c4005833706d6 0x82c10380b100ce 0x37c01c81cf0256 0x1c44ac402f81b2)) (q (w 0x1fb2095c0b1042e 0x2b943fd86870c82 0xa4095820f116a 0xbc09c80e3023e) (w 0x1e4c01c81cf11ea 0x4c06c80df154a 0xcdc0158376805f 0x19c03881390016)))) (q (q (q (w 0x2e4059820b041e 0x4c06f80d9005e 0x340c01c81cf154a 0x4e41578c7c8027) (w 0x2dfc45a88150ff6 0xcdc01d80b3005f 0x47c11080630762 0x37c06c849d0016)) (q (w 0x23d403781850316 0x1f5c0098a951a06 0x1cc2095c1cf006a 0x78c47a8bad122e) (w 0xec60958013039e 0x1114149812f01ad 0xec401d83370896 0xefc033800b04c6))) (q (q (w 0x78c06e8189030a 0x1f5c0098a950256 0x842095c1cf006a 0x22c243412f90f2) (w 0x4bc1f083dd0ff6 0x340c3c988f5055e 0x4ac24e802b01c6 0x2a540e780350312)) (q (w 0x78c5d387d70026 0x4c54a818500de 0xcc0e780350fae 0x223c3fd412f8256) (w 0x244c24e88b5102a 0x78c037818b0166 0x38c09780df01ba 0x2a54681879311ea))))) (q (q (q (q (w 0x73c01a87d70026 0xba097c12b0066 0x1bc0c580b3093a 0x23d406f80dd03c6) (w 0xcc0978133039e 0x1f5c0098a950256 0xc72017c1cf006a 0x2a40f18bad122e)) (q (w 0x364343818500de 0x5ec47b811f0c82 0x73c47a80e30046 0x4c54a8d030f26) (w 0xd601780770fae 0x73c0c280a90265 0xbc3eb8013152a 0xfa452e4035806a))) (q (q (w 0x23d45ba412b87c2 0x84402686de825f 0xcc04a87fb0256 0x23d43f587ab101e) (w 0xec448429380ee 0xfa40958815015e 0x2c04887fb025e 0x1bc0c5849d0526)) (q (w 0x37c06c80dd03c6 0x1e4c0178a9d006a 0x73c0098a951a06 0xbe3b080138fae) (w 0x296a01ac54b0bed 0x18f439882f105da 0x1dec0a180af9856 0x17a4095c7610026)))) (q (q (q (w 0x23d43f587ab101e 0x2043a287c103da 0x1cc2097cd030f26 0x112455c429391ea) (w 0x25bc43088b512f2 0x2572176c3931726 0x204c37b80af027e 0x203c244881b05da)) (q (w 0x13f447a87eb0f56 0xac40f685e90ec2 0x4c3bd8293056a 0x1f040f685e90ec2) (w 0x21c040874500ee 0x340c3c9808b0ff6 0x1f02009c12f101a 0xba009c013122a))) (q (q (w 0x1224398877b056e 0x2c82017c7c111ea 0x22d41ed83dd070e 0x1cc415b812a815f) (w 0x23d43f587ab101e 0x4ae68187930f82 0x20340578bcd155d 0x22c04087fb0256)) (q (w 0x20443e088f500ee 0x206c68187930026 0xadc2434013805e 0x203c00989f4805f) (w 0x1e4c47a87eb0f56 0xfcc10840139a06 0x4c3a289f48257 0x1eac4078d030f26)))))))))) (q (q (q (q (q (q (w 0xa4a009c8f50fd6 0x186a009c013055e 0xfa40c9412f84f2 0xa4e0f08c4a84f3) (w 0xbb62c2850d1101 0x77c2ac8a7f1795 0x253c31843b189ea 0x179c14689ee877f)) (q (w 0x29dc512428d8a42 0x1d1604b83dc8d1f 0x1d861748a650931 0x111424780d3085d) (w 0x1dee496819881a7 0x28823d5c38d178d 0x22fc24d89c7085a 0x168c22588b48f83))) (q (q (w 0x2c0af80d1013a 0xf5c1ef87c1091e 0x112c17285a281a3 0x271c53b83371696) (w 0x123c068809b004a 0xf5c1db83df0f82 0x794333824c81a3 0x15c45f89c702bf)) (q (w 0xf7c03b83d701a2 0xe061d2838081a3 0x123e235846d0d39 0x199e214842704e1) (w 0x183a3e0c4af16e9 0x203619e87fb910e 0x125a206c40d0301 0x1f92408c49316ee)))) (q (q (q (w 0x156c4f548198572 0x246435389769037 0x1972353c3fb12ce 0x32c32b465d875e) (w 0x11e623c84668caf 0x237a43cc1cf16e1 0x2182440cc39041e 0x39424348878726)) (q (w 0x4146224889856e 0x22460a98184911f 0xf42489c8b51319 0x1ec24249178116) (w 0x263615b82a092b3 0x136a44ac1b91129 0x1bca445c0f51116 0x23bc62b49eb87d2))) (q (q (w 0x2dac22c48ef8636 0x27d6184890d1a3e 0x10ca510c61f091d 0x31ec18d4a25888e) (w 0x297651285e294b7 0x245a532c3910a8d 0x1e5249ac7ed126a 0x1e8c17a87a311de)) (q (w 0x55c45048ef8ee6 0x29fe0d58b0b170a 0x13d254acb8916e9 0x1f254ec719072e) (w 0x280c2b4407d8946 0x2a961b2890e9407 0xf72557c00519dd 0x27c256ac3df075e))))) (q (q (q (q (w 0x65a4f8c1f919b6 0x11bc0c94ae588de 0xccc20e8b2c95d7 0x1061e2804095f3) (w 0x168a490c0951241 0x2b8a586c5bb0846 0x72c4aa4ae3896e 0xece1de83b292ab)) (q (w 0x26f249ec93d19fd 0x6d444449bd8012 0x1ca60c887289113 0x244a566c3331599) (w 0x6dc24049138666 0xf6199803c836f 0x32e2240c5650c11 0x21c40bd4b0f8646))) (q (q (w 0xaa62e682a890e3 0x35201ec4030079 0x2c2c47740d58212 0x6be0d7819891df) (w 0x15ba588c37910b1 0x15be5b989cf1406 0x273e30383bd154d 0x2902501c2b90f15)) (q (w 0x2caa590c01b10c2 0x17fc24b4b57916a 0x2ba41ed42e385c6 0xdf43ec4ae990c2) (w 0xe6e1d7839a96cf 0xebe02b805b117d 0x2dae3b180e50f85 0x1ae245bc377116d)))) (q (q (q (w 0xa8c1508b7184ee 0x2df60de879c96ef 0x2e360d5818b1615 0x1eea5c7ca030f41) (w 0xae442548199032 0xaf434a4b918f96 0x1e843ab879d0e76 0x212a15ec7990f16)) (q (w 0x27ca34ac8090f02 0x6624f9c5b30486 0x3fc42e48e391c6 0x2e660e78d3290bb) (w 0x2f0e3ce808b1009 0x1f9a06bc0ff01ad 0x2e0a5e6c77705ea 0xb0418e4b838b7a))) (q (q (w 0x1b0e361869703b6 0xf5624c83d50935 0x115a5e7c395114d 0x2e1233dc2a30cf6) (w 0x167c22c4bd38622 0x1f1c07a879897ab 0x2f6e48e818097b3 0x2fa601981cd0265)) (q (w 0x215c1d383210709 0x64c1f284a6870b 0x33cc4cb4beb832e 0xcda4cbc34512ce) (w 0x1f5a240ca410902 0x22425f7c46f178a 0x22c4577489181b2 0x2fc618687cc95df)))))) (q (q (q (q (w 0xa2e09c828b0265 0x1325facc2903c5 0x20bc3f9874d0372 0x33ec47d41b98f66) (w 0x7243a84bf7915e 0xe941d5853c97fb 0x206e19a881a874b 0x108c2d182830bc5)) (q (w 0xfec4b388bf0b6e 0x22ec2bf42838726 0x78a1b4c36706d2 0x16cc33f8c290512) (w 0x300e25e8c349177 0x302e0e381c30ea9 0x22ea611c46f0cc5 0x70c24548bb93e6))) (q (q (w 0x30c62e088de985f 0x101c37283b70925 0x239261acbe1084e 0x4040d44c3b8946) (w 0x29dc4564c458126 0xccc5da84231696 0x312e03d804c9697 0x315641f82f50efd)) (q (w 0x207441883c1101d 0x1ec3ce43c189f6 0x1eb45de44fb8e9a 0x20762da89ce901f) (w 0x1cfc4e7cc4b09d5 0x1f6c3c687d30f4e 0xab42ce85e298af 0x178a2cec2d1020a)))) (q (q (q (w 0x1c2ce8273050e 0xc341688105055a 0xa1e1f9873e84e7 0x2cbc2f1844f066d) (w 0x27c456a81370b3b 0x7d401282d1020a 0x9cc00f802d03e6 0x10140738ba0803f)) (q (w 0xf8435f83dd0672 0x5ec03b8663158a 0x1d746708bd70f1a 0x192400f830d0fae) (w 0xc4400f8cbd0c1e 0x961e28074803f 0x258a016c07b0ea5 0x33ac00f40e78046))) (q (q (w 0x4de1648c96803f 0x1bc0598aed1169 0x7cc16681e283e7 0xcc1888b0b026e) (w 0x4140d58bd3012a 0x4de4b38a9e820b 0xdda0f9c23b1a51 0x266a01bc349006e)) (w 0x1f58226 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(7,1188999232510689289),(9,14362787926),(12,846849518089030855946956030024),(13,1094496220117393614),(15,136903090692231),(18,1139547611097325726),(19,14429577351),(22,1134986279256317967),(23,2029285980340234665998),(26,563013732679901244),(27,8560226112736668622983),(30,8892249488366194991249),(31,900821639964467334),(32,139104932995279),(38,130869909619354619324129294),(41,6494024117452704669832),(57,111611974123661),(58,9335174030109292347470),(60,4464634533977927385120),(62,4612167953620597465105),(79,510079659085119510680716787846),(87,8523382166934332252302),(104,73450766932766704241557702),(105,121510397894811),(106,9187559539076192723097),(107,64987511238522682488291475),(109,64383048328715367900954771),(115,114363102060679),(130,932345738448396321),(134,118209782145162),(140,963870386419859607),(142,9335146994218279608473),(149,1585329197415661585),(150,4612194984015327363104),(151,282280554353289553171869614098),(155,614091105900292572029103235270),(165,34457706651298199509360650),(174,102815008776326),(175,1368078),(176,842260002139848737),(185,1288047087694594070),(189,1288047087694561294),(190,5801363412875189371982506428194841),(192,1540279456911474758),(193,6715299469140554866704),(201,193519952724000),(203,193520221224992),(204,1288047087694594062),(205,1558296054712582170),(206,1558296054712647706),(207,136354878382214),(209,963870386017198219),(214,708176662587380121594640662619),(215,7890565457472276351062194079899674),(216,34760307072599182939512861),(217,130869503854033742759862286),(219,50033617788953),(220,15975961310915394265102),(223,14026506272),(224,86871888756769),(226,86871620321313),(235,1558296054712647754),(236,111234457600773039487164461),(237,14905419600110310195234),(245,11437526317883373985814),(247,255045873673483131460744527882),(248,10847144912192706764806),(249,8707921659766699933834),(250,968389382498607239),(255,1139544312226996437),(260,353),(262,508966138500546592),(264,193520221159456),(265,16712106153),(271,1342130966025822218),(277,196825936879654),(288,1121528813870252205),(290,963870386419859479),(300,16107577488),(301,128107534688406),(304,1378164161628233746),(314,50583642456090),(316,1585329197147611168),(319,14020966716625668972576),(321,75264598474127206478651599),(323,102264245985361),(325,815239503753166984),(326,136905372786869),(328,134706416558269),(329,9335174029561348718773),(338,297137346941367964621597106216),(340,126456119214201),(345,123617129618052973334986786),(349,193520221225040),(350,614090803521047510010643480606),(355,614054529363309102598229131288),(357,193528878202912),(358,6752269527285920612497),(359,136905372393641),(365,136351858475160),(366,3449203),(369,9335156003616356540603),(371,1080990366620844071),(374,72846488431799449416040480),(388,420),(407,14499591248083033849922),(415,2028466291749552967052931537059858),(416,12027664488512367419398),(417,12027736546106405347334),(432,59485386977857125842259524010826317858),(436,34155438284886498997313550),(448,12175256457150223441930),(449,262473514573395310948597170186),(450,55497419007054343473973257905663180870),(455,9335146996416430424203),(461,1053962173599563979),(463,8966171583096624423118),(466,199018785939533),(471,986403230782185611),(472,1139543762806472873),(473,1090001416650145997),(479,9187564043223025680528),(480,1666464917665529957),(485,12322906976431257542726),(486,1504246261309063182),(487,1504246261309030414),(488,1504245711217672206),(490,8929210537655118545042),(507,76473708761179823164465352),(508,579421832554398342737652990090),(512,72845344589573134576918664),(514,1540279456911376406),(518,465522895143708307142464802077541291606022),(521,424),(523,117112015798416),(524,12470512451469814947858),(525,188030850195478),(542,61479310120983581664321861974965420066),(545,2515318406800869481699317691990048),(552,9003002017000365203609),(553,76473708761182573486997692),(555,1540278906820018198),(556,1540279456911474710),(557,1558295504352788506),(558,1855549574514081824),(562,17594266599438),(564,136351656902713),(570,15052993573043099418649),(572,12323393397626606575630),(573,136351925338201),(576,9335137985368885264541),(578,171154380106678286),(579,252219173399347214),(580,8388870173),(581,50583440949280),(583,15052993573043837698114),(586,8117553796212875042955),(595,15053106169082238533698),(598,15052993575241854238749),(600,2515266406971510306941989988876316),(610,1585329197147226129),(611,563016481593032760),(612,10201727009),(613,465521373494125413362618785932),(614,106394622792062421254275089),(615,8892389092256384262289),(616,3394561215127013769238),(617,12618090910408166268998),(618,23878351220444054044270614),(619,10551947455322220896270),(620,12322888959833657655327),(621,10551929453568162258958),(622,43432857034774),(624,136355549855927),(627,30790016974870),(628,66528238829624),(629,432),(630,416),(637,1080950781652107279),(641,36573843430029008950460454),(653,13282160193960348811304),(654,13282196222757367775272),(655,1396182408629731369),(657,136350046027809),(658,1085494517749383337),(667,1117024664621293736),(682,277331515939561726010775109666),(683,2515288693821595256373964144181282),(689,1058458625931436205),(692,1121528812594897041),(694,9335151511563211866284),(695,623997044398305785206686482577),(699,100954161428869262558674958),(704,1139540462124204220),(710,8892393620597372199057),(715,63779392602162),(718,1121511219872071829),(719,136353804386393),(724,13872496542212319518776),(727,13724918087124272185396),(728,1117005962520485920),(729,1139547611231649980),(736,9335137998013873062076),(738,9150688575525389566132),(739,131955220938833),(741,136355885326525),(743,100066161770529),(745,139100906021032),(747,1085494517279621265),(750,70730204160229230425260167),(752,1121530463137374361),(756,30239120154649),(763,68727262249020),(764,8120623136),(773,76472638732920062094139546),(774,12684034080),(775,428),(776,14351864145614343323654),(777,8486466158039661658246),(778,14499438098204019736582),(779,1139547611298504891),(780,14315123789751604543522),(781,282280554021248159845097685010),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3449143),(786,4280162589641406038090),(787,176478596423718),(788,3547439),(789,846853145309220565352855535686),(791,2203913),(792,136905372786872),(793,3350797),(795,3514641),(796,3547409),(798,17594266632214),(799,3350811),(800,3383583),(801,75264524642054433703165984),(804,3514655),(805,3547423),(806,139104932503705),(807,27649343520),(808,307039355139001662269479469084),(809,3187015),(810,6125540270296067348021251699720226),(811,120960977133715),(812,3186987),(814,7564079388915934544008),(816,3350827),(817,5906235424),(819,8080642294215360282803),(821,508963937866530830),(822,1751962930699984914),(823,14315123807345938333762),(825,3383607),(826,75264192078219908173053974),(827,6912786470),(829,26297162157928486757777430),(830,3547447),(831,139104933011640),(832,13872496542763753201720),(834,10551929453568162258970),(836,7785570386),(838,4464634540574997348384),(839,8670956116774760177821),(840,3547457),(841,3318087),(842,9150666037728257966112),(843,14942313105852063088706),(844,396364600662482975),(845,1117010367814959136),(846,15052993570294320398402),(847,12765664863547799822362),(849,132505983885488),(851,9335137998014544224463),(853,37783101309053013345296398),(854,481935193277063182),(855,3514703),(856,24181431311140196295327758),(858,8633913946610403524687),(860,34456821063449881121734662),(861,156547503123609431374476603121202731696160),(862,34760011924706101771370518),(863,3514711),(865,29231370927457706375785904184748718557442733260832),(866,450585),(867,264946977058585738679398121486),(868,64985297241889629805297678),(869,3514715),(870,360331405865336846),(871,1040449725516931207),(872,76473708761179823231574216),(877,68727262249052),(878,986403780672577675),(880,69520097636378601300557856),(881,3449191),(882,941365585442832528),(887,563016481593065532),(888,3416427),(889,68727060914256),(890,132506990485703),(891,344102),(892,4026990624),(894,4612194984015327526972),(895,3800421136337516027918),(896,1612425572171702342),(897,50032946708506),(899,3416435),(900,70730204160228680669446282),(901,32987429388305),(904,30788406132753),(905,175925551767584),(907,189168778616193038),(908,1040449725315760270),(910,8486488679886492393677),(911,86441553801710807428620317),(913,563013732679901276),(914,10552375358859539374102),(915,66527433523256),(916,10552465453941830967318),(917,64987437370481044064665735),(918,508963938403745824),(919,37783396492987540009615392),(920,458784),(921,42041298039091981039655947453574930446),(922,8634058125577939419334),(924,113262181203983),(930,936862535235395729),(944,579422437386157457088412221594),(957,17594266632206),(958,119857237147681),(960,62128313196576),(975,16241279006),(981,8670960626971792859293),(982,66528037625936),(992,68724845707293),(1014,1288072926284996630),(1021,48384350666774),(1030,463919145969901590),(1031,8486213909175555719201),(1032,66499000698567076326113426),(1036,136351925583929),(1037,9187564045424532250829),(1038,1139547611231527100),(1059,66196141802109452939427862),(1066,133605361377478),(1067,1504246261309063238),(1068,1504264403250921542),(1069,9335043359741414146080),(1070,64986551913254707258335368),(1071,113813010628689),(1072,113813011112078),(1073,14430126151),(1074,166029074620433),(1075,3383655),(1076,1445673074652561430),(1077,3800276994757939609614),(1078,1117019161626460249),(1079,626446022704158281875865084041),(1080,270233571908829198),(1081,7584153680),(1082,770202407363797126),(1083,1058459725644046478),(1084,7416298266895443984529),(1085,544997683292143648),(1086,3449209),(1087,4464621029226359226400),(1088,1139543212648169641),(1089,3383599),(1090,1657386792527921231),(1091,1058466322848489614),(1092,30238650343438),(1093,26297162157928485549760526),(1094,2892063),(1095,100615582834826),(1096,56826413324833400894414988),(1097,1932092074401251350),(1098,157232243326993),(1099,8523382168583667310797),(1100,1040449725315276938),(1101,36573843362457421347078166),(1102,562999986569347103),(1103,9298280542513911357651),(1104,66496823744058005491163275),(1105,139102986313901),(1106,1080950781651853342),(1107,986399382491603083),(1108,936862535235281035),(1109,8523382164735309004942),(1110,1058466873409683663),(1111,118211460325511),(1112,343),(1113,226506979254304),(1114,116562259992721),(1115,4787223137138765071650748412035208),(1116,954876934080757899),(1117,139104933011676),(1118,166033168457770),(1119,986403230916870298),(1120,1585333594590093344),(1121,1121528812528042168),(1122,114363101986887),(1123,118210990121095),(1124,1657391190909968463),(1125,1139543212782157992),(1126,9298244509318241714379),(1127,335),(1128,1504246261309030431),(1129,1094477525801844870),(1130,1396182408629731366),(1131,118211527385238),(1132,1585317101915709472),(1133,8855486620552029077654),(1134,963857191877664907),(1135,1139543212648366288),(1136,1139547611231568050),(1137,3246987262537337356302),(1138,66526628208720),(1139,3514721),(1140,2892097),(1141,3481935),(1142,1139543210836074669),(1143,9298140884740269309982),(1144,86322065752154),(1145,2892123),(1146,14362001441),(1147,102814874558598),(1148,87421711769734),(1149,1040449725382910154),(1150,1139531116141191322),(1151,184174372323360),(1152,3481903),(1153,32987899232270),(1154,9335146996416699236506),(1155,11843201539279130247199),(1156,127008023109782),(1157,9187564045425672847533),(1158,3449175),(1159,297137347494716231541116469282),(1160,3088727),(1161,1040445326866129038),(1162,6912663566),(1163,1504245711217672223),(1164,139103053766856),(1165,1117010367546597430),(1166,2892119),(1167,3416445),(1168,1085481323139833991),(1169,23689740302),(1170,12215115830),(1171,9335151499467107565724),(1172,120410952876179),(1173,16241279009),(1174,287),(1175,62871780292669494613074056),(1176,968388282987126926),(1177,139104933011688),(1178,2914918868503589281814),(1179,1139543210634641553),(1180,121508719665298),(1181,7674777888648294695046),(1182,990912328639283339),(1183,1099011362334376050),(1184,8892371089404626256054),(1185,3481969),(1186,1085494517682479240),(1187,1135039063399211180),(1188,131955691233424),(1189,381),(1190,8634062630277010899082),(1191,101716705247376),(1192,1035947773277192231),(1193,7674750867052342616200),(1194,8117283551094550700171),(1195,113812742193233),(1196,171154380106678289),(1197,129206173646957),(1198,264949393987766173110248816646),(1199,837748151007035408),(1200,9298275992726473170974),(1202,136349642858551),(1203,132505379938511),(1204,8486430102296889712670),(1205,196819494158391),(1206,1103514963975757970),(1207,1058466322848465038),(1208,175929981067296),(1209,1139531116543705242),(1210,175930249314333),(1211,1139544862318485724),(1212,1139531116342493384),(1213,986406529451647123),(1214,1094495670428459155),(1215,1049465171377447046),(1216,1085497268072161425),(1217,139104597278893),(1218,1058466323049865370),(1219,1139547609218121885),(1220,14020088508102268911676),(1221,16712106089),(1222,1396146123604959254),(1223,118211393167510),(1224,1094495120404332698),(1225,1657393389933256784),(1226,114363102093451),(1227,8892299034010014261387),(1228,9150670557827942711496),(1230,121510196502728),(1231,1135044011537268948),(1232,16710967353),(1233,1121530463741853896),(1234,936862535235395735),(1235,28521611278),(1236,1035911480870232088),(1237,932353984919879819),(1238,133605361377430),(1239,1139539913039519931),(1240,1058466322915647686),(1241,10588822942266880737311),(1242,819734300642762767),(1243,409875946682949654),(1244,76171514199766513923891408),(1245,8634058125027579117706),(1246,8634062628076712550547),(1247,517964540790104090),(1248,481935743771099215),(1249,68725584314442),(1250,1666468766894940242),(1251,127007620407462),(1252,1441220603993653277),(1253,1040449725517127830),(1254,1630371792169033802),(1255,3689646071011162185745),(1256,15827824379233628250182),(1257,68725584363552),(1258,118211594346675),(1259,12765664862997775466522),(1260,1085497266461343889),(1261,14430126215),(1262,9335137963375833579550),(1263,114363102478471),(1264,968389382498762887),(1265,995415378242396298),(1266,8486466158589753508040),(1267,202317723697231),(1268,9335151511563212128460),(1269,68727060914255),(1270,1058460275534078091),(1271,136905574195431),(1273,1139547611231649965),(1274,8080367507011749019670),(1275,127008023134415),(1276,1121528813937361065),(1277,1121528814205788361),(1278,1121528814205984976),(1279,175925551693849),(1280,15089999657227509891106),(1281,819742001720664094),(1282,16617114724944771795730637837180223498),(1283,1094501717474189519),(1284,233653805088848),(1285,1121530463204581529),(1286,72846488431799447536992288),(1287,767614104159990935534109646886),(1288,297137347494716228791800496162),(1289,138553096110173),(1290,78617229123606),(1291,101717040750726),(1292,1121528814205796553),(1293,1548320),(1294,1139544860908806301),(1295,14428987415),(1296,2028461339989100619057313886584838),(1297,9150287688078612226075),(1298,1103514964244193426),(1299,114363101405199),(1300,12483543073),(1301,2068998919981883390543564107759622),(1302,9335174027361318961352),(1303,10552235715936553009183),(1304,14429085719),(1305,16711065657),(1306,1139543212648267957),(1307,9335169527061367455956),(1308,9335174030109359808685),(1309,1139543211641249949),(1310,931039717331005828323848421448),(1311,118211594150041),(1312,139103053611165),(1313,76473450484245341574242449),(1314,1504264403250921486),(1315,14020088509751939129436),(1316,1089990971021230278),(1317,1089998118048161993),(1318,132506990485680),(1319,118210788843673),(1320,122106119917489475364913186),(1321,127008022667399),(1322,931043344219167655751412547668),(1323,136905372278937),(1324,1585335794418778144),(1325,11807051246232075632672),(1326,9187568539678109270162),(1327,8892371093253520957623),(1328,1058466873409265803),(1329,1139540462862295195),(1330,1062978718434410635),(1331,127008022642823),(1332,9335137998014275797193),(1333,62476231120297846563851675032787419202),(1334,5903647235703502340231),(1335,63475173277808086433841299),(1336,8929215044004330766538),(1337,1085496716705276043),(1338,4612231004563861405727),(1339,121510733349021),(1340,136904768422005),(1341,127008022716551),(1342,126456320933902),(1343,8117409652433872838689),(1344,1288047087694594065),(1345,12618090908207934595091),(1346,1121528814004502732),(1347,1585335794150318160),(1348,1135044011537268957),(1349,9298280542513911357661),(1350,117660227412057),(1351,1094495670428213395),(1352,1139547609687875765),(1353,1135044011537080521),(1354,9298140884735168348190),(1355,1117005969499996192),(1356,1612416766616059942),(1357,136905506611381),(1358,8929264581400738250891),(1360,9335174031210683146397),(1361,9187239745015581425809),(1362,297137347494756763937762803746),(1363,1139547611231781052),(1364,113260302041103),(1365,1121529911972421813),(1366,53199119357155448965939336),(1367,1035945575932190859),(1368,9335169527061702738093),(1369,1085497268072161446),(1370,1058459725174284427),(1371,66496823744058005826723980),(1372,69521130735134064464044180),(1373,194071386488912),(1374,986399382491603098),(1375,114363102224523),(1376,6789122481387425939603),(1377,121510666248348),(1378,3506207),(1379,517249969341432039186687935647780430217282),(1380,1121530463137751250),(1381,1058460275534192779),(1382,1121529913986040021),(1383,1094495119531794579),(1384,1135024762164027481),(1385,76171514199766512648708300),(1386,113813212414094),(1387,851282596369686674),(1388,1139544310817661106),(1389,1044962121035997319),(1390,127008023109779),(1391,64987621946012021447401622),(1392,21476384800),(1393,9335169527061702992077),(1394,1585333595462623264),(1395,136904701190297),(1396,1067469673812541582),(1397,1585333595127021600),(1399,517963990832963606),(1400,5903674262249538740366),(1401,1585329197416046624),(1402,118211594543305),(1403,1094495120404373705),(1404,1139531116678127770),(1405,139104932528309),(1406,1139544312226742453),(1407,56825306493165181198278796),(1408,116008611299462),(1409,116009685147786),(1410,118211392749703),(1411,262473513392650549699564290058),(1412,6973711533054328791094),(1413,10604478497),(1414,1139544311086096562),(1415,2332724718724998253256490438705158),(1416,1504313883555913798),(1417,1441220608355901472),(1418,122407096840658888262115334),(1419,188572150399007),(1420,262466865186225991416331493382),(1421,120960977551507),(1422,1085497266528559277),(1423,936862532349649030),(1424,626471110276386791330766102670),(1425,76473081472792229632860314),(1426,986375190215745566),(1427,1040445877024710791),(1428,936862535235281031),(1429,968388282986668167),(1430,1139531116342476954),(1431,136903225057464),(1432,1085481323207401670),(1433,986402131471908998),(1434,9335047917225635365071),(1435,118207768813703),(1436,491576),(1437,76171182131344440615600298),(1438,11031603344631304355874),(1439,113260301500449),(1440,986402131404865678),(1441,7711644334306893152404),(1442,463901000336613398),(1443,1040449725651321031),(1444,12617969311018801094687),(1445,4929207431702367910972120286478471),(1446,1121530461661241528),(1447,133055739748507),(1448,8523328107792261324935),(1449,995415378779332754),(1450,119859250954333),(1451,968390482009923719),(1452,1139543212648366256),(1453,8855491084563197567006),(1454,7933045807683017572498),(1455,1085496716369961130),(1456,1058466873409249419),(1457,1139544861982433437),(1458,1094495670428688586),(1459,981886980529446987),(1460,113809252556943),(1461,8043600154838469697559),(1462,1657391190910009447),(1463,132503232192657),(1464,34456821085967879258587142),(1465,1121528814205984944),(1466,6174670880),(1467,6287829247410280234767445055848454),(1468,9335174030106943537182),(1469,1139544862318485692),(1470,131951999451169),(1471,132505379938449),(1472,990912328639144093),(1473,1139544311152943261),(1474,10604380193),(1475,12282216478),(1476,1135026963468754974),(1477,206716307021912),(1478,8117414156033902870561),(1479,1116992773749678110),(1480,1117024661197946937),(1481,1058466322915647630),(1482,1044936279223894046),(1483,9335151509361906786461),(1484,7932807100959110078600),(1485,136349643120727),(1486,1053925882802675799),(1487,1058472916629209118),(1488,1499166),(1489,1080977172481056822),(1490,129206643695786),(1491,6789217058629136621704),(1492,927841589400092687),(1493,12618469225971206258775),(1494,9187293788211378331784),(1495,87421443301514),(1496,614088687900872197106937569428),(1497,1139531116342124698),(1498,1058466322848104590),(1499,599232500292500697545736077446),(1500,9298276032309361516649),(1501,1085481323139948679),(1502,126454441230369),(1503,9335151500564874297500),(1504,8671005660219421343883),(1505,1080977170870697999),(1506,133605361377415),(1507,990912328102273181),(1508,1058466323049701515),(1509,9335169527061367193780),(1510,138550948626493),(1511,986402131270672523),(1512,1035941176207327271),(1514,103372308125965243355119638),(1515,963872585443115031),(1516,8486322015906839584791),(1517,1589819052812550214),(1518,1117019163639873575),(1519,1085481323140030609),(1520,1094495120404390089),(1521,355805263430934550),(1522,11437373169657520111647),(1523,50180385245267462592221979176201240582),(1524,5866753748655930482823),(1525,1010265462141132818458998226976),(1526,968358042658816138),(1527,8966104010404878295129),(1528,133053457252406),(1529,1117024663345430617),(1530,1139547611231322284),(1531,1040449725382910150),(1532,131953811923116),(1533,72543223797119520225738892),(1534,136349106503713),(1535,136901614207129),(1536,7933045807684426907800),(1537,1139544310683238557),(1538,1360250921812328486),(1539,114363102445583),(1540,86871821565985),(1541,10470228001),(1542,1040445877024596103),(1543,1058466873409659027),(1544,113813010571345),(1545,1058466322915647623),(1546,1085487920612253835),(1547,1121530463808970936),(1548,9187564045424129376432),(1549,1139539912234213546),(1550,1085496717511073962),(1551,76473708761182573487063239),(1552,117570471175457090184601610),(1553,66526292607008),(1554,9335137998015349203089),(1555,9335137990317962666160),(1556,139104933011625),(1557,491552),(1558,136353804664921),(1559,50583440949277),(1560,9335137998015416565948),(1561,14942159955973921456143),(1562,8966104026352763650192),(1563,62871558931738411075223692),(1564,1139543212648169648),(1565,563016479982411856),(1566,129206173704365),(1567,1085466478122434705),(1568,72845455256526777952116878),(1569,139104060121269),(1570,5903674260600472608903),(1571,1515552),(1572,23690944544),(1573,130869909619354619324129297),(1574,6752323570481717518472),(1575,1135043460169924701),(1576,127558852329543),(1577,1085494517682217105),(1578,1135033560404377661),(1579,102265185763360),(1580,1135020366264647741),(1581,1612345297286586423),(1582,136902688047273),(1583,1121528813870096557),(1584,12282167329),(1585,122407096840658888262115343),(1586,1121528812259319953),(1588,127558851551271),(1589,65889777709046191922167814),(1590,12483493921),(1592,123616354679158742280585245),(1594,1116992772810154000),(1596,1135026962529230864),(1600,123616354679154344234074141),(1601,3948013102772724670478),(1602,123617277286604795088936994),(1603,12027736552154121953286),(1604,391843957598109727),(1607,76472675437228434505547921),(1608,309515236398254127625273671714),(1609,9297978718315480530976),(1610,66196547657538609962229900),(1612,76472675473257231524511897),(1613,6789217058629136621718),(1614,62870046285209169762017416),(1615,133605495578802),(1616,10470162465),(1617,136905506594969),(1618,1693419987324821559),(1621,1117005969499996217),(1622,7859141725703172726920),(1624,139100905865373),(1625,66498779238544706291048588),(1626,515043810768819082324989821067),(1629,1121528813870047385),(1630,10604445729),(1631,98967926169768),(1632,196819561537591),(1633,981897978128842767),(1634,1135043456009175133),(1635,1135020366264770638),(1636,1135024764043100249),(1638,1094495119531729050),(1639,66800715464475091397607563),(1640,70730204155700334916419617),(1644,981886983817388059),(1647,1080981568514555993),(1648,117660227666009),(1651,203417369329699),(1652,8929282597998270988423),(1653,118211393020039),(1654,1085484072322023622),(1656,72846488553444473883279498),(1658,133605092925590),(1659,7859263322892843270280),(1664,7637672709877644050571),(1666,8966158071747718054092),(1667,1067482318263410886),(1668,8966153565948933161160),(1670,8671010166567827783815),(1672,64078972100324597892792456),(1673,413),(1675,113259361976353),(1676,119857371365409),(1677,128653464518689),(1679,6174736416),(1681,1116992772810154017),(1682,1121529914053157045),(1684,8707921659766498492554),(1685,1080983771161509969),(1688,16926990787607296603275286),(1689,7932820613957418115208),(1690,1139543212648112304),(1691,1080977170870444062),(1692,1441288232415461408),(1694,981868287690743863),(1696,1035927979517337616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a082c10518c1 0x261211dc397157e 0x33b2139c0cf0196 0x118446184470716) (w 0xb4643d86628593 0xd2619c80771115 0x16ac274843f0be9 0x1a1c18b8a010d3a)) (q (w 0x15e428b8d130e42 0x39a43dcd130df6 0x172c2d1496387fe 0x23c0d445cb95ae) (w 0x2b5419b499b829e 0x2a7e1a78bf693e3 0x281c4b34abf8036 0x27e2503c01b157e))) (q (q (w 0xccc684452d8a5a 0x2afe0e5899a93f3 0x75a4f8c34f13e1 0x107c4f848f391e6) (w 0xf846094ad793ee 0x248e491812a95db 0x2f1a316c6150c59 0x232c4ec4bc78976)) (q (w 0x159c30448cb98ca 0x1b145f84bd38602 0x1cc23b6c76d0fc6 0x30fc4654c61856e) (w 0xf9434e48cb98ca 0x11d468f8663093e 0x236630788e711b2 0x9c2160c2c10e61)))) (q (q (q (w 0x36406e8761061a 0x56c0c5818900de 0x5fc09d4761839e 0x29dc45a803b0166) (w 0x73c5da8761096a 0x4fc308476182b6 0x2fc415a8619035e 0x1db43b0878305e2)) (q (w 0xbac157860f0c92 0x1dc3988c2b04fa 0x22c40380870102 0x24ac3fa84eb009a) (w 0x6be3f188310f6a 0x197c0ed81fd1809 0x18f4061845a97e3 0x2fc458a861d0187))) (q (q (w 0x1b2c29c83db06f2 0x2fc620989010c1e 0x205c48480d509c1 0x38c07580ed0f9a) (w 0x1db449581450c7a 0x14ec0cd40d5904a 0x12940a182490af2 0x76c17c81fd0402)) (q (w 0x183c3658bf11086 0x9f420989011286 0x20403b87311856 0x1340458807010e) (w 0x1ed449587f509d6 0x2a0a1c6831062 0x4ec01b82f981b2 0x19c21b83370076))))) (q (q (q (q (w 0x14345fd869d00e2 0x15f42bc81cf07e2 0x8bc17882350f06 0x15cc3b688310fea) (w 0x22cc20989431856 0x24ac39882af1a26 0x1b0c2208a46806f 0x22746028363091e)) (q (w 0x7f41618a590946 0x239c01b81db0286 0x247c20989010c1e 0x344c459868709da) (w 0x20943988c2b04fa 0x197c04380810c3e 0x201c0d780d51866 0x1342b980770116))) (q (q (w 0x20c449587f509d6 0xd9c33740378f6a 0x22d44398663086e 0x354308803707c2) (w 0x2040438807035e 0x13ac459804d0116 0x1fd43da85731a26 0x30a01bc92b1062)) (q (w 0x30e30786cb028a 0x2ae4237844f127d 0x24845958337102e 0x30541c388ab0016) (w 0xf7405e80c3104a 0x21241ff83db06f2 0x1cc4157876d006e 0x1d843f140d59256)))) (q (q (q (w 0x12b42508783104a 0x1db441887f50cde 0x30ac1758731055e 0x7bc28041439256) (w 0x18c4428883b05e6 0x11dc1b3884f00ea 0x354308861f0286 0x6441088663087e)) (q (w 0xc24371860f11ce 0xabc01b8849078a 0x2043988c2b04fa 0x13ac3fa804d010e) (w 0x50e41887b51256 0xd4415c82a90f99 0x48440b847d069e 0x1b6c42841218eda))) (q (q (w 0x2b9442785af00ea 0xfd419683ab0242 0x2124495836309be 0x1d61e2860f11ce) (w 0x213c4658a910fc5 0x18ac251885114aa 0x21f435f80371092 0x239c0cb849d0612)) (q (w 0x20ea090c92b0c1e 0x48440b834f09fe 0xea41fa832b06ca 0x1b0435b8075032e) (w 0x1844001870f0d66 0x239c05181911866 0xf1418486e30c1e 0x21241ff83dd0672)))))) (q (q (q (q (q (w 0x1cc4615827d006e 0x1fd402680870102 0x20c43da892b09d6 0x3b420240758286) (w 0x30540058b2b102e 0x2f406180d5104a 0x183c35f892b00ea 0xf7419c83db06f2)) (q (w 0xde01b884907fe 0x1ed427587f50099 0x24ac01b80771062 0x201c045804c806f) (w 0x1fd43da84eb006e 0xf3201bc92b1062 0x125c1bc849d11fe 0xb2c24940758936))) (q (q (w 0x1ac432083790da6 0x35603a813d0332 0x20c43fa87b5139d 0x1e7c01b874f1256) (w 0x4861d58556806f 0x17020a1c3e90f81 0x127442d41af9a6a 0x6be0d78c3883df)) (q (w 0xf2a0fec3471661 0xcc436842cb919e 0xd62d3803485e3 0x1d52195c333132d) (w 0x13bc01b432d92ea 0x127c250866e86a3 0x32f41878c6c8753 0xf2e40e80368757)))) (q (q (q (w 0x22d419b83450e89 0x12e425a8d0487eb 0x11062668750886f 0x113e03d886b107d) (w 0x14d4199836d026d 0x16245268580826f 0x11f6470803686db 0x12d642286ad104d)) (q (w 0x78a266cb8f0e61 0x15fa277c2411a4a 0x344c37d851707ce 0x13fe045877a87cf) (w 0x1f7c3ea89eb0fc1 0x17bc29e45358fce 0xcfe19f83cc8a77 0x12561ca8a770929))) (q (q (w 0xda2abca990bcd 0x99401b4427884e 0x99e133803684cb 0xda2d7c5b9006d) (w 0x168c01b45b98b7a 0x16f62c785c88b47 0x13d22e4c8d3006d 0x168401b44f58b1e)) (q (w 0x166e2cd80368b43 0x10ca138c58f04e1 0x16d401b44338b1e 0x16ee2dd80368b6b) (w 0xda20fc41f006d 0x163c21844238846 0x10d62c784348863 0xda216c42d006d))))) (q (q (q (q (w 0x163c137442b8856 0x16de2db803684df 0xda135c26b006d 0x264401b426984d2) (w 0x1a0e2c7896c8c57 0x267a279c58f09e5 0x163c51b46ad8b1e 0x1ace2c78a488d63)) (q (w 0xda08ec11d006d 0x163c54541ff83fe 0x1b0e2c78a4a8d83 0x29c2368c855006d) (w 0x163c549470f8b1e 0x1d5654d80368e9f 0xda3b0cacf006d 0x2a3c01b476d95ee))) (q (q (w 0x1e0e48280368ef7 0xa423cfc58f1511 0x163c2e242918b1e 0x1ed62c78b4e8b8b) (w 0xda3e0cbc5006d 0x163c558438f871e 0x1f8e55380368f9b 0xda3fac58f1795)) (q (w 0x2f8401b48079556 0x20764d68036902f 0xda2d9c5b3006d 0x25f401b467f8cfe) (w 0x20c66668036904b 0xda41dcacd006d 0x163c1d9484395b2 0x21262c78ae28767)))) (q (q (q (w 0x33a2427c58f176d 0x6c01b48518b1e 0xe7e1cf80368037 0xda42acb65006d) (w 0x341401b486b9542 0x227e2c7889e9157 0xda465c933006d 0x163c1d840d181a2)) (q (w 0x15be2b780368763 0xda469c58f14b9 0x163c54e48e1961a 0x24162c78a2491ff) (w 0xf52495cb21006d 0x27cc01b43d58b1e 0x24fe5fa80369267 0xda4b6cb83006d))) (q (q (w 0x2fbc01b497d9852 0xa0e14180369323 0xda4cbca07006d 0x172c01b499f9806) (w 0xf062c783c08b97 0xda2c7cad7006d 0x33d401b48bb9176 0x27ce61a8036935b)) (q (w 0xda4fcc9f9006d 0x327c01b4a079696 0x10de21b8036944b 0xda51bcafd006d) (w 0x328c01b44ef89de 0x147411988bc806f 0xd9c34b86eb03b6 0x24042be857f075a))))))) (q (q (q (q (q (q (w 0x20cc3fb87b71286 0x291e2378826875b 0x29263ce88a50af9 0x292e2be8aa50af1) (w 0x347a4abc07712ad 0x2d5468f4a5d893a 0x2a2650d860894e3 0xcd41c684b70e1d)) (q (w 0x66402589d69517 0xd741d48611028e 0x3b407986631a3e 0x183c365864915de) (w 0x71e0e3875a8097 0x2e644cd88c70015 0x21e2547c03b0206 0x132a17cc99b05f2))) (q (q (w 0x1f3c2ef8b2f0bfe 0x2cc1f0837111ca 0xbe45d7808f00ce 0x4c01d849d11f2) (w 0x21e217cca41151e 0xbe4622810102f2 0x19c5d741799482 0x173a17cc1a90166)) (q (w 0x1dd40e4873d02f2 0x5e60d581c70386 0x132e47c8ab70015 0x2b6056808f0126) (w 0x1afc3e38c510809 0x4c48d860f101a 0x40c10782050bce 0x6a412b8bf901c6)))) (q (q (q (w 0x1efc5bf80ad191e 0x4e2102c0df116a 0x53c5d788a317f2 0x81606f8b7f040a) (w 0x2ebc0f1820b0261 0x63c4aa8305060e 0x4c605680b1040a 0x6a447c817517d1)) (q (w 0x2b40988067175e 0x5d45d78be8815b 0x2cc17c806711f2 0x36409940ad815a) (w 0x23c0498baf0016 0x32640f140ad815a 0xcc01c88f9191e 0x5e40d585cf015a))) (q (q (w 0x2b40e18774815b 0x72439e40ad838e 0x113409a40ad815a 0x2cc5bf8bf88263) (w 0x24942e741798162 0x142c2868872831f 0x81609e863c838f 0x273a12bc4690e61)) (q (w 0xbe63de87a50f8a 0x2dd2226c4a316e9 0x174456345cf8bda 0x2dd436d8d1f07e2) (w 0x32422e8cd130e42 0x17442be83650402 0x30ac39888b30af2 0x32022e8cd130df6))))) (q (q (q (q (w 0x1e14247831b0e26 0x11bc3fb88330f6e 0x32846898d1f0d0e 0x1f8c11e8c268bdb) (w 0x273c3d045ff9266 0x1edc3a887e5061e 0x32842fc87f71066 0x159c52684bb04a2)) (q (w 0xf8447246db9232 0x28ec6508ae08fef 0x1b6c30488ed16fe 0x13ac348856703fe) (w 0x28622ffc5670bfe 0x127448c8b7507c2 0x100c2c646db8ace 0x100c65086da8807))) (q (q (w 0x12ec2b389190a56 0x165614b85948b1b 0x159c3048c5f09e5 0x1be22c6c58d0bfe) (w 0xa543bb88190386 0x1f34183830105d6 0x13a22c6c5ff0b1a 0x2b0a2ffc7e5151a)) (q (w 0x159c3e686b1060e 0x70c3c246b18666 0x260c24e88e48db7 0x1b6c128858907c2) (w 0x4c2b38b971942 0x1ac42ff85a5052a 0xc043fa45ff8b1a 0x159c2ff86b183c2)))) (q (q (q (w 0x21f423785d88bff 0x1dc48a47f58612 0x16943fa8012901b 0x2ff414a85670c0a) (w 0x9442b3836c8feb 0x302a3fac7f51147 0x172c2d180cd0262 0x2dfc2dd8603088a)) (q (w 0xc1c16c8ca1163a 0xa542ff87f50602 0x6ac2b381dd03c2 0x40c0d58ade819b) (w 0x2c2c58e8c0b16fe 0xb6418385671942 0x4c614a81dd03c2 0x161412d86f51349))) (q (q (w 0x9444b38999170a 0xdb400d89970b76 0x159c3e686090c0a 0x1634066813105b3) (w 0x2acc2a384f0819b 0x6a4520805900b6 0x159c0a7806b0316 0x4c44518ca08263)) (q (w 0x6ac0ee800b03ee 0xae436d4131852a 0x8b4123806f06db 0x242b38251035e) (w 0x3282116c0cd061e 0x2594157822d1582 0x2392116c1ab019a 0x29045dd8d1707d6)))))) (q (q (q (q (q (w 0x32845fe8a3b093a 0x163416c801318ea 0x5aa123c0cd052a 0x24c0198aad061e) (w 0x141238251188a 0x25942c6822d0262 0x1602049c0cd0356 0x1a405880b70076)) (q (w 0x348c2b38251011e 0x24c08080fb0016 0xa540d580cd12ca 0x3340de8b8e80d3) (w 0xdb2034c069052a 0x1a603480cd060e 0xc3c049c1c30eed 0x14ac20140b79616))) (q (q (w 0x3345208a3a819b 0x72439f40cd8ace 0x2dc0668b85061e 0x28e4520406980d2) (w 0x12745ba40b79476 0x28ec03480b707c2 0x3362088596816f 0x17e2098c07b1229)) (q (w 0xac4328416b80d2 0x1a4418d831d0e26 0x5ac41987b709d6 0x5b4034822f0bd6) (w 0x2a3453840b7816e 0x3d431e416b8fca 0x1ac440c860c845b 0x2b0c30442478f9a)))) (q (q (q (w 0x317c27a8c3105b3 0x13cc12385670a42 0x1a42c68567052a 0x1a46154247816e) (w 0xc1e40c873080d3 0x17b4009436d852a 0x19fa295c9970807 0x1b4c10845cb855e)) (q (w 0xfdc00d84028bdb 0xa541d1849d045e 0x130c1db858904a2 0x163456186050896) (w 0xbac3f180b70c12 0x14ac123856700d2 0xe8c24e822f052a 0x130c1db858904a2))) (q (q (w 0x18242c686050896 0x1a417587e3016e 0x2e9a034c2470ace 0x2de01d81ab1886) (w 0x102c20882670b45 0x2dc2ac85fd19a2 0x23d425d8d19093a 0x2e14520803b1a66)) (q (w 0x162a05bccbd0356 0x61430981370156 0x2eb414589450196 0x159c30083a103c6) (w 0x12ec00480070ab2 0x34cc06c84bd16fe 0x29045ef84bf0076 0x2ec462181e28157))))) (q (q (q (q (w 0x27642c289fb04a2 0x6ac5ef80ab1302 0x12f45c28b7f1482 0x2ae05b8cbd01b2) (w 0x2de128806f0175 0x78c129852f0b15 0x2dfc01d80ab016e 0x6ac5c28cbd1482)) (q (w 0x2ef2055cb0b097a 0x47c150834b03da 0xddc275802b0cfa 0x4de62180e30b06) (w 0x19c5b48a6d0141 0x28605d80b902fe 0x2e9c0568b8f026d 0x2845b78c4d0516))) (q (q (w 0x2dfc01d80b716f2 0x2ac0d58b85197a 0x12f425f81bd066e 0x10cc23140a19616) (w 0x2b6065881c8157 0x125c02f87c10016 0x1e2a05bc42710aa 0x2c7c0b183e109a2)) (q (w 0x2614139813d0016 0x109c0c789f709e2 0x38c3e080b7093a 0x2f243dd40b7903a) (w 0x20743e080cb0016 0x187c23a40cb884e 0x42c49a878a826f 0x18ac1bc83990016)))) (q (q (q (w 0xce43e0818f0196 0x1efc40e80e30da2 0xde449a40cb816e 0x26f43c5800b0dba) (w 0x63c06587bb061e 0x1b4419c87c1084e 0x2dc3df881d01c6 0x662088018816f)) (q (w 0x9ba065c55b0785 0xb4c0f1417f850a 0x99e1bc89c2848f 0x4e2137c91d0325) (w 0x224c30743778066 0x1f0c69e82a087ef 0x1f444c687708807 0x12fe4a5898888eb))) (q (q (w 0x104a10fc233043d 0x24400544d1934e 0x22c422c452b970a 0x14be3c987a108de) (w 0x160e22c89110bb5 0x22a22c2c8f30421 0x22e4676458b916a 0x22d41ec432b8656)) (q (w 0x6d423243d98122 0x38c65e8a14836b 0x6e4275458d8212 0x16362c68b868bb7) (w 0xf7a2fec07b08c9 0xc3439f458d8b1a 0x271c2c745fd8bfa 0x7142fe45ff91fe)))))))) (q (q (q (q (q (q (q (w 0x17f60718b870212 0xaac46985ff033d 0x33c1ee88b5083e 0x17f404882a719d6) (w 0x18f20cfc58d072a 0x301c23242a799b2 0x33ac0cf800a8557 0x24345ea419f819e)) (q (w 0x7c18687d70612 0x33c20580e3022e 0xcda08bc88f033e 0x2b5427a89c70846) (w 0x1636011896f01ce 0x141ca852b07bd 0x19c4d581868bfb 0x6ac002852b170a))) (q (q (w 0x17c0c346019616 0x1124300405f80aa 0x17f62fe8b53085e 0x61a300c92d0e49) (w 0x18040e78067040a 0x183650a83de840b 0x11241868205054d 0x17f40718b53085e)) (q (w 0x2e1c0cf811711ba 0x38c3064205819e 0x67c0678b870bfa 0x45e08b8205072a) (w 0x1f5c19c840b07ed 0x45c22f80e3061a 0x67e0e788a0822f 0x81639e8cc10e91)))) (q (q (q (w 0x22543c58cc10f31 0x1924071898b040a 0x1a0c18486e30c1e 0x268a102c117019e) (w 0x1a0c199820507fe 0x33c08f80e70862 0x1bcc3a94205822e 0xa9e0bd807b09f6)) (q (w 0x1e743d18b5b0ba1 0x17463cb878f0f12 0xa9a227c44f0ea5 0x4c441b42a7925a) (w 0x174415387c90e96 0x32445ba4131970a 0x1f2c4178c2b0e26 0xa9e27586910de6))) (q (q (w 0x4c20b8c1710961 0x108c45d88b512ce 0xf844b780e3040a 0xac1ef848d01ce) (w 0x45c067811f0046 0x17f65688852840b 0x30aa098c0e30261 0x110423588b302e2)) (q (w 0x106c5f9846f1066 0x1afc473863d08b2 0x4c3078d13099a 0xd6c09885eb170a) (w 0x38c211833712ce 0xf8456a847f0816 0x8c015896f01ce 0x81408b80cf023e))))) (q (q (q (q (w 0x5c650d89728263 0x11642fe853b0d11 0x183c27686bf0de2 0x4c421881711856) (w 0xde4009840b01c6 0x8c01583df0922 0x81408b80cf023e 0x9bc22c4131970a)) (q (w 0x4c40b8c84508de 0x4c20580e3170a 0xf84011802b12de 0x45c067811f01ce) (w 0x11bc2914131840a 0x27a42fe44418026 0x2fcc2208171139a 0x13b435f86f108b2))) (q (q (w 0xffc45a84470c1e 0x102c07182050262 0xf8456a896f0026 0xf7c246837901ce) (w 0x33c08f80230056 0xac014858d022e 0x4c608b80cf023e 0x1f420b8c4fb08c9)) (q (w 0x10240734205889e 0xcd41998117023e 0x10260678131085e 0x1b4c220cc790421) (w 0x2e142328d1300f6 0x25dc07180e707c2 0x2d4c21784470812 0x45c067811f0262)))) (q (q (q (w 0x8c01585dc889f 0x99e13383de8923 0xf7c1f083790b09 0x14ee011802b01ce) (w 0x113c3ca82670f45 0x102c204849112ee 0x45c08f80230056 0x10bc223833516a6)) (q (w 0x14ba133c0cf0262 0x1e544e187a31176 0x2c5c22c440981c6 0x20cc510444f88de) (w 0x12840a381450f6e 0x106c0eb845b08de 0x183c35f86cb08b2 0xde4204800d01c6))) (q (q (w 0x4c011802b07be 0x22ec2058117023e 0x33c0988b53086a 0x113e22788268837) (w 0x102407188bb0836 0x8c01583df06f2 0x2d4c21a80e707c2 0x33c08f80130262)) (q (w 0x4ea20dc40b022e 0x26dc1578787039e 0x2ee442985fd0b06 0x4c071844f1386) (w 0x212c61d884c889f 0x268c009844f1046 0xe841a884090836 0x39c1ef83e106f2)))))) (q (q (q (q (q (w 0x7401580050816 0xcd419984350046 0x258c21784470892 0x464098826716a6) (w 0x46608b80cf023e 0x22d45ab88a90015 0x46420f845f019e 0x25440dd89588263)) (q (w 0xb9a133c7950e8e 0x5ec24286471412 0x19aa204c0770a56 0x1e743d081ed0a1e) (w 0x1dc204878b0f32 0xf5c2a383e10a92 0x2c1cb832b00b2 0xd4406780e3083e))) (q (q (w 0x45c08c845f020e 0x2e142438a948813 0x2d341b882af1196 0x151c2cd83b9066e) (w 0x24ec43a839707c2 0x102403b841f013a 0x41c098845f01c6 0xe5c00544098232)) (q (w 0x41c20483df0837 0x102608c845f019e 0x14ea227c1c50dc1 0x99c10284918946) (w 0x8160e280e3152a 0xb6c10b85d30c09 0x113c2cd854104b2 0x4c420582051196)))) (q (q (q (w 0xf7c0148351003a 0xcdc1b8896707c2 0x107c22f802315aa 0x45c2048115115e) (w 0x14ea00ec119019e 0x121a098c7951712 0x1f0c3a38d3d00f6 0x1d4c03d802e840b)) (q (w 0x81424887710fa2 0x22bc4a489770262 0x102c0718115038a 0x11140678905022e) (w 0x46422f801d0d66 0x2c1cb860c805f 0xf5c1f0844c840b 0x1e543d1800b072e))) (q (q (w 0x252449d4205840a 0x41c5c2820512ee 0x33c48280e3005e 0x117c00e86b3088a) (w 0x33c5f6402f8232 0x254420142058232 0x4da10bc4eb0cfa 0x1dc43fc87b9106a)) (q (w 0x4de331889d0942 0x11c10b80c303ae 0x183c232863d0d96 0x2cac1f0800d01c6) (w 0x8c1ef8379005e 0x81408a813108be 0x102c08c80cf022e 0x30c0238136842f))))) (q (q (q (q (w 0x3429d84650c7a 0x15ea09bc3e101c6 0x344c34486fb0b9e 0x143409b88231052) (w 0x102c09882170a16 0xffc1f08b03003a 0xf7c1bc802f1656 0x45c10281150046)) (q (w 0x4c608c845f019e 0xf7c09885410c05 0x45c10281150046 0x1acc22280cf120a) (w 0x7608c845f003a 0x2ad400e82051979 0x7608c845f005e 0x192c4a1817b1491))) (q (q (w 0x70410886df0db2 0x7dc0ee89470976 0x151c4e3849d0a92 0x1641d784f30932) (w 0x25bc03b839300ae 0x22d400589b107c2 0xe4c4d8802319da 0x74213841d12de)) (q (w 0x117c08b80cf01c6 0x13d4213401d8232 0x1e8a017c01d0232 0x13c2098cb890e46) (w 0x271c4f84137803a 0x117c5fb8b031132 0xea413b866c840b 0x75c15082a3018a)))) (q (q (q (w 0x13ac365867d08b6 0x7941bc835b0c1e 0x102c2ff871913e2 0x107c3ca878f0f2e) (w 0x85e17582e883cb 0x79403b815f038d 0x107c4b3879d040a 0x45c3c5802f01c6)) (q (w 0x4dc22f8bf707c2 0x4de00e84f50232 0x26aa0afc05107bd 0x7427a41c780ae) (w 0x1d046a08b7683cb 0x10c4da807b010e 0xc0c03d84408087 0x1c641f08055031a))) (q (q (w 0x19f403b804317ee 0x13ac31e84650da6 0x55c0cf81571a26 0x117c09b802f01c6) (w 0x45c00281150232 0x10a0c6c1e5019e 0x13ac31e84650cfa 0xdcc50b813a8087)) (q (w 0x2fdc002858f0bfe 0x21c42d08216833f 0x7440cf807700b2 0x6342c58043038e) (w 0x79420f813701c6 0x1408a811908be 0x142a0c6c0cf022e 0x2fdc01b81f70a6e))))))) (q (q (q (q (q (q (w 0x3842c581df0086 0x38620f832b000a 0x62c035807302bd 0x24ba035c1571436) (w 0x4a4070806b116a 0x117c071818d024e 0x4640f2841f026e 0x33c08b8005022a)) (q (w 0x73c61b899c80d7 0x22d404883d900ce 0x1842d082e880e7 0x130418180430e32) (w 0x55c20f83dd076e 0x1ce20f8073142a 0x10a070c5b51345 0xe2c1db83d9153e))) (q (q (w 0x38c03580730986 0x79420f8137005e 0x1408a811908be 0xaaa021c0cf022e) (w 0x22d4300406b81c6 0x38c021806b083e 0x46422f81e5026e 0x15461b83368087)) (q (w 0x22d404883d90716 0x10c0d58b8500ab 0x45c0678005022a 0x4640f2841f08be) (w 0x2c08381c48087 0x119403b89ba80e7 0x117c06780e300e6 0x10c09b801d005e)))) (q (q (q (w 0x117c035401d8232 0x107c00e88b5026e 0xf72017c11903ca 0x107c00e88b508be) (w 0x14aa00ec11903ca 0xbc067801d0046 0xbe19c83f6803b 0x38c1fb404387ba)) (q (w 0xc4400e406b8816 0x4562468b5280e7 0x39c22c83e104dd 0x38c009811b0b3e) (w 0x39e03980cf0816 0x26c0158ad51185 0x1cc00e80cf0236 0x178c164800a8233))) (q (q (w 0x11a408c810f08be 0x740678731055e 0x43c580411980e6 0x234c33f4127803a) (w 0x270c23a8137819e 0xa8420182af08d2 0x1d9a0afc40b01c6 0x57e0af81ed13fe)) (q (w 0xabc23481370fa1 0x57c3e187311386 0x1a1c18486230816 0x34e209bc0731a26) (w 0x344c1038687169a 0x13d42cd858f03ee 0x1cc09b8a9f0bfe 0x740938099021e))))) (q (q (q (q (w 0xde40938395072e 0x2b542c683a0824f 0xac00e809b0052 0x33c039811b0346) (w 0x2d143b84029824e 0x1da209bc7d1107e 0x57e37987c918c2 0x1fcc3d982a71081)) (q (w 0xcdc1ad813702be 0x4de1f084231176 0x10c434183331345 0x38c1ee80e7026e) (w 0xac00e809b022a 0x46401480cf0236 0x1cc09381a30742 0xcd41c3842e8053))) (q (q (w 0x111c4d180e68057 0x10d421783510666 0x49c01580290726 0x106a014c0cf0232) (w 0x740148101019e 0x116423787e481cf 0x1cd208cc60f0d7e 0x284c2788507037e)) (q (w 0x17c08c88bb0bbe 0x1124223830f0342 0x38c21a842f0742 0x45403980130816) (w 0x7401481030056 0x40459980e7019e 0xa600e80cf0052 0x740d281a71681)))) (q (q (q (w 0x4c19c806a8057 0xf7a035c07308be 0x74014806b034e 0x2c0408083aa8053) (w 0x17a035c029003a 0xff41fa899d0892 0xf7456a84c91816 0x1cc0d1845f07be)) (q (w 0x1ac04c80290356 0x75c3be40e7803a 0x27a43078a130d96 0xe5c02f8ca107fe) (w 0x2640d583df06f2 0xcd42248447005e 0x102c071842f16a6 0x40c009806b019e))) (q (q (w 0x1cc014801d01ce 0xae1ca802a8053 0x4c01580290085 0x1ac04c80e70206) (w 0x1cc00e840b01c6 0xa6219801a803b 0xae0368ccf0315 0xa619a84b90051)) (q (w 0x10e19a838d0e1d 0x1b7a02fc33f079d 0x126424e812b1896 0x6ec41687b10fe2) (w 0x6640b7806480d7 0x19631b8649014a 0x153434e86330c1e 0x10fc2be84f90a9e)))))) (q (q (q (q (q (w 0x18b4007406d86d2 0x29c0e98017017e 0x6cc126817b0332 0x1c14314864b0c72) (w 0x824262821100da 0x19a431b80a4802f 0x87438b8865008a 0x1943178030808b)) (q (w 0x15fc11b82030246 0x5ec26282110afa 0x239c37d80a5014e 0x19a444186370c92) (w 0x3c31780648063 0x5ec26282110246 0x18dc053864911ce 0x934432821b0c1e))) (q (q (w 0xc9c00083250062 0x603b8045002e 0x18c2007c2990e61 0x744844017988e) (w 0x1163f5803193ee 0x245a032c0f507ed 0x1b6190831f119e 0x114191831f00c9)) (q (w 0x11403687e8808b 0x1e3c18787d2808b 0x233c1e84045808a 0xc7c0f6867680cb) (w 0x2c1a022c0450fde 0x1db44bc406d8462 0x1f4a039c4270726 0x11602287bd061a)))) (q (q (q (w 0xcda052cc470559 0x51c0cc40a78712 0x139a041c083019f 0x22ea073c5971466) (w 0x2dfc2c441158036 0x126458d81688233 0x48e1c9862a8237 0x2caa06dc42101b5)) (q (w 0x1114231412787fe 0x11c5b841378982 0x1a1426d82a317ca 0x57e022864b0cfa) (w 0xce41a786990025 0x3c3e2804c82d3 0x1374045824d03a6 0x114209890109d6))) (q (q (w 0x1f1c1f487ac82df 0x10fc1d6418d8f9e 0xad434a83e915e6 0x1cc413e818d0bf2) (w 0x30ac30788e70826 0x214308418d952e 0x1e720cfc0450112 0x17e442541a1861e)) (q (w 0x6360c681a38f96 0x69607189090025 0x18820d3c1cb15e1 0x6ce02288d90582) (w 0x1140bd8c6302e5 0x51400a8a2a8377 0x18f41fb846d008e 0x1142088aef08ca))))) (q (q (q (q (w 0x75c26f8856837f 0x20c61083a8838f 0x198c68f864907ca 0x28120e5c0450c1e) (w 0x22d44f641e5808a 0x80e384871883ef 0x20143ce817d0ed5 0x43c101892d061a)) (q (w 0xd540028023020e 0x2342011ca6706a2 0x59c005417d919e 0x5943f0420382ca) (w 0xbac5be890282cb 0x151417382e91786 0xc344c2830f06a2 0x126c3f080070b92))) (q (q (w 0x8160048165085a 0x5c42328077015d 0x205407a879d09e2 0x112c18687cb15ba) (w 0x13c44a684970b46 0x1f842e4842d040a 0x1e740b280070012 0x6820b8c7e1061e)) (q (w 0x1f840b881a1837a 0x816376851a82e3 0x198a103c0f509cd 0x1192104c7fb0792) (w 0x1e745e1821781ea 0x1e7427d85da846f 0xd244d84259861e 0x289c1fb4267976a)))) (q (q (q (w 0x2df420580f508ca 0x109445a830f0f3a 0xc343e58429102a 0x118a12cc7e104b2) (w 0x261427a426f81fe 0x5960b8816504b2 0x1f2c0b28b7d046d 0x5c640a830f061a)) (q (w 0x118c5be80e309b9 0xc3c3ce81710852 0xcda0b2c165100a 0x29dc24b8043084a) (w 0x5960b287e08087 0x5c60e680970351 0x273a0e6c40b0b31 0x20bc3d98237808a))) (q (q (w 0x10ac06b42598f3a 0xaae022895c854f 0x1872001c0450005 0x11430f42c1808a) (w 0xb6e02284b08593 0x19ba18fc0450d2d 0x11434e4321808a 0xc96022832e8647)) (q (w 0x1852193c0450c21 0x114563432b808a 0xcfe0228b14865f 0x29aa1a4c0450d75) (w 0x1145f3434f808a 0xdc602284a686d3 0x12b21b9c0451865 0x1140d84387808a))))))))) (q (q (q (q (q (q (q (q (w 0xe2e02286b88363 0x1321d6c0450885 0x114247404d808a 0xfd60228bea8793) (w 0x312a201c04511b1 0x11443d4409808a 0x10960228c908837 0x12a1d4c0450751)) (q (w 0x16d430b4045808a 0x12c52e85b28097 0x24d2025c9d3109a 0x2df4230842f8672) (w 0xe54402830f0f3a 0x2c24d80e306f2 0x109c3e08203103a 0xb9c282416582ca))) (q (q (w 0xc3441c83090dc6 0x2f0a101c3390062 0x183c3578577061e 0x594411835706a2) (w 0x119c10188050672 0x10d6270818c86af 0x2104197822512b5 0x270448f837906f6)) (q (w 0x102c41784ed1386 0x22ec42684a30b9a 0xd6c1a584350096 0x684411800b06ae) (w 0x10ac101801b100a 0xd5e0b2846708c6 0x213422683c71229 0x208c02580e1038e)))) (q (q (q (w 0x1abc41c88050342 0x6340b2860f0d96 0x8c186834d0f96 0xce4205820306ae) (w 0x6840b2846708c6 0x1b8c11584608047 0x7441c82e70612 0x12e018830d0046)) (q (w 0x13743b581030f39 0x8c07181a10d8a 0x38602588050f96 0x1dac3ce8bc30369) (w 0x12c07081090222 0x582011c02301c6 0x1f8c163404b82ba 0x8041758bcd046a))) (q (q (w 0x30ac237827d024a 0x604439857d0e62 0x2ba419c83e108ae 0xa541ca83df07b6) (w 0x1bec02b87d70816 0x1f84184890d1a26 0xc4421181591616 0xf6a070c427061a)) (q (w 0xe5402b80e112ce 0x2c2c62b40e18846 0x14ac1868c568223 0x240028c151682) (w 0x32d2092c3950622 0x2e1465e852b116a 0x140d58b0b179e 0x8e4114415d8012))))) (q (q (q (q (w 0x19c1b78063016a 0x24445a81f707b2 0xe545a040b5872a 0x2dd414381b882c3) (w 0x59618684eb0ba2 0x15c40ee81f90149 0x5942a383511062 0x2d40b0807700b2)) (q (w 0x45c18680050976 0x108c0ae8125093a 0xc441ca84990936 0xc3408840a58662) (w 0xc4405281610122 0x1e34035874a814b 0x2443f087e7025a 0x2d041ca8499093a))) (q (q (w 0xcdc5e683bd0476 0x2941c788bf179e 0x108c0ae8125061a 0xc441ca84990936) (w 0x15c1ca886080d7 0x4b43ef40a580d6 0x265205ac7e10fce 0xc440048811076e)) (q (w 0x1ac0ac830d01c2 0x13c44ea8bc08223 0x15c0888337144a 0x240ac8811014a) (w 0xc44186806b01c2 0x127458580b48223 0x4441a88979179a 0x56440880a5072a)))) (q (q (q (w 0x384188830d0012 0x308c3f240b580d6 0xcdc22580b513de 0xf6c3eb83e1076e) (w 0x2c2c05281110e32 0x56402b80e11022 0x24186831100d6 0x2f34615406b872a)) (q (w 0x2941888b0a814b 0x2d657a8494814b 0xd14070c8d707ad 0xe5405a801d179e) (w 0x1ac1ca800907aa 0x29618680a502b2 0x7448c860b01c1 0xf5424d849915f2))) (q (q (w 0x29403583950012 0x3863da8b34816b 0x21845748a1b0b01 0x124c20e8b0b132a) (w 0xc44035839501c2 0x2d402b8159014a 0xa2428482ac81c3 0x5643038bbf050a)) (q (w 0x2abc1ef870f088e 0x3840528493003a 0x15c1ca806b061a 0x218448c406b816a) (w 0xe5405a805700d6 0x227c249406b814a 0xfc09a40a58d82 0x1dca01fc44919ee)))))) (q (q (q (q (q (w 0x1cf205ac7a312ea 0x4ac39e40e1846e 0x239c09541118f96 0x14aa08bc2590c1e) (w 0x58404c8009000a 0xf5c46b83ae824b 0x4ae0b08395003a 0x18a408b8d410499)) (q (w 0x264048807709d6 0x45e035812502c2 0x78411e866705d1 0x2664351852d04aa) (w 0xcdc1de811714fa 0xc409583d3068a 0x1dc0358499093a 0xe540b080590122))) (q (q (w 0x45e1ca849b083a 0x1f2c3e483f30001 0x2e6c42340018e7a 0xdbc4658d11048a) (w 0x4c0928b2312fe 0x2640358005023e 0x45c00483d502c2 0x12ec48c849b088a)) (q (w 0x248a08fc3950932 0x1e7439d879903da 0x1dc10b412b8f16 0x34409580018002) (w 0x12ec0e8811f19da 0x58404c809100ee 0xf540358013024a 0x111424e81170012)))) (q (q (q (w 0x47e1ca849b0932 0x2b4c445891b1a3d 0x259c676871d0672 0x58404880770002) (w 0x102c08b8013024a 0x47c24c8445093a 0x603583950936 0x1b4c48d89fd0221)) (q (w 0xcdc1de8d131a3e 0xce41e983471116 0x24403b800101a2 0x1ac009812502c2) (w 0x102c08b800907aa 0x126c24c8445093a 0x1bd41ac4001872a 0x1e8467685491372))) (q (q (w 0xf8445283ef065e 0x2dd4390846d08de 0x1cec3d18d131a3e 0x1408f80010f2e) (w 0x4940b080990122 0x241ea806b0026 0x1264222849d022e 0x932000c3950936)) (q (w 0xce428286e90c52 0x1e6409581ed19da 0x2f6c57240d18f16 0x25fc2ef87cf1236) (w 0x259c67682670672 0xd442cd80d10026 0x126424e84450002 0x241ea849b0816))))) (q (q (q (q (w 0x24404c8125022e 0xe54035816100ee 0x19042f6411f800a 0x4ae13384db07c2) (w 0x1f2c08883f31575 0x4c08f812b0e7a 0x151c1a880d10a92 0x1274222800100b2)) (q (w 0xf5424d840b0932 0x26409281170012 0x1ac0b080770122 0x7045ba4001872a) (w 0x9b40f08947182a 0x21542598a25093a 0x2f042798ae907c2 0xe5400485471726))) (q (q (w 0x15c0ac805d00d6 0x13c4000816302ce 0x58c0ac8b0a80bb 0x58c59240918002) (w 0x8b43dd40d18002 0x3440488167027a 0xe5402e87190026 0x6035800100ae)) (q (w 0x1e8a02bcb1b0016 0x109c24b405d837a 0x246193832080d7 0xa7a068c04d09d5) (w 0x44615c85d90b22 0x279208bc20908c9 0xb0c30c411f9662 0x2c4c615873105e6)))) (q (q (q (w 0x236a092cd130d0e 0x15a09ac8cb12fa 0x25020aecc130726 0x3ec0d34161868e) (w 0x59616a813a81f7 0x3520b3c4a30d79 0x100c07c41b587d2 0x19619e806481f3)) (q (w 0x1174157850d1729 0x6e6689873110e6 0x9e413e8367121d 0x1a1c369831b063a) (w 0xf341d38b748383 0x71e30786af07c6 0x7020e8c2530a49 0xc6c2bf857d046a))) (q (q (w 0x34ac1e741dd8d0e 0xc9c1d441f98aee 0x215c1e6801506be 0x5604181450906) (w 0x20e08380330515 0x1a82101c6ef0a45 0x33dc23142098656 0x15744ec42299a22)) (q (w 0x276c67b84328457 0x54400384670042 0x43c59b81a91942 0x31e413a42398356) (w 0x32a03fccc300fe 0xf441f085c706f2 0x181c278807f079e 0x4cc0ba81770b36))))))) (q (q (q (q (q (q (w 0x183c35789db0816 0x6ac19c83550042 0x6c68b8ca1027a 0x8646389ad066e) (w 0x119a03fc1c90e91 0x32840a882390042 0x43c59b8b050352 0xb2c41b40218356)) (q (w 0x1b8c4b58801103e 0x19741f08c3d0612 0xcdc0bc80b30162 0x33dc19c817502a2) (w 0x119c5f481390452 0x231c0d48007147e 0x63c58280210066 0x6ac0878b370622))) (q (q (w 0x2e41dd80b08043 0x31b453d80208173 0xd344a94021861e 0x1c4037833703c6) (w 0x2e140d5872a8197 0x43e0108cbd0042 0x32a0bac0211979 0x20c09c813301be)) (q (w 0x5d40838b850066 0x2c2c01081ab021e 0x845c240cb8042 0x43c0198cbc821f) (w 0x151c68d410f8042 0xf84304805d0de6 0x8f465f83b90cba 0x20c09c820b03c6)))) (q (q (q (w 0x9c46383370172 0x4cc06f8b7f16fa 0x2c2c65e810f020e 0x840d58b850196) (w 0x231c4ed83370052 0x4cc06f88b5000e 0x32f408781ab020e 0x32c0108b851616)) (q (w 0x62c1758034800f 0x19c5b081591a36 0x865c28b0b0356 0x2a013c10b1251) (w 0x20e5148027000e 0x2af4527834b09e5 0x40c40e81a900b6 0x28a40418c6d0356))) (q (q (w 0x6a4047800a8107 0x20c6058ca10206 0x28a40d58027000e 0x20c0b1800a8107) (w 0x9e0038a29004e 0x2a041c8b507b5 0x23e00384630842 0x23c05cc1030755)) (q (w 0x23c05c8abe811f 0x23e40d4408f8126 0x2e404b80070356 0x32e0a68ab6812f) (w 0x2afc00381ab0995 0x1ad43ec410780e2 0x35c20581f30faa 0x53406c8aff02fe))))) (q (q (q (q (w 0x278c00d83bd0016 0x1c1d58107093a 0x25c05c8abf0622 0x35e0498071004e) (w 0x6ac00580cb18d9 0x2ae01380aa820f 0x41c0d380a91a65 0x1c0d5800b18da)) (q (w 0x2a604980b9157e 0x534085c86f1a65 0x6c26083ab0156 0x25c05c80d70152) (w 0x23c04980270356 0x25e0a78d00811f 0x1dc48a803100fd 0x63c005814d0352))) (q (q (w 0x1c0d580970622 0x27a054c4c90206 0x2c00381ab029a 0x27e2648103000e) (w 0x290409b8029147d 0x2442784670696 0x1c054801b013e 0x7e2014c4c90206)) (q (w 0x119c19c860f0d5e 0x90c185855f0aca 0x62c14780771a2e 0x40c0d48051030e) (w 0x53c01380290992 0x24c0d5808f013e 0x183c35784788153 0xf0c1f080771a2e)))) (q (q (q (w 0x6a4028805b0152 0x132408181ab029e 0x9c0498029013e 0x245403f40a9811e) (w 0x2a419b8a4f0696 0x1dc028818701be 0x53c18881a9031e 0x132408181ab013e)) (q (w 0x9c049808f0052 0xd1401f833680a3 0x1c0d58a4f08c6 0x20341ed403f8206) (w 0xed41dd88fb00fe 0x63c01f800b0196 0xa402880970622 0x24c04784c90206))) (q (q (w 0x28a401380070356 0xa620f8460804f 0xfe20f85b70b45 0x2ca028c01d08c1) (w 0x1fe0338129101a 0xe405d820b0271 0x205c02d8c9c811f 0x9bc53b800b0076)) (q (w 0x56c213806b0c56 0x2c2c65e80070356 0x62a04bc027170a 0x55c0fb80670036) (w 0xa9a04fc0270356 0x2c2e4815301b2 0x2c2c65e8027000e 0xd444078b7c8153)))))) (q (q (q (q (q (w 0xf842ce8b7f0a46 0x2e140d580b302f2 0x2dfc03f808e8157 0x151c1a88571177a) (w 0x19c0d580ab00b6 0x6c53f830d031e 0x78c01c830303ee 0x25c04f82ff05f6)) (q (w 0x8945858b85197a 0x2ef204fc0270152 0x18c1a88077122a 0x894033809f0722) (w 0x2a40ab830d031e 0x27e5c280271616 0xbfc1cb8a731675 0x47453f81850036))) (q (q (w 0x6ac112809f01be 0x9c0ab8097197a 0x2e1458580a900ce 0x22dc1a58bbc813f) (w 0xf0c1078337122a 0xc340c781ab0176 0xe453f80df00ee 0x2e3417f82fb03c6)) (q (w 0x1c031852b0036 0x19c0ab80970012 0x32f40138b0b0152 0xf8435540ab970a) (w 0x34640d0856b0156 0x2cfc03b809f1a36 0x2e34181805d05fe 0x1c031852b0036)))) (q (q (q (w 0x19c0ab80970012 0x2c2c0138b850152 0x2dfc12980ba8157 0x37c0f180390156) (w 0x2e3453f82ff05f6 0x6ac031852b0036 0x2404b8cbd000e 0x2a4033802702ae)) (q (w 0x612031cb851616 0x172055c0dd05f6 0xbac1818b890dfa 0xdf43668b8d0116) (w 0x37c45a8b3f0036 0x82c1f081a10276 0xe402980b304a6 0x864110805903c6))) (q (q (w 0x27c68d80971a32 0x55c5c280670156 0x9c65e8b0b0152 0x32b445a40b98356) (w 0x2cc058839b0416 0xd1419b40b18072 0xac00d80df00aa 0x78c17f818b030a)) (q (w 0x2e4031805b0162 0x55c033809f0156 0x9c0d580970152 0xae5c28b0b197a) (w 0x16e186827105d1 0x224400581570442 0x6ac0f0806f05fe 0x2c2c65e8027000e))))) (q (q (q (q (w 0x16a031c02b170a 0x16e0d580270156 0x17da04bc2530801 0xd468d8a650a92) (w 0x84c29140358b4e 0x25c0d0802b006a 0x18c0f18cbd0072 0x9c0d58b0b170a)) (q (w 0x25e08482cc806b 0x17419a85bd0069 0x37c53f40358056 0xc0c65e82910b7a) (w 0x1274101409f9616 0xe40d58a7f02ca 0x2ef2054cb85197a 0xdac1a5808f00fe))) (q (q (w 0x2a406f8337031e 0xc0c01a805d012e 0x18c0f1805b05d6 0x2ac5c2802b0012) (w 0x9c65e8b0b02ae 0x128c68c407f8356 0x68401580210dde 0x14c42f24021804e)) (q (w 0xf4010852305aa 0x37c49c833700fe 0x17401a809f0152 0x2e1402d82eb0606) (w 0x2ac0f180090056 0x9c65e8b0b02ae 0x1b0a010c0630356 0x7b402e8bbd178e)))) (q (q (q (w 0x25c0c786f70de6 0x2c2c65e80270356 0xae1f0802b170a 0x2e3418186f300b9) (w 0x37c0158337076e 0x82c1f0813b0342 0x14c68d80b304a6 0x864112806100b2)) (q (w 0x2ac0f180390042 0x32f401381ab02ae 0x860318b851616 0x2ac0f180390265) (w 0x2c0a980ff01b2 0x9c00381ab0042 0x18c5c28b0b197a 0x78c13180da8043))) (q (q (w 0x36443c8039066e 0x2c699815301fe 0x18c010806700e2 0x6ac65e8b0b170a) (w 0x9c1878027000e 0x30341a983f8800f 0xc3c3ef4021800a 0x28c413a40279a36)) (q (w 0xd740c9402b8c7a 0x12ac1b883c9080a 0xe6071881c806b 0x118415783390aad) (w 0xf6071801d0542 0x18f2029c1470705 0x149c48c4059828a 0x347a02dc8bb1196)))))))) (q (q (q (q (q (q (w 0x192c3f6406183de 0x1c61f08a0c80c7 0x347c27485f10df1 0x44422c407f858a) (w 0x23e43e8623121a 0x116562804513a1 0x25e3ec81670fcd 0xd7400c86530751)) (q (w 0x347c33186bf09a6 0x10443ec409f8c1e 0x2c640cc40a98b26 0x1b2c324870313ae) (w 0xb4c64d40ab8c1e 0x29643dc80448163 0x11bc4e940b388de 0x3b407982c88173))) (q (q (w 0x27c0df87030792 0x7540e9824e8177 0x1eec07a81be8197 0x1044276870719ce) (w 0x11bc1d640d78026 0x3764528b7481b7 0x37e2dc830516f5 0x29ba07fc71f0f09)) (q (w 0x10b413480fd02aa 0x40e4d984da81fb 0x20ca087c25d0539 0x77c12a41119716) (w 0x6bc5bd8a430b8a 0x2b84094c5590f9a 0x32c3ed804c826f 0x28a427586290116)))) (q (q (q (w 0x30c19341398322 0x13ac045804c8277 0x1cfc6298cb0829b 0x6c43bb82370252) (w 0x4e43ea87db0f4e 0x4e609c87d4829f 0x1efa0a7c14f09e9 0x1f5a0abc80912e2)) (q (w 0x1f9405981598062 0x4e430788e70fb6 0x131c3f340b3829e 0xf5a0a7c7e51032) (w 0xb447141659756 0x78a016c3e107fe 0x5d651d816792da 0x5d20bbc0310271))) (q (q (w 0x314c0b58ae5093a 0x183c11b88e70e7e 0x1f5c3f287a70fb6 0x29044b3816082d7) (w 0x5dc0b54161897a 0xc4a059c1390166 0x30b452c41398322 0x5dc68986d302d7)) (q (w 0x6f43ec80b30fce 0x1f841f482d08167 0x5de05987d50fca 0x3420bcc5f90f75) (w 0x5343ea417f832a 0x11720c2c7db0f4e 0x6fc0ac418787e6 0x5fc3d383c509fa))))) (q (q (q (q (w 0x1f5a0acc7a70fb6 0x38c04089090176 0x19240ac863d0332 0x1f6c1e284fd0c1e) (w 0xc461640bb8f4e 0x64e11b873e82b3 0x6f40bb80bb0fb1 0xfa40e0857e8177)) (q (w 0x69e16086708343 0x127c1d483830275 0x21c04083ed07e2 0x56406882d11a3e) (w 0xf143ed87a70fca 0x8c429f413b8a72 0xd3c18d86210aea 0x1a4438a86f10646))) (q (q (w 0xb0c1f683f1093e 0x344c27689d3057e 0x1cc43318d1f09d6 0x1e9c3f281590fbe) (w 0x2cc3f0813b0fb6 0x15e2059c1770176 0x1f6205dc4f709f2 0x842059c1bd0166)) (q (w 0x2dfa09dc3e30956 0x73c0378c41192a 0x15643538cf082ef 0x1a320d8c0010726) (w 0x15c1f08adb0a1a 0x1cba0e0c39302ba 0x70424e8a77179a 0x4f401641c18b4e)))) (q (q (q (w 0xe4c53b8abd02ba 0x297408d402d8362 0x1f5c23781c1005a 0x40c880310362) (w 0x2cc3f2839303fa 0x1dc42f402d830a 0x1e9c3f080d105a2 0xb43f283930fb6)) (q (w 0x28ba016c0b3030a 0x3d404788470c8a 0x5643dd80310fae 0x24640ae411b8726) (w 0xb408d41598d4e 0xd443f281850166 0xff41eb402d837a 0x29dc02b411b868e))) (q (q (w 0x13dc27c88848383 0xc8c23983f483bf 0x7c209dc13b1182 0x21c1b983690cb6) (w 0xb0c15f8c2b009a 0xa5431484fd10b6 0xb427a41ef817a 0xce4207818083e3)) (q (w 0xfc408883dd05b6 0x2b9423788b307c2 0x344c38a86d31846 0x1cca088c60f0d7e) (w 0x297c48c808b10c6 0x4344e541f9884e 0x1f5a086c001084e 0x29d2101c0f5103a)))))) (q (q (q (q (w 0x1ddc3f38bcd095e 0xf9425480908417 0x71c09f814101e6 0x13fc26e8c231a3e) (w 0x7e43eb8c2d0116 0x7c405987770416 0x1f543d387db0fca 0x65c03186de81e7)) (q (w 0x38c084849d08f6 0x1b3c478881d00d6 0x18e3ea847f084e 0x30b427f817f022d) (w 0x7c407980630fae 0x1f543d387db0166 0x109c39c80d480c7 0xfa434d87d50322))) (q (q (w 0x7c43ea80630fc2 0x2502031c1bd0166 0x4e206ac34b102e 0x303439f406380c6) (w 0x40f7800b046e 0x3ce27587a70fb6 0x1d740058b510325 0x1f9c105807f0ef6)) (q (w 0x347c1f0849d01e6 0x1f5c23780011846 0x1fe3d387db021a 0x3ce31e813d13e9) (w 0x1f94031807f0165 0x74c124407f83e2 0x41407e800a8213 0x64403f8cbd1616)))) (q (q (w 0x2cc031800103e2 0x159c2dc81e280c7 0x4e203fc6090c0e 0x11bc079406380c6) (w 0x3f603184f28167 0x24844f282f10741 0x8dc39f83ff024e 0x1e9c3ed82a9000a)) (w 0xaa2082c1790fca 0x10d99d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14698537099),(1,1805962143481282566),(3,1761313),(7,30239187271703),(9,14362787926),(10,3724613747799608054975243769990684050920300571),(11,136905372786720),(12,6937391256114866212516770131591240),(13,995415378846400626),(14,14161666199),(15,136903090692231),(16,70730683825116388485349511),(17,1080982120619196528),(18,1139547611097325726),(19,15704342561),(20,118211795796082),(21,7932514332890752081946),(22,1117021915707818015),(23,109407246106646),(24,15503909071),(26,8276094731445308154164325199904790),(27,136901345615986),(28,120410952581143),(30,7261870236195220250834057556320294),(31,1121514519010885746),(32,139104932995279),(33,581898015048859899945064489075),(34,284756435538831614969550995487),(37,102814740168737),(38,15975330746489054158862),(40,118211393142935),(41,17614299410440977953203345825040949275),(42,64080706283422559432220811),(43,990912328437940358),(44,409845160357314579),(45,1139547610426335346),(46,138549069316129),(47,55497297290311987246705503494408912910),(48,1139477232084254752),(49,136354945515551),(50,463918595677175822),(52,139104395567159),(53,990912328974418034),(54,262473513724727971823355183114),(56,72846488039968137544138784),(57,9335110967620418527346),(58,66196436950010233708871694),(60,4464634533977927385120),(62,4612167953620597465105),(63,9335137989766126305394),(65,954876934013198478),(71,127243907144467899847467030),(72,247613398103517339262421909510),(73,12483526689),(75,623987673119707413600631259158),(79,284757040333796326963105349664),(80,1139543211708235809),(82,76171514199764863850987635),(83,1058462474557808840),(84,13651572501526201917527),(85,156547502900490542402913964823707813822470),(86,986406526297202802),(87,8523382166934332252302),(88,9187293788211378331798),(89,8080218887670598983702),(90,11807051201152098238494),(91,986406528108871734),(92,563016479982411808),(93,24696987749),(97,409868250168680467),(101,20267163662),(102,522480784801194034),(103,10551947455322220773387),(104,450378656582459406),(105,121510397894811),(106,72846304013949990973390962),(107,4340896223886439635206749901029407),(109,307045703955184262902748733472),(110,8855148803292720791582),(111,9335137998011993661554),(112,55011437905148507632959519),(115,9186996507748172447766),(121,8080070268882895757334),(124,555387015516291389645947698718894205321222),(125,5866771764703640297614),(126,136351925035039),(127,5801383212056397883288890477117471),(129,26296202859673312393682958),(130,344406966280499197356711591484458948362271),(131,544749838202951158768449142817),(132,20267221027),(133,626462645544871958818315198609),(134,1035946125688234105),(135,1396214294534086694),(136,337594504640371099876408274524410971684892),(138,9335174017465445892210),(140,1085497266796888209),(141,1040445326933696657),(142,9335020892325443477618),(143,72846267097939997529555142),(144,2515288693821595278891962281033762),(145,8670956121173276180594),(146,14315236417679198011424),(148,626472622171607642554435346547),(149,319901816720906869024092501516591881773070),(150,4612194984015327363104),(151,282280554353289553171869614098),(152,76170370127770295754121246),(154,76473745650164371492618354),(155,6490997545790706143305672766152736),(157,123323420671536547930693664),(161,563012081130143773),(165,34457706651298199509360650),(166,450403395728310303),(167,9298276008123998036056),(171,11807033213143613030432),(172,9335137998014544208072),(174,1058466873409667279),(175,8782565635006296249892509514383366),(176,76473450461721847154524317),(178,846813858651681905616595124311),(179,9335043387784330190962),(180,69823103931107737904537631),(181,106394622675020510539767840),(183,100060859990047),(184,7637668203529170501777),(185,1288047087694594070),(186,9335137989764784038002),(187,596753294007457792766359249038),(188,102266796187680),(189,1288047087694561294),(190,43985767284767),(192,1540279456911474758),(193,6715299469140554866704),(194,113262180171807),(195,1855549574513688593),(198,9150666050928169631776),(199,12214255649),(203,193520221224992),(204,1288047087694594062),(205,1558296054712582170),(206,1558296054712647706),(207,1751943688038268943),(208,8357263916845346266558722539274272),(209,1117024661197946912),(210,1040445325590577175),(211,1382623778508455942),(214,708176662587380121594640662619),(215,1139543212648005808),(216,9335137998014544208058),(217,247615513834292062811819606041),(218,66196436765362096076742670),(219,50033617788953),(220,711630868900479006),(221,122414291183437625738649622),(223,2332729671694228797331117286088726),(224,8080606260471746764934),(226,86871620321313),(229,2028466292051599846406918072688663),(230,203423812050994),(232,1085494517749325969),(235,1558296054712647754),(236,111234457600773039487164461),(237,14905419600110310195234),(238,8357263916845346266559274643898400),(239,202317723639887),(242,2028456387322359838346022978994186),(245,11437526317883373985814),(249,8707921659766699933834),(250,968389382498607239),(251,1058462474557333643),(254,1085494517682487497),(255,1139540462795399282),(257,66195551488298987227963415),(258,15053047625036465766440),(259,391843957598208031),(260,1472695771055865862),(262,508966138500546592),(264,193520221159456),(267,391843406298734606),(271,1342132619454013450),(277,8892389103251701997713),(278,391843406298734618),(283,450378656582459409),(288,1121528813870252205),(290,963870386419859479),(291,1121498023584923801),(299,136351656902688),(301,128107534688406),(304,1378164161628233746),(306,102816485367922),(309,102816350888050),(311,118211594100883),(312,819754100241612915),(313,1058466322848080019),(319,14020966716625668972576),(321,75264524660120517112094834),(326,136905372786869),(329,9335174029561348718773),(338,297137346941367964621597106216),(340,126456119214201),(341,32342455257716895141478406),(345,123617129618052973334986786),(349,193520221225040),(350,614090803521047510010643480606),(352,1823976541990764550),(356,1841990940500246534),(359,136905372393641),(360,66528037437472),(364,9335115470669350404252),(366,3449203),(369,9335156003616356540603),(371,1080990366620844071),(374,72846488431799449416040480),(380,819684821143117841),(387,136351925583904),(388,420),(399,1824012830304206920),(400,1747451636638908488),(401,1837523629186318408),(402,1769969634775760968),(403,1751918947952836614),(405,1769933346462318598),(406,11806618852287255412760),(407,63140865398124028221031242144504447048),(415,14942272545964605792262),(416,12027664488512367419398),(417,12027736546106405347334),(420,19109802627393729415829663466943430688),(424,15772475506),(432,59485386977857125842259524010826317858),(436,6125535306748698934758688518455302),(438,136351924543520),(441,1823976542863245327),(443,6789122479188201316487),(448,12175256457150223441930),(449,262473514573395310948597170186),(450,55497419007054343473973257905663180870),(451,1837523629790265373),(453,4206091864025759563782),(463,8634067138824910782578),(466,199018785939533),(468,1747451637243011144),(469,1245217),(470,307045703955184262902748741664),(472,1139543209493733491),(473,1067473522573025395),(479,9187564043223025680528),(480,1666451723256750181),(484,1837523629521952844),(485,1139547608681250930),(487,1504246261309030414),(490,8080637785666051260531),(499,66528037429321),(507,47834259308566),(514,1540279456911376406),(516,15975330746489054158865),(518,465522895143708307142464802077541291606022),(521,424),(523,117112015798416),(524,12470512451469814947858),(525,2535600816102105216254875384741922),(527,118211795902578),(529,120410819158130),(530,37782621630646255477915682),(531,120410953375858),(534,120410684416114),(535,7342159966391041777686),(536,963886882650996851),(539,8523391177982414659698),(542,61479310120983581664321861974965420066),(544,106394770266964405961097232),(550,68725584298016),(552,9003002017000365203609),(553,76473708761182573486997692),(555,1540278906820018198),(557,1558295504352788506),(562,17594266599438),(564,136351656902713),(573,136351925338201),(574,1139547609016713330),(576,9335137985368885264541),(578,171154380106678286),(579,252219173399347214),(580,8388870173),(581,50583440949280),(602,74962034874184199735730190),(607,563012083009683516),(611,563016481593032760),(612,10201727009),(614,1116992773749473310),(615,8892389092256384262289),(616,344078),(618,23878351220444054044270614),(619,10551947455322220896270),(620,12322888959833657655327),(622,43432857034774),(627,30790016974870),(628,66528238829624),(629,432),(630,416),(631,9187564043225106022514),(633,1884275),(634,1917043),(639,43432857034778),(641,36573843430029008950460454),(654,13282196222757367775272),(655,1396182408629731369),(657,136350046027809),(661,7637663695530825400353),(662,136905372598441),(663,9150548917747116654614),(666,1135039063197860026),(682,277331515939561726010775109666),(689,1058458625931436205),(692,1121528812594897041),(694,9335151511563211866284),(695,623997044324487282061497999474),(714,13651113095327587426343),(715,63779392602162),(717,16443400306),(719,136353804386393),(720,14161436786),(721,134154512908402),(724,13872496542212319518776),(727,136905640812658),(728,1117005962520485920),(729,1139547609687883890),(730,139104933027954),(731,136905641074802),(733,139104664330354),(734,1135041810500321395),(736,9335137998013873062076),(740,842271545871089778),(741,139104931954745),(745,139100906021032),(747,1085494517279621265),(752,1121530463137374361),(756,30239120154649),(764,8120623136),(766,1135043459901522009),(775,428),(780,14315123789751604543522),(781,282280554021248159845097685010),(784,15089887040847405711394),(785,3449143),(786,4280162589641406038090),(787,176478596423718),(788,3547439),(789,986406529451376754),(792,136905372786872),(798,17594266632214),(799,3350811),(800,3383583),(801,75264524642054433703165984),(804,3514655),(805,3547423),(806,139104932503705),(807,27649343520),(808,307039355139001662269479469084),(810,6125540270296067348021251699720226),(811,120960977133715),(812,3186987),(816,3350827),(817,5906235424),(825,3383607),(826,75264192078219908173053974),(829,26297162157928486757777430),(830,3547447),(831,139104932528242),(832,13872496542763753201720),(834,10551929453568162258970),(836,7785570386),(839,8670956116774760177821),(840,3547457),(841,3318087),(847,12765664863547799822362),(851,9335137998014544224463),(854,1135044010866016371),(855,3514703),(857,981902930495455347),(863,3514711),(864,9298280541963484373107),(866,450585),(867,264946977058585738679398121486),(868,64985297241889629805297678),(869,3514715),(872,120410953269362),(881,3449191),(882,941365585442832528),(888,3416427),(889,68727060914256),(890,132506990485703),(891,344102),(892,4026990624),(895,3800421136337516027918),(896,1612425572171702342),(901,32987429388305),(904,30788406132753),(905,175925551767584),(913,563013732679901276),(915,66527433523256),(916,10552465453941830967318),(918,508963938403745824),(919,37783396492987540009615392),(920,458784),(924,113262181203983),(930,936862535235395729),(935,1135044009322422387),(938,136901480063090),(944,986399381619105906),(960,62128313196576),(961,9335038901779036323954),(975,1135044010866090099),(981,8670960626971792859293),(992,120410952753266),(1009,1139547610761625714),(1014,1288072926284996630),(1019,114907086028887),(1027,1121511768487010418),(1036,136351925583929),(1037,9187564045424532250829),(1038,120410952876146),(1042,990912327095312498),(1053,1121528264047370354),(1057,1139528917520367730),(1059,66196141802109452939427862),(1060,9335169526510470668403),(1064,8670956116770867437683),(1068,1504264403250921542),(1070,64986551913254707258335368),(1072,113813011112078),(1074,166029074620433),(1075,3383655),(1076,1445673074652561430),(1077,9335174026808475754610),(1078,1117019161626460249),(1079,626446022704158281875865084041),(1081,7584153680),(1083,1058459725644046478),(1086,3449209),(1087,4464621029226359226400),(1088,1139543212648169641),(1089,3383599),(1091,1058466322848489614),(1092,30238650343438),(1094,2892063),(1098,157232243326993),(1099,8523382168583667310797),(1101,36573843362457421347078166),(1103,9298280541963484291187),(1107,986399382491603083),(1109,8523382168583935721586),(1110,1058466873409683663),(1113,226506979254304),(1114,116562259992721),(1117,139104932823154),(1118,166033168457770),(1119,986403230916870298),(1122,114363101986887),(1124,1657391190909968463),(1125,139104932921458),(1126,9298244509318241714379),(1130,1396182408629731366),(1131,118211527385238),(1135,1139543212648366288),(1136,1139531116543623282),(1138,66526628208720),(1139,3514721),(1140,2892097),(1141,3481935),(1143,9298140884740269309982),(1144,86322065752154),(1146,14362001441),(1147,102814874558598),(1148,87421711769734),(1150,1139531116141191322),(1152,3481903),(1153,32987899232270),(1155,11843201539279130247199),(1156,127008023109782),(1157,9187564045425672847533),(1158,3449175),(1161,1040445326866129038),(1162,6912663566),(1164,139103053766856),(1165,1117010367546597430),(1167,3416445),(1171,9335151499467107565724),(1173,626464461073684928479320195186),(1176,968388282987126926),(1177,1139547609687761010),(1179,1139543210634641553),(1182,990912328639283339),(1183,1139547607003398258),(1187,1135039063399211180),(1191,101716705247376),(1195,113812741693455),(1196,171154380106678289),(1199,837748151007035408),(1200,9298275992726473170974),(1203,132505379938511),(1204,8486430102296889712670),(1206,1139531664151781490),(1207,1058466322848465038),(1208,175929981067296),(1210,175930249314333),(1211,1139544862318485724),(1213,986406529451647123),(1214,139104932405362),(1216,1085497268072161425),(1218,1058466323049865370),(1219,1139547609218121885),(1223,118211393167510),(1224,8080511648040630501465),(1225,1657393389933256784),(1227,8892371096552592826482),(1228,9150670557827942711496),(1231,1139527816330846322),(1232,16710967353),(1233,1121530463741853896),(1236,1035911480870232088),(1238,118211795402866),(1239,1139539913039519931),(1240,1058466322915647686),(1242,819734300642762767),(1247,517964540790104090),(1249,68725584314442),(1250,1666468766894940242),(1252,1441220603993653277),(1254,1630371792169033802),(1257,68725584363552),(1260,1085497266461343889),(1261,14430126215),(1262,9335137963375833579550),(1263,114363102478471),(1264,968389382498762887),(1267,202317723697231),(1269,68727060914255),(1270,1058460275534078091),(1271,136905574195431),(1273,8080642293117458972786),(1274,8080367507011749019670),(1276,1035946126091075698),(1278,1121528814205984976),(1280,15089999657227509891106),(1281,819742001720664094),(1283,4766908538978287230469930816168050),(1285,1121530463204581529),(1286,72846488431799447536992288),(1287,767614104159990935534109646886),(1288,297137347494716228791800496162),(1294,1139544860908806301),(1295,14428987415),(1297,9150287688078612226075),(1298,121510330515570),(1300,12483543073),(1302,9335174027361318961352),(1306,1139543212648267957),(1307,1139540460714762354),(1310,931039717331005828323848421448),(1312,139103053611165),(1314,1504264403250921486),(1315,1117012560395837527),(1317,7464223873909382567510261274869794),(1320,122106119917489475364913186),(1321,127008022667399),(1322,931043344219167655751412547668),(1323,136905372278937),(1325,11807051246232075632672),(1328,1058466873409265803),(1329,1139540462862295195),(1332,9335137998014275797193),(1338,4612231004563861405727),(1339,121510733349021),(1340,136904768422005),(1344,1288047087694594065),(1345,12618090908207934595091),(1346,1121528814004502732),(1347,1585335794150318160),(1348,139104060407840),(1349,9335110967620351402099),(1350,117660227412057),(1354,9298140884735168348190),(1355,1117005969499996192),(1361,9187239745015581425809),(1364,113260302041103),(1374,986399382491603098),(1380,1121530463137751250),(1381,1058460275534192779),(1386,113813212414094),(1394,1585333595462623264),(1395,136904701190297),(1397,1585333595127021600),(1398,1058466322847948881),(1401,1585329197416046624),(1405,139104932528309),(1412,6973711533054328791094),(1413,10604478497),(1415,2332724718724998253256490438705158),(1416,1504313883555913798),(1427,1040445877024710791),(1428,936862535235281031),(1430,1139531116342476954),(1431,136903225057464),(1436,491576),(1438,11031603344631304355874),(1439,113260301500449),(1441,7711644334306893152404),(1442,463901000336613398),(1443,1040449725651321031),(1444,12617969311018801094687),(1451,968390482009923719),(1452,1139543212648366256),(1453,8855491084563197567006),(1454,7933045807683017572498),(1455,1085496716369961130),(1457,1139544861982433437),(1459,981886980529446987),(1460,113809252556943),(1461,8043600154838469697559),(1462,1657391190910009447),(1463,132503232192657),(1465,1121528814205984944),(1466,6174670880),(1469,1139544862318485692),(1470,131951999451169),(1471,132505379938449),(1472,990912328639144093),(1474,10604380193),(1476,1135026963468754974),(1479,1116992773749678110),(1480,1117024661197946937),(1486,1053925882802675799),(1487,1058472916629209118),(1488,1499166),(1489,1080977172481056822),(1490,129206643695786),(1491,6789217058629136621704),(1492,927841589400092687),(1494,9187293788211378331784),(1497,1139531116342124698),(1498,1058466322848104590),(1504,8671005660219421343883),(1505,1080977170870697999),(1508,1058466323049701515),(1510,138550948626493),(1512,1035941176207327271),(1513,1139543211641364653),(1515,963872585443115031),(1516,8486322015906839584791),(1518,1117019163639873575),(1521,355805263430934550),(1535,136901614207129),(1536,7933045807684426907800),(1538,1360250921812328486),(1540,86871821565985),(1542,1040445877024596103),(1543,1058466873409659027),(1544,113813010571345),(1545,1058466322915647623),(1547,1121530463808970936),(1548,9187564045424129376432),(1549,1139539912234213546),(1550,1085496717511073962),(1551,76473708761182573487063239),(1553,66526292607008),(1554,9335137998015349203089),(1557,491552),(1558,136353804664921),(1559,50583440949277),(1565,563016479982411856),(1566,129206173704365),(1569,139104060121269),(1570,5903674260600472608903),(1571,1515552),(1572,23690944544),(1575,1135043460169924701),(1577,1085494517682217105),(1578,1135033560404377661),(1580,1135020366264647741),(1581,1612345297286586423),(1582,136902688047273),(1583,1121528813870096557),(1584,3691249689),(1586,1121528812259319953),(1588,127558851551271),(1589,65889777709046191922167814),(1590,12483493921),(1592,123616354679158742280585245),(1594,1116992772810154000),(1601,3948013102772724670478),(1602,123617277286604795088936994),(1603,12027736552154121953286),(1604,391843957598109727),(1609,9297978718315480530976),(1616,10470162465),(1618,1693419987324821559),(1621,1117005969499996217),(1624,139100905865373),(1625,66498779238544706291048588),(1629,1121528813870047385),(1630,10604445729),(1631,98967926169768),(1634,1135043456009175133),(1635,1135020366264770638),(1636,1135024764043100249),(1644,981886983817388059),(1647,1080981568514555993),(1648,117660227666009),(1667,1067482318263410886),(1670,8671010166567827783815),(1673,413),(1676,119857371365409),(1677,128653464518689),(1679,6174736416),(1684,8707921659766498492554),(1688,16926990787607296603275286),(1691,1080977170870444062),(1692,1441288232415461408),(1696,1035927979517337616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x482055c0ed0155 0xb0c5b6857f046a 0x7ca08bc50f057e 0x24dc0d789d9073a) (w 0x1411b873f16de 0x25c406f87bb0552 0x1a1c3d387db0ab2 0x42c00540059a26)) (q (w 0x4740e781f716ae 0x30b423d873f0faa 0x1f841d681871192 0x33643f3813d000a) (w 0x1bec3ee87e50fb6 0x18ec07c40059a26 0xcac164872909b2 0x192414a82a9001a))) (q (q (w 0xdf4183860f0d5e 0x1f943d387db0faa 0x1f640a281470fba 0x18c3f2810500c6) (w 0x5457940f98fbe 0x4340bc401587d2 0xeb461680150faa 0x1f6c3f380f90fc2)) (q (w 0x1f643ee87e50f4e 0x1abc3248d130da6 0x18c07e80050c1e 0x1f5419c8b28800b) (w 0xde43eb84d90302 0x125c24c806b0816 0x8dc24e83e10e7e 0xaa44c881970cc6)))) (q (q (q (w 0x1b4c3ee87a70fb6 0x183c35f86af1a26 0x544b887ba802b 0x344c34387e501fa) (w 0x259c1ee401580c6 0x4f400a800481f3 0x207408982a8800b 0x42e5d18aea820b)) (q (w 0x115452a85130751 0x10ec35b870d0832 0x66c22d8003064e 0xffc1ed83790186) (w 0x2a0439c80810e7e 0x1c543d387db0322 0x4403b86cb1a26 0x18f430786490332))) (q (q (w 0x4340c240038fba 0x36c3eb40c38fca 0x1f743ed80c301b7 0x1f943ec80030fc2) (w 0x1f9400280fd02f2 0x24c419b400380c6 0x26b419b40c3916a 0x6c42784113868a)) (q (w 0x4860cc81910e72 0x2a093c1910e71 0x421380ad03ea 0x4843f0812701b6) (w 0x5430786490332 0x1f6c3f287e70fba 0x3f4001800500c6 0x15645348998802b))))) (q (q (q (q (w 0x3f410187ba815b 0x54002863d01c6 0x27cc05640038006 0x12741f0815c800b) (w 0xb2200acae515d6 0x1b4c154813b001a 0x1f646898147028a 0x1f5206dc7db0f4e)) (q (w 0x13fc06d810d821a 0x43403180030fca 0x36e18387e500c6 0x344c369816b0fb1) (w 0xaa06dc00301b6 0x4143f2402b8946 0x27d40ca804c820b 0x13ac3d387db185a))) (q (q (w 0x36c08287d7027a 0x492082c06301fa 0x3b4086c081064e 0x38c008881d0fae) (w 0x1924082863d0332 0x36c07e80030c1e 0x4163f287a70fb6 0x48c3ea842f0da1)) (q (w 0x18ac27880e306f2 0x3f406d8063103a 0x7ac0974121827a 0x139c31182f3018a) (w 0x1f5c07a83090df2 0x1f6c07e80030242 0x18c3ee87e50f4e 0xe08288190f76)))) (q (q (q (w 0x36c07e80390c7a 0xe411687d68073 0xe08287bb0006 0x119a01cc345014d) (w 0x109c00240638226 0x1a9c37a811e800b 0xe4c039855902b2 0x3164c78336814f)) (q (w 0x36e0b9813d108d 0x2dfa001c1bd0005 0x3f646f85df0b7e 0x9040e8828d03c5) (w 0x44e29684ee820b 0xcda08fc5af1415 0x32c02641218b7e 0xfa43ea40cb8c52))) (q (q (w 0x11343ec41258fc2 0x78a093c1250fce 0x202a097c2cf0eaa 0x13aa08ac1150056) (w 0x172c39841398196 0x148407e84f48277 0x344c37d81dc827f 0x195c49e800a8283)) (q (w 0x2b2423189db0896 0x149c19b4147883a 0x2d1a0a3c1470d5a 0x5762318467083a) (w 0x5a423289570cc5 0x36e44680da82d3 0x36a0b5c5b70bc5 0x36e1c9801508de)))))) (q (q (q (q (q (w 0x5e6360889f1159 0x26c40e280c91685 0x5541a3811b130a 0x9cc1c981ab14ee) (w 0x45608a87fc8193 0x25bc19b8a0706b1 0x12740954155910e 0x8241a0412b8816)) (q (w 0x3c607a80f101d6 0xa8c15082770715 0x5fe02381ed010e 0x3120c0c1951229) (w 0x14619b834500a2 0x19f40b9817f02f5 0xcac31a40c58c96 0x61e008808d811a))) (q (q (w 0x168a05fc047017e 0x10444e141938896 0x156437a89b0832f 0x44a0acc6a702b2) (w 0x347c5ba891b07c2 0xcf40ef83848227 0x11b423583e915e6 0x58c1cc83d48337)) (q (w 0x34dc54a40098012 0x6be214826e82c7 0x21b20cdc19b0f01 0x1c47a41b18062) (w 0x26604c8bc0838b 0x22b2073c41101cd 0x4842f141c7839a 0x29da0e6c5270243)))) (q (q (q (w 0x71e0e383930236 0x11c40eec0310025 0x7ae001878c83bf 0x1c6237807115d5) (w 0x142138b7f0159 0x2a22002c55903fe 0x316c00980050036 0x156414a83090dc6)) (q (w 0x12743fb41ef9012 0x1694286897711be 0x7c623784e90e4e 0x2ce20facc1f07b9) (w 0xa84060861b05e6 0x7e628a85ad11aa 0x7fe4358037127d 0x2c60588aa303c5))) (q (q (w 0x1b2101c2950625 0x1f7448a88bd0092 0x1c4c398827d0f4e 0x316c3ea406d9856) (w 0x1a1c3ed806c8413 0x1b627586291a26 0x1b20e0c3930381 0x82e514806d8a72)) (q (w 0x264005810106ed 0x126403b812a8203 0x4ae1c98bb5130a 0x38c07a881d0025) (w 0xa7406082a0841f 0x40400682af011a 0x93407d80490016 0x7b439f895f0492))))) (q (q (q (q (w 0x1f7463680930392 0x19f431481ab0f4e 0x2641e2819109d6 0x3603680070416) (w 0x266342813d0255 0x25a080c46d0705 0x4c3ae8ce101d2 0x2a142f340e9852a)) (q (w 0x65c3ec420b82d6 0x156c08c41978fce 0x4663a1820b02d6 0xc2437182090fb9) (w 0x36006806d038a 0x16dc2118a2508a1 0x3260648c0e80db 0x1c64b888e900e1))) (q (q (w 0x2fc0e389bf0fb1 0x15f412587d509c6 0x8d4118829b13ce 0x3dc077865106d2) (w 0xb7404782810a32 0x13a439386fb0c52 0x13ac1848b390e7e 0x131c0e481c31a26)) (q (w 0x1f6c3f08c2d0126 0x1c006802d0f4e 0xb615c836d038a 0x1f92047c39307a9) (w 0x54455e402d805a 0x26e04d8850817f 0x206461681f1029d 0xa540e280070fca)))) (q (q (q (w 0x341a8836d005a 0x16fc28386b2805b 0x6120a7c5e30bce 0x179a0b5c00d0062) (w 0x29840f941c7839a 0x157c25b838d0c12 0x1cc415781c6839b 0x7340f8c00d005a)) (q (w 0x310c57d41cd8406 0x1cc4157814e83e7 0x1a220a7c02d001a 0x1cc420882af14f2) (w 0x7cc0f185290fb2 0x53c00981f10abe 0xa540e6802d001a 0x18841e4809e83e7))) (q (q (w 0x1c4c1d181a10562 0x1f843ec81f10e62 0x1bec16e83c10f4e 0x13f468983090d0e) (w 0x4c01685cd001a 0x53c0f9822f052a 0x3f41df409f839a 0x27c290806916b2)) (q (w 0xeaa04fc00d005a 0x2b9c1d540fd8c9a 0x53e04f800d005a 0x102c04981511765) (w 0x149c2ef85a50d12 0x53c0f18561145a 0xc4c0038a8b01fa 0xb4006809f052a))))))) (q (q (q (q (q (q (w 0xc2416e80a8829f 0x78c2b08b628153 0xeac05485a50bc2 0xb40a7809301fa) (w 0x27e04f81c5001a 0x34a2054c1850f19 0x19d207ec0010726 0x79458781e701de)) (q (w 0x22419d850d054a 0x2a1c4398551010a 0x4944f38a4510b2 0x1f6c3f087e70faa) (w 0x27c01685cd0f4e 0x151c1bc82950026 0xc4c07e8009044e 0x183c36986fb0d5e))) (q (q (w 0x27c0a385711a26 0x51e14a800d005a 0x27ba0a7c5410149 0x94c19b81e30b86) (w 0x27f45b9874f080e 0xb404f814702f2 0xb40a3814f001a 0x1dda0a3c00d013e)) (q (w 0x1f540548143017e 0x24c04f87e10fce 0x151c07e8227114e 0x2a60a3838d0662) (w 0x1bec3f089e70fa9 0xecc4a388971a26 0x27c00680a90a92 0x51c1c680a5028e)))) (q (q (q (w 0x29604f800d005a 0x1f643c6816b01ad 0xf1400684fd052a 0x257c07d800a8153) (w 0x1d745658b270e7e 0xadc5e683e107e6 0x1f643988c2b089a 0x27c00687e10fce)) (q (w 0x2a60548191078a 0x6a41ef80e3005d 0x26fc0cb813d06f2 0x724251841112be) (w 0x6ac1e287e70fb2 0x2a45148191038a 0x27c093402f813e 0x79c28e40a9805e))) (q (q (w 0xc7c33086eb180a 0xdec2a9846d0792 0x279c54382bb10e6 0x1f5409281970946) (w 0xf043f087e70fb2 0xb740548007038a 0xc2436986fb0c52 0x14e40178d1309d6)) (q (w 0xb42e6800d09fa 0x91a054c0a5013e 0x3a405fc63115ce 0x2a401880a5013e) (w 0x1f9a06bc00d005a 0x91c3ae40e9813e 0xf840d9852d0c62 0x190c5ba82ef05e6))))) (q (q (q (q (w 0x1f6c3ec87d50946 0x3406b80e90f4e 0x29605480a5005a 0x2a405280bf18d9) (w 0x1652052c02d001a 0x19645258c050bde 0x186437d862905ba 0xad468984eb0612)) (q (w 0x1f9c3988c2b0562 0x14e43d387db0fc2 0xb42e6800d09fa 0x2a6052822f013e) (w 0x128c1088c490c61 0x27c0bc87e70fb2 0xb4054824107c2 0x305a06bc0a5001a))) (q (q (w 0x94420b85bd188e 0x35c05482411216 0x78404f800d005a 0x257c44340a9814a) (w 0x7240de809b0382 0x2a41e28a290126 0x41c286879e8137 0x1cfc622887300de)) (q (w 0x24c0e4800902a2 0x1f840928a2918da 0x27c01680070356 0x2604d80a9014a) (w 0x1d3c12886e51879 0x24037c2411216 0x27c006802d0136 0x32cc6504009814a)))) (q (q (q (w 0xffc11f86c10992 0x9044858c5f12ce 0x27c006802d005e 0x2405481ab014a) (w 0x52412f8598805f 0xdfc34f83c90c7e 0x128c20882bb06f6 0x1f5409281970386)) (q (w 0xb741e087e70fb2 0xc240c886d30d96 0x27c5148d130c1e 0x2405481c5000e) (w 0x294017806f005e 0xd4404f800d005a 0x7540844009801a 0x152c1798a4a801b))) (q (q (w 0xbe00484f4805b 0x62422480d90861 0xdb2037c4bb1766 0x292a04dc02f0276) (w 0x344c15882f30df6 0x27e2fc87311856 0x1c84212832f1a3d 0x344c1f883ed056a)) (q (w 0x17e437987311856 0x26c3f380a58a96 0x1f7c3ed87a7005e 0x13c204dc7e10012) (w 0x8bc2b640a98012 0x35e17585eb0ca2 0x1bcc074c3ed0835 0xa0406b87e70a96)))))) (q (q (q (q (q (w 0x2ce427485190b4a 0x1f9440c8c2d194a 0x1c3ed87a7052a 0x344c38a81c30fc2) (w 0x26c0e280090fbe 0x290429388ca81f7 0x16d42f08cb10b66 0x1014071817081fb)) (q (w 0x1d14593833911f2 0x14d437983e109ca 0x2a407d80fd0fce 0x72439f860f0d7e) (w 0xbc5148c6d0126 0x26c0e280090fbe 0x11bc030409b8fc2 0x3dc15586f680c3))) (q (q (w 0x2354150827b0182 0x32940f684e90a2a 0xae43ed87dd185a 0x13ac33e8d130e2a) (w 0xdb401381c5000e 0x5840ba40fb8012 0x41e04d829518a6 0xe7c084cb670a79)) (q (w 0x24dc52083370a92 0x26c00485d70b0e 0x422092c1070faa 0xc1451b84bb0a92) (w 0x1f540928b6f12da 0x1cfc286802f020e 0x71404981c9194a 0x1bc46898715004e)))) (q (q (q (w 0x3ec004809b09da 0x314c0b340fb86da 0x3ec3f2410782c2 0x42610d88bc81f7) (w 0x2a4290802f1195 0x78a017c09b01f6 0x79c37b40fb8ad2 0x49e5008204824b)) (q (w 0xd9409381e7141d 0x54459c85f111ca 0x3294275867d0c52 0x344c38a82b90bb2) (w 0x10340f2808c8287 0x87407b80ef074a 0x79c09282a1049a 0x30ec1b28b39024e))) (q (q (w 0x17642d581430fb2 0x24c54681c9194a 0x1e9c3ed87e71452 0xc05484fd0ae6) (w 0x19f43148d130e2a 0x1bc430786bf09d6 0x6ac017809b09da 0x2401381c5000e)) (q (w 0xe3f282b906da 0xc05480170135 0x24e5b7856e804f 0x31b40e4811f0e7e) (w 0xbc04d84f50a42 0x9c00480030152 0x4d2004c7bb0007 0x1bec08b4027803a))))) (q (q (q (q (w 0xbe61587311a26 0x26004831103d5 0x270c19384390641 0xf6c0058379017a) (w 0x11341b183e113da 0x26e3ed87a713a6 0x552054c13b0011 0x26c3ec88f10246)) (q (w 0x1dc043808110ee 0x344459873f179a 0x7c68982371856 0x1f6c3d380090626) (w 0x2a43f387e10f1a 0x46c04e409b89e6 0xe4c02b8919110e 0x654055409d8002))) (q (q (w 0x1f6406881bf010e 0xf143d387db0f1a 0x274054c0310fae 0x14e40048313003e) (w 0x1e7a055c09b09fa 0x2dd41f089b10a0e 0x7c1c98057093a 0x2ac04d80090626)) (q (w 0x13f429c80a8803f 0x26c1a8801f0136 0x15e278801f9452 0x1f9a016c27d0059) (w 0xc6c398802d0276 0x13f42e687df0fc2 0x3468986fb0d0e 0x13d400484eb0c52)))) (q (q (q (w 0x1e340de801f00ae 0xf6c03b80ca803f 0x8dc39f83ff119a 0x14843d387db09d6) (w 0x940bc800900af 0x26e004801f09e6 0x1f5c5eb8ce1012d 0xc4c012809b1976)) (q (w 0x2400f84f30062 0x4bc5b7822a812f 0xc4c11b873f0eaa 0x1f6c3d38009003e) (w 0x15a04dc4f1012e 0x7c04d8351004a 0x28a43c680970012 0xc5d087ba8013))) (q (q (w 0x2600480038322 0x7e1268c69079d 0x1e743c883e90371 0x1f4422687c280af) (w 0x1cc44d08872812f 0xb443db81408137 0x240c240a987d2 0xe0018a290f1a)) (q (w 0xa004c91b1925 0xbf400140ab84ca 0x46e1118002822f 0xa091c2250005) (w 0x56c001412f8b92 0x5060a98002826b 0xa0a1c2e90005 0xc3400141478606)))))))) (q (q (q (q (q (q (q (w 0x53e18780028293 0xa0a8c2e50005 0xb84001415385be 0x56e135800282ab) (w 0xa0b0c3010005 0x26bc001416785fe 0x5c63b0800282d7 0xa0baca630005)) (q (w 0x2e0400141859612 0x65e5e480028323 0xa0d4c8070005 0x158c00141b3904a) (w 0x70626780028373 0xa0e4c8f70005 0xb8c00141cd8d1e 0x7862e9800283ab))) (q (q (w 0xa0f2ca1d0005 0x12c00141eb97a6 0x7c63d580028097 0xa0f9c97b0005) (w 0x2e8c04b40038046 0x11623780448047 0x25e4048cab00c1 0x18f2101c2150a65)) (q (w 0x183c32481990022 0x81648383188023 0x1dd448d84af0e5d 0x209a104c7cf0fa2) (w 0x6040cc41ad835a 0x9740a1419988ca 0x8c459e8c048427 0x8cc59e821e842b)))) (q (q (q (w 0x32f40a3806e8437 0x1be00381ab1616 0x662109c2190425 0x32a0ccc60f0c92) (w 0x1102110c4eb0f8a 0xf74111c3e107fe 0x1d22112c077176a 0x22c03d880118ca)) (q (w 0x8865d48220844f 0xc7415a82150491 0x2ed45d442159856 0xa641b4422980ee) (w 0xc7418d87130562 0x8b63d7882b0457 0x1abc47386fb0335 0x344c343822c8337))) (q (q (w 0x18f400884131202 0x1ffc1154011827a 0x38c07580131212 0x22c043863d0d0a) (w 0x343258d130d0e 0x208a115c4eb0c52 0x7640ed422d837e 0x8ce19f81d98dd6)) (q (w 0x192c31e86850349 0x22c2d841a589d6 0x8ee007824c8473 0x1e2a11ec29701cd) (w 0xe1a09cc7c50272 0xfc4022811118e2 0x1f3c16182d115ca 0x9f43e287a50bd6))))) (q (q (q (q (w 0x2772022c7311856 0x10f2088c0690bf2 0xb741188215052e 0xad415886870c52) (w 0x13ac615830909a2 0x17ac2fc87311a26 0x13d43cb87890a72 0x15e08880568463)) (q (w 0x8f204ecd0d0139 0xc410a8793001e 0x133415886870c52 0x1e543988d1309d6) (w 0x8c403b8057013a 0x13d429c87890f2e 0x1a1c0ab400f89e6 0x15e0bd84dd0c82))) (q (q (w 0x4a2088c84902b9 0x190426b8779028e 0x5bc0ab87fd0d0e 0x38c07a80130222) (w 0x48c2a3405780ae 0x15c27941118732 0xbb202bc4f5001e 0x15645bd85c10b4a)) (q (w 0x45c61281e28247 0x202465589810246 0x13cc02b808b1552 0x13d42ac8069001e) (w 0xcdc0aa8ba480af 0x253c2df83b1165e 0x148409f85df04aa 0x156402b8b7313fa)))) (q (q (q (w 0x15e27984f500d2 0x13ac23286290475 0x4a094c00f0247 0x8e4094413f842e) (w 0x5ac3fe4157801e 0xac40ec81bb038e 0x192c0ca82af056a 0x8ac3988c2b0df6)) (q (w 0x173427e8d1309d6 0x2f0c04587a90ffe 0x13d402b81570252 0x2d2202bc00f09e6) (w 0xdcc20a8a83190e 0x3405d81d90d26 0xac435f86290df6 0x183c2758d13056a))) (q (q (w 0x2ee04387311856 0x3d41e284fd037d 0x27405d88230f66 0x4c020813f00ee) (w 0x13d427e85cd0062 0x15c1e2800f09e6 0x15c01884f2827f 0x2ee2fc80ba82af)) (q (w 0x13cc27e81290346 0x4fc02b83c5001e 0x288a094c1570026 0x1a444b88827026e) (w 0x4a40ac84eb0c7a 0x4fc0ab801301ea 0x13cc27a800f00ae 0x15e110878a801f)))))) (q (q (q (q (q (w 0x244c0904129801e 0x1dc4da82af10ee 0x1e2c09480d10e62 0x13d400787c50f4a) (w 0x3c09c412189e6 0x12740c28608826f 0x4c3d2891b0692 0x183c47380448273)) (q (w 0x1f2c2ac8138808b 0x1dc04e87c3008a 0xf140188013026e 0x3c3c581210252) (w 0x13cc27e84f50a72 0x17bc2ca824c801f 0x18a404f87311856 0x11618482dd09d6))) (q (q (w 0x48c3c487a30f3a 0x276279800f09fa 0x64415789c90ef1 0x202c360889f0c62) (w 0x4a600b84f28243 0x27209bc1c1017d 0x48c26684f3002e 0xa5c0638596813b)) (q (w 0x17bc0ed821506e6 0x18a42a982b50562 0x27c3988c2b0d22 0x13f45e184eb0456) (w 0x31e04587a90ffe 0xf84090844d0ff9 0x1a4455484f3020a 0x31c007880b09d6)))) (q (q (q (w 0x274007808b1016 0x27411c84f30a72 0xc6c17981a0818f 0x1e8c3c484fd0b9a) (w 0x2f0c26686fb0f22 0x3c68984eb0d22 0x274063812909e6 0x1b2204ec0c7099a)) (q (w 0x31e4138c4f06fa 0x77204ec09d09e9 0x272082c46501ea 0x2ea090c4f30062) (w 0x484009822d078a 0x4f40ca800d176a 0x13f4275822b0c52 0x2740828077078a))) (q (q (w 0x27205dc4f509e6 0x31aa082c4f3020a 0x115c20888290912 0x48419c80131506) (w 0x4f40ca8225176a 0x183c0d286bf11ce 0x13cc007809d0176 0x1ec043808100ee)) (q (w 0xffc60640bb820a 0x842082c7510016 0x36c662800b15da 0x17f40b441238002) (w 0x13d2094c01301ea 0x1dc43040bb8176 0x13f405a8045039a 0x1e8c27586910f12))))) (q (q (q (q (w 0xe4c05d84f3001e 0x11605d879d013a 0x17bc10a82970199 0x27c18d873105de) (w 0x1e5427586290d22 0x1e740188793008a 0x1e5c3c4809d09fa 0x2ec279800f0f46)) (q (w 0xca451e40458a72 0x80415985550dda 0x17d42ea827d05ee 0x247c43e872f00f2) (w 0x1dcc36a86d7095e 0x1e840e6846f002a 0x5e40fe879312c2 0x27427e83930062))) (q (q (w 0x3c3d187970f12 0x15cc29c80bb09e6 0xde45af4079808a 0x2fc2d2811b0c4a) (w 0x77c4f78757016b 0x2e2405c83490f42 0x1e2404e83c509fa 0x14e4279800f0f46)) (q (w 0x4843c98411008a 0x13d405d80790f2a 0x1dd203cc057008b 0x3444ba8229026a) (w 0x1a443e287a50f16 0x14c0eb409d89d6 0xd8c1f689bf08d6 0x113425189d30822)))) (q (q (q (w 0x1f143c5809d0f86 0x4c30786cb078a 0x1f4427980790062 0x14e29c800f008a) (w 0xb428c842515c9 0xc74615857907e2 0x1a4430788e71326 0x152c68986fb09d6)) (q (w 0x1f2c3e287a509fa 0x1f243e880310026 0x1e400787cb00a6 0x822029c04509e6) (w 0x7f40e6877505ea 0xc43e8839302f2 0x27bc05a875a813b 0x10441a487cf03be))) (q (q (w 0x2743e184a30172 0xf143e887a509fa 0x13d429c80310026 0x3c022807900a6) (w 0x287c0be400f89e6 0x1b7a022c3e909ba 0x1bec01640538196 0x1e668987311856)) (q (w 0x43204ec1170525 0x15e441740b5810e 0xf2205dc4f709f2 0x17cc10f8d1f0cc2) (w 0x204c52586550aa2 0x30ac13e802d05e6 0x13ac31485cd0e62 0x2fe68986fb0176))))))) (q (q (q (q (q (q (w 0x2c2a007c149001d 0x3a037c06f026a 0x1bc00740cd837a 0x43609b84f480df) (w 0x3c00380c9011d 0x15140a1408f826a 0xf5c005814109ea 0x97402a88b5181a)) (q (w 0x6ac0a380e7130e 0x63c65e8b0b170a 0x71420883f70672 0x59c0a14055801e) (w 0x25401040c98236 0x67c1ad83208043 0x10e09a80bd0086 0xa9406481fb03c5))) (q (q (w 0xde45d6885904e2 0x10c00583d50066 0x1c0d585cd003e 0x1e5c3c4800f038a) (w 0x7e2868135019a 0x1e845c7846f098d 0x15242a88111003e 0x18a437d8a8713ce)) (q (w 0x21cc3cd86af11ce 0x27ac30784eb1a26 0x2e140e2806f0f46 0x3340078cbd1616) (w 0x1e5420889c4803f 0x71418482dd019a 0x7c439850d001e 0x3343ce87911a6e)))) (q (q (q (w 0xea40cf805e8067 0x11bc47285a901de 0x1e845c7852f07ce 0x344c35787150066) (w 0x7c3ca84110c1e 0x3c0e28007031e 0x1e443ce87970f12 0x1e0a480cd1a6e)) (q (w 0x3c585808f09e9 0x3644378132803f 0x7dc6068c090016 0x1540718987116a) (w 0x2c2c5c281ab028e 0x7c3ca800f197a 0x15440804033819a 0x10e2be8a870576))) (q (q (w 0x10c1f084e502c9 0x270c0ce8379009e 0x14e401987a31712 0x239c36586bf0f2e) (w 0xf1468986fb0c1e 0x33400f87950822 0x52427a800f038a 0x15f41f68324803f)) (q (w 0x194400c82350d42 0x1e8c140806f1a32 0x17642d485190a2e 0x2e3c6528317098e) (w 0x70c3cb8789031e 0x13ac348860f0d7e 0xf1468987150df6 0x3c0e287a108de))))) (q (q (q (q (w 0x1c00f8149019a 0x13cc066879d09fa 0x6605081e4800f 0x131c2ec87a30b4a) (w 0x7c0a48a02803f 0x1c5408687a108de 0x2c2c65e81c51a26 0x3340078007170a)) (q (w 0xcb43b8400789e6 0x2a5a007c31d056e 0x7e0c684fd0152 0x7ca003c14f000d) (w 0x34c0a140338726 0x181405581a90a86 0x25f445d81e105ae 0x1b92021c5b50cfe))) (q (q (w 0x2204534854716fe 0x78c2dd859b02aa 0x28d40f589770c12 0x1c2ac80050036) (w 0x1d7c15b87be800b 0x13e06284ea8037 0x1d5c3c58b450f31 0x17e00f800280ab)) (q (w 0x32f40b7801b0e61 0xd2c2cd84608037 0x1e2a037c1e50902 0x52400d87570d8a) (w 0x11c4331401b829e 0x2a60938b38811f 0x9e0038031004d 0x5240138c0108f9)))) (q (q (q (w 0x1a040d84027800e 0xd1468340ab8bb2 0x130c19b860311ae 0x249c00e81551836) (w 0x6b405585a50b46 0x1c421814900e6 0x182403b892a8157 0x8642a185450496)) (q (w 0x1cc05581470286 0x60c0b94073800e 0x7245ab82bd1502 0x210c0558073027a) (w 0x1c0a480310006 0x16845ae4073804e 0x1cc003815b0292 0x21f434388830c82))) (q (q (w 0x5240138d390d16 0x6c0a4802708d2 0xf6c01c83dc804f 0x1c0a480428073) (w 0x1c1a84027804e 0x52401382568087 0x2b400e825a804f 0x762ac899911be)) (q (w 0x259c22981531085 0x1c020801d07f6 0x2f742f4401d8086 0x1ce2ac8a0d0f9e) (w 0x15643c580710f41 0xffc0db87468157 0xffc506407380e6 0x1c44039876f0e6e)))))) (q (q (q (q (q (w 0x4c2ac859f0156 0x740208469048a 0x5240218027014e 0x6a013c0070036) (w 0x1c09d40418062 0x19fc4be82d680e7 0x9c003809d0292 0x6c012814904ae)) (q (w 0x1e0c0a888e0804b 0x23f2013c007066e 0x2464013856502ea 0x1d6c0db87c2804f) (w 0x5240128256814f 0x2ec0654025997a 0x2b668984eb0df6 0x77c664875900f1))) (q (q (w 0x4c27e8b9d19be 0xd440a4801301e6 0x1e2a05ec5cd000e 0x2f4066c75718c2) (w 0x940a48041048a 0x152c04f40bd8036 0x1d643b887690ed6 0x20404840d398c2)) (q (w 0xd8c2358551010e 0x27c232844d00b2 0x1dc43b5876313a6 0x29c63087650eb2) (w 0x91400984fd173e 0x5240128041017a 0x2fc3e84091800e 0x119406980810f96)))) (q (q (q (w 0x13ac314800d019a 0x52402082450122 0x10600b84fd004a 0x21a2048c42713c1) (w 0x73445f800f027a 0xe4c0b8800b1826 0x26a2007c001000e 0x221c03b84851112)) (q (w 0x23a007c01b001e 0x304c007875b07c2 0x2c04882450026 0x5241c9800102e2) (w 0x6c0208025000e 0x2c048824500aa 0x1c0a4839302e2 0x13c4020801b0002))) (q (q (w 0x304c005400f8082 0x41c9828302e2 0x13c3b34055800e 0xfa047c00718c2) (w 0x21dc061841f1802 0x1c0a48077136a 0x27e0c0802a807f 0x2dac07287710ece)) (q (w 0x1d2205ec149011e 0x31444a822701f6 0x13ac325800708ca 0x13c401f804c817f) (w 0x2f43d287c509d6 0x10400780250292 0x6e0a480cd0036 0x9140478c610ead))))) (q (q (q (q (w 0x29c3c540258292 0x3c00d8013004a 0x52412b81490082 0x6e048800a801f) (w 0x3e0a78cbd001d 0x2002012c08b0369 0x1c27584dd018a 0x1060458198807f)) (q (w 0x41c980330035 0x36c5ee401b800e 0x190436981228067 0x1c027404d826a) (w 0x7842b087e2809f 0x1c01b897d127e 0x65c005408f801e 0x3c3e08427035e))) (q (q (w 0xdd41014091800e 0x2f6021803e814f 0x316c37388670335 0x2f43cc80c38f22) (w 0x244009847f0a72 0x30c5ec40bd8086 0x11fc29c80bd01ea 0x2f604880130086)) (q (w 0x201417380f517c5 0x12e40f840c38f3a 0x4c05e80c2819b 0x2f602b80430122) (w 0x2c4ef83e10135 0xe4c00381710002 0x3d44ac409b817a 0x26c3ce82e70e9a)))) (q (q (q (w 0x20ec45a80910026 0x400589df0086 0x2f41c9800702e2 0x1cf417c878a8137) (w 0x277c41d88b50136 0xe4c00081710016 0x26e0218007017a 0x1b8c62d8c550c9d)) (q (w 0x3d43f686450c82 0x94c65f8c1c8187 0x1d0c15781190416 0x2f4462c870b040a) (w 0x3d402a80070186 0x78a061c0910026 0x5da069cd410382 0x40c5ff874300ee))) (q (q (w 0xb5438880d309aa 0x4d4066820b055e 0x3d402a800f000e 0x30e06180910026) (w 0x16dc36988670e01 0x30641f08b7f0422 0x12bc4818aa916de 0x1c007803705ea)) (q (w 0x1cec1f5807481a7 0x3240e085a11552 0x33410582d503c6 0x7b40698773026a) (w 0x25a43d187990f22 0x3c00380370186 0x4c04d8055011e 0x15c02181490122))))))))) (q (q (q (q (q (q (q (w 0x1560a4809b00aa 0x1d634382b10429 0x1904698809b9202 0x20cc3db813d0c8e) (w 0x14e406d812b0132 0x4c07a803301ea 0x11bc43f40338036 0x2e3c3cc879d0f42)) (q (w 0x143c608872c8187 0x246c3e587c70016 0x4c06180330f9e 0xe4c00081710036) (w 0x1540218007017a 0x4c07a803e8067 0x13340218091017b 0x26202bc05700aa))) (q (q (w 0xe4c0b8812b009a 0x4c0ac80f5000e 0xcc02b84cd0036 0x102439e404d80aa) (w 0x544ef86df07fe 0x1e943e287cf0016 0x6c009804d0f16 0x15c1c9800102e2)) (q (w 0x52402a80070066 0x6e0bf8684802b 0x3d400386410ce6 0x1ee40a6880a8067) (w 0x60408a404d906a 0x1c0228801007e 0x58c01180070006 0xfc05e8022807f)))) (q (q (q (w 0x23c021801502c6 0xf8403b80388047 0x1c0018873015a 0x78c16a85e70a1a) (w 0x1441c480370372 0x3c01180071076 0x2da443b403f8086 0x2e2447780dd10ba)) (q (w 0xb542f380a7007e 0x268c0dc85a503c6 0x20ec02883310712 0x1c00a800f006e) (w 0x8e011808f0086 0x21c19f81d90635 0x20ac3d7881f1072 0x1a1c37d82b50562))) (q (q (w 0x1cc402784650c7a 0x173401fc0f51a26 0x7a460240558026 0x198450082f31202) (w 0xfb41e48c2b0826 0x1f443e3844d13a6 0x1e943e287c30f96 0x156009853900aa)) (q (w 0x104c39881ed0135 0x1e5c3c587991a26 0x23c01180550f12 0x8e00a85390086) (w 0x2ec006831f03b1 0x22cc480846d08d6 0x5a415a82b10df6 0x1cc46158d130826))))) (q (q (q (q (w 0x193a02ac0f509fa 0xad4158837314a2 0x344c398846500b2 0x192400d405781ea) (w 0x1c33286690c46 0xc402f401b81ea 0x243e14059800e 0x2f745f188088013)) (q (w 0x19cc5e882a080bf 0xc7424386870116 0x14202fc05f0572 0x141443b83390052) (w 0x1214374875100ee 0x20f45ee80c512b2 0x210c0284029800e 0xa7c6a0825d10ee))) (q (q (w 0x1a1c03b86730542 0xae418e8711090e 0xa6003805f0052 0x2b540788077019d) (w 0x141428083390a22 0x199433486e30c92 0x1edc5ee8827117a 0x3502028c3c5107a)) (q (w 0x92c43280770106 0xc7434388830492 0xe2410c80510572 0x26b400f80631836) (w 0x54003802901c6 0x1d200fc0430046 0x121464480330036 0x20cc41e87b717ba)))) (q (q (q (w 0x7c00985f901ea 0x6e01180430a72 0x1f143e3802f0f9d 0x10c29c801b0f4a) (w 0x189a00dc5eb0046 0x1e8418e81ed0a1e 0x6c3c58b8f0f32 0x13a00dc0430046)) (q (w 0x20f44138853013e 0x17e401f401f8bf2 0xc8a014c01f0026 0x1cc461583ed190a) (w 0x274c226847708e6 0x1f143e187d10f9e 0x6c26680290f4a 0x5401180430346))) (q (q (w 0x7bc41e401b8292 0x10c04780070f9e 0x156415c80708047 0x13fc24180648053) (w 0x1efc5d4891b1a3e 0x8c01487c30f8e 0x23c02180050026 0x1dc1ff81f48047)) (q (w 0x3d44ac84850ea2 0x1942017c7cf17ba 0xb0c15f81e3045e 0x127450688810916) (w 0x51c4cf860912ce 0x17ac003877501be 0xce3e287a50ab2 0x30bc17582d908a5)))))) (q (q (q (q (q (w 0x1564019816d094a 0x7448d87c30086 0x4c0178029011e 0x540218023003a) (w 0x12011c01b011e 0x2e3c0558013003a 0x6c04780430046 0x1ff4020881e800b)) (q (w 0x44064877e803b 0x19240cc84d703c6 0x3ec55440118c1e 0x118c2d0801d0022) (w 0xdc05f80e301d6 0x1c0078a5713f2 0x2f400a801b0086 0x2762008c2210086))) (q (q (w 0x15743a4801d84a2 0x20ac3d781e3046e 0x88c4d680388047 0x66401e807700f6) (w 0x188c371802303da 0x10c307830911ce 0x1c007803714ae 0x1d22011c0150036)) (q (w 0x78c2ae801d009e 0xabc16a82d30e22 0x4c40d80f50416 0x10c008800f0046) (w 0x8e00280070036 0x14b40f1855d0039 0x8dc1f0873d006e 0x1f143e187d1089a)))) (q (q (q (w 0x4400780230f4a 0x5400280070036 0x8bc2aa832e8023 0x14b410581e30746) (w 0x9fc15782b5006e 0x247c343873106c6 0x13b468983e11a3e 0x1e2c54a8b890f46)) (q (w 0x173400887890f2e 0x5429c800f000e 0x46002801b0ae6 0x51400dc0b50195) (w 0x1f3c3e8802b09d6 0x7c3d287c50f86 0x440218005002a 0x207c05c883e803b))) (q (q (w 0x2407a804f107a 0x54021801d0026 0x442668011000a 0x1c0ff40058292) (w 0x2843044009801e 0x6f400240118ab2 0x22f4024808c802b 0x3bc19e8629049a)) (q (w 0x226c281871b01ee 0x11bc0f6850f194a 0x1e245cf8799171e 0x148c0088b7d002a) (w 0x1c58581470012 0x7140c78b850146 0x2542954009800a 0x4d41c98bb502e2))))) (q (q (q (q (w 0x145c280071616 0x2e9c62e81e28023 0x1b406483370076 0x1c00780cd026a) (w 0x23ac588849a803b 0xa8c33d86790816 0x3245ff801c803f 0x7b4007801f04ba)) (q (w 0x2e7c4b481350f32 0x18a4602401d800e 0x8bc62d865f0dd2 0x38c07780b10582) (w 0x1bfc0428089003a 0x6ac29c8b7d1a6e 0x1e640f68789038a 0x14585818f173e))) (q (q (w 0x78a00ec00f000e 0x740e08a57006e 0x2c2c0078011167e 0x540028b85000e) (w 0xc5410d85fa8023 0x61a00ec2b50562 0x316c00e82a101de 0x71412489150092)) (q (w 0x188c371890103da 0x13b41848413123e 0x28c29c80111712 0x2402e818f170a) (w 0x1e643cb8789000a 0x460038015173e 0x1c9c274862303f1 0x148c5c7846f0612)))) (q (q (q (w 0x2e7c3cc81ed0022 0x17400a87890f2e 0x714003818f0012 0x16a002c149000a) (w 0x10dc0354009800e 0x202a008c135000e 0x200c62c8cc7025a 0xc42138003004a)) (q (w 0x316200ac009000e 0x1a1c6158a5b00aa 0x4c07a84dd1a26 0x5c00485cd002a) (w 0x28040ec884c802b 0xd0c35286931856 0x21c1fb80bb001a 0x11c0a586fb1202))) (q (q (w 0x11b423582b50562 0x18f4689841308ca 0x1c26e89f50e62 0x5b427e847f0b9a) (w 0x1c1078009026a 0x5c00a80110026 0x1f42008c00509e2 0x1f2c004801580f2)) (q (w 0x13f43e487a50b9a 0x148408f8092803b 0x38400fc00f000e 0x1e9400e80090047) (w 0x1400884f10f8a 0x4c12e82068013 0xcdc2228ac908fa 0x71c46582af0a4e))))))) (q (q (q (q (q (q (w 0x24cc0b087e3077a 0x2742da85e103c6 0xb2008c007001e 0x30ac37d88030f52) (w 0x1346898731008a 0x1c2e680310006 0x154405400389fa 0x7607a84dd109a)) (q (w 0x208441183811399 0x1aa401a81bb16ea 0x741798a0103b6 0x20405d800d1856) (w 0x1bec48689010c92 0xad415886f10da6 0x104c30784dd08ca 0x1cc42768d130612))) (q (q (w 0x1734001801301ea 0x5c00480050022 0x832001c00509e2 0x71c46582af0a1a) (w 0x5843f183cb0a92 0x2742da85e103c6 0x543e58007001e 0x1f243d285cd0f96)) (q (w 0x232a004c4fd000a 0x242908023000e 0x13c400287c50f4a 0x1e8a001c0050006) (w 0x1e243ce8073014a 0x1e2c004c0070f2e 0x5c00280030f36 0x14004879a8023)))) (q (q (q (w 0xac408483608013 0x1cc43718901056a 0x242b983090826 0x1e6c008879903da) (w 0xc3c487970f16 0x2a5a001c0050b9a 0x2cc26e8b9100aa 0x16400980f50e62)) (q (w 0x21c119822a8013 0x34438988270562 0x30ac27e85f90e62 0x344c37d80bb0d0e) (w 0x68c2098901001a 0x42a004c0030012 0x363e28ba900a6 0x127460681b30015))) (q (q (w 0x8dc68f83e118ea 0x3400082d10e62 0x1c05b80131236 0xc3e787c50f4a) (w 0x1032006c0090f96 0x1dc0438081118a 0x246c18480d1121a 0xfc41f680310026)) (q (w 0x1f0c16883e11746 0x1f143e787cb001a 0x2600180090f4a 0x109c0a880d51659) (w 0x12dc304400d800e 0x168c0ea88ab0aca 0x1c213800d11c2 0xccc1a380f8801b))))) (q (q (q (q (w 0x119403b8097004e 0x3400980f509ba 0x16c2006c0090006 0x137c25a401189ba) (w 0x22c1be81cb0d92 0x1edc42288271012 0x4407185f91066 0xc400680050006)) (q (w 0x209c08380fe802b 0x1cc432482b918ea 0x1ec03480070c1e 0x4c07a84650022) (w 0x24001800d002a 0x78c08b807e801b 0xf8463a81eb03a2 0x308c0308237093a))) (q (q (w 0x1c05b80130226 0x1f3c3e287a50012 0x1ba00ac00d0006 0x320c3ba8147023a) (w 0x265c0188ba90f7e 0x143e48007001e 0x74403f40178f86 0x12740c283e118ea)) (q (w 0x44c6118061046e 0x543e180170026 0x343d287c50f9e 0x360048003000e) (w 0xc003820f0021 0x64c0d940158062 0x414057815b085a 0x17e400080070ea2)))) (q (q (q (w 0x119403b807b0022 0xc00a801301ea 0x3b400d40158012 0x2dc00984eb0166) (w 0x1e943e287cf0fa2 0x340018007002a 0x202404580c6802b 0x4407185f9108a)) (q (w 0x1400680150006 0x20cc02b40178062 0x57c15c8a4703a6 0x1c275873102d2) (w 0x3d4232808701ea 0x4c07a80110252 0x3400a8003002e 0x364529800a8023))) (q (q (w 0x73c0c5818900ce 0x1f4363873d027a 0x128c0078ba90f7e 0x1f0c00389970062) (w 0xbac17a87750226 0x1f443e184a314ea 0x5400887c90f9e 0x140038009001a)) (q (w 0x1427840098006 0x52400184cd0012 0x2607e84f08007 0x3a006c1bd0005) (w 0xc0038b0b0012 0x10b42d14009800a 0x1c8c005812f0b4a 0x34dc2718001181a)))))) (q (q (q (q (w 0x7c5be899307c2 0x344c37d8007170a 0x346c006800900ba 0x50a000c003000a) (w 0x12fc1758315021e 0x264c12484e30432 0x13c2005cd130df6 0x2a000c0050002)) (q (w 0x284401081e70096 0xa0469b83f105e6 0x4c44c984bf0af2 0x13f400f8b7d16b6) (w 0x1bec3c485cd170a 0x188c68d805d1a26 0x1420989010612 0x63c00480011712))) (q (q (w 0x14278800d0006 0x146414080d68003 0x2c2c0b68b7d062e 0x344c34387970f12) (w 0x2e3c39384e90b4a 0x148c006846f000a 0x6400181c50002 0x2e3c58584e90b4a)) (q (w 0x4291800d08de 0x3a2004c003038a 0x2df45ad89930a32 0x11bc39387970f12) (w 0x346c68986fb038a 0x147c10981248017 0x17c44728365024e 0x1c9c09a8b3905d6)))) (q (q (q (w 0x11bc27483090c46 0x87407b81a6801f 0x49415080c104c2 0x188c00381e70a3e) (w 0xd9405440118612 0x2c2c0078d191876 0x2c2b987270f2e 0x17427485ad0022)) (q (w 0x1e245c7846f0012 0x63c0008523001a 0xc0e280051a36 0xa84060861a8017) (w 0x2c0f6810911aa 0x188c48085ad0022 0x174184841309d2 0x1e5c5c7846f0012))) (q (w 0x4291800d0f12 0x346c0e28007031e 0x53c0a480050006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112 h113
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4108,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z985 18),Z2053,Z3223⟩,⟨(R u23 Z314 23),(R u18 Z1306 18),Z2283,Z3602⟩,⟨Z543,Z1535,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3830⟩,⟨Z716,Z1874,Z2897,Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z2094,Z3328⟩,⟨(R Z352 u87 87),(R (R Z1366 u31 31) u59 59),(R u48 Z2331 48),Z3644⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2678,Z3873⟩,⟨(R u95 Z756 95),(R Z1903 u97 97),(R u113 Z2958 113),Z3979⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3460⟩,⟨(R u1 Z420 1),(R u32 Z1411 32),(R Z2376 u112 112),Z3725⟩,⟨Z620,Z1768,(R u113 Z2732 113),Z3904⟩,⟨(R u48 Z792 48),(R u98 Z1950 98),Z3004,Z4039⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u29 29),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3525⟩,⟨(R Z510 u66 66),(R u95 Z1475 95),(R u48 Z2448 48),Z3784⟩,⟨Z658,(R u34 Z1802 34),Z2788,Z3929⟩,⟨(R u82 Z910 82),Z2011,(R (R Z3119 u123 123) u128 128),(R Z4061 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R Z2063 u112 112),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u23 Z319 23),(R u82 Z1325 82),(R Z2300 u61 61),Z3615⟩,⟨Z548,(R Z1547 u96 96),(R u113 Z2636 113),Z3837⟩,⟨Z720,Z1881,(R (R Z2909 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1071 u81 81) u87 87),Z2103,Z3339⟩,⟨Z380,(R u95 Z1379 95),(R u48 Z2342 48),Z3670⟩,⟨Z593,(R u34 Z1719 34),Z2682,Z3880⟩,⟨(R Z772 u111 111),(R u34 Z1916 34),Z2968,Z3993⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4162,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R u98 Z2152 98),Z3465⟩,⟨(R u65 Z441 65),Z1423,(R Z2381 u112 112),Z3738⟩,⟨(R Z639 u29 29),Z1779,Z2753,Z3912⟩,⟨(R u48 (R u32 Z797 32) 48),Z1965,(R Z3016 u114 114),Z4045⟩⟩,⟨⟨Z276,Z1277,(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨Z522,(R Z1498 u125 125),(R (R u48 Z2458 48) u64 64),Z3792⟩,⟨Z665,(R u34 Z1814 34),Z2795,Z3935⟩,⟨(R u23 Z924 23),(R u48 Z2019 48),(R (R Z3123 u108 108) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),Z2076,Z3317⟩,⟨Z330,(R u82 Z1332 82),Z2320,Z3619⟩,⟨Z557,(R u127 (R u95 Z1598 95) 127),Z2653,Z3849⟩,⟨Z724,Z1888,Z2922,Z3969⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4147,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),(R Z2114 u97 97),Z3375⟩,⟨Z400,(R u32 Z1395 32),Z2354,Z3688⟩,⟨Z612,(R u98 Z1735 98),Z2693,Z3884⟩,⟨(R u48 Z781 48),(R u98 Z1936 98),Z2990,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1224,(R Z2166 u108 108),Z3491⟩,⟨(R u65 Z449 65),Z1430,(R u63 (R u48 Z2392 48) 63),Z3756⟩,⟨Z648,Z1790,Z2767,Z3916⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1984 u55 55),Z3087,Z4049⟩⟩,⟨⟨Z288,(R Z1285 u81 81),(R u48 Z2230 48),Z3560⟩,⟨Z529,(R u32 Z1514 32),(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3803⟩,⟨Z681,(R u98 Z1837 98),(R Z2805 u114 114),Z3939⟩,⟨Z941,(R u48 Z2028 48),Z3196,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z2088,Z3323⟩,⟨Z341,Z1349,(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨Z561,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2665,Z3861⟩,⟨(R Z747 u31 31),Z1898,(R (R (R Z2938 u49 49) u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3399⟩,⟨Z404,(R u32 Z1401 32),Z2364,Z3706⟩,⟨(R Z616 u108 108),Z1746,Z2700,Z3896⟩,⟨(R u32 Z785 32),(R u98 Z1943 98),Z2995,Z4015⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1232 u87 87) u96 96),(R Z2193 u59 59),Z3498⟩,⟨Z486,(R Z1442 u96 96),(R u63 Z2399 63),Z3761⟩,⟨Z653,(R Z1796 u97 97),Z2781,Z3920⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),(R (R Z3094 u59 59) u64 64),(R Z4055 u29 29)⟩⟩,⟨⟨Z307,(R u18 Z1293 18),(R u48 Z2241 48),Z3577⟩,⟨Z536,(R Z1525 u29 29),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z704,Z1852,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3949⟩,⟨(R (R Z966 u81 81) u87 87),Z2041,(R (R Z3200 u61 61) u64 64),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4109,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z986 18),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨Z315,(R u82 Z1316 82),Z2285,Z3603⟩,⟨Z545,Z1536,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨Z717,Z1875,Z2898,Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,Z2096,Z3333⟩,⟨Z353,(R (R Z1367 u31 31) u59 59),(R u48 Z2332 48),Z3649⟩,⟨Z574,(R u34 (R u1 Z1668 1) 34),Z2679,Z3874⟩,⟨(R u95 Z758 95),Z1905,(R (R Z2961 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3462⟩,⟨(R u1 Z421 1),(R u32 Z1412 32),(R Z2377 u112 112),Z3726⟩,⟨Z622,Z1769,(R u113 Z2733 113),Z3906⟩,⟨(R u48 (R u32 Z793 32) 48),Z1955,Z3007,Z4040⟩⟩,⟨⟨Z244,Z1267,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3536⟩,⟨Z512,(R u95 Z1476 95),(R u48 Z2450 48),Z3787⟩,⟨Z659,(R u34 Z1810 34),Z2789,Z3930⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2013 48),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4062 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4113,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1007 82),Z2064,(R Z3228 u125 125)⟩,⟨(R u23 Z320 23),(R u82 Z1328 82),(R Z2302 u61 61),Z3616⟩,⟨Z551,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨Z721,Z1882,(R (R Z2910 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1072 u81 81) u87 87),Z2106,Z3341⟩,⟨Z382,(R u95 Z1384 95),(R u48 Z2343 48),Z3680⟩,⟨Z594,(R u34 Z1720 34),Z2690,Z3881⟩,⟨Z777,(R u34 Z1917 34),Z2977,Z3995⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4163,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u98 Z2160 98),Z3467⟩,⟨(R u65 Z443 65),Z1424,(R u63 (R u48 Z2385 48) 63),Z3739⟩,⟨(R Z643 u29 29),Z1780,Z2755,Z3913⟩,⟨Z805,(R Z1979 u55 55),(R Z3017 u114 114),Z4046⟩⟩,⟨⟨Z281,Z1280,(R u48 Z2224 48),Z3543⟩,⟨Z524,Z1500,(R (R u48 Z2459 48) u64 64),Z3799⟩,⟨Z669,(R u98 Z1826 98),(R Z2801 u114 114),Z3936⟩,⟨Z926,(R u48 Z2020 48),Z3177,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),Z2077,Z3318⟩,⟨Z331,Z1337,(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z558,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2655,Z3854⟩,⟨Z725,Z1892,(R (R (R Z2933 u49 49) u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨Z172,Z4149,Z172,Z172⟩,(R u18 Z1083 18),(R Z2115 u97 97),Z3380⟩,⟨Z401,Z1398,Z2361,Z3689⟩,⟨(R Z613 u108 108),(R u98 Z1736 98),(R Z2696 u114 114),Z3885⟩,⟨Z782,(R u98 Z1937 98),Z2991,Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,Z2170,Z3493⟩,⟨(R u65 Z450 65),Z1436,(R u63 Z2394 63),Z3758⟩,⟨Z650,Z1791,Z2768,Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),Z1991,Z3091,(R Z4051 u29 29)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1286 u81 81),(R u48 Z2235 48),Z3572⟩,⟨Z530,(R u32 Z1515 32),(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3808⟩,⟨Z701,(R u98 Z1838 98),Z2859,Z3940⟩,⟨Z951,(R u48 Z2031 48),Z3197,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1027 23),Z2089,Z3324⟩,⟨Z344,Z1355,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z562,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2670,Z3864⟩,⟨(R Z748 u31 31),(R Z1899 u97 97),(R u113 Z2946 113),Z3976⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,(R u82 Z1107 82),(R u34 Z2122 34),Z3424⟩,⟨Z405,Z1403,Z2365,Z3716⟩,⟨(R Z617 u108 108),Z1751,Z2710,Z3897⟩,⟨(R u48 Z786 48),(R u98 Z1944 98),Z2997,(R Z4034 u29 29)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1233 u87 87) u96 96),(R Z2195 u59 59),Z3505⟩,⟨Z489,(R Z1443 u96 96),(R u63 Z2401 63),Z3762⟩,⟨Z654,Z1799,Z2782,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),(R Z4057 u29 29)⟩⟩,⟨⟨(R u23 Z308 23),(R u18 Z1297 18),(R u48 Z2242 48),Z3578⟩,⟨Z539,Z1532,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z706,Z1854,(R (R Z2882 u24 24) u55 55),Z3950⟩,⟨Z970,Z2043,(R (R Z3201 u61 61) u64 64),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R Z2058 u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u23 Z316 23),(R u82 Z1319 82),(R Z2297 u61 61),Z3613⟩,⟨Z546,Z1545,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3832⟩,⟨Z718,Z1877,(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,Z2097,Z3335⟩,⟨(R Z377 u24 24),(R u95 Z1368 95),(R u48 Z2333 48),Z3651⟩,⟨Z575,(R u34 Z1714 34),Z2680,Z3875⟩,⟨(R u95 Z762 95),(R u34 Z1906 34),Z2965,Z3983⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4160,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1121 82),(R u98 Z2148 98),Z3463⟩,⟨(R u1 Z423 1),(R u32 Z1413 32),(R Z2378 u112 112),Z3733⟩,⟨Z631,Z1777,(R u113 Z2745 113),Z3907⟩,⟨(R u48 Z795 48),Z1958,(R Z3013 u114 114),Z4042⟩⟩,⟨⟨(R Z272 u2 2),Z1268,(R (R Z2220 u108 108) u123 123),Z3539⟩,⟨Z518,(R u95 Z1485 95),(R u48 Z2453 48),Z3789⟩,⟨Z663,(R u34 Z1811 34),Z2793,Z3932⟩,⟨Z917,(R u48 Z2016 48),(R (R Z3121 u108 108) u123 123),(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u82 Z1008 82),Z2065,(R Z3229 u128 128)⟩,⟨Z322,(R u82 Z1329 82),Z2307,Z3617⟩,⟨Z554,(R u127 (R u95 Z1592 95) 127),Z2647,Z3847⟩,⟨Z722,Z1886,(R Z2911 u128 128),(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1075 u81 81) u87 87),Z2109,Z3352⟩,⟨Z383,(R Z1391 u123 123),(R u48 Z2344 48),Z3684⟩,⟨Z597,(R u34 Z1723 34),Z2691,Z3882⟩,⟨Z778,(R u34 Z1922 34),Z2978,Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4164,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u98 Z2161 98),Z3488⟩,⟨(R u65 Z446 65),Z1428,(R u63 (R u48 Z2388 48) 63),Z3741⟩,⟨Z645,Z1781,Z2756,Z3914⟩,⟨Z808,(R Z1982 u55 55),Z3071,Z4047⟩⟩,⟨⟨Z282,(R Z1282 u81 81),(R u48 Z2228 48),Z3553⟩,⟨Z525,(R u32 Z1512 32),(R (R u48 Z2460 48) u64 64),Z3800⟩,⟨Z671,(R u98 Z1828 98),(R Z2802 u114 114),Z3937⟩,⟨(R u23 Z935 23),(R u48 Z2025 48),Z3194,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),Z2080,Z3319⟩,⟨Z333,Z1341,(R Z2324 u111 111),Z3632⟩,⟨Z559,(R u32 Z1618 32),Z2656,Z3858⟩,⟨Z735,Z1893,(R (R (R Z2934 u49 49) u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨Z175,Z4151,Z175,Z175⟩,(R u18 Z1094 18),(R Z2116 u97 97),Z3384⟩,⟨Z402,(R u32 Z1399 32),Z2362,Z3697⟩,⟨(R Z614 u108 108),(R u98 Z1739 98),(R Z2697 u114 114),Z3886⟩,⟨(R u32 Z783 32),(R u98 Z1938 98),Z2992,Z4011⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1229 u87 87) u96 96),Z2174,Z3495⟩,⟨(R u65 Z452 65),Z1440,(R u63 Z2396 63),Z3759⟩,⟨Z651,Z1792,Z2776,Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,(R (R Z3092 u59 59) u64 64),(R Z4053 u29 29)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R u48 Z2236 48),Z3574⟩,⟨Z531,(R u32 Z1516 32),(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3813⟩,⟨Z702,(R u98 Z1841 98),Z2871,Z3944⟩,⟨Z963,Z2034,(R (R Z3198 u61 61) u64 64),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1039 23),Z2091,Z3325⟩,⟨(R Z347 u87 87),(R (R Z1363 u31 31) u59 59),Z2329,Z3641⟩,⟨Z563,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z2671,Z3866⟩,⟨(R Z749 u31 31),(R Z1900 u97 97),(R u113 Z2947 113),Z3977⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3445⟩,⟨Z406,Z1404,Z2374,Z3719⟩,⟨Z618,Z1763,(R (R (R Z2721 u49 49) u55 55) u61 61),Z3901⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1948 98),Z2998,Z4036⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R Z2196 u59 59),Z3517⟩,⟨Z497,(R Z1445 u96 96),(R u63 Z2402 63),Z3763⟩,⟨Z656,(R u34 Z1800 34),Z2783,(R Z3924 u29 29)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3112,(R Z4059 u29 29)⟩⟩,⟨⟨Z309,(R u18 Z1299 18),Z2247,Z3579⟩,⟨Z541,Z1533,Z2594,Z3827⟩,⟨Z713,Z1866,(R (R (R Z2883 u24 24) u55 55) u64 64),Z3951⟩,⟨(R u18 Z972 18),Z2044,Z3220,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R Z2059 u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u23 Z317 23),(R u82 Z1323 82),(R Z2299 u61 61),Z3614⟩,⟨Z547,Z1546,(R u113 Z2623 113),Z3835⟩,⟨Z719,Z1880,(R (R Z2907 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1070 u81 81) u87 87),Z2102,Z3337⟩,⟨(R Z378 u24 24),(R u95 Z1373 95),(R u48 Z2341 48),Z3661⟩,⟨Z592,(R u34 Z1715 34),Z2681,Z3879⟩,⟨(R u95 Z767 95),(R u34 Z1910 34),Z2966,(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4161,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,(R u98 Z2151 98),Z3464⟩,⟨(R u1 Z424 1),Z1418,(R Z2379 u112 112),Z3735⟩,⟨Z633,Z1778,(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R u48 (R u32 Z796 32) 48),Z1962,(R Z3015 u114 114),Z4044⟩⟩,⟨⟨Z275,Z1271,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3540⟩,⟨Z519,(R u95 Z1487 95),(R (R u48 Z2456 48) u64 64),Z3791⟩,⟨Z664,(R u34 Z1813 34),Z2794,Z3934⟩,⟨(R u23 Z922 23),Z2017,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4064 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z2067,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z328,(R u82 Z1331 82),Z2309,Z3618⟩,⟨Z556,(R u127 (R u95 Z1595 95) 127),Z2652,Z3848⟩,⟨Z723,Z1887,Z2912,Z3967⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,Z1076,(R Z2112 u97 97),Z3353⟩,⟨Z385,Z1394,(R u48 Z2345 48),Z3686⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),Z2692,Z3883⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),Z2989,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4165,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2163 98),Z3489⟩,⟨(R u65 Z447 65),Z1429,(R u63 (R u48 Z2390 48) 63),Z3745⟩,⟨Z646,Z1789,Z2757,Z3915⟩,⟨Z814,(R Z1983 u55 55),Z3085,Z4048⟩⟩,⟨⟨Z287,(R Z1283 u81 81),(R u48 Z2229 48),Z3559⟩,⟨Z528,(R u32 Z1513 32),(R u113 Z2525 113),Z3801⟩,⟨Z680,(R u98 Z1829 98),(R Z2804 u114 114),Z3938⟩,⟨(R u23 Z936 23),(R u48 Z2026 48),Z3195,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z2083,Z3321⟩,⟨Z335,Z1343,(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨Z560,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2664,Z3860⟩,⟨Z746,Z1894,(R (R Z2935 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,(R u18 Z1095 18),Z2117,Z3397⟩,⟨Z403,(R u32 Z1400 32),Z2363,Z3703⟩,⟨(R Z615 u108 108),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3895⟩,⟨(R u48 Z784 48),(R u98 Z1942 98),Z2994,Z4013⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1230 u87 87) u96 96),(R Z2191 u59 59),Z3496⟩,⟨Z455,(R Z1441 u96 96),(R u63 Z2398 63),Z3760⟩,⟨Z652,(R Z1795 u97 97),Z2778,Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),(R Z4054 u29 29)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R u48 Z2240 48),Z3575⟩,⟨Z532,Z1520,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨Z703,(R Z1850 u108 108),(R (R Z2880 u55 55) u64 64),(R Z3945 u29 29)⟩,⟨(R (R Z964 u81 81) u87 87),Z2040,(R (R Z3199 u61 61) u64 64),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u29 29),Z2093,Z3327⟩,⟨(R Z349 u87 87),(R (R Z1364 u31 31) u59 59),(R u48 Z2330 48),Z3642⟩,⟨Z564,(R u34 (R u1 Z1663 1) 34),Z2673,Z3868⟩,⟨(R u95 Z753 95),(R Z1901 u97 97),Z2948,Z3978⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3449⟩,⟨(R u1 Z417 1),(R u32 Z1407 32),Z2375,Z3722⟩,⟨Z619,Z1764,(R (R (R Z2722 u49 49) u55 55) u61 61),(R Z3902 u29 29)⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),Z3003,Z4038⟩⟩,⟨⟨(R u65 Z238 65),Z1251,Z2211,Z3524⟩,⟨Z498,(R u95 Z1474 95),(R u48 Z2446 48),Z3764⟩,⟨Z657,(R u34 Z1801 34),Z2787,Z3928⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4060 u29 29)⟩⟩,⟨⟨(R u23 Z310 23),(R u18 Z1303 18),Z2276,Z3582⟩,⟨Z542,Z1534,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3829⟩,⟨Z715,Z1867,(R (R (R Z2884 u24 24) u55 55) u64 64),Z3955⟩,⟨(R u18 Z973 18),Z2047,Z3222,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
