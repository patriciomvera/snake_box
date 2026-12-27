import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (lf 30239724199943) (lf 5973286983) (lf 68727060930605)) (node (node (lf 81605370723237347941498886) (lf 1876035) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218155) (lf 13960339654) (lf 139104933028053)) (node (lf 819742003734659206) (lf 133603213598867) (lf 729173) (lf 3244315)) (node (lf 8117414157133615890572) (lf 102816351084699) (lf 5906235424) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 1884195) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 1663051) (lf 9298240007367613317292)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 25841342136334) (lf 132505178595529) (lf 66528305946681)) (node (lf 50029859676187) (lf 16443187381) (lf 136354006204568) (lf 3309875)) (node (lf 1318945) (lf 8389107765) (lf 15638257891) (lf 136349106503696))) (node (node (node (lf 900812294652559497) (lf 119858445107246) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831877675) (lf 981897982156300426) (lf 132506722107568)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703081) (lf 133605361361107) (lf 68727329235005)) (node (lf 102814874558611) (lf 828762948696850582) (lf 990912328639266970) (lf 3244363)) (node (lf 270353) (lf 4094107681) (lf 132506789404841) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022219) (lf 14832771277) (lf 16309313715)) (node (node (lf 30238650327047) (lf 136355683172466) (lf 30238650327047) (lf 30238650327047)) (lf 32439284441139) (lf 16443416787) (lf 3162371)) (node (lf 8043618171440365453450) (lf 136901614280857) (lf 139103053766869) (lf 3178857)) (node (lf 1466531) (lf 1745097) (lf 58830449360938) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 7047159881) (lf 110016824881924623227781164)) (node (node (lf 2951695242168969052168) (lf 16241279043) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12684992653) (lf 5436465225) (lf 9298276040563618513076)) (node (lf 119307817394327) (lf 3825639475) (lf 729113) (lf 3260709)) (node (lf 18144022421519) (lf 103366643761306) (lf 133606435250403) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 58829174300683) (lf 62129454063665)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 11812593834) (lf 132505178546321) (lf 66528238829624)) (node (lf 50029859659795) (lf 9002857885867424759956) (lf 51133398212635) (lf 3350935)) (node (lf 2214846489) (lf 95509714816837451367415836) (lf 15504007367) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 128654538260526) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 5436448843) (lf 64329148555315)) (node (node (lf 99516071190675) (lf 15705358442) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 133055135768722) (lf 68727262117948)) (node (lf 120409073885339) (lf 3825655833) (lf 6241869901) (lf 3211601)) (node (lf 88521223381137) (lf 4026990624) (lf 136904835670185) (lf 10469269532))) (node (node (node (lf 17043571204103) (lf 138550679928886) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 1695823) (lf 68727597867123)) (node (lf 84022336846697872777953286) (lf 63225878470707) (lf 14564368533) (lf 3260675)) (node (lf 3394471143134332141580) (lf 1531963) (lf 139103053766813) (lf 3178861)) (node (lf 1384611) (lf 125358554317000) (lf 129758144512170) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 12482723875) (lf 89070240874630) (lf 89070240874630)) (lf 100617059360903) (lf 15638012103) (lf 139104127639757)) (node (node (lf 114910844690577) (lf 13825253454) (lf 114910844690577) (lf 114910844690577)) (lf 1433647) (lf 7583965261) (lf 2040039)) (node (lf 7969822190145161576596) (lf 7852204085) (lf 5973385241) (lf 3211559)) (node (lf 17594266599438) (lf 4094124085) (lf 827491) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 16643981347) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 99740291233316286277107722) (lf 62129386946608)) (node (node (lf 12013707411) (lf 1884261) (lf 12013707411) (lf 12013707411)) (lf 3288719405) (lf 6107603027) (lf 16712114361)) (node (lf 50031738707987) (lf 31339772698647) (lf 50583642390554) (lf 3260741)) (node (lf 2214830105) (lf 139100906021037) (lf 1044962122311188646) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 6241787981) (lf 63779392733234)) (node (node (lf 954862087519248530) (lf 16913318012) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833297) (lf 6241820755) (lf 139104664395965)) (node (lf 120407194820747) (lf 3825639449) (lf 68725718605901) (lf 3178845)) (node (lf 88521156264080) (lf 614467) (lf 9150634525732254580904) (lf 102265050841116))) (node (node (node (lf 25840603750411) (lf 15369453626) (lf 25840603750411) (lf 25840603750411)) (lf 7315234859) (lf 43435743043599) (lf 68727597867061)) (node (lf 100615985504407) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3350935)) (node (lf 121508719730843) (lf 32439015923739) (lf 995415378645057692) (lf 3285391)) (node (lf 1482921) (lf 12027628456416746422278) (lf 129207784521898) (lf 102265185058846)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 15638143177) (lf 9298240007368016167116)) (node (node (lf 936845490254913676) (lf 131955220676686) (lf 936845490254913676) (lf 936845490254913676)) (lf 25841409253391) (lf 7583965201) (lf 1892535)) (node (lf 1269787) (lf 12148170901) (lf 136903762026649) (lf 3309867)) (node (lf 87971601793174) (lf 68723570860085) (lf 1876195) (lf 15436218384))) (node (node (node (lf 92919001391241) (lf 100067235512366) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 129207314800843) (lf 132506789224625)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 6107586579) (lf 1121530463204868280)) (node (lf 87421711769747) (lf 30790016876566) (lf 120410684874907) (lf 3211591)) (node (lf 270365) (lf 851282596235411612) (lf 13282160193960214593576) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 14027432139) (lf 16443662547)) (node (node (lf 3691192343) (lf 138554169589866) (lf 3691192343) (lf 3691192343)) (lf 1080961229026328720) (lf 5973385237) (lf 139104597278908)) (node (lf 6862900449933387776138) (lf 8120639513) (lf 8389369933) (lf 3162467)) (node (lf 417827) (lf 696393) (lf 58830516477995) (lf 10469810204))) (node (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 43435675926542) (lf 139104933028083)) (node (lf 711652314142883974) (lf 133603213615283) (lf 5906251798) (lf 3211535)) (node (lf 8117288054694580748428) (lf 32438948806682) (lf 5973352481) (lf 3252619)) (node (lf 1876149) (lf 127007486173319) (lf 62129722712109) (lf 10604027934))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10846892702916925472774) (lf 7047028807) (lf 62129722466349)) (node (node (lf 1187857) (lf 1884227) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 13893189830) (lf 139104933028021)) (node (lf 1253401) (lf 8929043885775664726162) (lf 8120901717) (lf 3178789)) (node (lf 1302559) (lf 846779546229620890) (lf 1859683) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 1884323) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 50033081294923) (lf 1974385)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 114912858284177) (lf 66527500640313)) (node (lf 32437539397651) (lf 12685058197) (lf 136354006106264) (lf 3211577)) (node (lf 2214846493) (lf 4094009373) (lf 15638257863) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 11677769774) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 1053955576194228362) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 16644874360) (lf 46732801187861) (lf 46732801187861)) (lf 7583703057) (lf 120410819158163) (lf 68726792364093)) (node (lf 120407060603027) (lf 1515577) (lf 120410617757850) (lf 3293515)) (node (lf 88521357631641) (lf 4094042145) (lf 136905372803273) (lf 136349643374616))) (node (node (node (lf 774704907479523466) (lf 131953610063926) (lf 774704907479523466) (lf 774704907479523466)) (lf 6862972516324592599178) (lf 15906513101) (lf 133605898215603)) (node (node (lf 2080563207) (lf 138554706460786) (lf 2080563207) (lf 2080563207)) (lf 63225610018867) (lf 14295916693) (lf 3187075)) (node (lf 8043618172539877081226) (lf 136901614182553) (lf 121510733455517) (lf 3211625)) (node (lf 1859747) (lf 1745101) (lf 130307900137643) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 5973286921) (lf 139104396091627)) (node (node (lf 2951695242168969035784) (lf 16643981379) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15906349229) (lf 62127843434569) (lf 9150688575524852891828)) (node (lf 119307280490633) (lf 4094074931) (lf 8120901705) (lf 3309861)) (node (lf 17044242358287) (lf 846779546229620890) (lf 1053968771944571042) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 58829979607051) (lf 62129655578704)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 11812593830) (lf 941365585509941392) (lf 66527433523256)) (node (lf 32437673615371) (lf 1499191) (lf 50033349713947) (lf 3178821)) (node (lf 2214846481) (lf 103916399665309) (lf 15504007335) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 90067113590792198824411146) (lf 6241755211) (lf 64329148424243)) (node (node (lf 99516339658901) (lf 16108011632) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 133055538421906) (lf 68726725247036)) (node (lf 102815008776339) (lf 8120639543) (lf 8389369947) (lf 3277139)) (node (lf 88521290514584) (lf 4026925088) (lf 9150666052579048063176) (lf 10940022812))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 3288703019) (lf 44535523139655) (lf 66528306159701)) (node (lf 87421443301523) (lf 63225610002451) (lf 16443482325) (lf 3285391)) (node (lf 3394471143134332092428) (lf 33539064487979) (lf 139103053717661) (lf 3244397)) (node (lf 1417379) (lf 1630279) (lf 1062978719843958954) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 13490512009) (lf 139104127639725)) (node (node (lf 792721505079361672) (lf 15369617486) (lf 792721505079361672) (lf 792721505079361672)) (lf 26941189349415) (lf 5436448785) (lf 2039991)) (node (lf 7969822186296669536392) (lf 7852236853) (lf 8120901705) (lf 3309863)) (node (lf 17044175241230) (lf 4094124077) (lf 860261) (lf 119856431841296))) (node (node (node (lf 92918464454791) (lf 16644333688) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 120410416455883) (lf 132507057856721)) (node (node (lf 14161191059) (lf 1884389) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 7718215763) (lf 16712016089)) (node (lf 50031738707979) (lf 30239992635415) (lf 50033282596890) (lf 3293509)) (node (lf 2214830105) (lf 139100906021021) (lf 1908841) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 7315529805) (lf 63779392602162)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 7852433491) (lf 139104127525053)) (node (lf 120409073901723) (lf 8120639541) (lf 68725718605853) (lf 3244381)) (node (lf 1335331) (lf 680003) (lf 9150666052578913616040) (lf 10469531676))) (node (node (node (lf 43432789794827) (lf 15436562490) (lf 43432789794827) (lf 43432789794827)) (lf 4094042157) (lf 43985767317574) (lf 112434528969722038816768052)) (node (lf 100615582834823) (lf 92487031319405306755432466) (lf 5973368903) (lf 3293449)) (node (lf 121508719763613) (lf 32989308665898) (lf 6241853521) (lf 3277173)) (node (lf 1876137) (lf 127007486189767) (lf 1941613) (lf 10603749406)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 14564270217) (lf 9298240007368016167084)) (node (node (lf 936845490254913672) (lf 133054732320846) (lf 936845490254913672) (lf 936845490254913672)) (lf 26391433527334) (lf 101553901283135817486237712) (lf 136355684073654)) (node (lf 17044376608787) (lf 16443154611) (lf 136903761928345) (lf 3211569)) (node (lf 10738720922) (lf 68723570860077) (lf 1908965) (lf 128652524994576))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 120410416439435) (lf 132506990739664)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 3288702993) (lf 7718199315) (lf 2072701)) (node (lf 87421711769739) (lf 30239925518358) (lf 120960977617098) (lf 3293511)) (node (lf 2214797329) (lf 1135011022429913260) (lf 13282196222757233557544) (lf 15436283928))) (node (node (node (lf 9887797121270329483274) (lf 12214640694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816082649227) (lf 14832738507) (lf 16443662515)) (node (node (lf 30238650327059) (lf 133057014022256) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026295952) (lf 7852499029) (lf 139104060407996)) (node (lf 8043492070650799079562) (lf 94300641405253634983526424) (lf 6241755165) (lf 3228003)) (node (lf 811043) (lf 696397) (lf 59380809351242) (lf 15369207836))) (node (node (node (lf 43433863536647) (lf 136351925076026) (lf 43433863536647) (lf 43433863536647)) (lf 11879686315) (lf 114912858300615) (lf 139104664576213)) (node (lf 819742003801809042) (lf 133602810945683) (lf 5906153494) (lf 3244303)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 6174736464) (lf 3187075)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 68726792478797) (lf 15369224222))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 5973352521) (lf 110016382146554406048989228)) (node (node (lf 44533509398543) (lf 15704342595) (lf 44533509398543) (lf 44533509398543)) (lf 11879686285) (lf 1712209) (lf 136905641074869)) (node (lf 48932092846103) (lf 8929061900174174208146) (lf 729161) (lf 3195173)) (node (lf 18144022454295) (lf 103366643826858) (lf 13060772240729089523746) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 15704342563) (lf 13355786375) (lf 13355786375)) (lf 3825541129) (lf 58829979639883) (lf 62129722695761)) (node (node (lf 5570224147) (lf 15436824666) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 132505178595473) (lf 66528238960728)) (node (lf 50031738724379) (lf 16443220149) (lf 1794139) (lf 3277117)) (node (lf 2214846493) (lf 8389107757) (lf 15638257831) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 15369355310) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 1053962173263995018) (lf 1990771)) (node (node (lf 10182981059645284720658) (lf 16912449637) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 91882494582086001678942224) (lf 133605361344659) (lf 68727262249052)) (node (lf 102814874558603) (lf 3825655861) (lf 1810525) (lf 3342667)) (node (lf 88521357631633) (lf 3825606689) (lf 136905372803241) (lf 138548666662936))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633859947400709554314) (lf 15906611405) (lf 1099011914909499570)) (node (node (lf 3691241495) (lf 138555109113976) (lf 3691241495) (lf 3691241495)) (lf 63225878454323) (lf 14832836821) (lf 3195139)) (node (lf 1286173) (lf 1116994424628740264) (lf 139103053766861) (lf 3309929)) (node (lf 368681) (lf 1876173) (lf 129207851638955) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 14027399367) (lf 132507057873101)) (node (node (lf 97316510998665) (lf 16912449603) (lf 97316510998665) (lf 97316510998665)) (lf 15906218125) (lf 7583965263) (lf 9298276040562678857908)) (node (lf 6789122479188201341064) (lf 4094107701) (lf 8120901657) (lf 3326245)) (node (lf 17594266632214) (lf 102816283967642) (lf 1089997568963535010) (lf 102264245534736))) (node (node (node (lf 891803995751907463) (lf 16241279011) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637749927) (lf 99739700883462732043010058) (lf 62129655578672)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 11745444006) (lf 1080978823225868432) (lf 16712114409)) (node (lf 50029859659787) (lf 31339772796967) (lf 50583642456138) (lf 3195205)) (node (lf 2214846481) (lf 139100906021045) (lf 127008828350631) (lf 95667712540696))) (node (node (node (lf 5033385995) (lf 133052584837166) (lf 5033385995) (lf 5033385995)) (lf 90068884478223274941366282) (lf 7315497035) (lf 63228563054643)) (node (node (lf 117108525703317) (lf 16242229362) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 1744981) (lf 139104664527069)) (node (lf 120407194820755) (lf 66524279136297) (lf 6241869853) (lf 3293523)) (node (lf 88521290514576) (lf 3758489632) (lf 9150666052579048063144) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 119859250413626) (lf 43432789811215) (lf 43432789811215)) (lf 4094009387) (lf 44535523139599) (lf 66528306159669)) (node (lf 100615582834835) (lf 63225878437907) (lf 14832803989) (lf 3293443)) (node (lf 103914654638235) (lf 33539064487963) (lf 139103053652125) (lf 3309933)) (node (lf 1482915) (lf 5302198343) (lf 129758144315562) (lf 95668115193886)))) (node (node (node (node (lf 2617319431) (lf 13825064995) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 14564335817) (lf 139104396091597)) (node (node (lf 936836693155217544) (lf 15436726350) (lf 936836693155217544) (lf 936836693155217544)) (lf 26941189349391) (lf 7583965257) (lf 1990887)) (node (lf 7969822190145161576584) (lf 12416622771) (lf 5973286937) (lf 3162411)) (node (lf 87971601793174) (lf 4094124061) (lf 893029) (lf 9664503824))) (node (node (node (lf 92919001325703) (lf 16912449571) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 129206509478091) (lf 132507057856689)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 63228026200147) (lf 16712016057)) (node (lf 85232590831888008332066826) (lf 30790016974886) (lf 121510733439179) (lf 3342661)) (node (lf 2214830097) (lf 139100905971869) (lf 66528037642313) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 5436448781) (lf 63228495937586)) (node (node (lf 30238650343447) (lf 133056611369066) (lf 30238650343447) (lf 30238650343447)) (lf 797232803100295312) (lf 6241853525) (lf 139104597410012)) (node (lf 120409073868947) (lf 3825541145) (lf 8389369941) (lf 3342685)) (node (lf 319523) (lf 811075) (lf 1925227) (lf 113260167282716))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 3288702989) (lf 43985767317518) (lf 112434676543674628493180980)) (node (lf 100615985488019) (lf 102816619602099) (lf 5973368855) (lf 3178765)) (node (lf 121506572181645) (lf 32989308665882) (lf 6241853473) (lf 3309941)) (node (lf 1482925) (lf 113812943986823) (lf 68727060930667) (lf 113260301500446)))) (node (node (node (node (lf 2617434119) (lf 1876003) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 15638012041) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 136353267253326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26391433527310) (lf 132505178595533) (lf 2039929)) (node (lf 17044376608779) (lf 12685090997) (lf 136354006204616) (lf 3162419)) (node (lf 10738720918) (lf 68723570860061) (lf 1941733) (lf 131951059927056))) (node (node (node (lf 110512261243017) (lf 11677491246) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 7583703085) (lf 63228026183699) (lf 68727329366109)) (node (lf 102815008792731) (lf 100617327796375) (lf 120960977617050) (lf 3342663)) (node (lf 2214797329) (lf 1135011022027194524) (lf 136905372803303) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 15906480331) (lf 134706483716275)) (node (node (lf 2080563219) (lf 136355548954736) (lf 2080563219) (lf 2080563219)) (lf 1080961228892078224) (lf 14564368595) (lf 1139544861982818492)) (node (lf 8043618172539944263826) (lf 101717107974297) (lf 8389369885) (lf 3309923)) (node (lf 1368227) (lf 11953940565911115726914) (lf 59380809351210) (lf 15436316700))) (node (node (node (lf 43433863667727) (lf 138550948364346) (lf 43433863667727) (lf 43433863667727)) (lf 12684992683) (lf 114363102478534) (lf 139104664576181)) (node (lf 819738705199775878) (lf 102816619585683) (lf 5503500310) (lf 3277077)) (node (lf 8117414157133615939724) (lf 103916399648923) (lf 6174736416) (lf 3219847)) (node (lf 1368103) (lf 1646665) (lf 68726792478765) (lf 15436333086))))) (node (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 7047094345) (lf 110016824868412175078228012)) (node (node (lf 2951695242168969052172) (lf 16107044931) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906250925) (lf 5436465229) (lf 139104664330421)) (node (lf 101715631349911) (lf 1482805) (lf 991321) (lf 3227941)) (node (lf 18144022454287) (lf 103366643826842) (lf 13060808269526108487714) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 50033081278475) (lf 62129722499121)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 132505178579089) (lf 66528238960696)) (node (lf 32437673615379) (lf 16443154581) (lf 51133398278171) (lf 3309885)) (node (lf 2214846489) (lf 8389107741) (lf 128108608413863) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 15436464174) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 1679437) (lf 64329148555347)) (node (node (lf 86321931657363) (lf 16913309820) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 119860996235410) (lf 68727262249020)) (node (lf 120407060603019) (lf 3825655849) (lf 6241869909) (lf 3178833)) (node (lf 88521357598865) (lf 4026990640) (lf 132506789159081) (lf 86871887822876))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633913990596238000266) (lf 15906480269) (lf 2007157)) (node (lf 3691175943) (lf 32439284424723) (lf 16443449557) (lf 3227907)) (node (lf 3394471143134332141588) (lf 1116994424494424216) (lf 121510733389981) (lf 3342697)) (node (lf 10773348927599370633250) (lf 1876181) (lf 129758144512202) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 14564270279) (lf 132507057873069)) (node (node (lf 114910844559501) (lf 119860592590926) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488486540) (lf 5436465169) (lf 2040051)) (node (lf 7969714099905612644488) (lf 3825639445) (lf 8120901717) (lf 3162407)) (node (lf 17594266632206) (lf 1548349) (lf 1089999767986790562) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 16241680498) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 99740291179273090748661770) (lf 62129655382064)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1728595) (lf 16712114393)) (node (lf 50031738740763) (lf 31339772796951) (lf 50583642456090) (lf 3227973)) (node (lf 270367) (lf 103916399599773) (lf 15503777959) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 136351119769646) (lf 10403029131) (lf 10403029131)) (lf 90068884532266470469812234) (lf 5167996941) (lf 63779392733266)) (node (node (lf 117110136316053) (lf 16644882552) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 5973385299) (lf 139104664527037)) (node (lf 102815008776331) (lf 66524279136281) (lf 68725718605909) (lf 3342675)) (node (lf 88521290481808) (lf 581699) (lf 8855486620552901755048) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 12483076154) (lf 43433863553039) (lf 43433863553039)) (lf 3020251149) (lf 44535523106831) (lf 68727597867093)) (node (lf 87421443301511) (lf 92484965266054652776169490) (lf 16443416725) (lf 3326211)) (node (lf 121506840682651) (lf 33539064422427) (lf 1135028616763703500) (lf 3342701)) (node (lf 1417385) (lf 5302181895) (lf 1062978719843958954) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 13825761358) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 15638077641) (lf 139104396091565)) (node (node (lf 936845489248239752) (lf 128656685744206) (lf 936845489248239752) (lf 936845489248239752)) (lf 26941189316623) (lf 5436416017) (lf 1990839)) (node (lf 7969822190145161560200) (lf 12685058227) (lf 8120901657) (lf 3244331)) (node (lf 87971601793174) (lf 8389107771) (lf 958565) (lf 15369109520))) (node (node (node (lf 110511187370119) (lf 16912769148) (lf 110511187370119) (lf 110511187370119)) (lf 15637749897) (lf 129207314784459) (lf 132507057660081)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 7718264915) (lf 136905641238745)) (node (lf 85232590957988797898440714) (lf 30790016974870) (lf 121510733373595) (lf 3162439)) (node (lf 2214830097) (lf 139100905906333) (lf 66528037642281) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 7315628109) (lf 16443662563)) (node (node (lf 2080579607) (lf 136355146301546) (lf 2080579607) (lf 2080579607)) (lf 1080961229026328744) (lf 7852466261) (lf 139104597409980)) (node (lf 120409073868939) (lf 8120639529) (lf 6241820701) (lf 3318163)) (node (lf 352291) (lf 630857) (lf 59930564976683) (lf 119857237147676))) (node (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 7315267629) (lf 43985767284750) (lf 112434676557187076642734132)) (node (lf 100615985488007) (lf 102816485367955) (lf 5906251846) (lf 3162383)) (node (lf 6936696433977169445004) (lf 32989308600346) (lf 6241787937) (lf 3342709)) (node (lf 1876141) (lf 127007083520135) (lf 62129722712141) (lf 119857371365406)))) (node (node (node (node (lf 4764917767) (lf 1335397) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 8560262142083443769480) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (lf 26391433494542) (lf 114912858316945) (lf 66528306077753)) (node (lf 32437673631771) (lf 12416622741) (lf 119311240331416) (lf 3277107)) (node (lf 10671571094) (lf 4094074909) (lf 2007269) (lf 133050571571216))) (node (node (node (lf 900812294115631238) (lf 113261375242286) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 129207314768011) (lf 132506990543024)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 3288670225) (lf 102158438020455122562727954) (lf 68727329366077)) (node (lf 120407194837147) (lf 12282388647) (lf 120960977551514) (lf 3162443)) (node (lf 270361) (lf 4094107697) (lf 132506789404873) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 15436529718) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715851) (lf 13758980237) (lf 134706483585203)) (node (node (lf 3691175955) (lf 138554572243056) (lf 3691175955) (lf 3691175955)) (lf 1466419) (lf 14832804051) (lf 1139544861982818492)) (node (lf 8043618172539944263818) (lf 101717107875993) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 1400995) (lf 1679561) (lf 59380809154602) (lf 128653330300956))) (node (node (node (lf 81605370651179753903570950) (lf 14630469699) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11611234445) (lf 13960339658) (lf 134706483601589)) (node (lf 819742003801809030) (lf 133603213631667) (lf 1777753) (lf 3162391)) (node (lf 8117414155484147122316) (lf 103916399583387) (lf 6174670880) (lf 83572547584016)) (node (lf 30239724216359) (lf 5436416071) (lf 68727060930637) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e22473c5950c0d 0x11ca474c2c3056e 0x10541f448eb891a 0x23be242847e91db) (w 0x23c6241840d08fd 0x1efa479c5170f75 0x63247ac8dd0a2e 0x21ec0d788f7825e)) (q (w 0x11fa47cc8ad100a 0x23cc46748fb893e 0x23f60d7858091e7 0x23fe46584990f31) (w 0x79c39987570e15 0x14ea481c3dd1203 0x128c1f449058872 0x1de43b5449f893e))) (q (q (w 0x181e1ee86070e5e 0xf32483c25d0559 0x15343f04909856e 0xe543f0490b9152) (w 0x1fb412e87f0921b 0x2446077819c921f 0x6bc489c12f031d 0x245e122829c922b)) (q (w 0x21ec48cc5070b01 0x24760d089189237 0xf342c086a30c61 0x7841808010923f) (w 0x1c763bd871c9243 0xbc60f382f10e06 0xf1a491c34b0669 0xe643634925872e)))) (q (q (q (w 0xe5c1e449278ce2 0x18ea495c1af1253 0x10e43ef492d8c16 0x179a497c7d70faa) (w 0xecc1c349318c16 0x24d61af810c9267 0x21b40a181470021 0x206c00849379026)) (q (w 0x5240a081451037 0x20dc0084937926e 0x204e40980109273 0x14fa49dc1390276) (w 0x57249ec5650866 0x176a0aec15f0016 0x1b520afc5910b2a 0x4249fc59d0b3e))) (q (q (w 0x15941f4480f901e 0x250e28388669283 0x79c391877d0e09 0x25160a7819a8e47) (w 0x1c2417986eb0e3d 0x1c7e39583dc8dd7 0x251e2ce859f0dad 0x20de463883703f5)) (q (w 0x1bc60f386f10e19 0xc3e1ee830f1201 0x14f2386c43b0a7d 0x3ac0cc48c78172) (w 0x67a4a4c14b1203 0x52c40d494b82a6 0x67a4a6c153029e 0x84c156494f829e))))) (q (q (q (q (w 0x254e25b88a492a3 0xe543f34955919a 0xe9c1e54957872e 0x256e1ca87dc92b3) (w 0xe5443c495d90e6 0xe9c46c495f8fc6 0x1c8c1ad49618fbe 0x202c008435b9182)) (q (w 0x202e40b80108e47 0x85a40bc25b0551 0x105c2e8421783ba 0x1f724b1c63f0c7a) (w 0x259643987fd023e 0x259e20a84190c81 0x120c20a84590959 0x141c42749698902))) (q (q (w 0x12842df841e92d7 0x1674231862092db 0xf841f184ac92df 0x25ce1fc848092e3) (w 0xf324bac24506ed 0x11ec31d4977856a 0x120c22c844492f3 0x118c30f497b8902)) (q (w 0x7cc11a86410c7a 0x25fe0e1819892fb 0x14f42a1845b0885 0x260e11782d49303) (w 0x1e0a4c2c1c10f25 0x121424049878382 0x187e2ce861e9313 0x262e18a831d070d)))) (q (q (q (w 0xe1c1c6827d04c9 0x263e3bd86e0931b 0x26460f380030e06 0x1aa24c9c23f048e) (w 0x91415049958cd6 0xfe20d803e932f 0xd024ccc34b11ad 0x1b84001499b85be)) (q (w 0x10341fd46e18dc6 0x267601484808dc7 0x231e0a688c7033d 0x11fa4cfc6690ca5) (w 0x99a371c4830dc6 0x25e42d849a184f6 0xab44d082aa92f3 0x7740ef82ac9343))) (q (q (w 0x1f0a4d0c9a11347 0x213a4d2c3490696 0x20e24d3c87b048a 0x54c29e49a98696) (w 0x26b625083e89357 0x22724d7c6690d91 0x16642c649b18696 0xe5c36349b383c6)) (q (w 0x15402b85f0936b 0x26e611d8376936f 0x12aa4ddc4390905 0x26f631e863f082e) (w 0x17a24dfc34b0799 0xac15549c18c16 0x271612e82a89387 0x199c4e3c38f0db1)))))) (q (q (q (q (q (w 0x272e30586d49393 0x16324e6c2e90ca9 0x16324e7c6910d1e 0x25022c6c6970d32) (w 0x274629d89418ac2 0x14f24e9c4e70d15 0x10ec2a149d582aa 0x1b6c19286d493af)) (q (w 0xa0414382a893b3 0x9f414182a893b7 0x277e4ed86db13bb 0x8624f0c2290551) (w 0xaa41568229004e 0x279602a82ac93c7 0xba41ba49e79342 0x444d1872293d3))) (q (q (w 0x27b612285de93d7 0x12024f7c4e10991 0x18dc30e49f18942 0x27d616582aa93e7) (w 0xe3c4fbc5f30db5 0x27ee2df863a93f3 0x18ea4fec1530719 0x13ac36d49ff8be6)) (q (w 0x280e15a829c9403 0x227a39fc77b0e7d 0x10e42a14a058cd2 0xe340ef898c940f) (w 0x212c15a879c931b 0x282e14882b71413 0x1b2a504c8e91411 0x9c0cf4a0d8bea)))) (q (q (q (w 0x284629c819e941f 0xfa2509c5f50c5d 0x7d416e4a1589ca 0x18fc11985d0942f) (w 0x103c1f44a198c76 0xb6c0f782d89437 0xb6e12f82ac85b3 0x1caa3d5c7ab0021)) (q (w 0x1cae1ee8003131e 0x263e17082e71321 0x1a3636883250d19 0xe320f4c1e90021) (w 0xe3c36d4a1d85fe 0x288627386d4943f 0x1b4636883250779 0x16022c5c5990b15))) (q (q (w 0x10dc29f4a238932 0x10e423e4a258aca 0x28a6035878a944f 0x1b644284a2b9072) (w 0x1bae37581e6945b 0x28be2a1845b0a79 0x1aa22d6c5ad1365 0x152c2964a318cd2)) (q (w 0x108c213872a9467 0x28de14586d4946b 0x14f429d80570885 0x28ee1d383c89473) (w 0x1a9251ec153070d 0xe3251fc5b30cce 0x123423a4a418bca 0x29162fa85da9487))))) (q (q (q (q (w 0x1caa523c5bd0c81 0x1902524c4b90962 0xf3435582af0b66 0x4842984a4b86b2) (w 0xf043544a4d884a 0xc941c24a4f8afa 0x1b40c74a518636 0x295608f818c94a7)) (q (w 0xab252bc54b0a61 0x15c23f49e193c2 0x19a452786c894b3 0x1ca43a24a4f8a0e) (w 0x296e001842f0dde 0x10d452ec6110bcd 0x29860e3819c94bf 0x652531c13f0335))) (q (q (w 0x7043c44195838e 0x299e1c7838894cb 0x18aa534c06d0321 0x6e43e64a6b891a) (w 0x29be244858094db 0x85a538c5450af9 0x15742be4a738452 0x21441d987cc94eb)) (q (w 0x152c516854b0a9a 0x1eb40698110945b 0x29e62a5857c94ef 0x1fb2516c5451459) (w 0x1cd41ee4a7b835e 0x29f60d081988e6b 0x1aaa53fc0e509f5 0x6840cd49a99352)))) (q (q (q (w 0x3641a783369503 0x2a160ce87ec9507 0x211a543c1bf0af9 0x12343174a898d2a) (w 0x2a361cb86ca9517 0xf72547c0e50319 0x4bc1bc472f8e5e 0x2a4e21a847e9523)) (q (w 0x14c254ac48d0af5 0x1ccc1ee4a97825e 0x2a6603684748e67 0xcda54dc1570a85) (w 0x158436a4a9d81ca 0x179c02c8440953f 0x1b544284aa18bd2 0x2a962a2854b1547))) (q (q (w 0x15fa553c54b0afd 0xd641e44aa98a8a 0x2ab61a483cc9557 0xc122c5c1e30b15) (w 0x167c345430583c2 0x163e0f1858e8d17 0x98a181c1e10605 0x77c133426383be)) (q (w 0x9960ef826484cf 0x1a2210cc1dd0431 0x167430e46898b3e 0x17362cd85cc8c3b) (w 0x173a2e5c59b0b95 0x166c2e945cf8b36 0x18862ce86208ba7 0x186a30cc59d0c31))))))) (q (q (q (q (q (q (w 0x166c2e8461b8b3a 0x274e2cf89d28ba3 0x16324e7c1e3139d 0x13ac346458d83c6) (w 0x9360eb824c8d1b 0x19d22dcc5930b71 0xf4421846758b2e 0x10be1e8842e8863)) (q (w 0x93a216c3d10859 0x164c2dd424f83ae 0x19de2cb86768b77 0xbca339c5970ce5) (w 0x76417742f383b2 0x18262ca860885df 0x12fa302c5950c09 0x75c12544bf87a6))) (q (q (w 0x8160ea82048497 0xfc2101c1d50405 0x76c2c343f1879e 0x16160ed85848b0f) (w 0x27ca4b6c3f312d9 0x268c4f149f38b3a 0xbc60ec82f09347 0x296a1adc83106b5)) (q (w 0x75c4c949e387a2 0x28d61e88a349327 0x15ea524c3d31491 0x1bb40014a5b8a0e) (w 0x1bbe37780028ddb 0xa372c6e50005 0x1ba400146e78dce 0x1ba638181e68007)))) (q (q (q (w 0x79a381c70503cd 0x1c240f347058e0e 0x79e38581e68e0f 0xf72384c72d07b9) (w 0x1dec3ac43dd8e62 0x1cb63bd87368e17 0x1bfa37bc77b0ded 0x1dec38746ff8ef6)) (q (w 0x1c563bd87148e1f 0x1c0a372c77d0dc9 0x1df438447038efa 0x1cc63bc875a8e13) (w 0x1c12373c7790dcd 0x1de439747058ef2 0xe3b880028e5f 0xf72383c7710e0d))) (q (q (w 0x1d5c37943dd8ee2 0x1cde3ab873a8de7 0x1d3239dc7570e85 0x1d5c37647438eae) (w 0x1cce3ab87328ddb 0x42377c7290ddd 0x7b400841dd83ba 0x78e0f1801083db)) (q (w 0x420e9c1d30021 0x78400841df83be 0x7ae0f5801083c3 0x42394c81f0021) (w 0x208c008474d8fd6 0x1d6641780108eaf 0x423adc82b0021 0x20cc00847718f96))))) (q (q (q (q (w 0x1dee41380108ef3 0x7ea008c7870021 0x340fd40098012 0x3e00781fa801b) (w 0x16120fdc3d50b0d 0x16440fd458587aa 0x16162c8858483f7 0x1a322c3c5990b1d)) (q (w 0x118c4f9458f8b3e 0x13f40c584788d1b 0xac0ee477d8a66 0x7bc2e886408f0f) (w 0x28643e5c61f050e 0x3400481e08fd7 0x208e1ca83c8903f 0x240a413c4650c7d))) (q (q (w 0xabc1e5482b880a 0x20ce02a8264905f 0x26324f9c27d0779 0x1c82557c00b017a) (w 0x10cc23f47218dda 0x2ace0908a8e9563 0x187a55ac6151431 0x2ade31d8641050e)) (q (w 0x29164248a451095 0x2ae636c828b0c39 0x1bba55dc13d070d 0x6440718abd81ba) (w 0x2b061d286f0957f 0x1bc2561c0290339 0x29644904ac58446 0xabc1e64ac78712)))) (q (q (q (w 0x1c8a565c63f1593 0x2b36006800f0012 0x582567c0d3032d 0x9044814ad1800e) (w 0x464257853c95a7 0x2b5e25e8a3495ab 0x1456cc3fb0901 0x11fc56ec44515b7)) (q (w 0x2b8632586c895bf 0xf2a571c4e10db1 0xecc36c4ae5871e 0x2ba6140862095cf) (w 0x14ca575c5e70be2 0x20e2576c475008a 0xe3c1e44aef8d32 0xfbc1f68a3495e3))) (q (q (w 0x2bd6333864e95e7 0x1d9a57bc7330ec9 0x182c5504af98dde 0x1c0c3b185b895f7) (w 0x2bfe07b819c95fb 0x2c0630085ff1205 0x2c0e0a8814d0e45 0xfc2582c5f50c55)) (q (w 0x1b52583c6ef0e7a 0x2c263408ab99572 0x1b52585c1190a7d 0x10e45754b0d8d02) (w 0x2c4608c8a8e961f 0x2a8a589c3970795 0x1b6a551c6670cd2 0xc943454b15864a)))))) (q (q (q (q (q (w 0x2c66212852c962f 0x2c5e36a8b170db5 0x182258dc45b0bcd 0x178458ec5db04e2) (w 0x2b364228acc963f 0x2132590c1b90af9 0x2843774b239512 0x177c299804b164b)) (q (w 0x2bb43774b27884a 0x2c9c39a4a35946a 0x14b41f683ef0a92 0x133421284f709f2) (w 0x185430583e91092 0x20f442188450be6 0x29dc27c4aed9012 0x13bc354834306b2))) (q (q (w 0x15145528b171546 0x213c25b8aed0c8a 0x89c2dc4a77907e 0x2ca63548aa38d4a) (w 0x1dac58f8b2b8c8e 0x12d4384872f0ec6 0x28d258fc4251632 0x1cd434c883901be)) (q (w 0x13e41f683ef108e 0x210c24684b709ee 0x151c2a48809107a 0x28d453b884a946b) (w 0x16cc4d44a35907e 0x182c50c863b0d32 0x12242438b1f1092 0x210c422857b090a)))) (q (q (q (w 0x2a544258851107a 0x2c8c51a8845909e 0x26a64288841107e 0x28d62b5856d07d1) (w 0x160c32a4a778db6 0x26a64b589a8965b 0x2cbe42584ff1529 0x20ea598c6f10edd)) (q (w 0x28b441c8585139a 0x139c34c8b270eba 0xfbc42387330e6a 0x13dc27c85b50a3a) (w 0x20f4421862b096e 0x152424684ff1012 0x20fc425884f0a8e 0x2a942738b16939b))) (q (q (w 0x151432289cd0be6 0x28b60d78a84939b 0x2c8a542c3e30a39 0x214441f8b2f139a) (w 0x211627f8844939b 0x199c3e683b50dad 0x16cc56686a50372 0x18fc31d82d305a2)) (q (w 0x15ec242848f0f12 0x2882552c8510afa 0xb445664a2189ca 0x288428e4b2f85a6) (w 0x20fc4228b229667 0x2bb2422c8411352 0x288458b4aed896e 0x13fc3228aed166b))))) (q (q (q (q (w 0x273442285451646 0x2144420883f1352 0x12242438b1e908b 0x88435349a98af6) (w 0x19424e6c5b70c62 0x27340f3830b0b0a 0x18042ff87330eba 0x144c28786c50d92)) (q (w 0x2bb62468669152a 0x2bb458fc5f50d89 0x193a576c54b0cd2 0x16143368b37896e) (w 0xaf4399875d03ce 0x18ac31785b70b6a 0x2ce62a38549091a 0x2112391c1390e45))) (q (q (w 0x213c576852508d2 0x2cee421883d1012 0x1eb40e488e9123d 0x16042a685170f9a) (w 0x2a52474c1a10afe 0x17cc59c4b3d92d6 0x2cec1f08645162e 0x2cf42a2848d11d2)) (q (w 0x20244278aed10a2 0x2c92576c843107a 0x12dc27c8533008a 0x109447584750036) (w 0x151c39a896b15da 0x2cec1fe8b3d0a92 0x20f4421848d11d2 0x1812474c84f1012)))) (q (q (q (w 0x182c5524aed8ed6 0x16cc4ff4aa590a2 0x2a9433486a50d8a 0x79a4ffc57b090a) (w 0x1b2418682270bfa 0x28c439986a50d8a 0x2c644d484b50cd2 0x122424389ff1092)) (q (w 0x20f4421896b0af6 0x23a4425884f1012 0x72452587ac9353 0x1604242848f0f12) (w 0x2c5a422c8450342 0x2c9c42449ff87c2 0x202441e85f30c16 0x2a944ff8844954b))) (q (q (w 0x13dc1f783ed0e6a 0x20f442184b709f2 0x213c322852508d2 0x1f342a385490a8a) (w 0x26a42a588510a9a 0x21164b588e91096 0x23a6208840d0c75 0x26a631f84170c79)) (q (w 0x11e2422c8451645 0x27fe1f784fb002e 0x19d2552c1fb0bc1 0x2c9635286ab0622) (w 0x2122593c6951099 0x2ce62f9860b0bbe 0x2cee30586151471 0x18ec31e8b2f0955)))))))) (q (q (q (q (q (q (q (w 0x16cc58b83e107c6 0x1b5433383250d4a 0x1bba597c84f0db6 0x11dc2398049002e) (w 0x2cfe1ab81e6967b 0xf2c1e683070746 0x210c15782d3159a 0x19242ee4b419012)) (q (w 0xd5c162826b06e6 0xe3c1d6883b0796 0x1aac56686670db2 0x19042d985c10d4a) (w 0x1c6c3a9855f1682 0x210c384872f0e66 0x1e243118545107a 0xcbc57747898d76))) (q (q (w 0x265432984f9159b 0x1e245a0c66b09a2 0x185c30588491646 0x1e2624285f3108e) (w 0x13dc27d80a5097d 0x19a45518a309687 0x155438487631646 0x123c2bb878910a2)) (q (w 0x20f44218489090e 0x188c4b58845109e 0x2a8e06f8aee8f13 0x13dc27d84bb1679) (w 0x1d4c3aa872f07da 0x2c8c5a087558abe 0x211c404883d1086 0x2cf62c081b90d76)))) (q (q (q (w 0x2be625d8af91655 0x6243f6813f032d 0x2be427c80d30313 0x2ce42ed80471646) (w 0xf5c225847513fe 0x21240dc87cd167a 0x2104404883d0c16 0x16040d085f30c46)) (q (w 0x28c41e086c687af 0xf5c4288b230cd2 0x211442787890b02 0x110a1ebc5f312d6) (w 0x6840c4478988ba 0x1d8c594418981a6 0x62423b4af98e12 0x12241f6858109f6))) (q (q (w 0x156433487cd15f2 0x191459788510aba 0x11a441e88431646 0x15144228841109e) (w 0x2cae1eb862312d6 0x15544288695165d 0x151423483d71656 0x1b1a1ebc84712d6)) (q (w 0x79c300862f04e6 0x1d742c286510612 0x273435285b50e66 0x1a924e6c6691462) (w 0x2c9a35ec62b0d7a 0x20f442185d5139a 0x28c24e6c8471012 0x249c1254b2b878a))))) (q (q (q (q (w 0x1774214826b03ce 0x18bc59581fb148a 0x210c4e688490bea 0x1c5c3ae884b1012) (w 0x16dc2da872f0e66 0x210c2ac85550d7a 0x212c2468581107a 0x115c1e2862e8497)) (q (w 0x20f442181b90eaa 0x1d5235ec48d1012 0x202441e88430372 0x192c19b8aee8eab) (w 0x1f3423a818909f2 0x1aa43aa855b0896 0x12342c088410d7a 0xf5c125884b164e))) (q (q (w 0x626422884f12d6 0x92e39787530abd 0x194a0c4c189108d 0x1aa459383d7959a) (w 0x134426d84f9108e 0x626427896b0312 0x1af630684370bcd 0x1b6412483b31075)) (q (w 0x2be439a86670dde 0x1cbe404883d1086 0x1cbc33583d71329 0x11ac42385df1546) (w 0x12bc27b84f907de 0x21240dc8a390f9a 0x2cbc2f9860b0c2a 0x12242438a4f10a2)))) (q (q (q (w 0x213c234857d0af6 0x2a5442588451082 0x29b21ebc6450312 0x15f452788510ad2) (w 0x2114420884f07ae 0x1bc43b341898312 0x25ac0c48b2287af 0x1cbe3348b1e8313)) (q (w 0x9923a9c43f0a7d 0xe1a3aac38d0762 0xe1a404c6d90cbe 0x121431d483b8292) (w 0xe2418b8302907b 0x24b2422c38d1087 0xe22424c4150832 0x213e130884b828a))) (q (q (w 0x1322428c0c70181 0x1b22493c53f017a 0x2fc55749cd8d42 0x110c29f4a458992) (w 0x132400580bd149f 0x2b40684a6d9472 0xf22551c115022e 0xf2a557c6a91392)) (q (w 0x1a444234a1f943e 0x15fa0c4c189159b 0x158c1f44aef891a 0x11945744b238ace) (w 0x932574c5e70be2 0x194a38bc7050e2e 0x2bdc2dd4b2785da 0x2cae0e2819a95ef)))))) (q (q (q (q (q (w 0x15742bf4b2f827e 0x2cf630a86d49673 0x2d0635c83430799 0x2d1625d80dd09f9) (w 0xfa25a3c60d0bcd 0x23b25a4c51b0a32 0x14ea476c4e508c2 0x10dc52e4927924e)) (q (w 0x184c1d886da94bb 0x1a0c1d686d89697 0xe2405d8302969b 0xedc36d4b4f870a) (w 0x2d4e01c811496a3 0x17a25aac27b05a9 0x10842f74b578b06 0x2d6621085328bdf))) (q (q (w 0x190256bc4b515ad 0xb443214b5b890a 0x119422e853a96bb 0x2d8623083e896bf) (w 0x24a5b1c48d1609 0x185c36b4b6580be 0x2ba41f1892696cf 0x13744824ae9961e)) (q (w 0x2dae219892696d3 0x1c6a5b6c28104c5 0xf325b7c2c50e06 0x1cfc2174b718c52) (w 0x1384482442f8e3e 0x2c241f4473f89d6 0x2dae1f18b6a9613 0x2c364a08b0d07d1)))) (q (q (q (w 0x2dce0c7811d157d 0x44a574c43915d1 0x2dd61fd8029004a 0x14fa5bbc4210a59) (w 0x7042bf4b799646 0x13dc00f83f096f7 0x21245994b7d89f2 0x13945b44b338c16)) (q (w 0x2d1e21a8b4696d3 0x1bc25bfc3e10ae1 0xcda5c0c2bd0582 0x3940c8464b8c96) (w 0x244402b87229707 0x1f343f6847f0336 0x12143d681b9035e 0x15f42bd81a1037e))) (q (q (w 0x2b344b58189107e 0x1eb618482f08e47 0x19ca5c2c42108fd 0x13da5c3c7330eea) (w 0x34c5164b8987d6 0x135c5c34a2d8342 0x2e2e36586c50626 0x18ea21ac43511f5)) (q (w 0x12744d64b8d88ba 0x12842e18ab6935b 0x28841f44b8f87d2 0x2a12510c60b1092) (w 0x15c0cd4a8587be 0x11743e54b918906 0x2e365c68ab68f97 0xe323e5c7cb1431))))) (q (q (q (q (w 0xdf429e4b938602 0x19ec26086d90cca 0x2e5e1fc8482972b 0x2be25ccc4850b01) (w 0x14f257cc6a5080e 0x2b344b54b9b8986 0x25ae348896a959b 0x13dc5cec3eb0901)) (q (w 0x2e8624a8580973f 0x2bd64e5858315e9 0x2e8e1f18615162d 0x213442084b7173d) (w 0x2b345cc8189107e 0x2e7e5cc8480959b 0x2a3c3f68b0307f2 0x14f408c86991072))) (q (q (w 0x20fc3918545095e 0x20fa3f6cacd0312 0x1fb45c481890902 0x626423896b1732) (w 0x6223f6c46307d1 0xd4c37841899512 0x211e1f1861c907f 0x25ae2c08b710d55)) (q (w 0x28b4566c4b709f1 0x2c0e09c8196945b 0x28b25b8c4b709ed 0x213439181890aea) (w 0x29ea391ca891082 0x1f340c48723165e 0x62453281890372 0x1c8e49083868313)))) (q (q (q (w 0x12023e6c0f50331 0x19f436b4a2d881e 0x29ee31986d494cb 0x2a261f484650c75) (w 0x185431d86b70da9 0x2e2605f84c8965f 0x1925d2c0f10339 0x4942974ba788be)) (q (w 0x1f3c2ae88689753 0x21a41d987ce9757 0xe225d6c54b0a9a 0x13641874baf84b6) (w 0x59c110827508aa 0x4e4407416782d2 0xc3e1ca83ca82d3 0xe3222ac35910cd))) (q (q (w 0x1540ef44d984ba 0x16d42db8b009763 0x5a609d81689767 0x1f3a5dac2610719) (w 0x2ede3c5854d038a 0x2ee607585090f5d 0x2eee093812b0ddd 0x2ef61a983a10791)) (q (w 0xe841e483110d91 0xac415986e8977f 0x4a409686ec9783 0x2f162a68b209787) (w 0x2f1e15882b303cd 0xe245e4c3170719 0x3c006880e9797 0x5241c44bcd90ba))))))) (q (q (q (q (q (q (w 0x2f360048bcc979f 0xa9a5e8c1bf0f5d 0x9741c44bd38b4a 0x2f5e11685d097ab) (w 0x67a5ecc6390555 0x2f760a68bdb81d6 0xab25efc5a517b1 0x1b625f0c9e10432)) (q (w 0x1244f14be3862e 0x2f9601582ac93c7 0x14ea5f3c6450b59 0x14f25f4c53f017a) (w 0x110a5f5c4e509ba 0xe34517854304ba 0x162c332869a97db 0x53c0a5880e97df))) (q (q (w 0x17a422e844097e3 0xf842914bf38be2 0x202429e45218a42 0x148e2b481490766) (w 0xe1a404c85d1799 0x116c50d4bcd8602 0x5ea50dc47f0902 0x250a5fac3b30282)) (q (w 0x16bc10c4bf78d22 0x2fee116821897f3 0xe125fec20b054d 0x18fa5ffc3890176) (w 0xa240324c018506 0x63a601c17902f6 0xfcc1f44c058242 0x30260db87c6980f)))) (q (q (q (w 0x11f2605c9410a79 0xc6c1814c0d8942 0x30463828740981f 0x304e0f782c912c5) (w 0xe3260ac1fd0559 0x78260bc2ad067a 0x137c5b04c19816e 0x1b1a5b0c5430a7e)) (q (w 0x9b44c84c1b8bfa 0x307e12d8844983b 0xab2610c2111341 0x1ed2611c1df03ba) (w 0x6d41e54c25837e 0x2db42f34c27872a 0x10345b04b6d8be2 0x66a206c48308fe))) (q (q (w 0x11942b84b6182a2 0x194a614c6d90dae 0xba419a4c2b85d2 0x30be15b8aac985b) (w 0x30c61ea85911321 0x1f82619c4210bc1 0xad45894c35873a 0x53405c819e986f)) (q (w 0x4fc2b4853e9873 0x1d563aa83869877 0x30f6002800b01f9 0x27c261fc4df0991) (w 0x130460549f187ea 0x10442404c4187d2 0x302a621c4a1156e 0x2b8e1f0856115c6))))) (q (q (q (q (w 0xfea622c1fd0535 0xe641b94c478942 0x3bc40d439985c2 0x116c2224c4981d6) (w 0x313620883fa9897 0x313e37287110409 0x66a628c40f07f5 0x16bc1564c538276)) (q (w 0x315e2e1863a98ab 0x31662f4845d0be1 0x316e037807d0f05 0x316c3fa806b0f21) (w 0x317603e819098b7 0x1f8262fc48d0b01 0x13e2630c8df14ea 0x47c3ea4c6381ca))) (q (q (w 0x1f82632c86b0fea 0x319e43b8801023e 0xdca307c60f0bd1 0x243ac4c69872e) (w 0x204a635c8bf001a 0x31b6438800d0012 0xa9a637c14d1201 0x24638c1df03ba)) (q (w 0x12dc2974c73801a 0x31b60078c6c98eb 0x15142a986db10d1 0x31e60a7838898ef) (w 0xaa2639c00f18e5 0x343a64c7b84a2 0x1fec00787fb0012 0x1b5c275868a98fb)))) (q (q (q (w 0x187a640c6db18ff 0x320e31e864108c6 0x3216075814b033d 0x150a643c2c90555) (w 0xc741c24c89817e 0x184c63f8b4a9917 0xec45a74b4b8762 0x323626f84c698ff)) (q (w 0x2682500ca010d15 0x304a647c2ad04aa 0x184c2f44c918c2e 0x27741c44c9384aa) (w 0xc546454c9584a2 0x1a2650086889917 0x280624784991131 0x325e2a5854d0fcd))) (q (q (w 0x32663f285170f49 0x326e45685170f69 0x18f264ec54d0fa1 0x1d7c0fd4c9f8c16) (w 0x11ca651c6f11943 0x1541334ca5884a 0x1e6c163881e994f 0x54c1c44ca9916e)) (q (w 0x32b618183869957 0x32b2657cc19033d 0x15744574cad9316 0x226a64bcc970fae) (w 0x19e436b4a05940a 0x32c6232861c8cf3 0xaaa659c3ad0709 0x9745f9422b8456)))))) (q (q (q (q (q (w 0x32de013819c996b 0x241a65cc25d0be1 0x1a545f74cbb804e 0x32f62fa87fe97df) (w 0x32c636b8cb10db1 0x8541554cbf8642 0x330e10482aa9983 0xa9616582090549)) (q (w 0x15c2662c0270555 0x13ac51a84611282 0x332612a860e998f 0x88418684511055) (w 0x1b1c362862b04e6 0x51c29f462b8c5a 0x54017482b887e 0x1bcc0f340158816))) (q (q (w 0x21c044826f002a 0xb441698c7c802b 0x21e01d810e805f 0x272a044c3b3179d) (w 0x1b6a137c60b162a 0x18f2205c6d7198e 0x109423a45bd8b7a 0x2c5602b81588de7)) (q (w 0x2f3e34183ad0dad 0x1602663c6910ff9 0xd241e44ccb8a12 0x333e30586d6999b) (w 0xcda668c6930fdd 0x1fda669c2e90692 0x10942984cd5884a 0x336625483e899af)))) (q (q (q (w 0x1b6266dc1490a79 0x9142ee4cdd876a 0x33862a587f699bf 0x19d2671c5450db5) (w 0x15c0b14ce58eee 0x339e21c847e82c7 0x33a651a83b70dbd 0x14b2675c1bf1559)) (q (w 0x14343d74ced896e 0x105c2e94cef90ce 0x3dc108802c99e3 0x141c28487c299e7) (w 0x33de28b87a699eb 0x33e60a6815103b9 0x1ef267dc5090f65 0x14243e04cfd8a12))) (q (q (w 0x1a4c283880499ff 0x340e34a88029a03 0x3416119822d0555 0x23c2621c3df1885) (w 0x320a683c3df088a 0x96c60c4d098b8a 0x2bda685c3870712 0x34362c983cf07da)) (q (w 0x18ba4c3c1af130d 0x123442b4d0f93ee 0x14c0334d1190c6 0x345606581169a27) (w 0x1bba68bc07d10ad 0xfa268cc73500e2 0x6e41e54d1b8d0e 0xd8468a4d1d872a))))) (q (q (q (q (w 0x3bc4074d1f9692 0x107408b4d2181d6 0x273a691c5d10832 0x16642c649cf8b32) (w 0x1a36143868c8b1b 0x2fe25d3c053174d 0x1a645fb4bf98056 0x34860788d2097ef)) (q (w 0x2ee254fc67b153d 0x3c40f4bb981ea 0x34962508c56903f 0x3242693c0ef14c1) (w 0x10545164c9183ee 0x30c60ed8c309a53 0x2e1a5a5c1f51695 0xf442174b878b2e))) (q (q (w 0x286e2728a1a885f 0x29d2571c3e715c5 0x7dc6744d2b8372 0x34260f78d0899d3) (w 0x2c0268fc1f91a3d 0x164c5d94b018b2a 0x2e562b08b949767 0x3ee07d800701fd)) (q (w 0x304a07fc8ed1435 0x2c60f4c1383ee 0x34b60df8aaa983f 0x202697c2810c39) (w 0x1112698c6e70df6 0x31b2699c0570a6e 0x1c0ac4c6d90e2 0x151429e4159800a)))) (q (q (q (w 0x2b460028ad09a6b 0x2fea69bc4390819 0x1e8a2d3c02b0b4e 0x1f5269cc89f091e) (w 0x99a69dc781091e 0x34f62f180590502 0x174269fc3df0c3d 0x7f41554d418d26)) (q (w 0x11fc62384829a87 0x166c2ce863c988f 0x7c434c82169a8b 0x84c10389629a8f) (w 0x34fe69f85d09a93 0xfea6a5c1390f99 0x353e4bd8d4d9a0e 0x11fa6a8c0590dc5))) (q (q (w 0x3c40cc4d5396b2 0x179c02c82629aab 0xf5c2dd42638bd2 0x3d407b8c2287af) (w 0x356621c89a09aaf 0x356e2f48c590c41 0xd026aec00f1845 0x1de26afc21101ee)) (q (w 0x230c004800d001e 0x1421e86e29ac3 0x359621285e09ac7 0xa9a6b3c6370bcd) (w 0x119c033425584aa 0x35ae05a83869ad3 0x1c05a82170681 0x185c3448b669adb))))))))) (q (q (q (q (q (q (q (q (w 0x3400781e296cf 0x207a6b7c5990012 0x3c0ee4d7185ea 0x237c33488da9ae7) (w 0x1f8c2a988aa9aeb 0x1c9638387249aef 0x219a4e1c9c30905 0x15c0ad4d798cd2)) (q (w 0xe1a6bdcbff0712 0x26ca644c1551912 0x46c3774d7d842a 0x52429f4d7f823a) (w 0x360e1d38a0c9b03 0xaa254dc43f1535 0xebc6b84d85859e 0xe0a6c3c38d0712))) (q (q (w 0x5aa6c4c3ab05ea 0x2e0439a405b80b6 0x3636662874c9b17 0x2b3265fc1f5197d) (w 0x211c3454d8f8a1a 0x3622423ccb11902 0xbf41c24d89828a 0x211c1438c809b23)) (q (w 0x356c14385e89b27 0x34fe69f8c829b2b 0xcda6cbc4af1a69 0xeb41c34d9985d2) (w 0x8ec1c78caa9b37 0x3d407b87aa9b3b 0x28de51b86d89b3f 0x3c00680090ef5)))) (q (q (q (w 0x9445ff4da1916e 0x3c00481de9b47 0x34004880a9b4b 0x1f5a6d3c893001e) (w 0x63c4898da9823e 0x36a60978da89b57 0x21826d6c06f1135 0x206a6d7c853048a)) (q (w 0xaa26d8c7710a9a 0x1f1a6d9c00504ce 0x1f426dac125025e 0x35c3d74db78242) (w 0x243ab4db981ca 0x36ee459800d001e 0x177a635c00f18d5 0x36fe2f98dbd8842))) (q (q (w 0x11e26e0c4a50c81 0x39419c4dc380fa 0xa6c0238c1c9b8b 0xadc1e54dc7853e) (w 0xd240d383c89b93 0x3736173833a9b97 0x79a233c4670c41 0x18862cb821f0622)) (q (w 0x5ec0bb80610add 0x373e03581908adf 0x2322615c4b71855 0x249446c4dd1922e) (w 0x25411882d69ba7 0x69c3fe4dd58132 0xa1c04c4dd78f76 0x15140be4dd9851a))))) (q (q (q (q (w 0x3776035818e9bb7 0x1cca6efc2770d8d 0xe845604de18aaa 0x378e09e819a9583) (w 0x93a6f2c23b0bbd 0x155439a4de7808e 0x10fc2f84de98ab2 0xa6c6f3829e9bd7)) (q (w 0x37b62898a6e9bcf 0x328a6f0c5591bc1 0x1a92651c6690ce2 0x641024def880e) (w 0xe1a6f8c29b053a 0x741014df385ee 0x37de09e8b2a9beb 0x37c26fcc1391201))) (q (q (w 0x181a6f8c6e90e1e 0x10e45f4460788ae 0x143c2898b009bf7 0x311611d8c449bfb) (w 0x26a6ffc2110555 0x10ec23f4e018392 0x19942f285429c07 0x4ac3704e05898a)) (q (w 0x1c163828aec9c0f 0xf22576c5f50bb9 0x10dc2f64e09835e 0x4644dc4e0b8c1a) (w 0x175e2eb85309373 0x1602706c1fd054d 0x33d42be4e0f99ea 0x384e07086e09c23)))) (q (q (q (w 0x338a70ac5c1193d 0x31c0804e178be6 0x386e2488d8a9c33 0x383270ec9a91281) (w 0x15345d44e0d8476 0x388626986769c3f 0x2b22711c70f0dd1 0x199c4e54e258692)) (q (w 0x38a611d82a89c4f 0x2c4a715c54d0afd 0x11941f44e2d856e 0xcd2717c63f12ce) (w 0xcea718c34d03fe 0x381a719c2a10316 0x38d63748e07824e 0x15ea709c0db1c25))) (q (q (w 0x9141b94e378a26 0x38ee34089ac9c73 0x38863288e210ca9 0x1bc438587770b0a) (w 0x19b43284e3d8dd2 0x38fe3ae81e70b0a 0x390603b80710dd9 0x14ca721c23d0535)) (q (w 0x19ec36c4e458092 0x18b420385ba9c8f 0x16ee13982790c5e 0x38ba724c60b0c7d) (w 0x1542064e2f89ca 0xa1c2f64e4b8be2 0x129c66c4e4d84f6 0xdcc05387ac99b3)))))) (q (q (q (q (q (w 0xc7436b47ad86ee 0x81c1554e4f8642 0x394e03784749ca3 0x1b6272ac4a913f5) (w 0x1eb41e44e578a8a 0x1aac26b86748f5b 0x2cc43044e598d4e 0x182622686089663)) (q (w 0x396e2df84a90c81 0x244a53bce5514ed 0x39045e34e5d80fa 0x2e165c285de9cbf) (w 0x1f9a730c35d1a29 0x1f3a731c7e30cd2 0x12dc4cf4e658696 0x399e53c8858933f))) (q (q (w 0x22b2179c72105e5 0x26fa390c8e50a96 0x96c4254e69856a 0x39ae026842e9097) (w 0x15fc283848f1139 0x17046e04e6d8afa 0xe1c4f9838c9cdf 0x1b9c380813693e7)) (q (w 0xf3c1e984fc826f 0x39ce15581889ce3 0xbce0ec80a705e5 0xea273ac2bf0799) (w 0x152c36447258e4a 0x39e627f81129cef 0x1ba273dc3a70fa9 0xa0c2de4e7d868a)))) (q (q (q (w 0x141c3d04e7f8516 0x39b6736857d1d03 0x3a0e3f28d3b1231 0x15744728d391231) (w 0x1e72736ce6d1d06 0x28065008791091a 0x2372741c48f0f31 0x15f424c8e858a0e)) (q (w 0x1dc5e14e878afe 0x3a2e283857c9d13 0x152c746c48f111d 0x1902747c57d0b02) (w 0x3a4625285c505a6 0x3a4e12882c70551 0x1eba68bcd170fdd 0x21a222ac9a508aa))) (q (q (w 0x206409b4e679cce 0x36e406c87a69d2b 0x3a6606b8c5c9d2f 0x369274dc2cb1ca1) (w 0x13441254da5801a 0x3a7e27a852e9d3b 0x3a86007800d02b5 0x133c22480771a31)) (q (w 0x14bc2988c05097a 0x15342bf857d080a 0xb4c40f44bd8242 0xe8c3784c0585a2) (w 0x15f474f818c9a33 0x63429384f89d3f 0x22fc6354ea38afa 0x14042ad890298d7))))) (q (q (q (q (w 0xd2c3c54ea58a0a 0xf2415a8ea78f42 0xd2c1e44ea98796 0x3ab62e386409d57) (w 0x1e225adc5b316b5 0x2a2a3c4c0590bc6 0x10fc2f64a8b856e 0x2bc27780d09d5f)) (q (w 0x1e8c2a58792815f 0x3ace23084aa9d63 0x237a670cce1100d 0xe3275ac7e1074e) (w 0x1cd275bc81f1b4a 0x201275cc55b0aae 0x26ba75dc7ef1d56 0x4bc74f4ebd874e))) (q (q (w 0x3afe55f87349d3f 0x2c4c1bb82951225 0xa72760c12f072e 0x164c3524ec386de) (w 0x20fc1e44ec58b2e 0x39442c4ec79d72 0x3b2e094872a9d93 0x14c2766c40107e1)) (q (w 0x3b3e2a4857f0892 0x56a768c05f02f9 0x3ad20adc005000e 0x37a2769c3c91212) (w 0xc6c40f4ed59582 0x3b6609788529daf 0x432768c3b71da1 0x15141374edb8196)))) (q (q (q (w 0x269e4d388d69dbb 0x39aa76fc0dd0319 0xd7c5a94e6b8892 0x2d4e1ca878086bf) (w 0x26fa5c3c407170d 0xb4c7374ee1856e 0xb4c2e38dc09cdf 0x3b8e1838bc68b8f)) (q (w 0x1e02772c05d0129 0x31d2773c1b90382 0x3bc0f64ee98a9a 0x3bb6076874c9dd7) (w 0x14ba71bc4891c6d 0x1aaa56bc53115ae 0x28ca777c34b0a0e 0x11c3764ef1896e))) (q (q (w 0xebc1d58c7c9de7 0x399673287e49deb 0x35824d8c9b110ad 0x1bc277bc8090696) (w 0xed46364ef9868a 0x4ec0ca4efb876e 0x146406681109dfb 0x3c062b486da9dff)) (q (w 0x1d6a537c50514dd 0x3c0e0068009001e 0x3c1617484b70ca9 0x228440c887f1205) (w 0x3c262a387349e0f 0x3c2e31e828b1905 0xeee1dd828902f1 0x3c3609881330dd9))))))) (q (q (q (q (q (q (w 0x2a422a0c4af0a81 0x15345264a91848a 0x4b42158532949b 0x3c4613d8da49e1f) (w 0x29343e84f138466 0x47c0c74a4d90ea 0x3c5e28386a89e2b 0x3c6643d824511ad)) (q (w 0x3c6e0d281ad0f01 0x3c7643b824511a5 0x3c7e43e8913100d 0x302678d8c090f05) (w 0x3c6e435807d0fe1 0x18ba790c1a514a9 0x6fc3df4f238be6 0x6bc0df87a69e4b))) (q (q (w 0x142406b8ea29e4f 0x34004881a9d47 0x22ec7814f29801e 0x1ecc28b889c9177) (w 0x16dc0ea8c4e9e07 0x313e15c8631053e 0x21ea794c8a31e51 0x145c3bf4f2b8a2e)) (q (w 0x3c0c2478f2d8f42 0x2392781c57d0afe 0x1ec2797c7c50a2e 0x157444f4f2b9e56) (w 0x152c69c4f318faa 0x1f82799c5810afa 0x3cba79ac8df0aba 0x1f1279bcf030a96)))) (q (q (q (w 0x3cdc7994f398a12 0x3cee28487ba9e6f 0x3cf63df81b30fc1 0x98a79fc43916d9) (w 0x2b8c5c442638c16 0x5242b48cdb070e 0x22bc64d8e8e95c7 0x2e267818f371d62)) (q (w 0x22ba64dcf1f115d 0x1e32747c87d025e 0x6340358793025e 0x123c3cf4f1f8322) (w 0x12347984f379136 0x23627a0c57d0b02 0x35c27a1c87d048a 0x246b94f459166))) (q (q (w 0x4bc4474d73801a 0x6440c6807d1e36 0x223c2a687d49e37 0x3d2618d83049e8f) (w 0x320a64ecc9d10d9 0x4844364f4b8b82 0x746274f4d8fa2 0x85e0158216989f)) (q (w 0x313a7a7c4991425 0x63c14f812b024e 0x1ac15c84990322 0x23dc3eb42b9835a) (w 0x3d046304c4f94aa 0x3d462ae872e98c3 0x34ea7a9c1df0be1 0x16047aacd390aba))))) (q (q (q (q (w 0x14243df4f578afa 0x12142408a009eb3 0x3d7628487b09eb7 0x37627afc5090f49) (w 0x186e30d861908c6 0x22726ecc14d0f99 0x1e7a7b0c7a100de 0x116c6994dad9b5a)) (q (w 0x35a61468d689a67 0x2ba146c28d08cd 0x3c46cf40af864e 0x119e0ea8620864f) (w 0x3bea310c32b1d2d 0xc7465f4d9f8766 0x3a5e0e18df8997f 0x35aa77dc1c518a5))) (q (q (w 0x35144b14d6b816e 0xf5e2c983d692c7 0x35b25b3c1f516cd 0x76c6514d6d8176) (w 0x1c162ca87049947 0x3a52303c5950c0d 0x6ac6e7487f90fe 0x2cc62ca8b309b9f)) (q (w 0x263a0f2c1e50b75 0xecc57145bb83b2 0x560eb8014931f 0x38ba571c5971945) (w 0x69425e4ca39a8a 0x3dc07a81de897b 0x137c1f18a4e9c5f 0x2222527c9810992)))) (q (q (q (w 0xe3274ac3cf16e2 0x15343c04f6383c2 0xa046d24f658f26 0x36c463a87589ecf) (w 0x3da60a78119129a 0x250436c8ba31a35 0x7f41a04f6b83f2 0x3dbe13d82649edb)) (q (w 0x17827b8c1250fbd 0x351c1a0464d8c9a 0x28c44684317862e 0x3dce56688a49a8f) (w 0x22927bac28b1ab5 0x7827bbc7dd024a 0x351c4664f7985fa 0x34fe69f89629ef7))) (q (q (w 0x1b2c363855d1cc5 0x21f453a87d09cc7 0x3dfe24c8eb09efb 0xdd2315cb010c55) (w 0x3c544034b01823e 0x35827c0c87d0fce 0x141c43d4f838a0e 0x3e1e2a688ac9f0b)) (q (w 0x3e263fe8a550fb9 0x16027c5c2511b49 0x23cc7bd4f8d91fe 0x3e3e0ef8d5a91e7) (w 0x37227c8c3591211 0x29646304f93871e 0xadc14d4c61828a 0x3e5e56688cc9f2b)))))) (q (q (q (q (q (w 0x1eea7b4c13d1ed1 0x23ce4798f9986b2 0x23ca7cdc1bf0f61 0x7143e648f38d2e) (w 0x11fc143896e9f3b 0x97c21e82a90bda 0x3e7e0d08ba492df 0xe247d0c05908fd)) (q (w 0x12141c7889518c2 0x31862c08dc918be 0x36427d1c1c71291 0xd0c1c78341188a) (w 0x62415b8f7b1b92 0x31843ab80ed05fa 0x1ff2622c18911e6 0x31863ee81451aaa))) (q (q (w 0x31843ab89490ff9 0x31140d081b9035e 0x4f46aa4c4591e6 0x311662288ca98c3) (w 0xe0e1e5838f0705 0x278474982af1e8a 0x121444a881714b2 0x96c2c08f8d18be)) (q (w 0x36ec06481129b23 0x12041fd840f0826 0x22541a082071d26 0x3e3462f8343090a) (w 0x3b417e8f7b0b02 0x23cc6228d910eae 0x6bc7cf87fc8193 0x232c47980c901db)))) (q (q (q (w 0x1b1a064c6970a0e 0xe5c58986690c4e 0xf2a622c8d1119a 0x31142c04d918726) (w 0x23cc064887301da 0x32634b85071196 0x7844278257108d 0xe1c17e82f505fe)) (q (w 0x1dfa076c3b30712 0xbfe4848a2306b2 0x23ce0c48f910f75 0x1f7445284bd1199) (w 0x208444188b10ffa 0x3c9c6f187a4897b 0x23cc0d081b9037e 0x1e7c5668792988b))) (q (q (w 0x200c56687f69e8b 0x95c17a88469ef7 0x1a5c1c4838704c2 0x3e360c48f930192) (w 0xe241c382fd03bd 0xadc7c68ae51f23 0x1a5c25e4f8d8312 0x6240a7814502ae)) (q (w 0x52c7b44f939f1a 0x1d5c0a084bc9ed3 0x12f60c486971ed2 0x3e4c25e81550ead) (w 0x3b43e344bd9f1a 0x68462280c91aaa 0x3b625e81af0372 0x31160a781450f8d))))) (q (q (q (q (w 0x1dc2776c0f11dd9 0x1d327b4c14b027a 0x31147b487c70282 0x12f40dc81af01da) (w 0x282c1e540ed9196 0x31164ae8dc8897b 0x62467a82ff1df6 0x23dc45242ff81da)) (q (w 0x3e27c6c8730ffa 0x14fa07cc00b05fe 0x317c44a42ff94e2 0x3e3417fc2ff0876) (w 0x34c07c80f10a0e 0x125478440f981da 0x1747688dd49e13 0x1e642a284850392))) (q (q (w 0x62415c857d0b02 0x141c5e287dd1106 0x23cc43987fd114a 0x3b407c819f0656) (w 0x141c17f40f98192 0x1ff207cc0f90573 0xbfe0d081af0336 0x3c242c040f981f2)) (q (w 0x1c437785071d3e 0x4bc767891300ee 0x31c0e4810c91e7 0x3e7447f891e978b) (w 0x23cc3fe4ed1856e 0x22c444188211da2 0x3114452809f10e6 0xd640e487ba91e7)))) (q (q (q (w 0x257447f890902f6 0x2cc6e48581071e 0x23cc2838a710a7a 0x62407c80ed0eae) (w 0x1d34776819891e7 0x1f343fe47ab8f56 0x6840d781bf0f56 0x242207cc0f911e6)) (q (w 0x151c24a8733167e 0x160476783930722 0x22943d5cdc90afa 0x22c444188210232) (w 0x3b40c480f910e6 0x1f340a38c448f9b 0x141c0c480ed01f2 0x220c41087aa8f9b))) (q (q (w 0x1eae0c488731162 0x1eac45281431889 0x3e408c87570a0e 0x3b63e6818901da) (w 0x1ff409d80f10f49 0x1eac0ce87fc8f57 0x6fc0d781b90342 0x1f3607c80ed0f57)) (q (w 0x6e43ab81390fb9 0x3b40d787cd0ffa 0x34c27c40ed81f2 0x1f361ac897681f3) (w 0x232a323c64709ed 0x120444a40ed81da 0x317c24284fb07d6 0x34c0788cf50b02)))))))) (q (q (q (q (q (q (q (w 0x3d1c2be48f3833e 0x153457748ff98be 0xf2c1578816967f 0x311612d8389071e) (w 0x12542a386f70e3d 0x16042be8a230102 0x34743ee46f798be 0x11fc02c82a9055e)) (q (w 0x12142be88ff193a 0x5c7c648ff8b02 0x1ff445289130dee 0x3b14248888310e6) (w 0x1bde02185070b02 0xae662282910572 0xae2622c25f1bd5 0x23fa15cc0ed11e6))) (q (q (w 0x53c09d81510a0e 0x123452c889491e7 0x15342bf88ff890a 0x5140ab87dd114a) (w 0x3ae441f8e089bd7 0xb0415e87dd12ba 0x1bdc2bf891f028e 0x1ff445888831042)) (q (w 0x37ac47f85810a26 0xae4076829111e6 0xaf424a8ec681db 0xae61e585810afa) (w 0x36943ee821b0a0e 0x366c1c783b30762 0x1d5c17e8f91071a 0x208444188b11166)))) (q (q (q (w 0xb7c428895c8def 0x63c023837906ee 0x38c3dd8e070dde 0x1c7c39a87fd01ae) (w 0x34c25784d1033e 0x12041f584fb09ee 0x12142488495112a 0x20842c0857d18be)) (q (w 0x27c43988b11106 0x32437b87570a0e 0xbf41c640c981da 0x2d6437140d784ba) (w 0x20fe2a68e8a8def 0x5540a088a50fba 0x214606480ed0eae 0x225437b869712a9))) (q (q (w 0x141c08c88a518be 0xb0415c46f78192 0x50c3ee895d1a3a 0x3243ab85070dee) (w 0x21cc45888831042 0x1f1a064c85101da 0x3dea076c1b9035e 0x6bc3fa42b9835e)) (q (w 0x21462b4853c8def 0x3e42479c1af0ff9 0xbfc06448ff8766 0x6e40df87a485ff) (w 0x37ae7cf813b16b3 0xfe088803f0219 0x1d5c0dc8d4b0fb9 0xbfc3d5c7ab0342))))) (q (q (q (q (w 0x6bc3a642ff8192 0x3b1e07681411a97 0x232c06482ff11e5 0xbfe742857c8193) (w 0x1bec53784970101 0x37437786e70e6a 0x28c3704081802e 0x29be01d80948df7)) (q (w 0x3b460f380171de5 0x362a064c0c9119d 0xdd424a84cf0612 0x387c1e4857d1d9e) (w 0x153468e81251c56 0x33d45114d8b872a 0x1bc2776c1c30f42 0x53c3bc4ef38726))) (q (q (w 0x15343ee4f098296 0x3e36069819e9e8f 0x3d1c45585071ee6 0x21327c9c6971d16) (w 0x2dc43e04fa5959a 0x25dc240835907d6 0x3e942c08f45090a 0x67c0e180d319ea)) (q (w 0x5fa7a2cefb18a6 0xc6c345805109de 0xecc36c8389070e 0x1462be8f330a8a) (w 0x305a6aac1c31aa9 0x1b8c7a2819f00b2 0x3bec02886971f26 0x1a5c7c98d5519ea)))) (q (q (q (w 0x36241648f2880a3 0x305e12d881713c2 0xd6460b89771081 0x355402887b50f26) (w 0x1ff40648f931df6 0x7640ed865480a3 0x305e2f985de9083 0x38c06e83ff0e55)) (q (w 0x20844668acd16e2 0x15242a38ec50b02 0x10c2838e950afa 0x14645280510d2e) (w 0x22bc3eb8c971d79 0xc5e4c583169b13 0x3a2a75ecc971d15 0x29e44684f339b62))) (q (q (w 0x3d8a7c9c5071e8b 0x15f206bc0d704ba 0x1447c988ff1e8e 0x1ff2028c8a50a0e) (w 0x22543dd8e5d1aaa 0xfac24088730fba 0x153452588cd16e2 0x141c2be8581090a)) (q (w 0x23fe06480510312 0x397644a8e5d0ff9 0x208443980811225 0x3e5c069819f0ffa) (w 0x151c2a48e951d8a 0xa44021857d0b02 0xd5c73a4f638a0e 0x23fc0288f629ceb)))))) (q (q (q (q (q (w 0x7641bc881091ff 0x1a5c47f4f6383ae 0x2ad655a83e891ff 0x12144e58a3f1259) (w 0x28fe2be85810a8a 0x1c7c37f8a4b01d1 0x2b345b8801f07fe 0x3e9674a84851d8a)) (q (w 0x14ca7bdc8f71ef5 0x1b845be81330852 0x7c1ff871f0e5a 0x232404f8acd16e2) (w 0x20843ab88cd12aa 0x160447f88731d2a 0x15f42a485471d8a 0x1b8c72e405180a2))) (q (q (w 0x14628380508267 0x98c4e0827d16cd 0x3c1668e508853 0x3e4a47fc26f127e) (w 0x3242838051147e 0xf8c24e8ab480a3 0x14634b80509f4f 0x3ea61668207054d)) (q (w 0x98a028c0511149 0x3e427d5c9c104fa 0x20bc1544baf975e 0x3eb60f087549f23) (w 0x351470ec6d31c39 0x1bc46ef83ca9f5f 0x76c1ea8de91582 0x14f420384af0c9e)))) (q (q (q (w 0xd4c1ab86a51d8a 0x15f42c08a310a8a 0x14446888cd0cd2 0xc6c5f143d58a0e) (w 0x1b84266871e97c7 0x10e00580430992 0x37402184810885 0xfac1e788210ffa)) (q (w 0x12bc27c84f7003e 0x13dc06983ff033e 0x14fc5d184af09f2 0x12142288ec50a7a) (w 0x28fc2be85810a8a 0x14406483d50a0e 0x3d1445240438d2e 0x24dc6c440518a0e))) (q (q (w 0x10c1b48f931156 0x24de2ae89ae87ab 0x1dc43ac8939074e 0x28fe0a4815502ae) (w 0x9147a18a750fbd 0x36267be895706ee 0x16047ab848514b1 0x51c6c481891b0a)) (q (w 0x38a27a1c11900aa 0x255c1e58377055e 0x50c6c481891efa 0x28fc08c8f430eae) (w 0x36261a18e08947f 0x3240288507147d 0x15747454a3f8086 0x5543b889391e87))))) (q (q (q (q (w 0x10c4db83d50292 0x39121eaca3f1366 0x39047c04e45896e 0x398c162888d100e) (w 0x1c0c0f387050e36 0x20c135830906ae 0xddc1e583750792 0x3b1448289571eaa)) (q (w 0x16047be854508a2 0x50c2ea8f630afa 0x1d5c04f80bd029a 0x141c4d989b70232) (w 0x188c51f83d500a2 0x2292162c0430192 0x5141eac57d1e8e 0xf5238dc0430eae))) (q (q (w 0x141c021871b0282 0x7741a183408e37 0x34c2a28aaf03c2 0x1d34283818d0afa) (w 0x1c6c0a9815502ae 0x1c6e16280430232 0x10c1ea813b0ead 0x14cc212889487ab)) (q (w 0x2334446c4b71192 0x58c08c88a50dc6 0x141c38d83d50086 0x151c7d287e282c7) (w 0xf5622888a50a9a 0x160251fce8d0f25 0x4e40c1857d07aa 0x141c04f80c90656)))) (q (q (q (w 0x21ca1eac04302c6 0x1344222824b0266 0x13dc1ef83fd07a6 0x4ce22883eb07f6) (w 0x4cc2408e5d10e5 0x5942be8ec50312 0xb1435d800b02ba 0x58c2838581090a)) (q (w 0x229438d83d50086 0x5766a684808267 0x226c48980730101 0x3dec0ae888d1006) (w 0x3d8c2a38e9510e6 0x15f42c08451090a 0x4cc14888a51d8a 0xf54283800b0232))) (q (q (w 0x20638d804302c6 0x23fc099c50714e1 0x10a44db8c1303be 0x10c040860b1382) (w 0x1c6c06482c51366 0x1ccc77183ca8103 0xffc30b838f0772 0x13dc36a86d9079e)) (q (w 0x249c25789ef099a 0x1d5c02b81470a76 0x11442a281191ec6 0x576762857d0b02) (w 0xaaa0b1ca591845 0xf2c157864117ae 0xf8427086d9071e 0x6240b18a6d1472))))))) (q (q (q (q (q (q (w 0x15142428ba302ba 0x324021857d0b02 0x57638d82c50102 0xd041168a730c81) (w 0xd0c05a80bb1ada 0xf4c74e40bb955e 0xabc27b83fd061e 0x120415483eb07f6)) (q (w 0x2ec648826710e6 0x11445d18a391d8a 0x15f42c08545090a 0x10c0ae800b017a) (w 0x20429280c90d76 0x1b8a05dc71b058a 0x141c05d40bd80ae 0x1b6c0a183b88177))) (q (q (w 0x304c29b81df04de 0x270421489b70bce 0x1c6c04080bb0c16 0x10c06489b3058a) (w 0x6fc3bf40438d2e 0x2a0415c40818382 0x335c3fa40bb81a6 0x5763fb8ce10ffe)) (q (w 0x68405d819911e5 0x3da205dc5070086 0x1f720b1c14f0372 0x1eac02142b98372) (w 0x51476340bb8176 0x2ec47942c581da 0x1dc205dc6970086 0x2a046f5813f0372)))) (q (q (q (w 0x2ec47981a11bb2 0x6bc3fd40438086 0xf5602188ce8177 0x2bc238dc3431ed9) (w 0x104c56d47ab8686 0x22362528481012a 0xb7247fc4a51c05 0xfe44d94a73845e)) (q (w 0x1421c89bb16da 0xab41178f8a97af 0xbf43aa4c138556 0x2e6a6b6c1551a9b) (w 0x5443864b9b829a 0xf8c22e89268e1b 0x1f2c2cd8b8c9bb3 0x2adc2cd87ea8f97))) (q (q (w 0x2ade12e82d48fd7 0x2e362cd859d0c75 0x37ae21d8a590a7d 0x18a481c5f91205) (w 0x54c0cd404f809e 0x1e740dd87be80c7 0x398e0f58f8e9cbb 0x2964746cc3d033d)) (q (w 0x78c7314e95888a 0x1d4e0a887529cc7 0x25404d828500cd 0x38167028b929d3b) (w 0x2ada763c5f50bbd 0x17a431d823304f6 0x7bc5fc4ab78c7e 0x218a771c9a104ce))))) (q (q (q (q (w 0x53c3ad4d839b06 0x96c5f04f458296 0x3d563478b4e9e8f 0x179a7b1c3f91375) (w 0x335c457446388c6 0x1ffa7b6c8d9113e 0x3dee3fb87f51632 0x1e6a7bec12f0a5d)) (q (w 0x28c1784f818382 0x3e2e0d787f685e3 0x1e927c7c1af0ffd 0x4942984fa5834e) (w 0x3ece0df87bc9f63 0x1e8a7dac48f0afd 0x34e644f8d391ca6 0x27362be89cd1c11))) (q (q (w 0x394e16982d11e51 0x116c7268461104d 0x32f665e8800904f 0x1e62794c1a31f49) (w 0x12344544fa58382 0xabc6a24fb7911e 0x3eee16782aa9f73 0x2dfa7dec60b1351)) (q (w 0x12344004b7f87be 0xd4c3744fbf8fea 0x3f0e15b83c69f83 0xf327e2c1b90fc1) (w 0x12347924fc788aa 0x3f2e22a83c89f93 0x3ca43d381b10f8d 0x39ee73d889e9e53)))) (q (q (q (w 0x3f3617c8251103d 0x3d2a54cc48f1531 0x212c3914f4b83de 0xe247e683868e47) (w 0x5140a08c709f9b 0xb441698c6c98e3 0x3f46490898c9f9f 0x3f4e02e805f04c9)) (q (w 0x78a7eac2cd1985 0x77c1c24fd78282 0x212c39189210282 0x3f5e0a28fd68e47) (w 0xaa27ecc25b03bd 0x1daa7edc3cd055e 0x6bc40247318e62 0x3f760d787ee8ed7))) (q (q (w 0x286266accd50ffd 0x3f7e4a3860b0816 0x622502ca051139 0x18843f74fe18552) (w 0x154c7d846219b72 0x3f9610c82aa9fc7 0x36de0c688f71b6d 0x17c2750cea11d6d)) (q (w 0x22aa75bc25d1af6 0x145439a4fe78a96 0x10ec3ac45118a22 0x18ba28ac47f12e6) (w 0x3fa6248857f08ae 0x3fae24385490afd 0x3fb616e80910335 0x5fa7f7ca350301)))))) (q (q (q (q (q (w 0x5246c34ff18166 0x1344054872a9b0f 0x3fd610f829a9fe7 0x12c00e821f1839) (w 0x63c14f829d0142 0x300260ec30d0322 0x7140cc4c018c2e 0x91458988e69fef)) (q (w 0xf5e11383d69ff3 0xf2a7facff51be1 0x1d6260ec3cd183a 0x349c7fdc1990272) (w 0xe441e34efd9dfa 0x90c37681e7068a 0xa740ff8201047a 0x3bf43cf4ffd853e))) (q (q (w 0x1f040dc87e30382 0x6840d78803037e 0x3bc77d87589dfb 0x1f8c3cf8efd01d6) (w 0x6e40e088030f82 0x1d6277ec1af037e 0x6027ffc0ef01d6 0x8ec2f6408f811e)) (q (w 0x53c5da41818842 0x5e4085809c8bdb 0x9141bc4bb580c2 0x400e52388cca003) (w 0x1f8a802c3a71b91 0x6e46c55007838a 0x10542078a269b17 0x105613986f0881f)))) (q (q (q (w 0x2602513c211120d 0x32804c1550172 0x402e12d89e1192a 0x14ca1b3c98b06cd) (w 0xc7436c500d896e 0x40466638804a01f 0x1102809c2cd0311 0x246ae444188b6)) (q (w 0x14c6b44d5d801a 0x11fa80ac47f012e 0x354280bcfa1088a 0x40661338d51800a) (w 0x36926a8cd5104c9 0xfa280dc36306c2 0x2a4e69289ad1526 0x190280ecc8b169d))) (q (q (w 0x2b7a80fc5c5045e 0x291c32086150b86 0x17a2523ce490c7e 0xba443b4adf939e) (w 0x171480f86b8a043 0x409631084fca047 0x14f2813c3610d71 0x6227f8c1431fe2)) (q (w 0x38e47b85029855a 0x16345f74f71914e 0x364433458d8cca 0x9c41bb4bef8f86) (w 0x69c74c502b84f2 0x40b64d181889d33 0x315a817c1210fc9 0x8ac63950318c2e))))) (q (q (q (q (w 0x40ce2e186408457 0x1ae25a8c61716a1 0x37444394a7b94f6 0x40d64a086d89ba3) (w 0x313c43c8ced10d9 0x67c66386211e52 0x31340148b7515a2 0x13b46d28bcf0902)) (q (w 0x300422283e91382 0x2b6c22d8545146a 0x11fc36a86d70842 0x171435686b50c6a) (w 0x1a4c3478b8d0b86 0xf32276ca47139e 0xb544468f298342 0xabc2228053055a))) (q (q (w 0x7c45fc861708fe 0x405c34983430902 0x291c496863b0c2a 0x14e34184ed0d72) (w 0x622446ce9508fd 0xc0c748838d1e3e 0x2c0068a5917c2 0x1a4c23f8445000a)) (q (w 0x12dc27e4bf98d1e 0x18847938bf89d2b 0x1a4c5c6888d198e 0x18ec30a90170c2e) (w 0x1a4402984ed125a 0x3c7e0728e94911b 0x2fe40728a2b1ba1 0xe340c481150342)))) (q (q (q (w 0xc0c748901f0462 0x3452c8be10202 0x11fc22280050016 0xabc3498b8d198e) (w 0x185480b86170d1e 0x34743eb400d948e 0xf2c4af84b710da 0x34c0d081c309fa)) (q (w 0xc0c1c6819f0336 0x11fc222800b14b2 0xfac029888d001a 0x18ec30a90170902) (w 0x291c15784ed125a 0x3634886930d1e 0x3c46386cd2045 0x1a048114053971a))) (q (q (w 0x2e344f8800907d2 0x11fc21d80530eae 0x14e00686911562 0x13b61f489411735) (w 0xabc1a18f290335 0x13b42e186410d72 0x2ac45c681ed029a 0x22360298683001a)) (q (w 0xc8c0148a1109e1 0xfa44a090350902 0x1a0c44689f108fe 0x380c5588b8d00a6) (w 0x34945864053801a 0xfac5ba9024911b 0xc8c27884af0902 0x1b645c68009063a)))))))))) (q (q (q (q (q (q (w 0x284630b86812046 0xc8c0f684c309e1 0x25045088ad889e3 0x2ac4446869307d2) (w 0x362435c4a11971a 0x632367c38f0d9e 0x352c29e8a2b8232 0x291e40784c901ca)) (q (w 0x2a8c31089650319 0x35447f88b4f039a 0xb341188065130e 0x1ac4523800f1d22) (w 0x2e346f586cf0db2 0x1a4c3058ab10d1e 0x8c63208617198e 0x15a436680ed1681))) (q (q (w 0x8c632082af0462 0x11fc29a8d330181 0x132452c89d68d9f 0x1b6407d86cf03da) (w 0xc5418f831d06c2 0x27c411886830d72 0x14c50883e10b86 0x2ac444686170c16)) (q (w 0x1a443478693001a 0x12142bf400d971a 0x34252898700a7 0x313c6db886c8463) (w 0x22362cf8e3a8d9f 0xe3c25289870791 0x223436c8a7b0686 0x8c600682310a8a)))) (q (q (q (w 0x24fc3cb854516f5 0x1214773857e8f2f 0x66c0838c3c93af 0x284600280bd033e) (w 0x1e5c2508a3513ad 0x102a4ebc485094a 0x223436c4a478c16 0x1b8c561848294b3)) (q (w 0xd0c22283c90342 0x440e0805295b3 0x2041e44b41894a 0x2d040048b7b86c6) (w 0x1e5c24e8ad909da 0xc741a1838f090a 0x1b5430b8a5914f6 0x275c25284a1111a))) (q (q (w 0x1a4c4468a7b1422 0x284453d44ed93ae 0x8aa508c693111a 0x1ac436a86170c6e) (w 0x8ae4468a7b063a 0x275c276888d1395 0xd0c1c78b7a89db 0x440e089768d63)) (q (w 0x185c358800f0012 0x29ec36a8343063a 0x28441158189111a 0x1e5c276854514b2) (w 0x3411884a5090a 0x1164550422b8d22 0x4944ba44ed8bce 0x1e5e1648c7a8d63))))) (q (q (q (q (w 0x2704413827d0db5 0x8ac44a48278c2e 0xb7c54e422b8d22 0x1c4709818c911b) (w 0x9747ed49d78346 0x2966161862e9423 0x3b2a53dc4b70ca5 0x15442a785331e1e)) (q (w 0x1df458c83ef07da 0x1644327454f884a 0x76c2f045518b2e 0xf3c2a74ad983ae) (w 0x2b6425b877d0aa2 0x1f40c9454f884a 0x64c23884fc8aa3 0xbe46be477d8a66))) (q (q (w 0x129431f4b41920e 0x2fe615a83ca96f7 0x26a627c4210a61 0x3cc49a4c7b8062) (w 0x17043204935806a 0x352e7e983888b83 0x35f61c7854502f5 0x26fa6c4c0c702f1)) (q (w 0x7d416b4db7855e 0x17d43634dd183e2 0x3b2e14389c49c77 0x11fc2408433180d) (w 0x2fc1814c07893e 0x3f4e24c857e9e53 0x1baa051c0a30dd5 0x85415646eb8616)))) (q (q (q (w 0x7d43418cb09fe3 0x3d3e1618f4ea03f 0x29461d68a510dad 0x2d6e2c08b5b0d55) (w 0xaaa57ec22315f9 0x2d2435c50238416 0x2f3c2328635204b 0x177a81bcb4d0d06)) (q (w 0x20cc1c25039884a 0xeac6394833870e 0x1094299503b875e 0x218481fc4b7207b) (w 0x200a820c85910ae 0x1fd43fb87ff207e 0x41160d083caa087 0x1e2a563cac70709))) (q (q (w 0x116c56e50478382 0x1243954add88fe 0x2ea454b80a5099e 0x6340c780171d9e) (w 0x15fc2be8405023e 0x2ea6224842c8e57 0x11c00b82411321 0x26460c6818f06ee)) (q (w 0x412628085050e69 0x8ec1bf837710a5 0x219a825c119071e 0x15f2826c85f0d22) (w 0x15140cd81a117ee 0x9c60c504f8a6e 0x268a828c90709b2 0x268e12d8c1f0d2a)))))) (q (q (q (q (q (w 0x16346a7858f1355 0x1032829c6950d1e 0x216282ac85d209e 0x416682a9057959a) (w 0x33bc82c89ab20ad 0x414c432885f0d22 0x34844078c190172 0x34c4d18d0b20a2)) (q (w 0x16c24d1cbf1033e 0x332a829c6950b0e 0x267424287af0342 0x415e0cf819b01de) (w 0x16c431c8d0519e1 0x338c29850598d22 0xddc825839710d2 0x178c429823b0232))) (q (q (w 0x1442c897b04ba 0x108401382ad20ae 0x3562671c0290906 0xa42418ce302a6) (w 0x338e82b8005004e 0x182c47884ad08fd 0x21a436d86110bc6 0x70c3d7850914f2)) (q (w 0x5840b781c502da 0x415c003800510b2 0xab4671819d0342 0x309c3c54d59920e) (w 0x4fc67387cf0122 0x241c15788531ab2 0x338c0ce90570556 0x30a64b88c289ab3)))) (q (q (q (w 0x412e24281a11c55 0x4f43e789bb10b2 0x3564015848120ae 0x1eba82dcce3033a) (w 0x416c0b081c31996 0xac24089bb090a 0x415c00380051ab2 0x3566671819d0342)) (q (w 0x20246d9868d13b1 0x144d0820913be 0x416e59c886893bf 0x121409f87cf13be) (w 0x120c240897b0a6e 0x415c00289a10056 0x3564671819d0342 0x1a34205905a93bf))) (q (q (w 0x6740d0885d090a 0x4f43e78d0719c6 0xac156837f0556 0x3564002815312f6) (w 0x14c2671d05713be 0x11fc22e842118ee 0xab41bf8ce3202e 0x21644bd87cf0056)) (q (w 0x35644ef8153027a 0x277e00290570232 0x3b8a62acc5517c1 0x120423f8c5500b2) (w 0x40645fb84fa98ef 0x1540cf825301a6 0x268c1f58c551dc6 0x415410c425393be))))) (q (q (w 0x11140f78cf9118e 0x164133880f1342 0x31dc129848308b2 0x231a671c9df1346) (w 0x33e64078445209e 0x70c25b8e1f0f9d 0x67c21d8c3d10b2 0x219467c80571722)) (w 0x11646718be10d2a 0x214c63b82530906 0x129c9df1346 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,9335174030109896736975),(7,1026919682631073939),(8,657604719695413264),(10,1115158413742489773173568690765327174625009678),(23,8892141388778314014750),(31,455612715245090992391564951686),(33,1117019163707097209),(39,774704908217745549),(40,1135033564565282848),(41,14026506272),(45,44531004028663239178086170507574640650),(49,120409073909919),(64,10201727009),(67,65289410570967669760229521),(68,1139531114798727325),(71,544756790596415182150296567953),(81,2312442300355490579888528234397719),(87,134700644655253),(93,15369224225),(94,1035941724151701638),(100,1117024664419754118),(107,71031291808897980798419078),(118,10604478497),(124,10134159442),(125,100066162573463),(127,125359158403279),(153,14832050208),(155,1825580289944514897476308764278790),(172,837756402579759239),(173,981871590655615111),(174,76170960693846113144520730),(175,7181475914),(177,842260551895662625),(179,9135411188751258165245873797788206449078548275226),(180,6715331001493094449206),(192,129758143275051),(196,1425454),(202,716157013416132753),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,1621361844134846509),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,23757471843),(257,1324083581899038726),(258,1324087979945549830),(267,1035937327380496551),(268,1035927981128999046),(277,1139547611097399374),(280,9335174030109896728734),(293,2515266406971510306941989988876316),(294,10994736874783114616842),(295,10994736881380184383498),(297,8634008571686239330358),(298,1058442681200779430),(305,76473450479738993033724076),(306,1053937981860438154),(307,1053944578930204810),(311,1139543212648267957),(326,138554573168781),(338,788223404620783751),(348,15436316705),(354,842260002139848737),(364,131953275027600),(365,129204361674891),(375,11289668611578937106450),(376,282280554095039643588122443799),(377,282270278373146871828672757766),(383,1117024656500162592),(385,1089971177462849682),(386,1089973376486105234),(391,32438814507037),(395,467997858884264306003884032134),(403,824246153117777944),(429,614054529363309102598229131288),(431,65288746528717261354746001),(435,9150427335406357004440),(449,6899884017769867771936),(460,562982392705753130),(477,5111711970866114490478215791067284),(490,136354878382214),(491,36271648728984866989113378),(494,14794739153262386675778),(504,1468216364308684806),(517,9335115476167445512380),(518,1026941125456904346),(519,1058466323519627465),(522,123616354679158742884614178),(532,626472622208528154501192302766),(534,12175256455500821782538),(535,262473514573395310948597170186),(536,12175328519691929477130),(538,129206509478033),(544,995415378242396298),(554,136351656902713),(561,1058470171273437386),(563,1819518574713471015),(591,1026937277300465809),(606,1080943079433035808),(607,12470512453668838203410),(620,1058448728716075162),(630,8707921672962785812686),(632,4949452703104951727475511396483206),(648,15052993573043099418649),(650,73148535468849800378728562),(656,16644776088),(657,1139544311085883549),(672,990912328102002771),(679,4612203991214515150879),(680,355810211166109718),(695,5111707026057354508643886771110033),(706,23757406307),(707,16242262243),(709,15705358563),(710,9150684072475383972018),(711,136355885326525),(723,128106460790951),(726,133056142303399),(732,1621357445551554600),(733,2028404386284037923462673126735878),(734,1121528814205984944),(736,1085494517749383337),(739,1085481323140030609),(741,1117024664621465800),(742,1117024664621465768),(743,1080992019110232232),(744,1117020816129196200),(745,1117024664621220008),(747,4021872143812453031962),(758,1058448728715944075),(759,1062978719843696715),(770,13429734148749316948012),(771,307042076882487431396084695084),(772,13429788193594314154028),(775,1085496717980573866),(780,1135039063399416012),(781,9298240007368015610001),(782,1080994218401956012),(783,1135037413930401964),(784,100066162573335),(789,11419275138694105665279225301307527153371190722594),(803,526984384965443654),(805,4317056072838673784854),(806,4243233067748024541226),(825,13724918087124272185396),(826,13724936101522781667380),(827,13724936103172250435636),(828,1139547611231781052),(836,9150688575525389566132),(837,1117027414004367540),(838,130307833077937),(856,3948013092329243402269),(862,1085496717980950733),(871,8043618171432110120982),(872,1103503417425625244),(880,14351864145614343323654),(881,126457730384006),(882,14499438098204019736582),(883,14647012050793696149510),(884,14315123789751604543522),(885,2312442301262406305528384630046738),(886,14942159955973048975366),(887,15089733908562725388294),(888,15089887040847405711394),(889,481935193277063182),(891,113260301500449),(893,117570471157442691138142214),(895,3186967),(897,14499591230488700059682),(898,277331515939561726010775109666),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,990912328437588107),(903,3186983),(906,3186987),(907,2150183021712667094620374800023562),(909,824256598410469415),(910,3186995),(911,14315123807345938333762),(912,1135043460169924701),(913,8965964399368870273158),(914,2515266397298923014271456770277404),(916,80273610948709),(917,2028468768837893184546921813106717),(918,3187015),(919,4612231017211802509404),(920,2990435),(921,14942313105852063088706),(922,15052993570294320398402),(923,3318087),(925,3318091),(927,1103511116020621519),(929,3318099),(934,711649014735487006),(937,1058466873409265803),(938,76473192009122789901680778),(939,126453636219014),(940,1089951383434608754),(941,1080944184179867760),(949,136350046027809),(952,702641815480746012),(956,1116972981198831736),(957,1053922586415644778),(958,3357676760017372659734),(963,109412615340170),(964,130305953980587),(971,132503701938349),(981,12685090848),(982,2312442300960211757623673771851808),(997,623996742093032377856596467912),(998,544961395582771217),(1013,623996742093032377856596476104),(1014,1067478470241165512),(1028,819754099772031030),(1029,927821796849270862),(1031,819735405792378934),(1033,837749804301860922),(1035,102816149790859),(1037,981864992377716826),(1039,1026919683100868776),(1041,32439351377949),(1043,9335137998015013953709),(1045,1058466873409249419),(1047,11878760480),(1049,8633923006042299809964),(1051,1135006073687965820),(1053,986391685037965469),(1054,132506990739537),(1055,66526560649245),(1056,7718191139),(1057,73146911988722182323912850),(1058,8929066404872709161106),(1059,626472622208523650349258932396),(1060,1139543212648243401),(1061,846779546028187787),(1063,1058449279075721355),(1064,1139531116342124698),(1087,539769060099315557196938428422),(1094,98410049232927),(1117,1080962878159519856),(1123,120960977199251),(1139,13429788191944845393964),(1140,132506990485703),(1141,62127709175878),(1142,125359158403281),(1143,13893189713),(1144,13893189833),(1145,15436333089),(1146,1117024659184681049),(1147,409860003831472150),(1148,9150566947543889936406),(1149,113813212446865),(1150,5906235423),(1151,1085487920612253835),(1152,720663361889706131),(1153,153825742750172195953045889649568328777762),(1154,1058466873409683663),(1155,129205167055014),(1156,62126165450784),(1157,1080983767806247005),(1158,1080949679992578107),(1159,8670739917045080899614),(1160,87971601784967),(1161,409860003831472142),(1162,50031738740750),(1163,481917598943272974),(1164,8120827936),(1165,1116994967538450464),(1166,10805518416),(1167,544997682687901728),(1168,1094477525801844870),(1169,66524144877606),(1170,68723436617776),(1171,1089992070801293514),(1172,68723436617760),(1173,68723436617759),(1174,1139543212648366288),(1175,7490080713748104462364),(1176,1139543212648317130),(1177,1139513522008596634),(1178,6752269527285920596103),(1179,563016481592803357),(1180,1134987379708313724),(1181,6862904954082770862138),(1182,1139531116141191322),(1183,16980418780),(1184,1139536064883155144),(1185,136351656386614),(1186,102815075917963),(1187,16980418748),(1188,842261101920067731),(1189,120409073901718),(1190,842260551895662682),(1191,102815008735371),(1192,127005875364010),(1193,126458467868755),(1194,133056343785555),(1195,138548934582331),(1196,68722698223645),(1197,126454306676795),(1198,126456320720957),(1199,1089973374874959933),(1200,1135035759427665981),(1201,9150670557827942449320),(1202,1035930179481075739),(1203,132505715417264),(1204,1080983221473689744),(1205,544997683224838176),(1206,8892371093803075444872),(1207,9298240006266692165771),(1208,131955691233424),(1209,127007553347719),(1210,481918149437284378),(1211,30789479956497),(1212,596758434119240261596547211430),(1213,1053962173465280650),(1214,76171219020309195453202601),(1215,716158662750707862),(1216,8634062630277010899082),(1217,833263249520951440),(1218,119856431841313),(1219,10604380193),(1220,13893156945),(1221,102816753819802),(1222,8633918497494601515146),(1223,1139543761330069661),(1224,1193225992035504769351963476334033625973735442),(1225,2170465435547780508135207559380998),(1226,544998782736703544),(1227,481917598876090382),(1228,1117021357562339383),(1229,828762947891413043),(1230,114363102060679),(1231,563016481593057330),(1232,1053944579131490442),(1233,62568811067091977283616822),(1234,136349642858551),(1235,9150639005139001606187),(1236,132506990485680),(1237,990912328639144095),(1238,1085492868750647503),(1239,563016481593065532),(1240,1117005969499996217),(1241,16242229475),(1242,68727262249019),(1243,129207784136843),(1244,94018646540347),(1245,129207314800838),(1246,8892393606303452627088),(1247,66524144861216),(1248,1139543212648317098),(1249,932356185352691847),(1250,129205167063215),(1251,139104597278781),(1252,139102985822269),(1253,1139544862318485724),(1254,4612231004563861405727),(1255,2040035),(1256,9335079442422691348680),(1257,1117027414004408500),(1258,990912328639144083),(1259,7890020760530149631895278991917071),(1260,139104060407989),(1261,15906234541),(1262,12685009069),(1263,7637771797865874645046),(1264,11745444009),(1265,262466865186225991416331493382),(1266,96218408771723),(1267,1053944579131490459),(1268,517946946456313882),(1269,80273610948654),(1270,486447588594638895),(1271,134706416476306),(1272,132505044328583),(1273,9298001285247925452954),(1274,96218610188433),(1275,139102986403949),(1276,139102985756733),(1277,1085497268072218825),(1278,986391134678106271),(1279,48383813828615),(1280,131955220938833),(1281,25841341964302),(1282,9298276038911934242894),(1283,1058466323049865370),(1284,131953073455153),(1285,131951059410991),(1286,563012083009683516),(1287,91819892490375),(1288,1058448728513773600),(1289,563012083009585200),(1290,1026942225639637192),(1291,1080963428250878096),(1292,74962293209726508034818248),(1293,1026942225639669967),(1294,1094477526070542490),(1295,1139540462861156384),(1296,9335137998015148269772),(1297,62128312811537),(1298,1139539913039519898),(1299,1058448729051619463),(1300,6715263390866586460175),(1301,85214298890262),(1302,119310971953353),(1303,120410617782426),(1304,563016481593032760),(1305,68725584314442),(1306,1139536064882999453),(1307,139104597278893),(1308,8634067138824709456076),(1309,68723235094557),(1310,986391685037965471),(1311,981897978128842833),(1312,8670992143371883397274),(1313,62127709175822),(1314,8929278090550621724846),(1315,76473450479740094089068732),(1316,247615513981974117185715519494),(1317,8892267458776856264729),(1318,70729023338862801624449055),(1319,73148646149313139567640714),(1320,1139540460647653546),(1321,355801964828901393),(1322,265729972281516054),(1323,68725584248858),(1324,62129655382033),(1325,8120926288),(1326,1139539913509396685),(1327,1139539913509298381),(1328,87421443293329),(1329,120407261962397),(1330,1139544312226742453),(1331,102815746965565),(1332,355801964828868625),(1333,62129655578703),(1334,73148646153823889913397452),(1335,7674750846159474008204),(1336,14831779872),(1337,1080965627274166416),(1338,68725382578205),(1339,626470506366937860168507170961),(1340,68725584363552),(1341,63779392675890),(1342,87421510402081),(1343,48383209693215),(1344,10671570977),(1345,66524144877593),(1346,16644776141),(1347,6174736409),(1348,72846340947973834312122568),(1349,62129655373871),(1350,68726725247035),(1351,30238717501466),(1352,3948013091778883608607),(1353,75264524664632914107597007),(1354,62128581705807),(1355,414381198463688735),(1356,43435675607057),(1357,1058466323049701515),(1358,30790016974879),(1359,1139544312226996437),(1360,8707921672962785788108),(1361,534854176828936409132123234440),(1362,1594336947433193514),(1363,68725584298016),(1364,14831714336),(1365,66524480274457),(1366,30239791251481),(1367,9335043359741414146080),(1368,120410483581133),(1369,409857804808216605),(1370,626472622171585122908642083016),(1371,72846488553454369890590864),(1372,9335151511563212128460),(1373,846779546229530781),(1374,123615100178952994078932998),(1375,123615100178953544371650570),(1376,15089999657227509891106),(1377,109412145684615),(1378,123616539322239865447612450),(1379,73449918319471875046326406),(1380,11878727712),(1381,1085497266527469600),(1382,63228026224662),(1383,87971601793047),(1384,981886983818403975),(1385,145657470096019569166547312004427082432546),(1386,120960976576539),(1387,2332724720236450689190755142156294),(1388,7181254691),(1389,1035942277397676171),(1390,70730646945145091490701512),(1391,136905037275306),(1392,4612203982967640916019),(1393,4612231018310374096936),(1394,12683968544),(1395,1139544860908806301),(1396,76171255940846431783051471),(1397,9298240006267967471818),(1398,563012083009732650),(1399,62128581632032),(1400,12684034080),(1401,247615514018881117783767400466),(1402,76473450479739545070755922),(1403,297137347420983308888509530152),(1404,2454458797984579023908704937934914),(1405,76473450479738995181469900),(1406,277330306792363168098911879202),(1407,100616052662407),(1408,270248416590946333),(1409,720663362091008147),(1410,563012083009781840),(1411,193140409413007300944476585990),(1412,626472924366164552817562976456),(1413,120960977551387),(1414,76473745632148873740386504),(1415,76171182131347190535807180),(1416,85215842402335),(1417,68723436552224),(1418,7490215850328657715346),(1419,9335169527061367455956),(1420,481935743771099215),(1421,1062978719844114637),(1422,901257829432717505183217172523),(1423,563013732679901276),(1424,6174736413),(1425,1026942225773822109),(1426,112434676561689027271131220),(1427,522480784196984851),(1428,13282200732404980318280),(1429,87421711761553),(1430,124802287943730),(1431,76473745654662473696542925),(1432,307042983687456028022492430370),(1433,1139547061341741273),(1434,9335169527061367455961),(1435,63779392733275),(1436,68724845707293),(1437,76473450488742895968469198),(1438,1139544862318362829),(1439,508956790973792285),(1440,71032767566441576284938375),(1441,12470512453669106647110),(1442,63226616471571),(1443,1085496717980852429),(1444,1121521666105114777),(1445,9335169527061300076717),(1446,1139547609687875765),(1447,8929070911221921120426),(1448,1139543211641249949),(1449,702640710801121296),(1450,797232803033186448),(1451,129758144053347),(1452,10470228001),(1453,8892123343588780605472),(1454,8892393620597372199057),(1455,130306826453197),(1456,120407261962379),(1457,563012083009781839),(1458,6494033124652764766344),(1459,9335169527061702738093),(1460,1058466323519676623),(1461,1089992070801252557),(1462,8670987639222433071242),(1463,2271877479334687806636249575604240),(1464,63228026224710),(1465,123615100178953544371773454),(1466,69521204522110359302250644),(1467,111606604980306),(1468,8412701696994047139994),(1469,1085497266461343889),(1470,1468221862537969736),(1471,121510666248348),(1472,15089945614031377539106),(1473,30238717501454),(1474,936862529195171882),(1475,2434178864865653283477311055216692),(1476,76171477202680176610246688),(1477,20771621605574722358532351492748804162),(1478,16175112400),(1479,623997044324487280414646984908),(1480,932353985255563403),(1481,1094477525197996179),(1482,9335147000265996673211),(1483,127007486197895),(1484,14026473504),(1485,990912328840241299),(1486,13960339527),(1487,113812741750816),(1488,62128313147424),(1489,9335169527061703000269),(1490,100616052662425),(1491,111611974123661),(1492,12175256457150223441930),(1493,1135007172125237302),(1494,6973711533054328791094),(1495,6936818045462168944774),(1496,94018647244934),(1497,2535600816102142132265419658395682),(1498,36558171682014199202284711022618157201),(1499,55012065360180836074700816),(1500,716155363745538102),(1501,123615100291544634567647238),(1502,68727597342752),(1503,68725651185696),(1504,14315123789751940145186),(1505,122407096840658888262115334),(1506,55616380669045303061651592),(1507,14905419600110645796898),(1508,851283146058317978),(1509,102816485294234),(1510,1094478076094660755),(1511,1139547610761617589),(1512,100065759117345),(1513,1049465718582927530),(1514,1058449279075868826),(1515,73148683042801838890270855),(1516,1085495617328111782),(1517,87421510426771),(1518,120407194804371),(1519,1085495618804785327),(1520,1035927981598785670),(1521,139102986346675),(1522,109413152407687),(1523,124807925784691),(1524,120960977551507),(1525,120411087610010),(1526,542281213413427157804422217866),(1527,1116992773347541015),(1528,6899902026121131114550),(1529,8670987648019868237962),(1530,76472675500278829288685715),(1531,15502876726),(1532,32988503212049),(1533,1049465169229701254),(1534,1040428282691272873),(1535,103366643761299),(1536,1139543210836074669),(1537,544755278406032920444406988938),(1538,8892357563211104788625),(1539,8523422703179605336209),(1540,86871888756769),(1541,9335079442422691332250),(1542,1085481323207401670),(1543,1103514961828012178),(1544,12212194965348715659298),(1545,8412557572458780418214),(1546,11745443879),(1547,130299309146154),(1548,98416425255046),(1549,563013732276863021),(1550,247607956904198815313656274958),(1551,8929066404873044705419),(1552,8633913996643820191879),(1553,96217066455174),(1554,119856968712225),(1555,32438814482449),(1556,626471413208817966489548325008),(1557,522480784800964663),(1558,517946396499173414),(1559,508936997617008665),(1560,29922832695026112912244742),(1561,111607611670570),(1562,8855139785649448001595),(1563,562982392168710161),(1564,120410684514451),(1565,1139531115805270173),(1566,100065759912075),(1567,133055739748498),(1568,76473524235186243397812378),(1569,1135039612953682121),(1570,1058470171944280203),(1571,1085493967926673542),(1572,8043496572600890507354),(1573,1053963823470960778),(1574,128108541304966),(1575,111606604980250),(1576,126458401448070),(1577,87971601817739),(1578,896316393150300294),(1579,1121528814205796553),(1580,129207784546474),(1581,927828394320977935),(1582,355810211233259542),(1583,62128313196576),(1584,6899906530270782922905),(1585,48384014999583),(1586,7600896314770914394139),(1587,8855274911783164182555),(1588,68723436568618),(1589,1089970077414260850),(1590,837768498281513018),(1591,986376289995923603),(1592,6899875013319594303622),(1593,8412526042313250930856),(1594,63228093358106),(1596,846779545692659851),(1597,7674638256168789745799),(1598,810742502202261534),(1599,76473487157030168680571050),(1600,9335169527061367193780),(1601,9298244509318241452204),(1602,102815008759955),(1603,132502896615590),(1604,986399381686542483),(1605,102816753819818),(1606,121510666330258),(1607,837765749569536138),(1608,9335169526511208620205),(1609,1139539913509036205),(1610,102816082665626),(1611,138553096110173),(1612,1116978479696125980),(1613,76170370253894175802261518),(1614,981886983817895994),(1615,1139543212648366256),(1616,27381350499),(1617,1085489020795486384),(1618,481935193277063238),(1619,1053944578930204827),(1620,4746529559774594979481672800354320),(1621,986391685037899935),(1622,73146948904731627220058258),(1623,806231754809622662),(1624,9335151511563211866284),(1625,1139513522210095274),(1626,71032730812578761746538634),(1627,91819959640199),(1628,1058470170803527855),(1629,1058448728514551943),(1630,8855491084563197567006),(1631,1139542662825058485),(1632,127005405601927),(1633,96768768680071),(1634,96768768532615),(1635,16711401502),(1636,1085496717980590253),(1637,5368971289),(1638,32989040082969),(1639,1139544862318485692),(1640,136899801301022),(1641,517946396431818774),(1642,8634058098081557733406),(1643,481935743771074586),(1644,1085492868750647441),(1645,990912328639144093),(1646,1139544860908757149),(1647,486447590205251631),(1648,1135026963468754974),(1650,15053101674829869383732),(1651,129207314809039),(1652,9335151509361906786461),(1653,3691380761),(1654,63228093358154),(1655,1116992773347287094),(1656,1117024664621293736),(1657,7305734908138730094727),(1658,16644243545),(1659,711652312129151006),(1661,113259898937422),(1662,128653061865561),(1663,133051108442201),(1664,100615917871134),(1665,127004197142558),(1666,15637799081),(1667,1053962173465305226),(1668,9298280541963685331113),(1669,6936818041062713122950),(1670,36271648783040158756298792),(1671,9335043396576731594800),(1672,1080977172481056822),(1673,918845935957803149),(1674,65288783476248604570755208),(1675,7600878300365559554063),(1676,123616354679158742280585245),(1677,9335156008563756302517),(1678,3959816221),(1679,75263159357832243644145800),(1680,716156463526002742),(1681,614088687900872197106937569428),(1682,1121528814205788361),(1683,87421443252359),(1684,14564319433),(1685,8389328925),(1686,8120664089),(1687,1080994218401956011),(1688,1582191371073917348503010435743750),(1689,128657693171867),(1690,120410617364573),(1691,1058471271456170138),(1692,9298086833846011641903),(1693,927827294809628700),(1694,130305752514731),(1695,623996742093032377854448730280),(1696,1049465170437791912),(1697,11812593703),(1698,16175112368),(1699,9298194907592080949304),(1700,614091105974070521880817033383),(1701,579412764798945852448534831245),(1702,626468388938756412872705859722),(1703,8634112174271025463430),(1704,8634112168221497196715),(1705,936862528054116378),(1706,824246153520562329),(1707,824254949747777674),(1709,9298240006267967209642),(1710,1026919682832433320),(1711,6789226075725204021383),(1712,1116991675178483832),(1713,129208052998283),(1714,481939042305957930),(1715,8892389113699277291697),(1716,130302598029450),(1717,103366643605651),(1718,626468390119366052937771147402),(1719,124806650757288),(1720,8412557571359201657000),(1721,1026919682631073959),(1722,9298249016208954138736),(1723,8929206002164486258781),(1724,9150404784419448447030),(1725,65893947393870761792094364),(1726,5903665253400881897533),(1727,123615100178952994481725446),(1728,990912328102273181),(1729,72542264354729364227014685),(1730,132502896590993),(1731,68916852234211894783967389),(1732,66496823744058005826723980),(1733,34155844162791870029905949),(1734,53199193135121246081597470),(1735,544998782937538582),(1736,32438814613536),(1737,626472622208523650349258932401),(1738,9298240006267967250602),(1739,120406858768467),(1740,517946396499173398),(1741,1139513522210095258),(1742,986391133402144811),(1743,1139514620849135674),(1744,1053941280395296874),(1745,846779546028318867),(1746,1026919682631098536),(1747,927840490828922958),(1748,981870484633411611),(1749,8043483010116975058958),(1750,8929151952371149299727),(1751,8633913996085943459883),(1752,8043483057952845250653),(1753,8633913992795529773191),(1754,711654509138894875),(1755,97314899681312),(1756,100065758928919),(1757,126455918198952),(1758,111607678853162),(1759,130305751867434),(1760,1085495067438088337),(1761,355825057190502431),(1762,30790016876575),(1763,136123914136696357036982884273683326713862),(1764,62126433886240),(1765,32989040074777),(1766,265742617134940179),(1767,25840603807761),(1768,131953543487662),(1769,9298212913740494864432),(1770,72543223806133317556904076),(1771,126454441639969),(1772,1090001416717295821),(1773,6936696433977169379421),(1774,211686776753045521),(1775,563013729122656301),(1776,14942425704639981224002),(1777,102815075917981),(1778,94015492808778),(1779,90068884532268669761585190),(1780,15053106169082238533698),(1781,990912328505090187),(1782,66525755678752),(1783,544999332492484681),(1784,2028374673607216617579044183277602),(1785,846779546430816403),(1786,1324083581899038743),(1787,102815008792721),(1788,720663362091032723),(1789,1058466873409659027),(1790,2535600816102142060197929076195362),(1791,100617126535303),(1792,7674638254519522304136),(1793,120410483581067),(1794,604188190085763268651303256211),(1795,117570471193471488694116358),(1796,4026990623),(1797,1085496717511073962),(1798,96768767647783),(1799,136349643046944),(1800,136349643145248),(1801,117570471175457090184601610),(1802,9335137998015349260457),(1803,139100838273117),(1804,55011954670742183938793606),(1805,2292159898610926742703633380810786),(1806,76473450448211049077776560),(1807,50033282474013),(1808,112434676557185976996626482),(1809,10884029392041627942946),(1810,97310470307865),(1811,1139543212648267893),(1812,11812593707),(1813,50033148035101),(1814,563012079788089376),(1815,824252750724522122),(1816,544965794837422121),(1817,16624574905800796888358939),(1818,16616688732437931716369072554770653190),(1819,66526628143177),(1820,481918149437308975),(1821,563013732679901244),(1822,20605468108576883489900163417705349154),(1823,8194393096125310387352883786219554),(1824,122406174417886809864421391),(1825,265738769448411174),(1826,517963986671624203),(1827,1139544311153205436),(1828,1139543212648169648),(1829,71032804635591001771688075),(1830,129206173704365),(1831,139104060121269),(1832,100617126535337),(1833,8892312527214696603738),(1834,1085497268072161425),(1835,139104597016669),(1836,112434676561689027270869044),(1837,1085494517279621265),(1838,1080947483117223969),(1839,2028404384168196360188290884845583),(1840,65288746582760457151651976),(1841,9298240006262598221958),(1842,1116992773615460380),(1843,9298140897929844932640),(1844,544965794635972625),(1845,262473514573408822846990909467),(1846,9298276019117369720864),(1847,1085494517682217105),(1848,548886),(1849,11812519982),(1850,66523205206033),(1851,68727262109756),(1852,6789090952341407989849),(1853,1135020366264647741),(1854,117269494108169190139822114),(1855,1121528813870096557),(1856,136349106249744),(1857,126453501534287),(1858,136355548889177),(1859,1117024655157493777),(1860,1002758937318736161087940681743),(1861,8120926240),(1862,819742553691848843),(1863,9298140900131283918875),(1864,1121528812259319953),(1865,102816082665617),(1866,63228026077206),(1867,87421711753363),(1868,43433863667737),(1869,100617059377297),(1870,62871669612204502599942280),(1871,414381197456834591),(1872,564566551271195428713596698780),(1873,50029926801433),(1874,2028471244113508813980457727442973),(1875,1116992772810154000),(1876,9150404794860983148576),(1877,66524480462880),(1878,1085481872895901865),(1879,1062978719373934731),(1880,1135026962529230864),(1881,995410430440046736),(1882,1135039057962598461),(1883,581900130816564151434351984796),(1884,15052993575241854238749),(1885,9150404802557564420126),(1886,1135026963334766624),(1887,16617053857906804222867422643681869834),(1888,4612095878432226017311),(1889,2250768515762013560846),(1890,8121000024),(1891,563012083009536042),(1892,981884780364947479),(1893,1067482316853862573),(1894,1468222412025290758),(1895,50032946708506),(1896,16616688715104353277841031299877453839),(1897,9298239962825848381472),(1898,309515236398254127625273671714),(1899,1103507265045233832),(1900,6863008500583537827867),(1901,55617266144289887205113992),(1902,1139543212647948381),(1903,17594266632211),(1904,544997681010171936),(1906,7674566196924947456136),(1907,10470162465),(1908,63228025741338),(1909,6678437511146383753354),(1910,614066924616559864928273309728),(1911,8121024567),(1912,68727195000906),(1913,123616354679162591376637986),(1914,6973711525362110013470),(1915,9150404814659709632569),(1916,123616354661145993307029538),(1917,87421711687819),(1918,16241279009),(1919,75263491412736369298186390),(1920,1139540462795194525),(1921,9150512885655724064800),(1922,517967839324758071),(1923,539769061058762446553242501160),(1924,9150427321111833264248),(1925,9298244509318241558704),(1926,122407096840672632358789126),(1927,481935193410887691),(1928,1026919682966642856),(1929,1049464069583937707),(1930,265729972281516046),(1931,8121122872),(1932,9150639005135377129515),(1933,539804123671036343260264259606),(1934,8855491099955487432747),(1935,517963989624741919),(1936,32437673631766),(1937,130299711848496),(1938,131951596797985),(1939,10604445729),(1940,1089987120515678387),(1941,1116994972370542650),(1942,1116976280135999504),(1943,1135043455740772441),(1944,1135020366264770638),(1945,65892213210749708293578784),(1946,1135039057962598493),(1947,1089984369185931345),(1948,138548666663001),(1949,15436283993),(1950,1080949682677350433),(1951,71032730817082911062605962),(1952,9298086840442343325728),(1953,68727597170717),(1954,8855279415932480438384),(1955,8486344547104015343750),(1956,1103514962096447634),(1957,9298244509318174343337),(1958,8043618171433854951451),(1959,68727060914193),(1960,4612231017211802509341),(1961,8670987639219748421766),(1962,9187325328253854843050),(1963,9298086840444423700512),(1964,131951596798041),(1965,131954684067921),(1966,102264782659642),(1967,85772108242972),(1968,9150512881256066572303),(1969,1058472920723611783),(1970,981870490338172944),(1971,1067478468093370536),(1972,6899798441129537486876),(1973,626472622208528145703354466485),(1974,76170960693846110863327258),(1975,1053939631262097546),(1976,4746623636263637249966093648650267),(1977,1035947768780881942),(1978,76171182140359338062487722),(1979,1035947771532107803),(1980,842273747645841542),(1981,70730204155700334916419614),(1982,414381199000559647),(1983,9298140877040802046033),(1984,128652524994593),(1985,1116991675178483801),(1986,136351924822074),(1987,1117012562409136157),(1988,8486213928413384933398),(1989,119857371365409),(1990,10671570967),(1991,128653464518689),(1992,96218676428832),(1993,1135033558055477280),(1994,62125561430054),(1995,1089997559768481814),(1996,126454038732857),(1997,102264782405665),(1998,6752224489640446550161),(1999,100615985504289),(2000,114363102224523),(2001,842260551761551505),(2002,15436218401),(2003,626472622171585122908306514120),(2004,1085468127255675049),(2005,76473450479738993235148974),(2006,626468388938715869480406302854),(2007,9335137990317962666160),(2008,414381198463688733),(2009,128653061865505),(2010,50582836740113),(2011,1080983771161509969),(2012,16175112241),(2013,132502896558225),(2014,1139543212648112304),(2015,1080977170870444062),(2016,117270269065076169429549090),(2017,62126433959983),(2018,131951865233441),(2019,1116992773346951200),(2020,1080947478889095201),(2021,1116992773347049504),(2022,73450656103665879947215002),(2023,8892168412026620747834),(2024,73450877460084016599351430),(2025,62128581246993),(2026,132502896582791),(2027,1022419930287661190),(2028,842269349062525062),(2029,96218676396064),(2030,100066161770529),(2031,76473708761182573486997692),(2032,11812552750),(2033,562999986166915101),(2034,8486322025807343845510),(2035,1089990964980629597),(2036,62127574745120),(2037,50033081294880),(2038,72543260713132264395104410),(2039,626466576029664847147148935308),(2040,127005338452103),(2041,16617236416925606785221221818539524102),(2042,2028382101852062818125846870835234),(2043,716158662750683281),(2044,7383066989629539751894003113877536),(2045,599211341913680401271933157490),(2046,2028404386284037909953523109478414),(2047,8928940288138948984946),(2048,481917599077490714),(2049,9187568552322291597426),(2050,563012078982660125),(2051,8928949298636335759388),(2052,70730241049204429214081162),(2053,8412557569709665632395),(2054,63228026109978),(2055,1139544860908789941),(2056,10604183582),(2057,132503030800430),(2058,71636529590043332133920904),(2059,8634058125577939419307),(2061,9187505471138766872729),(2062,8929070911222122463402),(2063,9335174029561348718773),(2064,8855274888140710928435),(2065,127005405601961),(2066,75264635327079107953885337),(2067,9187577554574280925337),(2068,11409866798),(2069,59927343505434),(2070,1035927981263085614),(2071,9150287688078612226075),(2072,9335174030109359808685),(2073,1121528812326690992),(2074,9335151504965135564988),(2075,5132066196709629925988871207002265),(2076,486447589735653418),(2077,68915745429563624255717533),(2078,481935193411280922),(2079,517972787127246874),(2080,70730204155713530599227418),(2081,73148646144809540207755290),(2082,10805018672),(2083,100065222246433),(2084,1837523629521862722),(2085,114909770375197),(2086,12214796342),(2088,8670811983991410974858),(2089,1053969871657287846),(2092,69823804952427337207898278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fb263bc09105b9 0x17a431b89db13c2 0x12041568be10b56 0x277c1298c550552) (w 0x2d463b819c99c7 0x276c31b880f19c6 0x120c24085e9087a 0xab44f08c550b56)) (q (w 0x94c4ef82a917c2 0x534715885898ef 0x6740d081690f9e 0x31dc12f880f016a) (w 0x338e24289df04a6 0x66c5dc81a10b01 0x203c2428ce3033e 0x277c1298c7704be))) (q (q (w 0x34c5dc84fa99c7 0x3ec25dcc3eb101e 0x33e642c87cf0a9a 0x33e409c8bb9033d) (w 0x97c40789a310a6 0x1084673848113be 0x94c63b8ce308fe 0x1ebc6c7904c84a7)) (q (w 0x15f42478bb69347 0x38aa4efc1a10b02 0x71c3e7878b091e 0x277c28487af0386) (w 0x277e0d0825310ae 0x6842c08bf710bd 0x2ede1298857091e 0x293a5dcc8230f9d)))) (q (q (q (w 0x252c60f90512012 0x11545dc4bf782a6 0x31de348885e9773 0x7145fb88531772) (w 0x21645db878b038e 0x191412981a113be 0x2ede62f886293bf 0x6cc6628509059e)) (q (w 0x34843e7880f0f5e 0x2d840ce8a63016a 0x6ce12988570336 0x2ee63c5848f0b01) (w 0x94c42b89df0366 0x6dc53187ce84a7 0x24445b0880e836f 0x94c28487af18de))) (q (q (w 0x277c0d9878b036e 0x6de77487ce8367 0x24440cd811902d2 0x94e4ef81b310b2) (w 0x94c4d180d30339 0x6ce4ef81b310b2 0x217a129c3951a59 0x6ce0d988650d2a)) (q (w 0x23601d808d1fdd 0x14f24d1c6690d89 0x22ea29dc53b162a 0xe324efc3ad0762) (w 0x1a644654b15867e 0x338e65f884697ef 0x154e46c85530fbd 0x2dc427d8ec90fed))))) (q (q (q (q (w 0x34861a5887a99f3 0x35660f581e905ad 0x21da771c1a30fc9 0x210a7d8c8a9025e) (w 0x263a421c5ed04c2 0x163c29e45238a46 0x1a3c32d8659070e 0x196616481888b1f)) (q (w 0x258a7f6c0490dc1 0xde24b1c1ef0c2e 0xfdc2d84fef85d2 0x40661668bfc87ef) (w 0xd243d086930f15 0x2884115504d86b2 0x2a4e3068a92a09f 0x2a3436384db0ce5))) (q (q (w 0x91414d5051872e 0x1eb282ac87911aa 0x747038bc10722 0xa840c782b10566) (w 0x1eb612289170322 0xd1c1c98e35031d 0xf341e580e1068a 0xe443744e358322)) (q (w 0x415e0c58e1306ea 0x63419b8e071cf9 0x17c273ec5bb20ae 0x39f282bc43d04be) (w 0xe4c1a3807300f2 0x38d61e583cd1c6a 0x26b44a0873f1395 0x10e4725505b8942)))) (q (q (q (w 0x417601b81129c97 0x24b2043c1c9010d 0x44a82fce490466 0xd8c26480b90166) (w 0xf841ef803d1692 0x418621c88f08167 0x241a831c3b31e01 0x419612e82a90452)) (q (w 0x2852833c4ff0d71 0x285608681110836 0x2aea834c2af1c29 0x98463c4abb8766) (w 0x23e048808e98f3 0x2f3c34186112049 0x2dec550461186c2 0x2a863058e49094e))) (q (q (w 0x207a651c8ed1945 0x3ea415390258592 0x14243bf506b85ea 0x15f46cb84f8a0db) (w 0x41be15b8a129b2f 0x344a838c6ef2091 0x9fc1324d1388be 0x28241e55073812e)) (q (w 0x3ad41e550759cba 0x41de03e87fc9d6b 0x24e0d08093130d 0x17a283cc3a70f01) (w 0x634400507b84ba 0x101c1eb507d9212 0x66c05a819ca0ff 0x420e015897aa103)))))) (q (q (q (q (q (w 0x355c6b1825f12a1 0x421e34987caa10b 0xb72844c0050179 0x254405e508b8c6e) (w 0x1a4c064405580aa 0x31ce7288c72817b 0x394624184590901 0x3cb210bc2170901)) (q (w 0x15945b54f2d80d6 0x423e1bf82a8a11b 0x187463fc1f518fd 0x1a0481a50919a5e) (w 0x2c6b6468187c2 0x40d62e286409adb 0x54c849c0f7033d 0x25c01881caa12b))) (q (q (w 0x35ac0cf41cb8132 0x3d9e2ce8f66a12f 0x3da241dc3b31075 0x9643074f69829e) (w 0x42662b28ba28c1f 0x1a027cec1391f39 0x11946ec43e787ce 0x376600590088d03)) (q (w 0x41ea6a6c00b1a99 0x1a4c7aa4ecb9d96 0x328e6a28ca29eab 0x102a50ccb8d1431) (w 0x60c78d440b928e 0x1c5e0eb8716928f 0x2ca57ec59315f9 0x7e430840b383e6)))) (q (q (q (w 0x186684886188c23 0x13c26a2c1a91d45 0xf4c7f94325864a 0x3a8e0a7900a89e3) (w 0x408a5dac1c91769 0x2c4214f1b859a 0x9c61388ff89087 0x152021c69d0085)) (q (w 0xd8481b4055800a 0x275e4eb818e86c3 0xfa27f9c3eb09f9 0xa2c30f4ff987ea) (w 0x402e2c78664a013 0x25fa811c0ef033d 0xeb46b7497f827e 0xd2c3f750378762))) (q (q (w 0x426e1588afca123 0xe7c022801905e5 0x2e0c5478dc5153a 0xabc155509d8792) (w 0x23c43f6847ea13f 0xe6e1cd8c1a8fdb 0x306e3fb899f1009 0x14cc29681191bb5)) (q (w 0x3ce459c8f5e9bb7 0x255432950a18b02 0x3ce42a587b492ab 0x428e2c0857f0a12) (w 0x18ea852cbe3103d 0x1834276863f1e26 0xeec0bd44ed98b2 0x1ec41ac887a8777))))) (q (q (q (q (w 0x1c8e1d987228c1b 0x1fd4447812f10d5 0x3c4e097903c98b3 0x36ae6d58f4d031d) (w 0xbca0d6c1ad1f69 0x6bc40042f38612 0x6840be80ec9e9b 0x429e8488804a07b)) (q (w 0x2372690cd2110a5 0x2bea854c8630696 0x317c46e44ed89da 0xd2c49450ab913a) (w 0x20041618782a15b 0x42c61ac83cca15f 0x2262859c54b113d 0x21f285ac80100fa))) (q (q (w 0x255e4ab87d1074e 0x223a66ec67d19b9 0xb3481250b3a166 0x5541808e04a04b) (w 0x38160e28afe8603 0x30fe29f8c3f0a85 0x1d8285bc449085d 0x17c285ccb7d0e5a)) (q (w 0x160285dc5e71ece 0x52c3c341bd837a 0x34f431e4787920e 0x416269ec9c50552) (w 0x17a282cc5e50546 0x18dc82c82ad0b56 0x12045ef84831a7a 0x11ee23d8d669a7b)))) (q (q (q (w 0x1ff26b3cd7711c5 0x2a226bbc85f01ca 0x15ea544c4e511da 0x1eea7e4c57d1f92) (w 0x13e442f905981b2 0x42fe2468876a17b 0x295281ac2cd2069 0x35dc27c4a5581ca)) (q (w 0x16042448de8a183 0x9ac38b50c38afa 0x1c5e1ba83730096 0x5aa0b3c40502cd) (w 0x1bf437880c504ea 0x1b6a062c3dd0e6a 0x5ae51a83e90c2a 0x9d616382cb18f9))) (q (q (w 0x2fd408788ed0135 0xecc3fd80c71ad6 0xaac10587fc87bb 0x2b8c2ee46fd84ea) (w 0x1bf60f886fc95c7 0xe143a68b411b29 0x213c5ff82cf04ea 0xda4148890f138a)) (q (w 0x284c2bb8a0c909f 0x34c19b83c50782 0x1fbc3a68031021a 0xb7c17a82f7062a) (w 0x1ff25a0c0cb0342 0x1fd42ef8421172e 0x1fdc3a687ff2072 0xe1c11d81490282))))))) (q (q (q (q (q (q (w 0x200465e8b41070a 0x212c42787ff100e 0x3c9c07686fd1dea 0x31ec252815c9683) (w 0xb3c08c814918e2 0xbdc6c68a1482bb 0xe1c4c5817b00c2 0x2d04167815d02ee)) (q (w 0x3c9c3fd81a10196 0x3b477a884b109e 0x1e5c30d415d8dfa 0x31f4128805f051e) (w 0x213c0d0815d04ea 0x57607686fd1dea 0x13fc07990a70d51 0xca408b810d0cce))) (q (q (w 0x407c65f828f900a 0x186e06983368653 0x213e3f790a7021a 0xca416f82f5062a) (w 0x32c42581410e9a 0x213a194cef5203e 0x366c4c582df05ea 0x32c77a901f0652)) (q (w 0x1d3465d810c8653 0xa444878bff1916 0xb3c046832906d2 0x32c77a884b0ff6) (w 0x31c4018828e811b 0x32c18d83211b36 0x7d465889c5203e 0xf74080428f938a)))) (q (q (q (w 0xec0438e6118f6 0x15ac51a8ca319b2 0x31ea18dc0cb0ff6 0x2fd4343874d19b2) (w 0x234147831b15ce 0x3bd442587fb0196 0x1d340188b64811b 0x23413a8c7d1b46)) (q (w 0x3b477a815d1096 0x2360d08f270dfa 0x13f20aed0af0795 0x41625b8b71020a) (w 0x25ea13ac06d16a5 0x26fc46b428f800a 0xc7c087431b90c2 0x2e3416e431f822a))) (q (q (w 0x1f42194c1f303ee 0x36a443681211b6a 0x1bf61ca87d487bb 0x39442b8a530f15) (w 0xad4613484f831a 0x28562868a4a921f 0x27264f489c91855 0x1e4a529c3490f69)) (q (w 0x3b6442c4b418356 0x30ae1668e1496a7 0x282c3ce81ab1839 0x31c641488b9110e) (w 0x328e81c8a7b11a9 0x32fe1e48dc92151 0x363640081a30fc1 0x1dfa6cac2b70c5d))))) (q (q (q (q (w 0x25416c4da3a09a 0x8ec14d4285850a 0x33de67b88049b53 0x1caa190c321201d) (w 0x141475c472b8a9a 0x1e8247ec57f11fa 0x153451f4db58382 0x28fe2be85811a76)) (q (w 0x34ee3f281c50f41 0xd1c5e08e430dd1 0x37c6e64e43868a 0x112422985da9b9b) (w 0x2a4e1f18a929db3 0x3bd61f489ad2065 0x2492723c56b1c8d 0x91471c829b065a))) (q (q (w 0x6e43d2500f872e 0x413648c8804a067 0xab45f0802b051d 0x431684c8a20851f) (w 0x103e5b4840f07d1 0x361448880eb1761 0xb525b4ca610336 0x2bea5d8ce4920be)) (q (w 0x15ea58dc60b1636 0x15fc0c384770802 0x1a4c46750c78912 0x3c8e79185e6a193) (w 0x432e3ce81ab1001 0xaaa866c54b14b5 0x123c0de4d499a92 0x15240c58ebe837b)))) (q (q (q (w 0x13f42ba8505025a 0x12dc5b885330a5a 0x68457f8f269d7f 0x12dc0978532a19f) (w 0x52460483cca1a3 0xabc1a18c131316 0x42c446750d38556 0xd0407989870f76)) (q (w 0x1a6415582af05ea 0xd0286ac2110d26 0x30fc24183810052 0x435e10882ad0d2e) (w 0x43662ef85f511a1 0xd041bd8d931192 0x436e34c86930476 0x233c3dd8dd72161))) (q (q (w 0xb345fb90db01e6 0xab412890d51aba 0x289c34c82ab055e 0x108410886930d2e) (w 0x84484a90d321ae 0x375c34c88b29baf 0x9e4608842c9baf 0x1f72608c595089a)) (q (w 0x17742c88ff50746 0x1240ea821f1822 0x3046186829d0536 0x10b43cc844f0115) (w 0x264c3a282251752 0x19542cb84bb0dde 0x91c1c282df0ca2 0x30440eb823b0bb2)))))) (q (q (q (q (q (w 0xf2c1c783cd061a 0x1ac60e408b87a2 0x113e401879f044b 0xf4404588bd105a) (w 0x2224227408b9812 0x2b6411287fc87a3 0x113c6ee87f2889f 0x3024045815f0f32)) (q (w 0x149408c814902a6 0x9a42ca8ff48117 0xe2411d82650bbe 0xf341e5830d071e) (w 0x261c56c81890656 0x22c61f90930842 0x62434c80130656 0x22e23486971bae))) (q (q (w 0x6340c780711579 0x30243c0878311fa 0x4640a48153090a 0x1e540098c3f08fe) (w 0x1e620afc7850f1e 0x1a64045844f856a 0x892045cdd70312 0x1ffc0d58225856a)) (q (w 0x221445a88250f36 0x375c0c490950116 0x63c035815e8117 0x52460481190312) (w 0x12b20afc439187e 0x3c8c4004745a0c2 0xad44ac880720b6 0x16740af87830f8e)))) (q (q (q (w 0x302434c89b30bce 0x30fc23f8149090a 0x375c0c4808b0872 0x1b62045d0950d2e) (w 0x1fb41bf89410e7e 0x179c2f88ae90b3a 0x418461f89b3094a 0x1a5c21c869919ce)) (q (w 0x160428390c882bf 0x43a39fc699090a 0xc466d80cd09ba 0x68486780ed01e6) (w 0x4254459849f0e7e 0x3b42bf473f8d32 0x22cc39f85451646 0x1a6484a84850946))) (q (q (w 0x1a6484a88f28e7f 0x1e3e7b790728f0b 0xbd47b782cb1b75 0xd0c1c783410712) (w 0xabc02f83cd0796 0x94014809b012a 0x1e5634c84810056 0x6243c78a671b91)) (q (w 0x8ec86c8ca88fdb 0x1fb415682ab0596 0x1a6404182f51196 0xaac1658366910b) (w 0xa4442898d0682 0x1a4c240802b004a 0x421a1b3c7950392 0x30fc210836713e2))))) (q (q (q (q (w 0x1a5c0af86990292 0xd9e3c2808b0e7e 0x1a4c3cac7cb08fd 0x1f72459c69913e2) (w 0x372447ec8d1074e 0xab40c488cb14cf 0xd9c3f588850702 0x10cc4b9815f0f0a)) (q (w 0x1cfc23f802507ea 0x1a4c00280070116 0xa41a1802b0682 0x32046c990148fd7) (w 0xdf631187ed06fa 0x2e3450c8c052029 0xa441be88ca8fdb 0xaac1bd8d9286fb))) (q (q (w 0x1fb41be8189055a 0x1fac2918e9d0342 0xa4349834105ea 0x1a5c1fa802b004a) (w 0x11fc219897302be 0x1c045873f0686 0x24fc852437d800a 0x10841be84808fd7)) (q (w 0x1c045873f08fe 0x37fc0c4437d800a 0xf341578ed3110b 0xdf43c283671166) (w 0x1c002815f0e7e 0x63c1cf8e5e86cf 0x20a440087e101ba 0x242483e88871172)))) (q (q (q (w 0xab41c481890232 0xe3c0e5806704fe 0x3b41e683c9055e 0x1439f837d212a) (w 0x1e1634b8367211a 0x1e140448d2f20c5 0xd9c846800702be 0x2b240e5415f8d2e)) (q (w 0x28642918d6901da 0x42540af89f10d26 0x1434c873f06fa 0x83410b415f86ce) (w 0x1a6439f815f0422 0x22e00380050116 0x2adc00485e31915 0x128460684450c1e))) (q (q (w 0x350400283df07ea 0x166c34b89b30116 0x17320afc699046a 0x1a6411a815f0d26) (w 0xfd420b848082bf 0x8920e5c6930b96 0x1e6444188211162 0x228459b88bc86cf)) (q (w 0x1ff21bec5970b22 0x172e4c3836786ce 0x2294467850716e1 0x238441f87e28b9b) (w 0x4f41f585cd1156 0x2bfc849802d0342 0x34140c485cb01ee 0x341c2e8822d046e)))))))) (q (q (q (q (q (q (q (w 0x1434c86930d2e 0x267c3d145cd8116 0x1cfe3cf87930f42 0xd9a3c2cc1b100d) (w 0x173451381890d32 0x8dc016483f930e 0x3dc4f885d1045a 0x1a640e58693107e)) (q (w 0x22bc4ac87d6845b 0x359c298483fa01a 0x1cfc15a883f1156 0xe044e085f10842) (w 0x424c0d08119027a 0x1a644d9808b15fe 0xb7c51381890d2e 0x221c0498366910f))) (q (q (w 0xa42e883410466 0x8b41fa802b004a 0x2d1c307818900ca 0x72c34985cd144e) (w 0x1a5c34c89b3000a 0x2bfc4c3409382be 0x2d043fb415f8342 0x1ff40d587988397)) (q (w 0x282c0af83cc845b 0x94453943678686 0x62410882ad0556 0x8b41e6436786ce) (w 0x22b4082835a845b 0x4161868669074a 0x239445786a116e1 0x6ac1e58955020a)))) (q (q (q (w 0x1ff4466832b0e7e 0xdec8498d93045a 0x86c1a082df0702 0xb741f5802903e2) (w 0x1a4c128897b055e 0x8441568a270556 0x1a640458697000a 0x30a423f410586ce)) (q (w 0x37241c786d91a66 0x2bfc849813d0342 0xb764778d94845b 0x1b5c23285f3088a) (w 0x37221adc0050db2 0xd6c1c783b31812 0x684533422d845a 0x172c57f9093027a))) (q (q (w 0x6244aa8667045a 0x22c34c81051196 0x1a5c34c88cd0d2e 0x7f46d48384845b) (w 0xa44bd435b8682 0x420c1a04465800a 0x1411682df08ca 0x432a116c3670116)) (q (w 0x17a457f85f31b2a 0x12141e5823b0342 0x83410b838f0536 0x26cc1a0835b03fa) (w 0x85e50481890d2e 0x28241c7815f0795 0x108408c900c86b7 0x376a232c5f10712))))) (q (q (q (q (w 0x8e22e5c421174e 0x8e685d8483004a 0x12dc23282590b96 0x68477e8c090396) (w 0xbd416c83670126 0x414116835b067e 0x22c34b86991366 0x1cfc03587848397)) (q (w 0xf4411c85e31902 0x8ec14d829d03aa 0x20b41e8423986fa 0x72c11c88a508ca) (w 0x28240c483670126 0xb7c349837d05b2 0x8b41ad833f05ea 0x1a5c34c89b3020a))) (q (q (w 0x119446641cb8116 0x72c8498381114a 0x1a6408289b306b6 0x72e116808b0d2e) (w 0x18bc1c2838f20e9 0x1e4a11cc5f30bc6 0x1ff46e78f2d1f2e 0x8e42f4823b053a)) (q (w 0xa42408483090a 0x85c06980f701e6 0x282411686930396 0x22c1b381050312) (w 0x41634b86991366 0x12140af86931c1d 0x72e07980290902 0x2e6210bc919119d)))) (q (q (q (w 0x4f4849422d82be 0x8942a688050fca 0x222c3d088ad1062 0x1214116857f0a0e) (w 0x22c34b815f06fa 0x1e14401422d8d26 0xe2408c873f1bba 0x57c34b83cb071e)) (q (w 0x178c1a082df110e 0x1114349822920be 0xa1c22e898305aa 0x11fc320863b055e) (w 0x140c481cb045a 0x24e08280930116 0xd0417a8f830b01 0x12140e5c3cd0686))) (q (q (w 0x27c434c8795045b 0xb3415782ad04a2 0x25ec01482110556 0x289c0af808b000a) (w 0x8b211cc1050126 0x3e9c80b422d855e 0x1a6411c822d0652 0xb34156825113e2)) (q (w 0x25ec01482110556 0x289c0af808b000a 0x24e34981050126 0x383a082ca090799) (w 0x1f92116c485219e 0x35142a688051c0a 0x1eec1ac896a8473 0x433c67a88cf1196)))))) (q (q (q (q (q (w 0x1f0c0d38804850f 0xacc3368f06834f 0x136c203845104e6 0xf241e686a90d56) (w 0xb66455857d0b02 0x1eec8678cf51495 0x22b411c857c8653 0x1eec8678cf50652)) (q (w 0x22c049822d050e 0x2dc42808ebe845b 0x23844568831100a 0x111211cc8c11116) (w 0x1f8c7d383b31fbe 0x3a2c53c854d11c6 0x141c5b888bf1dfa 0x12041f584210472))) (q (q (w 0x129423f89f1094a 0x1404580931a4e 0x1fb47298e00850f 0xb641a1834105ea) (w 0x3cc1438f8b0a0e 0x8e401589f10062 0x12041f5847f0842 0x22c0498d27094a)) (q (w 0x8e611686970312 0xb454284e91ff1 0x7cc114893506be 0x3cc04d828505ae) (w 0x320447e42298062 0x349c6bd878f0bc6 0xf2c1c78dd10392 0x1a5c00282af08fe)))) (q (q (q (w 0x8e411481a10116 0xa1611680930062 0xe22143cd1308fd 0x25c143828904fe) (w 0x8a40e4815b050a 0xc411c8d270116 0x85a0adc22d0126 0x349c0ad848511e6)) (q (w 0x56e34c8093045a 0x405c1a083e51ae1 0x72c1e684850686 0xabc74982ad219e) (w 0x25ec0148e9b0556 0x844483808b000a 0xd020e5c09302b6 0x8a67888d7106ba))) (q (q (w 0x22fc4518f8316e1 0xb41f5822903f2 0x72c07980310d2e 0xab474d82ab1d26) (w 0x24c045815b0422 0x3b0445240938d26 0x30dc3bf415b8ffa 0x72e7ae85091e72)) (q (w 0x23a116c35d1db5 0x127c066810f09ca 0x2d9402f8283012a 0x43e34b8304811f) (w 0xb406683f50a39 0x24106893506be 0x3b405d822d011e 0x6840af803115fe))))) (q (q (q (q (w 0xd02047c0f30d26 0x14610410f821e 0xfd401b841e82bf 0x23e04790ce806f) (w 0xa9a106c0051e8d 0x8b610882510592 0x2a3211cc3eb14fd 0x9fe589857f0c4e)) (q (w 0x247a142c1f1142d 0x1a8473b4287856e 0x174a144c3c90afa 0x18aa11bc41d046e) (w 0xb5e1a983570d46 0xb662bd86251345 0x1f643128ac10d8d 0x105217ac2270f92))) (q (q (w 0xc16363862f061a 0x18045d983091c7d 0x378417a83050bea 0x1a9411385b51bd2) (w 0x19a43e987c90fb2 0x144c16b42f58aaa 0x1f4c3e487d905ea 0x1f9217ac5550cd2)) (q (w 0x1f9417a85071462 0x2ecc1858e3e85eb 0x180433486a70b6e 0x268c2ff873305ae) (w 0x1f4c3e487d9135e 0x143c2898669163e 0x1a92182c2f50fca 0x19a417a830505b2)))) (q (q (q (w 0x3dd42f442d98fca 0xc167658d5a85eb 0xca64038b051001 0x1de219fc13b032d) (w 0x2f221adc13b0272 0xd766858ea304b6 0xcfa1afc2c30f35 0x3594412433f838a)) (q (w 0x41421b3c1d703b6 0x31a45c086490eee 0x38ec2fa83990bba 0x61419b43d1872e) (w 0xd14170892906ea 0x2e1c3164185872e 0x177463483d10c92 0xe5c71d84db0732))) (q (q (w 0xf962fa8a8d08a2 0x11441f2840715a5 0x2494509862d068e 0x2a341cb8e3b09b6) (w 0x38a40c443e58bea 0xabc15b83d1082b 0x2304445883107ca 0x29f21e8c87b11ae)) (q (w 0xdd440280d30232 0xb840c28929066e 0x21ec1cb83d1068a 0xabc822819a830b) (w 0x21ec1b781191c52 0x16021b7c9a7100a 0x1d621e8c6271bfa 0x36b414e43e5829e))))))) (q (q (q (q (q (q (w 0x23843498864883b 0xc1612e830488cb 0xf2a274c25d1fe1 0x53c1d388030346) (w 0x13a47eb81e30fc6 0xe245ff89b311c6 0x33fc2be41a384ba 0x349c1f2819a8af7)) (q (w 0x392c79f43e59292 0x31bc5b087588b97 0x23822ffc9110b9b 0x242442646018a0e) (w 0x2bf2312c359037e 0xc4c139862b880e 0xf241e686a90d56 0xd640df882d0b02))) (q (q (w 0x18963e086250a2e 0x1b6a324c5691b01 0x233239fc3b10c2e 0x1e5647087858d22) (w 0x1a4c47046258c4a 0xacc1aa83cc8fa7 0x1f660df87cc86ab 0x5f20ddc1bb12ed)) (q (w 0x5f60e481491a96 0x13fc04a8175022d 0x2c8c2be849f0076 0x34dc0be85450ac6) (w 0x1b8204ac1490392 0xd1c37489d70236 0x145404580bc82eb 0x2382045cce71ada)))) (q (q (q (w 0x121424f828707ce 0x5d4432808b02fb 0x1f8c1d183a711c6 0x188c31288bf012a) (w 0x3724186838f0686 0x226c03b80711212 0xadc4448c1d00fa 0x213445e882d1dfa)) (q (w 0xe3c45f817c8117 0x5d64268efd1b92 0x381c0c686fb2001 0x235482a821f0dd2) (w 0xe5c471817519ce 0xc3404588790726 0x1dc03889091b92 0x222460e807d1136))) (q (q (w 0x22f44168efd056e 0xcc4178408b909a 0x235482a8a91043e 0x21e447b884d117a) (w 0x12546ca41759dfa 0x1b843b6871f11ce 0x14cc2a380a51c82 0x175423f8421152e)) (q (w 0xe4c47b812f02ea 0x37241868fe910f2 0x226c03b80711212 0xadc4448c1d00fa) (w 0x213445e882d1dfa 0x79c10f8de682eb 0x294299417d8e32 0x2f0c37682f1831a))))) (q (q (q (q (w 0x175423f842102fa 0x3bf40948ede82fb 0x175c31645639156 0x89c2a681210536) (w 0x23540f383a9043e 0x24246e4830d02fa 0x1f444d807700e2 0x3bf415b8889183a)) (q (w 0x1c9c42688bd105a 0x35620bac17506d2 0x45c04d8037018e 0xfa42be803b09fe) (w 0x18402e84cd0a8e 0x12542d98dd50e6a 0x1f8c6ca862d0392 0x222413483a304f2))) (q (q (w 0x188c31288bf117a 0xd0c15b8fe91b92 0xde77e884d1212 0xdc0ba904914f1) (w 0x1c437788ab1fd2 0x22c2b18e4100ee 0x222460e807d1136 0x213445e8efd056e)) (q (w 0x102438f4037905a 0x127c3188581099a 0x158c3708037090a 0x1c403b889b0116) (w 0xadc7f48c1d00fa 0x22fc45e8889105a 0xbc201bcefd109a 0x3d544af40618252)))) (q (q (q (w 0x141c06680cf11c2 0x27c43c783e916ea 0x10cc28a87590062 0x18445588ff19ce) (w 0x108424088bf013e 0xdc46d84a508fe 0xe3c1e683430c4a 0x22e27f8efd0796)) (q (w 0x339c43c89ed11a9 0x115c3f188ab012a 0x222438f8eb90a92 0x189442688bf117a) (w 0xf2c1c783cd0686 0x1b8437785051dfa 0x15fc2c084d50116 0x236c252847f0842))) (q (q (w 0x307403b8071006e 0x22f44168efd1112 0x1b144714095909a 0x3a2c47086730462) (w 0x15cc24d83db08a6 0x236c77e84ff080a 0x2c943e940cf88d2 0x29fc5a188650a96)) (q (w 0xf642038efd0afa 0x33c2be84510936 0xc3ba87470e96 0x20c0c18e410dc2) (w 0x129424083eb08d2 0xf2c186803711b6 0x307403b8071079a 0x22f44168efd1112)))))) (q (q (q (q (q (w 0x13ea04ac095109a 0xfac04a808b01ba 0xdc46d84a50902 0x1f8c66d88788117) (w 0xc0388b730f5a 0x339c3a5874f11aa 0x222441688ab097e 0x12bc77e884d117a)) (q (w 0xa5460b88d48007 0x238c0c78e490c7e 0x1344001854b0a4e 0x13ec27b80dd01c6) (w 0x11fc210884d14fe 0x1514157848107d6 0x236c2528efd0afa 0x2382001c08b006e))) (q (q (w 0xc25285072006 0xdc46d808b055e 0x724085809a8007 0x13341f4408b8c4a) (w 0x4345e3803b0e66 0xe3c704834306a6 0x2d24470808b02f6 0x317406988bf176a)) (q (w 0x20b44448c1d055e 0x1f40c78119117a 0x121431281c9109a 0x226c2c08489090e) (w 0x3bf42be85450006 0x4443d5817a8117 0x33e0e48c7a812b 0x33c3ac805d0131)))) (q (q (q (w 0x22c04a80c700bb 0x16042be84850a8a 0x30741578c5d01a6 0x46445e882d1112) (w 0xc44d807d031e 0x18940e48efd109a 0x33466c805c8117 0x1760e488bf018e)) (q (w 0x2b042b784cd0e69 0x431c471838f090e 0x2c8c51a83c90afe 0x44404a83430a8a) (w 0x22c27f805d010e 0x236c31288bf0392 0xabc62e80d3006e 0x20b44448c1d0566))) (q (q (w 0x1f40c78119117a 0x3bf442680031136 0x30c1cf805a80bb 0x1cd475c8bc70dea) (w 0x121c6bf86ed0dc2 0x370c23a83ff003e 0x47405082b100fa 0x1b2426b80c480b7)) (q (w 0x2912043cbbf074e 0x21c47189411f7a 0x15f42bf90c7090e 0x14fc2a1854509be) (w 0x22ac43c805b0842 0x1743f181211e2a 0xabc15981190142 0x1f462e8c1d031e))))) (q (q (q (q (w 0x222441680031136 0x40c42688bf117a 0x236c04186251dfa 0x20b41124003806e) (w 0x1e7c77e88bd1112 0x1b6a001c84d0006 0x182c7248bb10506 0x2ec46008b66806f)) (q (w 0x1762108a5680b7 0x1b6a043cefd0795 0x121477e860b1552 0x15144fb8d948117) (w 0x213404588db0afe 0x240a045c4851dfa 0x18c46ca8409044e 0x2664fc88e2812b))) (q (q (w 0x87c4328c6120a9 0x200c0e1884d068e 0x337a061c6250006 0x20b439286f11942) (w 0xc3442688d5117a 0x21e2061c7e30186 0x26406183931bc6 0x15142a687e30386)) (q (w 0xe3c04589770afe 0x3bf442682b5010e 0x121400188030c4a 0x3ffc7fd408b91c6) (w 0x189469381c71df6 0x1f8a04cc0031006 0x22c3cf80991c56 0x1732045c4851dfa)))) (q (q (q (w 0x200c31281c71a4e 0x17fc31240c38006 0x22c45580031006 0x21c6ce841c818b) (w 0x1e7c15a890f10f2 0x213404588ab0186 0x200c06281c30fc6 0x67a067c6250006)) (q (w 0x54c386810b9ffe 0x21c2bf895f0a8a 0x1e7c15a84851dfa 0x213404588ab0186) (w 0xc40180c50386 0x378a043c0cf0c4a 0x21e43f1808b8386 0x200c3128397074e))) (q (q (w 0x2fe43cf40c58006 0x3bf44268099019f 0x47459c87e2823b 0x5d604384851dfa) (w 0x70c2bf80631fcd 0xe5c1d388790fc6 0x1894242808702ea 0x18e00188031dfa)) (q (w 0x21e77e80c50795 0x33a08ec0c50239 0x3bf442680cf8186 0x59c1e44175818a) (w 0x5f62ae8a751672 0x71c1f28879024a 0x22ac04382b50f3e 0x31408e87e302ea))))))))) (q (q (q (q (q (q (q (q (w 0x213445e8889105a 0xc40186251dfa 0x1f8c3588878810f 0x23540e3809907ca) (w 0xabc15a8e490f3e 0x18c00188030c4a 0x236c455808711c6 0x3164268efd1b92)) (q (w 0xf2a08eceef10c9 0x16a062cefd018a 0xdc49689410b86 0x213406780c4824b) (w 0x1a8c3ca40c59dfa 0x1e7c4268efd12ee 0x49446d8a230186 0x21c45f806311c6))) (q (q (w 0x33e061879f1dfa 0xe3c04389f711c5 0x18c20bac545018a 0x49446d8499019e) (w 0x21c4718063117e 0x2134061879f056a 0x288c26a8094819f 0xad424c8fe91fa6)) (q (w 0xf9c536409592ee 0x180436d8615001a 0x15fc2c0854509fe 0x25446d838f00c6) (w 0x23540628977061a 0x3bf4061879f019e 0x20b444488bd109a 0x257a006c08711c6)))) (q (q (q (w 0x380c0e18fff1296 0x30c0068f370bfe 0x18c00188030c4a 0x3e84085400d818a) (w 0xc40186250712 0x256062838f00c6 0x1f8c23f854d189d 0x200c04a8119027a)) (q (w 0x3445580630006 0x3a5c6298758812b 0x257c061c1c31222 0xc4018625012a) (w 0xf944af4095818a 0x200c31281c70132 0x1bca001c0c50006 0x22ac44d8f371b5a))) (q (q (w 0x254006884d0006 0x1ab402d400d91aa 0x365204ac92d199e 0x236c24c857f02ea) (w 0xc3cf800d012a 0x21c47180c5071e 0xe4268efd00c6 0x12642bf85451a1d)) (q (w 0x3bf41c7800d8586 0x21e46d80638f3e 0x3ffc1f28efb12bd 0x21e0438a61038e) (w 0xe3c77d8c7912bd 0x33147128864812b 0x2d404a87591aae 0x3bf4001819b033a))))) (q (q (q (q (w 0x31655688648133 0x1e7c46d82c301ee 0x1d6407a80c4819f 0x1e7c46d82c3019e) (w 0x1f0404c8efd033a 0x314c4af4099810e 0x2661c7809918f2 0xe3c04a800d0f3d)) (q (w 0x18a006cefd11b6 0x236c031c95f038a 0x84406240958132 0x2545ea814b0eb2) (w 0xc15482ad055e 0x21c3e08efd071e 0xc031825d001a 0x1602006c09911b6))) (q (q (w 0x8e424040639dfa 0x141c0318485010f 0x317a031c69111c2 0x18c44d80958a0e) (w 0x18e34888e11dfa 0x236c031869910c9 0x1b6a006c00d1006 0x3446640638f12)) (q (w 0x2661b68336801b 0x1d6460c814b09b1 0x3160018cbb0006 0x6f446d8fbb0f3d) (w 0x33e001889b18be 0x33fc0678b991339 0x3ffc3e08efd004e 0x42e7dd81d0819f)))) (q (q (q (w 0x160427d84851739 0x3ffc67f80d31dfa 0x1534803819a824b 0x15f40de88ab0f3e) (w 0x33fc092889b1bb2 0x1f0406787590296 0x31677e8fff018a 0xc45f800506b9)) (q (w 0x28aa062c0c5029e 0x2c08040cf9dfa 0xe0a092c0c5000a 0xabc1568125067a) (w 0xc12d8efd0552 0x34c0628803019e 0x9c60c8382819f 0x46415482ad055e))) (q (q (w 0x4960698003031a 0x29240e480690f3d 0x116c22f817919fe 0x108422285fb1466) (w 0x22f4416847f170a 0x12140c8804511aa 0x1f8c53c8aa7080a 0x3bf40c688ab0242)) (q (w 0x3fac5248b1882eb 0x10140ba889b00f2 0x22ac5538a790a96 0x11446a88bd105a) (w 0x5d677e818d0322 0x1bbc3a480690935 0x17ec26b87350e12 0x177c3648a0d080a)))))) (q (q (q (q (q (w 0x10841c7857d0afe 0x11a42068d0b0a8a 0x20b40ba8dd913aa 0xc45f88bd1112) (w 0x27c092823b11aa 0x1d6405680b9016a 0x6340c88045019e 0x3bf4062880301a6)) (q (w 0x15fc31385de80d3 0x38742a2842111b6 0x48445589d50a86 0xecc1e587e3055e) (w 0x1a44718d0b071e 0x1d6405a80b9031a 0x23540698003117e 0x200c06781250476))) (q (q (w 0x236a034cefd018a 0x226c79b8aef059e 0xc2bf8485133a 0x17cc50f40ad9dfa) (w 0x151429f84210bbe 0x34c0c68119015a 0x33c092823b11aa 0xabc77e80c51006)) (q (w 0x5d60018069198a 0x2f0c294875d1549 0x2354444882d1156 0x177c36183ca82f3) (w 0x5d429f88e30842 0x2b408c854502f2 0x4c66282af031a 0x2354069800300d2)))) (q (q (q (w 0x200c06781250476 0x1362034cefd018a 0x32ec3ac8c19016a 0x1a600180cf00d2) (w 0x2ce2056c5ab1991 0x38744e540c5891a 0x4967de8a46819f 0x5d64d4840b0c7d)) (q (w 0x5e643286991199 0xbc625c80dd0ef9 0x226a19ec1b91c55 0x1644bd435da072) (w 0x164683436d8906 0x18021c1c3fb0dc6 0x3bf42c088cd0d22 0x23540d183048753))) (q (q (w 0x236c7f48b8b0bea 0xe3c00188bd1112 0x238c58988790796 0xea42b984051dfa) (w 0x724249879e8347 0x32c56081112092 0x1e5c4328c6b068e 0x68c81a857b0d26)) (q (w 0x22f4444882d0d3a 0xf341a184850006 0x1a41e583a70fc6 0x3bf44718b1310f2) (w 0x18041d4857309fe 0xe246f288d48197 0x36040a4842117aa 0x15f445585450d86))))) (q (q (q (q (w 0x1f8c43c80cb14f2 0xc47183a71626 0x32e77e83cb071e 0x68e1a3835708c9) (w 0x117444d88fb0f3d 0x3430e848d0932 0x1b6c635903511b6 0xe3c2428003169a)) (q (w 0x226c13c8ca2801b 0xb7c6b888ab20ca 0xd044c780930cce 0x1a6402182110db2) (w 0x3447089bf10ca 0x68c392826904da 0x22fc45e882d02ca 0xc341c783a90006))) (q (q (w 0x3bf41e683430796 0x1a406583690d76 0x3bf44df817880d3 0x1b6c1408f5482f3) (w 0x5e44708b4d001a 0x151406583cb071e 0x361d48efd0afa 0x200c71a80871135)) (q (w 0x219467587c10186 0x22f4444882d0d26 0x257c43c83a9090a 0x21e77e83cb001a) (w 0xd040f881f52149 0x1c0798211021e 0x5e434c804282f3 0x26fc1ac88650f82)))) (q (q (q (w 0x1514006808711c2 0xd0c00188bf0afa 0x360658efd079a 0x34043c6930c01) (w 0x236c7f4904882f3 0x30c4018e350456 0xd1c47087c10de2 0x5e443289bf19d6)) (q (w 0x20b443c895f0726 0xf2c18688bd1112 0x13fc0658efd079a 0x341c1ae4179801a) (w 0x2a3c08c8bd511aa 0x200c13682791156 0x30c3928569146a 0x20b40b280691096))) (q (q (w 0xe3c00188bf117a 0xda435d83cb061a 0xf341a380cb02f2 0x219467587c11dfa) (w 0x124411588da80d3 0xe8c3789049090e 0xd1c47080690fc6 0x22244168865137e)) (q (w 0xf2c18683a9117a 0x3427f8efd079a 0x3600680870196 0xaac24085af1199) (w 0x1214001848d1136 0x233434c811c8007 0xc46d86410b66 0xabc1d4848511c2))))))) (q (q (q (q (q (q (w 0x10a001c785001a 0x1202006c2110426 0x3922034c2ab0b4e 0x16b42f84087824a) (w 0x1a432040c38906 0x63404c83c880d3 0x32e31a82a88133 0x64a08ec69f0791)) (q (w 0x19a471d4179825e 0x84e29484748347 0xba46168e0d06e5 0xd7634a800284d3) (w 0xea609d813903bd 0xf6e2a385490e3d 0x12dc00186950f75 0x10765408f2687cb))) (q (q (w 0x14bc2ba80f90339 0x107408c81a11e4e 0x1a3c00140f987ca 0x30b4149837287cb) (w 0x684531441d85d2 0x3e43da90331e4e 0x3fbc56a865281f3 0x1b444e446585d2)) (q (w 0x364431406d8f42 0x3d942be449b8f7e 0x167c76b44b99446 0x137e2dd8372897f) (w 0x5e228ac5451391 0x195c001417980fa 0xdbc08f87e48ac7 0x15d654788668adf)))) (q (q (q (w 0x201477188cf0d32 0x15ee08c814b0282 0x51402a8ee30ae9 0x3fc47848779100a) (w 0x24c2ba40558232 0x15408c90890ef2 0x169e1c78f9080ab 0xcea2d6c951119d)) (q (w 0x219c2d3838505be 0x39415681fd0b5a 0x67c1d788051dc6 0xbf460c8d6110ce) (w 0x15ec5ff838d1796 0x15ee4f080070016 0x2f2c1c489dd1ac1 0x3b8c02a45a793c2))) (q (q (w 0x27841418d610756 0x1522d6c57b0552 0x4340d345cd8af6 0x212c3bc80270046) (w 0xc642e681a11dc6 0x60c4f08d61062a 0x169c2d68385055a 0x6ac02a41a78af6)) (q (w 0xaa40d382c70f42 0x67202ac57b0b4e 0x1f9424088ad2096 0x54c15680270056) (w 0x1544028f09027a 0x2e4c00140558b4e 0x429c85783cc834f 0x24346c683ca8357))))) (q (q (q (q (w 0x2b8429742c790ee 0x8d408b431586ea 0x1aaa11ac2370ba6 0x16d42458631078a) (w 0x122e03e818e846f 0x1c12297c0d901f1 0x19a4327457b84ee 0x109c29945a7896e)) (q (w 0x4a41784427825a 0x16b6579847485e3 0x88417483450e2d 0x95616482548b9b) (w 0x175e3cc806f1129 0xa2fdc6970005 0xbec00142f985f2 0x17fe33f800285f7))) (q (q (w 0xa300c67d0005 0x1624001461d8cca 0x1896322868a8b13 0x161a32bc9210005) (w 0x197400145878c8a 0x198e33180028cbb 0xc0a330c6610005 0x19ec00143038c8a)) (q (w 0x130626080028ccb 0x132a264c6450991 0x131400144cb8c8a 0x197e32f8002898b) (w 0xa339c6450d35 0x19144f7465b8cb6 0x19f632289b28cf7 0x2c5a33fc64513a5)))) (q (q (q (w 0x2a7c001468b8c8a 0x1a563228a6c8d1f 0x2cd234bc645124d 0x19145d1469b8c8a) (w 0x1ac65ca80028d5b 0x307a362cc410005 0x191434446f38c8a 0x1bd65e680028d13)) (q (w 0x2d2a37dc6451959 0x19145b3470d8c8a 0x1c9e3228d748e2f 0x320233cc6790005) (w 0x191442347478c8a 0x1d2e3228f6a8e93 0x1a02214c6450851 0x191484c46818c8a))) (q (q (w 0x1d663228bd68e9f 0xa3aecfcd0005 0x1914502476d9fa2 0x1e1650e80028efb) (w 0x40723cac645149d 0x19145a7479f8c8a 0x16362c680028f57 0xa3d6c645181d)) (q (w 0x2b1c001458f8b1e 0x1f4e32290428f83 0x2daa3f1c6451085 0x191405947ed8c8a) (w 0x186632286188167 0x2112401c6452119 0x402c001482d8c8a 0x21163228c7e9087)))))) (q (q (q (q (q (w 0xa423c645187d 0x337400147238e46 0xc0618080029097 0x16a426ce470005) (w 0x19144aa405b8c8a 0xdf6322837c90cb 0x3ca243cc6451e91 0x191486248878c8a)) (q (w 0x30e32280c29113 0xa322c64519c5 0x102457b400394ca 0x222c6ca863108ae) (w 0x21da22bc2b71182 0x6840ce489b921a 0x22ce7c387e49157 0xe2245ec1ef12f9))) (q (q (w 0x2f8237ac6f51fb2 0x346a45fc00504be 0x7e436d86d90c2a 0x235681c8856919b) (w 0x22b246dd0391149 0x40e443648e18a0e 0x235443048e390d6 0x239e34c8ec891ab)) (q (w 0xb9471c83130ca5 0x18bc83f862c91df 0x23f624a8e1a91f7 0x21aa47fcc9d0af9) (w 0x215a481c87718be 0x334c431492198be 0xba480049278f7e 0x163433386a892a3)))) (q (q (q (w 0x257e71b8ad692ab 0xf224beca110311 0x13fc695498f8372 0x137434a499f8f9e) (w 0xffc32349a39472 0x1bc42d98eb90d4a 0x176c157826b0c82 0xe3c21083cb0bbe)) (q (w 0x139c26e86d913a2 0xd4c1ab848507c2 0x139e2a284ff155e 0x268c2738a2d07d1) (w 0x1a6c59985f310c2 0x203442d8867150a 0x21642a2885d10aa 0x160424287cf0a9a))) (q (q (w 0x139e4318c7709fe 0x23f437883a30795 0x219c4b5835706a6 0x139c24a8eb918ee) (w 0x2154406885b0b02 0x6e43e7855709fe 0x159434b43a38f9e 0x1f3a273c3e3086e)) (q (w 0xe8e1d184ff1642 0xe8e1d1899f10d1 0x1ebc0d48db91b2d 0x6a61d1814909fe) (w 0x43443483431461 0x1474063841b17ea 0x34c66d84dd0992 0x13fc2be8d970a8a))))) (q (q (q (q (w 0x43643383a30292 0x362220dc1a9035e 0x159c5bc84c908be 0x2d2428d8519145e) (w 0x21740a481a90836 0x39140c741a98746 0xffc1ed86e1025a 0x37407185810afa)) (q (w 0x33e40d7841b959a 0x13fc42a880d10b6 0x1eba22fc8590fde 0x117a28cc8591a8a) (w 0x2df20d4c7ef0352 0x1bc439c873509a2 0x18a41e583930e06 0x203442d886318be))) (q (q (w 0x15f4228885310aa 0xd5c1a9840709fe 0x3bcc1e5451b90ce 0x147624a88fd0e6a) (w 0x1cd41c98ac50799 0x19ac336811d0d3e 0x159610589f4823b 0x1f3a0b4cd2702d1)) (q (w 0x5a454045db8372 0xd920b4c5db1fba 0x5a4823431d863a 0xe3c754416997a2) (w 0x5a449488688bb7 0x6cc3f7462990a6 0xdbc1b946479072 0x32ac11288048d37)))) (q (q (q (w 0x1f943d0830f10f6 0x26fc44588c11062 0x3c441418ee70312 0x7d415782d10592) (w 0x26a42b481f703de 0x267e0fb89410c2e 0xa0c4b1c35d12c5 0x185c4cf86db1353)) (q (w 0x121462b499f87ca 0x7dc2a289410afe 0x12a45ae49b38c2e 0x272477389b29393) (w 0x185c0fb89410b86 0x4642a049b38ad2 0x21cc17489e90ca6 0x2c343338c0108b2))) (q (q (w 0x1b6c1c78e7f0b86 0x7dc4cf873f0c2e 0xa0c31e89b3146e 0x116630b89b30db6) (w 0x15063e88d21131d 0x15041748e391191 0x19f464884290312 0xedc1d8838f0656)) (q (w 0x263e4cf84590e2e 0x269c1a5841d078d 0x269e17483730312 0x1c5c1c7828304d1) (w 0xdba134c99f08b2 0x9a41a58e65023e 0xcac4f48373134e 0x1c5c1db83b1071e)))))))) (q (q (q (q (q (q (w 0x15044cf82e908b2 0xedc1d8838f0656 0x9a64cf84590e2e 0x18f413485a10bd1) (w 0x1c5c141827d131e 0x9a630b899f08b2 0xba41b7cf1710f5 0xd9408880d3066e)) (q (w 0xd960f7832b03ea 0xd947cd852f1b31 0xedc5bf43658342 0xf8430b87170d16) (w 0x18fa2a0c26908b3 0x33a477384a705a2 0x7dc0fa862507d2 0x6e43f244a78c2e))) (q (q (w 0x13bc6748f170c4b 0x185c1b28541094e 0x28dc2a28a5a86cb 0x1894168863f090a) (w 0x199c30b8ce91dce 0xd96134845906ca 0x1c5a22cc3b70e2d 0xfa420c86430506)) (q (w 0x7dc47684e5150a 0xd9433f8a370c2e 0xec43a3436583ea 0x185c1b2841983ea) (w 0x1b5c3338f1686cb 0x258a253cdb50c2e 0x26a41b284a705a2 0x704753436586ca)))) (q (q (q (w 0x185c195817505a2 0xd2c31244a786ca 0xd962538365076e 0x3dc2253c1b90fa1) (w 0xba44f48fab1c72 0x62425383e50cfa 0xe3c1348ee71b0a 0xec413e83b71cfe)) (q (w 0x16f415c44e586ca 0x185c1b28ee705a2 0x13be2e189c88573 0x7dc2778a3516a1) (w 0x199c53d44ef8c2e 0x7043c682e90dae 0x261c6f186170cf2 0x139427789850342))) (q (q (w 0xae61b282690572 0x2d440fb90311469 0xd942428aa886cb 0x11641b2cb510572) (w 0xd2c564896289cb 0x233c1b284e50572 0x14c4fd436586ca 0x151442681f702d6)) (q (w 0xd941db86170db6 0x233a1b2c4e50572 0x30b43f844e5937e 0x246445944ef9b8a) (w 0xe544f445418afe 0x2bec234904e8b7b 0x2a222e1c1f7104e 0x2bc235bc6b71a4a))))) (q (q (q (q (w 0x185c38b84191a42 0x22944a98b18904f 0x8ac35b889491db 0x1b6c36b854511da) (w 0x170c43988c90762 0x185c0fb832b104e 0x170e33e82690572 0x170c7bb85bd0fb9)) (q (w 0x1c5a2dec26906ca 0x2aa436a45c38d22 0x12142c186510cce 0x2704755856e8d6f) (w 0x30044f483730d6e 0x170c1c78e7f04fa 0xae430b836905d2 0xf2213ec5bd06ca))) (q (q (w 0x10641c7827d1a42 0xcac2de86910e2e 0x1a9a13ec2b90c2e 0x9f44b142b98696) (w 0x286220cc27d07ca 0x2dfc33c846106ba 0x1b5c275857104fa 0x106414186db04d2)) (q (w 0xcd213ec3650c2e 0x2b321b2c3371bea 0x34545e284ff01a6 0xec0d08e4f0006) (w 0x6bc7bd4003876a 0x12dc17d858c8833 0x182c3668419095e 0x15a47c585450006)))) (q (q (q (w 0x2ec51a803b1a3e 0x15b479381a1130e 0x34a44b686e28007 0x2c003860b088a) (w 0x28d42b6803b0ad2 0x348c727800e85f7 0x2dec31d8d2505a2 0x6842e382fb1caa)) (q (w 0x261c05d8cd9146a 0xc79380c70ad6 0xb4402f809c8007 0x3c1698eac80bf) (w 0x336401d800300be 0x261c05d8f27146a 0xe076856b0342 0x18d420f80290201))) (q (q (w 0x19d4594405f9c9e 0x1c2439987630eea 0x3dec24384b70962 0xc1c6948a5b0dee) (w 0x1fe431186bb005e 0x261c1fe87f70fe6 0x15144b3884909fe 0x15b41f490110ad2)) (q (w 0x2760d780ed0ad6 0x398418f805f1a29 0xec04e809b005e 0x6844c38f2719b2) (w 0x15b40d783e90006 0xe05d80ed0ad6 0x107202fc1bf01f1 0x6c43ed409d8786)))))) (q (q (q (q (q (w 0x6d43f242fb8f72 0x1b4c4ea41b58f42 0x20e40b48e2c863f 0x159c6c0885310d2) (w 0x2ca220cc4330746 0x155457c441f8eca 0x35e42be858108a2 0x215442d869110ce)) (q (w 0x217c230c4ff02d2 0x2ca476a81a28ad7 0x101c11387330eca 0x15546bc8a310d4a) (w 0x13fc42a880d10b6 0x2df22aac86708a2 0x2cbc3a7456f896e 0x15c423088688ae3))) (q (q (w 0x1604242857d0a8a 0x13fc0b48c5f10c6 0x37846bc841e88c3 0x107e433885510b6) (w 0x216423484611345 0x13fc0b4857d0a8a 0x134485c8b288ae3 0x1cb42b744d189b6)) (q (w 0x1344125871f0b1b 0x1aec2be858108a2 0x5a442a885b09fe 0x134631183a302ca) (w 0x1344434841f0af9 0x219c0b484ff0c46 0x103c2aa886089a3 0x215c42e8a7910b2)))) (q (q (q (w 0x13fc0b485810afa 0x146c352440f98ee 0x2164125810d09b6 0x11440b2885510b6) (w 0x14840e4896b092a 0xe8c2c084990f16 0x5a443188670afa 0x16341ed410d89fe)) (q (w 0x15f442a885b021a 0x13fc0b48581092a 0x43663b840f10c6 0x2dc41da874b10b1) (w 0x11643c58e6f1012 0x13441fe849707fe 0x31dc207810d10d2 0x5a427f88570b02))) (q (q (w 0x103e2b8810d8746 0x1224510841f10d1 0x15f42c08c77081e 0x21740b484ff0a4a) (w 0x19fa207c623021a 0x2eb455d86d917c6 0xde222cc5450746 0x3a412082ed0262)) (q (w 0xf6c39986ff03ce 0x288400f83ff10c2 0x14744318acd16e2 0x216c1ac835706a6) (w 0x160442e8855101a 0x60c43385490a8e 0x29e4434845910a6 0x5a427f857d18ee))))) (q (q (w 0x101c08e449790b2 0x216c24b86ab0d52 0x15242c08855101a 0x21a422c885310ce) (w 0x13fc2be8c7714f2 0x33e208ec85902d2 0x216408e87ef0836 0x2154406885b09fe)) (w 0x11d82d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139543211708235809),(4,1026919682631073927),(6,100617059360889),(7,1026919682631073939),(8,657604719695413264),(10,1115158413742489773173568690765327174625009678),(23,8892141388778314014750),(27,76473450479735695975235728),(31,455612715245090992391564951686),(33,126456119214201),(39,774704908217745549),(40,1135033564565282848),(41,14026506272),(42,9150517408498885935224),(45,626472622171607629909111996531),(46,111608819572762),(47,1245217),(48,409868250168680467),(49,9335043406478376927403),(52,8892267506062165672111),(54,9150512881256066441231),(64,10201727009),(67,9335137998015148032176),(68,1139531114798727325),(69,102815008792729),(70,6899870500373311791134),(71,113811735502881),(73,113812004331655),(74,66528037429280),(76,2176968032515577339926),(78,34758794281953105491124257),(81,2312442300355490579888528234397719),(86,8892389116445774422183),(87,134700644655253),(89,9187428918740993122419),(93,15369224225),(94,131956831871110),(97,8670902070828439232627),(98,563012081130143773),(100,1117024664419754118),(101,1085497817961980074),(103,626471413245788026278073835696),(107,71031291808897980798419078),(118,10604478497),(124,10200817688),(125,100066162573463),(127,125359158403279),(130,1080959577744670752),(133,8892118864733064626328),(134,69823472888507212044550198),(135,56221839838157080735432850),(142,8043757809418904690742),(146,76473450479740094088970416),(153,14832050208),(155,1825580289944514897476308764278790),(172,837756402579759239),(173,69521278119894779471192096),(174,8855148803290573307934),(175,1053944579668435079),(177,842260551895662625),(179,1115162498626862554142646482961081441754259482),(180,12214255649),(181,76473450448206100000374941),(186,1139543212715114672),(188,3357663238224448053270),(190,2535548808413805732673688350990362),(192,129758143275051),(194,74962034730071763123576887),(196,1425454),(202,716157013416132753),(209,4612231017211802509372),(211,842266599142613106),(212,65591125616120303815909430),(213,74962256073004392680521758),(214,50582836731921),(217,100067303481398),(218,1116978479159509025),(219,6715317467600172531738),(221,30789479899153),(222,48383813427217),(229,76169189509143372130279456),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,1621361844134846509),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,23757471843),(257,1324083581899038726),(258,1324087979945549830),(262,1035930730847658123),(265,3431504269261834248206),(267,136354877538336),(268,1035927981128999046),(274,30225580672271335360290833),(276,37886791143605540932545076570524688534),(277,1139547611097399374),(278,8892172917275381571719),(280,9335174030109896728734),(282,614090803631881119930512515220),(283,4464621020979418177569),(284,109407312994335),(293,2515266406971510306941989988876316),(294,10994736874783114616842),(295,10994736881380184383498),(297,66524413141017),(298,1085496714558021798),(305,76473450479738993033724076),(306,1053937981860438154),(307,1053944578930204810),(308,1139543211574140983),(311,1139543212648267957),(312,901253294632512176744873418784),(314,47153419983081675790999567),(318,139104395567159),(319,563012082002780192),(322,131953543487632),(323,544997682687893536),(324,4612231004565942009888),(326,138554573168781),(327,70730646931628243549544618),(338,788223404620783751),(348,66528238960695),(354,842260002139848737),(355,8855274911783164182576),(363,170161290386944797283166628070484412407842),(364,9150287690829002579996),(365,129204361674891),(366,932356181124284463),(375,11289668611578937106450),(376,50033080918035),(377,282270278373169389826809610246),(378,9298240006267967348906),(380,102816485367922),(381,125904551608353),(383,1117024656500162592),(384,9003069574291767058546),(385,819754100241612915),(386,9298240006267967332527),(391,32438814507037),(394,37783175028475312430604314),(395,467997858884264306003884032134),(397,9150639002935414358048),(398,1116996623853338792),(399,76473302833720013427794067),(400,139102986379445),(402,544759813944144032382082695302),(403,824246153117777944),(404,76171181784504590567866398),(414,6107562013),(415,716158662482206859),(426,25841274978329),(429,9150301219222755262584),(430,1892466),(431,1053921485226065969),(432,626472924403030996824612020377),(434,10846937747160274681896),(435,128648968003619),(438,1053962173465280683),(439,1116994969954369592),(446,14630674533),(449,70730646931628244690362502),(460,562982392705753130),(461,563013732276854829),(465,977381185167450166),(468,770202957992124550),(477,623988277582909994478114914452),(488,20771641885508746908528155557502402592),(490,136354878382214),(491,36271648728984866989113378),(493,14315123812294747291714),(494,8043618172539943247899),(498,2039922),(499,1139547609620979900),(504,1468216364308684806),(507,8560329705973458714759),(517,1139540462124204220),(518,1026941125456904346),(519,596756922482287334902540951606),(522,11811536939),(524,41875124252256596237297684231201103926),(525,2332724719934108517790560037371935),(526,34758831188952601950822447),(527,5030488229663089262107387968946230),(531,409872651369308171),(532,626472622171607639805522198643),(534,12175256455500821782538),(535,262473514573395310948597170186),(536,12175328519691929477130),(538,129206509478033),(544,995415378242396298),(551,126453501272111),(554,136351656902713),(555,5030334721470628655782429964230696),(559,8043757797322666172470),(560,571994494845279853927543201846),(561,1058470171273437386),(562,66499000275189672045895722),(563,1819518574713471015),(573,72846451619424479909306545),(581,355810211233259546),(589,1080963976328511511),(591,1026937277300465809),(595,102265050841121),(604,8043483056851655524384),(606,1080943079433035808),(607,134702188298408),(608,120410819158130),(610,120410684416114),(612,116562393710707),(613,119860928594035),(620,1058448728716075162),(623,16616688734915927820970547124394606598),(626,1117019155116458016),(627,1139539913039519859),(628,1058472918575865991),(630,626470506330030860124707995828),(631,6862900427386754883622),(632,2028471242300489109506482273075206),(648,15052993573043099418649),(650,76468801260647045581430810),(652,981884784525885471),(657,139102919286941),(663,83566574968855),(669,66499000698567076326113426),(672,1117012564824948768),(679,4612203991214515150879),(680,355810211166109718),(681,9298212941231439978587),(689,16443531378),(690,127005338443921),(693,8006706651849322004534),(695,12027795100049460543560),(698,9150404781664964435994),(701,277331515939561726011110653986),(706,23757406307),(707,15705333875),(708,129208120270962),(709,15705358563),(711,1103502317779632242),(723,563016481593114715),(726,2028466290842711028387168473202702),(732,1621357445551554600),(733,2028404386284037923462673126735878),(736,1085494517749383337),(741,71032804635591001771557038),(742,2332739577933629964770504813715502),(743,1080992019110232232),(744,1117020816129196200),(745,1117024664621220008),(747,1035941173656936463),(749,9150436340954732814368),(758,1058448728715944075),(759,1062978719843696715),(765,1499250),(767,134704470073458),(768,139104664068210),(770,13429734148749316948012),(771,307042076882487431396084695084),(772,13429788193594314154028),(774,1116994972370288697),(775,1085496717980688557),(776,76473745627647470988599449),(780,72544293987523164351414387),(781,83016886444082),(782,1099002567986659442),(783,1135037413930401964),(784,100066162573335),(786,136349911810081),(788,1135009372893020214),(789,33853797130285256305639458),(802,626472622134709627167687671923),(803,100059182383134),(804,1139531115805499549),(805,4317056072838673784854),(806,4243233067748024541226),(811,842271545871089778),(812,132503030833198),(813,16443138162),(814,134705409581170),(815,134704335839346),(816,15235178610),(817,124808731189362),(818,139104664330354),(825,136354878374003),(826,13724936101522781667380),(827,13724936103172250435636),(829,134704335569011),(830,15436898419),(832,130306826412147),(836,9150688572223633391731),(837,9335169523761758765171),(838,130307833077937),(839,1139540462795399282),(842,70730278001253119375802483),(843,990912328773484659),(845,5030616993863477924013934616231963),(854,9335169526510537777267),(856,9335070435223637811314),(862,1085496717980950733),(866,76472970792323388858908786),(871,8043618171432110120982),(872,1103503417425625244),(880,14351864145614343323654),(881,126457730384006),(882,14499438098204019736582),(883,14647012050793696149510),(884,14315123789751604543522),(885,2312442301262406305528384630046738),(886,14942159955973048975366),(887,15089733908562725388294),(888,15089887040847405711394),(889,6899902034917157068915),(890,6936818041062712983666),(891,113260301500449),(893,56826413437437135541125235),(894,927827290380279867),(895,3186967),(897,14499591230488700059682),(898,277331515939561726010775109666),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,9335169523209788039283),(903,3186983),(906,3186987),(907,9335169526508390031475),(909,824256598410469415),(910,3186995),(911,14315123807345938333762),(912,1135043460169924701),(913,9334894770645156020338),(914,2515266397298923014271456770277404),(915,9298239943588489093232),(916,80273610948709),(917,247615513354708236595070492701),(918,3187015),(919,4612231017211802509404),(920,2990435),(921,14942313105852063088706),(922,15052993570294320398402),(923,3318087),(925,3318091),(927,1139543211641364653),(929,3318099),(930,72544220132995625224077456),(931,9335169523759611019379),(932,626472622134709627167352127603),(933,626472622171535567917967384691),(934,711649014735487006),(935,9335169526510470668403),(937,1058466873409265803),(938,76473192009122789901680778),(939,126453636219014),(940,71032472508611137922719859),(941,1080944184179867760),(942,68915708536074926610923634),(949,136350046027809),(950,70729060313450380912541810),(952,702641815480746012),(956,1116972981198831736),(957,1053922586415644778),(958,9298276019114752237646),(962,842273747041992818),(963,71031734548770148672823434),(964,130305953980587),(967,70729835076710823032340616),(970,70730241049186286936604787),(971,132503701938349),(975,6936818046562150465651),(981,6936818044912748806259),(982,1103481976277581939),(992,62871780418786778531545202),(997,623996742093032377856596467912),(998,544961395582771217),(1001,70730204155700336459497498),(1004,66523607801873),(1009,71031291804385585078034547),(1013,1139531664017686696),(1014,990912328437964915),(1025,1139531116141191283),(1028,819754099772031030),(1029,927821796849270862),(1031,819735405792378934),(1033,837749804301860922),(1035,102816149790859),(1037,981864992377716826),(1039,1026919683100868776),(1041,32439351377949),(1045,1058466873409249419),(1046,6899902032168378056819),(1047,11878760480),(1049,8633923006042299809964),(1051,1135006073687965820),(1053,1139531114798792861),(1054,132506990739537),(1055,623987672012902761478859522074),(1056,7718191139),(1057,68312389427989571186147442),(1058,9334894774494520754291),(1059,986399379404505203),(1061,1139531664151781490),(1062,1139527816330846322),(1063,7600878292667501633562),(1064,1139531116342124698),(1074,1035947768848212018),(1084,1103484175300837491),(1087,539769060099315557196938428422),(1090,100617126207534),(1091,950359589014364275),(1092,626472622171607640907248771187),(1094,98410049232927),(1101,1080966175620202557),(1109,10671538209),(1113,1117012564825276509),(1117,1080962878159519856),(1118,9298244509315087335593),(1119,1058472368484507787),(1123,120960977199251),(1126,9335137989766931775669),(1130,70729761325728686972256298),(1133,8486484118005969707050),(1136,136354072313945),(1137,65894058065284569856688170),(1139,1040451366730063895),(1140,132506990485703),(1141,62127709175878),(1143,4243233067197262110767),(1144,13893189833),(1145,15436333089),(1146,1117024659184681049),(1147,409860003831472150),(1148,9150566947543889936406),(1149,297139765567648832940522438690),(1150,279804675123404140096965189666),(1151,8043618171435868438560),(1152,720663361889706131),(1153,8855364999164310536224),(1154,1058466873409683663),(1155,129205167055014),(1156,62126165450784),(1157,1080983767806247005),(1158,1080949679992578107),(1159,32438747373585),(1160,87971601784967),(1161,409860003831472142),(1162,50031738740750),(1163,481917598943272974),(1164,8120827936),(1165,1116994967538450464),(1166,10805518416),(1167,544997682687901728),(1168,7600878275628829687840),(1169,66524144877606),(1170,68723436617776),(1171,72542264476330953554747414),(1172,68723436617760),(1173,68723436617759),(1174,1139543212648366288),(1175,7490080713748104462364),(1176,1139543212648317130),(1177,1139513522008596634),(1178,6752269527285920596103),(1179,563016481592803357),(1180,1134987379708313724),(1181,6862904954082770862138),(1182,1139531116141191322),(1183,16980418780),(1184,1139536064883155144),(1185,136351656386614),(1186,102815075917963),(1187,65894058065251029718654998),(1188,842261101920067731),(1189,120409073901718),(1190,842260551895662682),(1191,102815008735371),(1192,4243233054552609906714),(1194,614088989394430290376474165304),(1195,138550948626493),(1196,68722698223645),(1197,126454306676795),(1198,126456320720957),(1199,2454456318477427859907135211257862),(1200,1135035759427665981),(1202,1035930179481075739),(1204,1080983221473689744),(1205,544997683224838176),(1207,9298240006266692165771),(1208,131955691233424),(1209,127007553347719),(1210,481918149437284378),(1211,30789479956497),(1212,596758434119240261596547211430),(1213,1053962173465280650),(1214,1058448720527736864),(1215,986375740105891990),(1216,8634062630277010899082),(1217,833263249520951440),(1218,119856431841313),(1219,10604380193),(1220,13893156945),(1221,102816753819802),(1222,8633918497494601515146),(1224,1193225992035504769351963476334033625973735442),(1225,2170465435547780508135207559380998),(1226,544998782736703544),(1227,481917598876090382),(1228,1117021357562339383),(1229,828762947891413043),(1230,114363102060679),(1232,1053944579131490442),(1234,136349642858551),(1237,990912328639144095),(1238,1085492868750647503),(1239,563016481593065532),(1240,1117005969499996217),(1242,68727262249019),(1243,129207784136843),(1244,94018646540347),(1245,129207314800838),(1246,8892393606303452627088),(1247,66524144861216),(1248,1139543212648317098),(1249,932356185352691847),(1250,129205167063215),(1251,139104597278781),(1253,1139544862318485724),(1254,4612231004563861405727),(1255,2040035),(1256,9335079442422691348680),(1258,990912328639144083),(1260,139104060407989),(1261,15906234541),(1263,9335133469124001595504),(1264,11745444009),(1265,262466865186225991416331493382),(1266,96218408771723),(1267,1053944579131490459),(1268,517946946456313882),(1269,80273610948654),(1272,132505044328583),(1273,9298001285247925452954),(1278,986391134678106271),(1279,48383813828615),(1280,131955220938833),(1281,25841341964302),(1283,1058466323049865370),(1285,131951059410991),(1287,91819892490375),(1288,1058448728513773600),(1290,1085481867526012953),(1292,9150670557827942711496),(1293,1026942225639669967),(1298,1139539913039519898),(1300,6715263390866586460175),(1304,563016481593032760),(1305,68725584314442),(1306,1139536064882999453),(1308,8634067138824709456076),(1309,68723235094557),(1310,986391685037965471),(1311,8043708243432174190624),(1312,8670992143371883397274),(1313,62127709175822),(1315,76473450479740094089068732),(1316,247615513981974117185715519494),(1317,8892267458776856264729),(1318,70729023338862801624449055),(1320,1139540460647653546),(1321,981868287690743863),(1322,265742616732360733),(1324,62129655382033),(1325,8120926288),(1326,1139539913509396685),(1327,1139539913509298381),(1328,87421443293329),(1331,9298194926833399881760),(1332,355801964828868625),(1333,62129655578703),(1335,7674750846159474008204),(1336,14831779872),(1338,68725382578205),(1339,626470506366937860168507170961),(1340,68725584363552),(1342,87421510402081),(1343,48383209693215),(1344,10671570977),(1345,66524144877593),(1346,16644776141),(1347,6174736409),(1348,8892375604000712237256),(1349,62129655373871),(1350,68726725247035),(1351,30238717501466),(1353,9187564045425471774925),(1354,62128581705807),(1355,414381198463688735),(1356,43435675607057),(1357,1058466323049701515),(1358,30790016974879),(1360,76473450479738995181224081),(1361,534854176828936409132123234440),(1363,68725584298016),(1365,66524480274457),(1366,30239791251481),(1367,9335043359741414146080),(1368,120410483581133),(1369,409857804808216605),(1370,626472622171585122908642083016),(1372,9335151511563212128460),(1373,1139513522008613021),(1375,123615100178953544371650570),(1376,15089999657227509891106),(1377,109412145684615),(1381,1085497266527469600),(1382,63228026224662),(1383,87971601793047),(1384,981886983818403975),(1388,7181254691),(1389,1035942277397676171),(1390,70730646945145091490701512),(1391,136905037275306),(1393,309521584144412972091932229672),(1394,12683968544),(1395,1139544860908806301),(1397,9298240006267967471818),(1398,563012083009732650),(1399,62128581632032),(1400,12684034080),(1402,76473450479739545070755922),(1406,33853797089752859659304994),(1407,100616052662407),(1408,270248416590946333),(1409,720663362091008147),(1411,193140409413007300944476585990),(1412,626472924366164552817562976456),(1413,120960977551387),(1414,76473745632148873740386504),(1415,76171182131347190535807180),(1416,85215842402335),(1417,68723436552224),(1418,842273747042099354),(1420,481935743771099215),(1421,76473450479738995382894798),(1422,901257829432717505183217172523),(1425,1026942225773822109),(1427,522480784196984851),(1428,13282200732404980318280),(1429,87421711761553),(1430,124802287943730),(1432,307042983687456028022492430370),(1433,1139547061341741273),(1436,68724845707293),(1437,76473450488742895968469198),(1438,1139544862318362829),(1439,508956790973792285),(1441,12470512453669106647110),(1442,63226616471571),(1444,1121521666105114777),(1446,1139547609687875765),(1448,1139543211641249949),(1449,8043618185727237677083),(1450,797232803033186448),(1451,129758144053347),(1452,10470228001),(1453,8892123343588780605472),(1455,130306826453197),(1456,120407261962379),(1457,563012083009781839),(1460,8892118861434395500689),(1462,8670987639222433071242),(1463,2271877479334687806636249575604240),(1464,63228026224710),(1467,111606604980306),(1469,1085497266461343889),(1470,1468221862537969736),(1471,121510666248348),(1472,15089945614031377539106),(1473,30238717501454),(1474,936862529195171882),(1476,76171477202680176610246688),(1479,623997044324487280414646984908),(1480,932353985255563403),(1483,127007486197895),(1485,990912328840241299),(1487,113812741750816),(1488,62128313147424),(1490,100616052662425),(1491,111611974123661),(1493,1135007172125237302),(1494,6973711533054328791094),(1495,6936818045462168944774),(1498,4462667441652123926058495919726737),(1499,8855256858896579870752),(1500,6715263409560431804448),(1501,123615100291544634567647238),(1502,68727597342752),(1504,14315123789751940145186),(1505,122407096840658888262115334),(1506,55616380669045303061651592),(1507,14905419600110645796898),(1509,102816485294234),(1511,1139547610761617589),(1513,1049465718582927530),(1516,1085495617328111782),(1517,87421510426771),(1518,120407194804371),(1519,1085495618804785327),(1520,1035927981598785670),(1521,139102986346675),(1522,109413152407687),(1523,124807925784691),(1524,120960977551507),(1525,120411087610010),(1526,542281213413427157804422217866),(1527,1116992773347541015),(1528,6899902026121131114550),(1529,8670987648019868237962),(1531,16107626608),(1533,1049465169229701254),(1534,1040428282691272873),(1535,103366643761299),(1537,544755278406032920444406988938),(1539,8523422703179605336209),(1540,86871888756769),(1541,9335079442422691332250),(1545,8412557572458780418214),(1546,11745443879),(1548,98416425255046),(1550,247607956904198815313656274958),(1553,96217066455174),(1554,119856968712225),(1555,32438814482449),(1557,9335137998015349252265),(1558,517946396499173414),(1559,508936997617008665),(1560,29922832695026112912244742),(1561,111607611670570),(1562,8855139785649448001595),(1563,562982392168710161),(1564,120410684514451),(1565,1139531115805270173),(1566,100065759912075),(1569,1135039612953682121),(1570,1058470171944280203),(1571,1085493967926673542),(1572,8043496572600890507354),(1573,1053963823470960778),(1574,128108541304966),(1576,126458401448070),(1577,87971601817739),(1578,896316393150300294),(1580,8043708259925788049435),(1581,927828394320977935),(1582,355810211233259542),(1583,62128313196576),(1585,48384014999583),(1586,7600896314770914394139),(1587,8855274911783164182555),(1588,68723436568618),(1590,837768498281513018),(1591,986376289995923603),(1592,8855085735302731653134),(1593,8412539555311223431340),(1594,63228093358106),(1595,16711598134),(1596,1058449279075737739),(1597,7674638256168789745799),(1598,810742502202261534),(1601,9298244509318241452204),(1602,102815008759955),(1603,132502896615590),(1604,986399381686542483),(1605,102816753819818),(1606,121510666330258),(1607,837765749569536138),(1608,9335169526511208620205),(1609,1139539913509036205),(1610,102816082665626),(1611,138553096110173),(1612,1116978479696125980),(1613,76170370253894175802261518),(1614,981886983817895994),(1615,1139543212648366256),(1618,481935193277063238),(1619,1053944578930204827),(1621,986391685037899935),(1623,806231754809622662),(1624,9335151511563211866284),(1625,1139513522210095274),(1626,71032730812578761746538634),(1627,91819959640199),(1628,1058470170803527855),(1629,1058448728514551943),(1630,8855491084563197567006),(1631,9150666024530091565088),(1632,127005405601927),(1633,96768768680071),(1634,96768768532615),(1635,16711401502),(1636,1085496717980590253),(1637,5368971289),(1638,32989040082969),(1639,1139544862318485692),(1640,136899801301022),(1641,517946396431818774),(1642,8634058098081557733406),(1643,481935743771074586),(1644,1085492868750647441),(1645,990912328639144093),(1648,1135026963468754974),(1650,15053101674829869383732),(1651,129207314809039),(1653,3691380761),(1654,63228093358154),(1655,1116992773347287094),(1656,1117024664621293736),(1657,7305734908138730094727),(1658,16644243545),(1659,1116979579207753758),(1660,8043600158138682769478),(1661,113259898937422),(1662,128653061865561),(1664,100615917871134),(1665,127004197142558),(1666,15637799081),(1667,1053962173465305226),(1668,9298280541963685331113),(1669,6936818041062713122950),(1670,36271648783040158756298792),(1672,1080977172481056822),(1673,111611974221965),(1675,7600878300365559554063),(1676,123616354679158742280585245),(1678,3959816221),(1680,1116994974383554617),(1683,87421443252359),(1685,8389328925),(1686,8120664089),(1687,1080994218401956011),(1688,1582191371073917348503010435743750),(1690,120410617364573),(1691,1058471271456170138),(1692,9298086833846011641903),(1693,9150310227519171952656),(1694,8892389116447922110639),(1695,623996742093032377854448730280),(1697,11812593703),(1698,6107160601),(1699,9298194907592080949304),(1700,74962293209725405503029423),(1702,76473192009125538680750227),(1703,8634112174271025463430),(1704,8634112168221497196715),(1705,936862528054116378),(1706,824246153520562329),(1710,1026919682832433320),(1711,6789226075725204021383),(1712,1116991675178483832),(1713,129208052998283),(1714,481939042305957930),(1717,103366643605651),(1719,124806650757288),(1720,8412557571359201657000),(1721,1026919682631073959),(1723,126456052301847),(1724,9150404784419448447030),(1725,65893947393870761792094364),(1726,5903665253400881897533),(1727,123615100178952994481725446),(1728,990912328102273181),(1729,72542264354729364227014685),(1730,132502896590993),(1731,68916852234211894783967389),(1733,34155844162791870029905949),(1734,1080950782457413665),(1735,544998782937538582),(1736,32438814613536),(1738,62129655382063),(1739,986372986695319574),(1740,517946396499173398),(1741,1139513522210095258),(1743,1139514620849135674),(1744,1053941280395296874),(1745,83572547854352),(1746,1026919682631098536),(1747,927840490828922958),(1749,8043618171432110120974),(1751,8633913996085943459883),(1752,8043483057952845250653),(1753,8633913992795529773191),(1754,136349106503713),(1755,97314899681312),(1757,126455918198952),(1758,111607678853162),(1759,130305751867434),(1760,1085495067438088337),(1761,355825057190502431),(1762,30790016876575),(1763,136123914136696357036982884273683326713862),(1764,62126433886240),(1765,32989040074777),(1766,32439284318227),(1767,25840603807761),(1769,9298212913740494864432),(1772,8634062628076712550547),(1775,563013729122656301),(1776,14942425704639981224002),(1777,102815075917981),(1781,990912328505090187),(1782,66525755678752),(1783,544999332492484681),(1784,2028374673607216617579044183277602),(1785,846779546430816403),(1787,102815008792721),(1788,720663362091032723),(1789,1058466873409659027),(1791,100617126535303),(1794,824246153520488583),(1795,117570471193471488694116358),(1796,4026990623),(1797,1085496717511073962),(1800,136349643145248),(1801,117570471175457090184601610),(1802,9335137998015349260457),(1803,139100838273117),(1804,55011954670742183938793606),(1807,50033282474013),(1808,112434676557185976996626482),(1809,10884029392041627942946),(1811,1139543212648267893),(1814,563012079788089376),(1815,824252750724522122),(1816,544965794837422121),(1817,16624574905800796888358939),(1818,2028436574840827119644608366379039),(1820,481918149437308975),(1822,20605468108576883489900163417705349154),(1823,8194393096125310387352883786219554),(1824,122406174417886809864421391),(1825,960671695807917995167299452962),(1826,517963986671624203),(1828,1139543212648169648),(1829,8670996659618042208395),(1830,129206173704365),(1832,13893214406),(1834,1085497268072161425),(1835,139104597016669),(1836,112434676561689027270869044),(1837,1085494517279621265),(1838,1080947483117223969),(1841,9298240006262598221958),(1842,1116992773615460380),(1843,9298140897929844932640),(1844,544965794635972625),(1845,262473514573408822846990909467),(1846,9298276019117369720864),(1847,1085494517682217105),(1848,548886),(1849,11812519982),(1850,66523205206033),(1851,68727262109756),(1852,6789090952341407989849),(1853,1135020366264647741),(1854,1115127104275570395223909618900013957127421958),(1856,136349106249744),(1857,126453501534287),(1858,136355548889177),(1859,1117024655157493777),(1860,1002758937318736161087940681743),(1861,8120926240),(1862,819742553691848843),(1863,9298140900131283918875),(1864,1121528812259319953),(1866,63228026077206),(1868,43433863667737),(1871,414381197456834591),(1872,564566551271195428713596698780),(1874,2028471244113508813980457727442973),(1875,1116992772810154000),(1876,9150404794860983148576),(1877,66524480462880),(1879,1062978719373934731),(1880,1135026962529230864),(1881,995410430440046736),(1882,9298239962829606486048),(1883,581900130816564151434351984796),(1884,15052993575241854238749),(1885,9150404802557564420126),(1886,1135026963334766624),(1889,2250768515762013560846),(1890,8121000024),(1891,563012083009536042),(1892,981884780364947479),(1894,1468222412025290758),(1895,50032946708506),(1896,16616688715104353277841031299877453839),(1897,9298239962825848381472),(1898,309515236398254127625273671714),(1900,58830449418317),(1902,1139543212647948381),(1904,544997681010171936),(1906,7674566196924947456136),(1907,10470162465),(1908,63228025741338),(1909,6678437511146383753354),(1910,614066924616559864928273309728),(1911,8121024567),(1912,68727195000906),(1914,75264524628591471295561904),(1915,9150404814659709632569),(1916,123616354661145993307029538),(1917,87421711687819),(1919,75263491412736369298186390),(1920,1139540462795194525),(1921,9150512885655724064800),(1922,517967839324758071),(1924,9150427321111833264248),(1925,9298244509318241558704),(1926,122407096840672632358789126),(1927,481935193410887691),(1928,1026919682966642856),(1929,3948013104425213583391),(1930,265729972281516046),(1931,8121122872),(1932,9150639005135377129515),(1933,132506654728361),(1934,8855491099955487432747),(1935,517963989624741919),(1936,32437673631766),(1938,131951596797985),(1939,10604445729),(1941,1116994972370542650),(1943,1135043455740772441),(1944,1135020366264770638),(1945,65892213210749708293578784),(1946,1135039057962598493),(1948,138548666663001),(1949,15436283993),(1950,1080949682677350433),(1951,71032730817082911062605962),(1952,9298086840442343325728),(1953,68727597170717),(1954,8855279415932480438384),(1957,9298244509318174343337),(1958,131951999451169),(1959,68727060914193),(1960,4612231017211802509341),(1961,8670987639219748421766),(1962,1121499673859096746),(1963,9298086840444423700512),(1964,131951596798041),(1965,131954684067921),(1967,85772108242972),(1968,9150512881256066572303),(1969,1058472920723611783),(1970,981870490338172944),(1971,130304208887976),(1972,842260551895662620),(1974,76170960693846110863327258),(1977,1035947768780881942),(1980,842273747645841542),(1982,414381199000559647),(1983,9298140877040802046033),(1984,128652524994593),(1985,1116991675178483801),(1986,136351924822074),(1987,1117012562409136157),(1988,8486213928413384933398),(1989,119857371365409),(1990,10671570967),(1991,128653464518689),(1993,1135033558055477280),(1994,62125561430054),(1996,126454038732857),(1997,102264782405665),(1998,824246153520504977),(1999,100615985504289),(2000,114363102224523),(2001,842260551761551505),(2002,15436218401),(2003,626472622171585122908306514120),(2004,1085468127255675049),(2005,76473450479738993235148974),(2006,626468388938715869480406302854),(2007,9335137990317962666160),(2008,8855419042361449373723),(2009,128653061865505),(2010,50582836740113),(2011,1080983771161509969),(2012,16175112241),(2013,132502896558225),(2014,1139543212648112304),(2015,1080977170870444062),(2016,117270269065076169429549090),(2017,62126433959983),(2018,131951865233441),(2019,1116992773346951200),(2020,1080947479627366479),(2021,1116992773347049504),(2023,8892168412026620747834),(2025,62128581246993),(2026,132502896582791),(2028,842269349062525062),(2029,96218676396064),(2031,76473708761182573486997692),(2032,11812552750),(2033,562999986166915101),(2034,8486322025807343845510),(2036,62127574745120),(2037,50033081294880),(2038,117570803266390011985125382),(2039,517946396431958042),(2040,127005338452103),(2041,13355335702),(2042,2028382101852062818125846870835234),(2043,716158662750683281),(2046,2028404386284037909953523109478414),(2048,481917599077490714),(2050,563012078982660125),(2052,1135037413930401981),(2054,63228026109978),(2055,4612167936026800947247),(2056,10604183582),(2057,132503030800430),(2060,1085494515534741673),(2061,9187505471138766872729),(2063,9335174029561348718773),(2064,8855274888140710928435),(2065,87421510426759),(2066,8892357563211104788655),(2067,9187577554574280925337),(2068,11409866798),(2069,59927343505434),(2070,1035927981263085614),(2071,9150287688078612226075),(2075,1139535512979595432),(2076,486447589735653418),(2077,68915745429563624255717533),(2078,8117414156033902870561),(2079,517972787127246874),(2080,70730204155713530599227418),(2084,1837523629521862722),(2086,1116979574375448606),(2087,76473745654670720771915854),(2089,1053969871657287846),(2091,1058470171138973835),(2092,126454038192151),(2093,76473450479740094760231119),(2094,65289410679054060817121415),(2096,129207314800841),(2098,129205167055017),(2099,1121530463204606041),(2100,9335137998015349202993),(2101,596756014607177867081553363110),(2102,83572548116496),(2103,563012083009585199),(2104,247614909260764835951126069254),(2107,1035914781015793679),(2108,702640715096104976),(2109,1062978719843836079),(2112,10738720915),(2113,8634058125025498710151),(2114,8670902060383414247575),(2116,126457729998987),(2117,8744698040578771058832),(2119,851283145722814619),(2120,819742001720664094),(2121,100615985512583),(2123,846779544954421395),(2125,33853797089752859659329570),(2126,282270278373164888426541211677),(2127,11745411121),(2128,1134992878205534240),(2129,1135026963065995296),(2131,1116992773749678110),(2132,1117024661197946937),(2133,9150666037728257966112),(2134,563016477834666016),(2137,1135026966689980494),(2138,8855364983772758269967),(2139,262473514573408822846990909450),(2141,1058470170803470504),(2142,1035927980054610002),(2143,1080966170586767418),(2144,1035927980457263186),(2145,123315045737118949758746656),(2149,1080950781652107297),(2150,68727597654096),(2152,517963989893210143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x436234810d10bd 0x317c431840f10bd 0x5a427f810d10ae 0x22c22f410d823a) (w 0x15b41d986db0d02 0xf8c1ef851f0746 0xc4c33b408b821a 0xbb4098865306ea)) (q (w 0x1b840388912823b 0x1dd437f811d01d2 0x7c1ff87330e3e 0x2b3425b8b710a8e) (w 0x217a08ec5810afa 0x2164401885708c2 0x40c0458853023a 0x13fc542851f0d3a))) (q (q (w 0x5a442a880d10b6 0x20e422383e307be 0x2482045c10d10d2 0x216435d810d0832) (w 0x13fc0b4808b14f2 0x4742b5808a823b 0xf8c1ef851e8117 0x123c42b411d821a)) (q (w 0x117c2b385810fda 0x13fc08e81c90f16 0x6a408683a302d2 0x50c0a3880e823b) (w 0xb3c0e48bb518f6 0x317c24788630f16 0x1604242857d0a8a 0x215a098c4ff02d2)))) (q (q (q (w 0x22c1d181311562 0x4341f183df0a3e 0x13fc0b48581090a 0x1c7c7f6900c8263) (w 0x4bc1ff801f01ba 0x33e456689130a8e 0x15f42c0813110b2 0x2154406885b09fe)) (q (w 0x1fbc086844702d2 0x6cc086c11d10a6 0x305419a408b8116 0x27a47f783c10476) (w 0x2c4181411d85d2 0x2c61c3817b0632 0x4c60b48bb710ad 0x22bc456834f1461))) (q (q (w 0x194a0d4c0d9159a 0x2b343348a31065e 0x1ed43e287c3096e 0x53c379432f8f5e) (w 0xe8e1c98e3c869f 0x103e43b8e1f0fc1 0xcdc29789090935 0x111e0a590968833)) (q (w 0x35cc64282fb0791 0xe3c1d68d9f1dee 0xd3c1b481dd088e 0x1a64348820b042a) (w 0x202a22cc90705f7 0x2534806877b084a 0x3aaa22fc1190296 0x36dc1554461871e))))) (q (q (q (q (w 0x1a6417d81b3092f 0x117c0778b5889a3 0x6840cd819d027a 0x22b228dc699069e) (w 0x408c08c8153207e 0x235c7e38c850ef2 0xd3c28d84d1113a 0x1a4422c82ab055e)) (q (w 0x25ea268c69905f6 0x146e0a98f0907f2 0x25ec45683eb1d29 0x147628d819f01a6) (w 0x231c2b08c0703a1 0x33c228fc19b190a 0xfe42d886390466 0xecc28f423392e6))) (q (q (w 0x146c0cf8d0b0a3a 0x3f64348834f1186 0x42040d084968a37 0x13441198fd90a36) (w 0x11642c382ad0556 0x1a6434881b305f6 0x6841e442fb8312 0x425c8408455071e)) (q (w 0x8ca22cc14b190a 0x11646118cc1042a 0x1a641a786910b0e 0x16ac69e83048467) (w 0x9744838ff118aa 0xe3c7e544598d32 0x8ce22c8232892f 0x116622a8c8503d9)))) (q (q (q (w 0xdfc0cd81a10792 0xaac40b82a9042a 0x53c0f642a9871e 0x22ac64280ef0336) (w 0xf1c1e584550342 0xdfc7f88c2289a3 0x134228dc14b029e 0xaa61c782a9055e)) (q (w 0x35846ae8aab0f71 0x82c41782aa8a3b 0xaa41de81c30a3a 0xe3c28d819b0342) (w 0x6840e18fca8553 0x6d228dc13d0336 0x6cc1e583c70696 0x159410582ab055e))) (q (q (w 0x3ee445d41b58a36 0x41ec6d081a3078e 0x35846ae8ef70b3a 0x6d60da88371ade) (w 0x116422f8a810791 0xabc1558817042a 0x1cc4302445989a2 0x3fc40ee445f8b0a)) (q (w 0x9744838c79088e 0x8cc22c81b489a3 0x7720dac2a909a2 0x39b2223c215088e) (w 0x30f40d081c3038e 0x111c4a7814f0336 0x11666428eea888f 0xcdc45682df1479)))))) (q (q (q (q (q (w 0x16c42d981b30d56 0x33d456684fb07d6 0x13442c3845908aa 0x22b222cc2ad04b6) (w 0x26fc41f8e7b084a 0x4f40d090410636 0x67c0ce811902a6 0x146c06984588a37)) (q (w 0x111c15582af09a2 0xd2c7c18a30888f 0x116640488371ac2 0x146c6b5802903d1) (w 0xaac2d8825b055e 0x11641058d0513c2 0x13442c381b5088e 0x6d617d82330552))) (q (q (w 0x8ce0c486990d22 0x27a463a86c10ca5 0x1fea154c2e9096e 0x14c417dc12f0336) (w 0x7e485d8421088f 0x24fc2a281f30b32 0x34c222cc8a310e2 0x5c052842b010a)) (q (w 0x23dc7be8a97122a 0x2ec63e83cb0afe 0x220440e84690336 0x116445b81f3071e) (w 0x21c40b881731146 0x7e41dc85690a8a 0x16742cf86d703ee 0x111a042c291127e)))) (q (q (q (w 0x22dc0428893084a 0x5c40b988a308b2 0xee42b4854510e2 0x167c36b81f703f2) (w 0x25d2042c93f0b3a 0x22dc042818905f6 0x5cc2b488a308b2 0x7e443883b902e2)) (q (w 0x167c36b838f03ee 0x419a042c93f0b3a 0x166c1e4857d0686 0x6e449f8545071e) (w 0x167c36b83b30fb6 0x15f205dc0850b3a 0x24fc2a280bb1f06 0x1b5c1d987db0372))) (q (q (w 0x7cc042859d0b3e 0x36ea042c1f703f2 0x7e40f981f70d22 0x7cc0fc8dba8177) (w 0x1a6477b417183ee 0x21441b81711462 0x7dc0fc8f831186 0xd740b8408583e6)) (q (w 0x1b7a042c0bb010a 0x57c02140bb8a8a 0xd2c283896a82e3 0x7ce47e857e82e7) (w 0x13e20fbc49914b1 0xbee40281f98a0e 0x18ba215cff30905 0x242443b4447890a))))) (q (q (q (q (w 0x134667a84f888b3 0x146e25780d30d26 0x12bc27c86931f05 0x3cc0f681eb03d2) (w 0x146e05c80d30a36 0x120a28ec4cb0bf5 0x2e428e451f8876 0x13f228dc51b0a3e)) (q (w 0x146c06983eb095e 0x1e646e787fc8a37 0x304c4d0451d81a6 0x147e04286b9204e) (w 0x3ec28e818917b2 0x2d240808027000a 0x12b44dd867b01f6 0x39444ce84c907c2))) (q (q (w 0x146c05c81010052 0x34142e7451d810a 0xc0a28fc0050a3e 0x20b44c6826503ea) (w 0xeec0768ed28a43 0x1ae48138343020e 0x6840e48f88820f 0x173c4398363022e)) (q (w 0x147c0c48521020e 0x138c28e84a51612 0x34c264867b07c2 0x26ec0108027000a) (w 0x120c29a8539133a 0xa472880fb1692 0x21428d80b90202 0x141c472410787ca)))) (q (q (q (w 0x14760fc88d68777 0x13e410b85070ed5 0x121425780d3020e 0x146c05c8101133a) (w 0x255c6e48c66820f 0x7240c48521031a 0x2ae411a8d050652 0x16cc24284a519e2)) (q (w 0x1afc1b94329882e 0x91417485df08ca 0x13e44a183bb1f0a 0x18cc0c485210daa) (w 0x147419484ad17be 0xca61ae84170d22 0x8d42528c031811 0x137427183290342))) (q (q (w 0xd7420b84c90cf6 0x14d408390530d22 0x120c72884210a72 0x3ec25780d3133a) (w 0xa44dd8027000a 0x3ee28d80b90202 0x120a083ceb10afd 0xf9417d4235888a)) (q (w 0x2304838432981a6 0x152409681291062 0x39c429685330a0e 0xca400980d309f2) (w 0x40401484830842 0x132c1f284af0a36 0x22b2194c0b901f6 0x34c1f2832903f2))))))) (q (q (q (q (q (q (w 0x12bc05c80fb0996 0x2144d6899c81f7 0x2004853890883f3 0x344c5958ba68653) (w 0x129483684f88a3b 0x8ac55c451f895e 0x200c29a843909ba 0x152623484cb0992)) (q (w 0x11a40fc84dd0455 0x159e29a8c8c8aab 0x13422a4c67b0a91 0x5fa268c4af01a6) (w 0x369428e810b0756 0xab4643819b1faa 0x14e44bb81891342 0x3944271851f088a))) (q (q (w 0x9c01481f9133a 0x34c07e8c3d0ace 0x21428d80fb0172 0x6240e58d968217) (w 0x130431c82ab0a42 0x129422286b90a72 0x155472884dd09c2 0x9c01481f9133a)) (q (w 0x2e406980fd187a 0x42c1a184550a36 0xf94268410b8a36 0x10e405c817f8996) (w 0x2cac850410b8216 0xf94264854912e2 0x14e424084d1090a 0x30f401480fb088a)))) (q (q (q (w 0x42c05c851b01fa 0xf8c21984c68217 0x42c21c817e8397 0x3f4a085c0b90396) (w 0x1e2c42c87cf0a9a 0x3e0c27c417f90c6 0x7ac0f481ed07ca 0x34c21c843d0996)) (q (w 0x42c07780b9095e 0x12142a041f981f6 0xd741f28adb055b 0x111426383e10996) (w 0x70c0fc80b90396 0x15c0cd80fb0216 0x2e407d81cb088a 0xad418741cb83f2))) (q (q (w 0x66c40981c70022 0x14e40c481df13fa 0x72c21d8c191846 0x3ec08580b901de) (w 0x7e60e1819a8023 0x10ec29c80110ee2 0x2e408580ef0396 0x34c7f9848301f6)) (q (w 0x70c6294011895e 0x72e265835c8217 0x66c0e585390855 0x440d084af01a6) (w 0x72e05c80fb0eae 0x3ec07783e519e9 0x132c25780d309f2 0x14e40cd442b8172))))) (q (q (q (q (w 0x72c01484830856 0x72e00881a101f6 0x34c7f981a11721 0x4407d81cb095e) (w 0x1aac33483ba8023 0x175c14e40fb8d4e 0x6a40b48e668397 0x2141f441a9865e)) (q (w 0xfa60428940865f 0x22007c085001d 0x2145c74009810a 0x10f60428b0c8857) (w 0x2c8a263c0851611 0x2145a444cb810a 0x146e0428a3489a3 0x103207fc08501fd))) (q (q (w 0x21440f440d810a 0x147e04286c48a3b 0x302a290c08513a1 0x2144d64539810a) (w 0x15560428d708a93 0x36922b3c08514ed 0x21455a456b810a 0x15c60428fa68adb)) (q (w 0x406a2c6c0850eb9 0x21466c4599810a 0x16760428d5c8b37 0x291a2cfc0851d41) (w 0x2146c345bd810a 0x171e042903a8b87 0x3c422e7c0851435 0x21424f45d7810a)))) (q (q (q (w 0x1816042905a893f 0xd82319c0851c95 0x2148274361810a 0x18ee0428c728c6b) (w 0x41aa33bc0851ae5 0x21477a4679810a 0x5ae042816a8cff 0x4092340c0851511)) (q (w 0x21460346b7810a 0x1cc60428a928d8b 0x13b23aec0851a6d 0x21409244ed810a) (w 0x1dc60428d48824b 0x172a114c0850451 0x21406745cb810a 0x1ee60428888819f))) (q (q (w 0x34fa042c085010d 0x22341c34087917a 0x11da3edc38f0782 0xd743fe44778b5a) (w 0x1e9c3108d8f0b5b 0x2344c347ed8656 0x1fee19883cc8fe7 0x13dc34885071115)) (q (w 0x2c4a1e7c3d3079e 0xf4e1cb89290b9a 0x3aac157838f0109 0x220a40bc34b079a) (w 0x16242e543cf879e 0x207e8308520903b 0x2c022b0c561098d 0x5540ee4827872a)))))) (q (q (q (q (q (w 0x35e1088c4501ae 0x776039812d031d 0x2bf241bc3ab1be5 0x20e635586a90cda) (w 0x2c3c21c846319cd 0xac415986f088c7 0x212629b89d8907f 0xc0a42ad0771129)) (q (w 0x2f2c2ce485d97c6 0x21c612e9065192a 0x2a1a440c5370db5 0x220e2a287a719ee) (w 0xbca444c4f109f1 0x2e0c19d8dc5008a 0x237a179c3cf151e 0x160453c857d1efe))) (q (q (w 0x3d6424c906c9117 0x218a445c88b2146 0x7ca20cc9090832 0x15340f9c3cf0786) (w 0x223615e82c10e4a 0x9dc15b82b31661 0x228e09c819e9127 0x3eda0d8c1b11045)) (q (w 0x22de2be85810a9a 0x22f644c89b11211 0x7543fd885b1839 0xf3c62e807d053e) (w 0x2bbc26a84569187 0x3b841a390ab091a 0x115e45e890910be 0xf3c03d80750dc1)))) (q (q (q (w 0x122c0258e1280f7 0x115c46544d5879e 0x231e5c1886288af 0xcd4709830b0dd1) (w 0x231c14b80710672 0x32fc4df82b10566 0x237443188291172 0x2c0a185c3cf2152)) (q (w 0xa5c17948c7838a 0x3940c883cd00ee 0x644744818c85e7 0x6c58348ed879e) (w 0x13f428280450252 0x12dc5668191031a 0x2c6c1374915879e 0x24fe13089c09243))) (q (q (w 0x41b24a0c1c31cd9 0x253e8508f57091e 0xf6a4a9c9191139 0x15f424481dd1c26) (w 0x32924b1c3cf0b02 0xf3c2b983db0802 0x13b649084ec92cf 0x2486547811910e1)) (q (w 0x25b600485551965 0x3c524c7c89b0791 0xb9413582211da2 0xdd41bb898f058e) (w 0x200445c8829031a 0x363444d87e110ee 0x27c2fd82c7879e 0x50c0aa814d0232))))) (q (q (q (q (w 0x4646c68a8e933f 0x218c0a1814d1002 0x214446f499f933e 0x6bc755889b072e) (w 0x21dc262899f1002 0x151417f49a391ba 0x13144cf853d134f 0x267c4288fc507ca)) (q (w 0x31bc79249a9898a 0x237c1cb83c90342 0xcac43b90a91352 0x17ec43183e51346) (w 0x195c52088429347 0x13142a189a3000e 0x162a2a1c00b133e 0x195c421854306ba))) (q (q (w 0x267c00580071346 0x1d9c2dc44c5898a 0x13ec23785808a87 0x26a67ac8fc89347) (w 0x151434881af05fd 0x232c0cf88010a7a 0x267c003800b1832 0x319c16342ff817e)) (q (w 0x200485a8b82858f 0x26ce3488e84935b 0x15fa4e4c4af18c6 0x15147a689899312) (w 0xfac4d984fa93a3 0x3944e489d513a2 0xe3412882331002 0x218c262899f0522)))) (q (q (q (w 0x267c206423385fe 0x8cc17f898c9367 0x267c00589b30872 0x2c5968f3e8467) (w 0x10324d9c4af098a 0x2f229ac99f0a6a 0x237a05ec699000e 0x274629c84cb186a)) (q (w 0x23744e9c48514b5 0x27441f986910902 0x21dc4cf853d0a8a 0x1afc36f88de93a3) (w 0x199c21085df0be6 0x12bc29a86530a7e 0x3c7471c838f13a2 0x21dc174899f11a6))) (q (q (w 0x281a29ac189098a 0xba44cf85351366 0x218a29ac4c510ee 0x272446549b397ee) (w 0x67c4008bf710c6 0x232a4e4c99f0172 0x1a6406445358a6a 0x218a4ebc69313a3)) (q (w 0xcea29ac0bd0a6a 0x34c4d089dd83fa 0x2724503800b033e 0x21dc1748535133e) (w 0x6bc0c84535898a 0x1ba4703833b0032 0x22e44148347068a 0x36641e788771002)))))))) (q (q (q (q (q (q (q (w 0x281c469824105d2 0x34c1ba837310ee 0xe5c29a84c505d2 0x267c4e4885111be) (w 0x3546cc49ed90ee 0x30406387bf0692 0x200443b84c513da 0x267c4e482ff0a6a)) (q (w 0x3a1439386a88183 0x30416340d591ba 0x306262809f0a6a 0x30606080bd10c5) (w 0x3045fb82331195 0x267c17f83868183 0x1a4c4d389d48467 0x200462e80e510c6))) (q (q (w 0x1efa163c0c11132 0x3ac29ac863199a 0xb1c4fe894b1c5e 0xb1e119838f0016) (w 0x68479289491e99 0x2fb40c442c7858e 0x267c060800b058e 0x36344d689b2858f)) (q (w 0x1c9e26c81890766 0x25264318d8d1705 0x2f141a1836301a9 0x7bc0f884c5077a) (w 0x2e439380398072 0x42d474c87bf18e2 0x13640c488010466 0x267c0608899058e)))) (q (q (q (w 0xc5c1d5894881ab 0xb1c05c8233000e 0x62485a8801133e 0x9641c641ef8182) (w 0x136406a81ef1176 0xebc4f940d5933e 0x9ac2ef431783ea 0x8845b784710bfa)) (q (w 0xa4451d819114d2 0x7bc3f08d8d1d6a 0xc5c45d83070756 0x22e441489df11be) (w 0x39427e88d30466 0x200406a8bf710c6 0x30444c82c7095e 0x15943ce40d5933e))) (q (q (w 0x22644d68a690312 0x1efa0f7c80101ca 0x432c1d980391b96 0x232c06a81ef1b1a) (w 0xe3c4008bf710c6 0x30416380b90466 0xe617f82c71872 0x1e437687130405)) (q (w 0x31740c681910256 0x87c0d780d5879e 0x20a404f83370676 0x21dc17480c11132) (w 0x200407284c50072 0x8ce4eb886283df 0x2720f7c00703de 0x15a40bd409d878a))))) (q (q (q (q (w 0xe3c06381c311be 0x21dc1e4898f1252 0x9ae4cf81ef0072 0xaec2c08ea50afd) (w 0x22e44148a011a3a 0x71c3f083cf0f3a 0xd141a381990386 0x21dc0608a7d04d6)) (q (w 0x267c0f780eb0072 0x67a060c0070466 0x8ce0f7899f01ea 0x304119849b124d) (w 0xe6262803910ee 0x103a060c90b0afd 0x3aac46e83e5096e 0x1c7a288a91136))) (q (q (w 0x4e47e288630072 0x15f205ecbdb017a 0x6ea119c90b1e7a 0x12bc59641bb8692) (w 0x6c61a481b084d7 0x218c05e87bf0fc2 0x622163c8a317ee 0xc5e1e682ffa13e)) (q (w 0x2cac3ce8e5d0376 0x6c419c87e103fa 0x8ca0d8c7bf0692 0x2f40d841bb9eb2) (w 0x3d443180b501a6 0x2aec48540b5858e 0x3c9453c857d11be 0xe445482fd0363)))) (q (q (q (w 0x2f47ac80b510ee 0x2b3432b81b08467 0x1c7ac82330936 0x2f401c88a90016) (w 0x29fa05ac0b510ee 0x366443b40bd89fe 0x109458e8d648363 0xb1e1e789928467)) (q (w 0x1bb21b1c3cf0dcd 0xf3c377440f879e 0x126e1e78abe88e3 0x1cca125c3cf0495) (w 0xf3c38f44c5879e 0x17f61e787348acb 0x1b82373c3cf0e11 0xf3c37246e1879e))) (q (q (w 0x1bb61e78bc28dcb 0x35fa377c3cf1775 0xf3c6f04709879e 0x1c9e1e78dc68e3f) (w 0x384a399c3cf1c81 0xf3c2dd4735879e 0x226e1e78e068b77 0x3ae2303c3cf0c0d)) (q (w 0xf3c09b48a3879e 0x22ee1e78f0c826f 0x3072493c3cf1b15 0xf3c2884949879e) (w 0x264e1e78ffc8a23 0x39f24c8c3cf1321 0xf3c71a499f879e 0x26b61e79048934f)))))) (q (q (q (q (q (w 0x34c2395c3cf0e55 0xf3c84e49b3879e 0x23f61e788fc9393 0x430a0b3c3cf02cd) (w 0xf3c11249d7879e 0xb5e1e782d6844b 0x5f21e8c3cf07a1 0xf3c76a417d879e)) (q (w 0x137e1e784de93bf 0x106a1edc3cf07b5 0x60c1ee43cf879e 0x58e0b182c487bb) (w 0x1caa20dc78710e1 0x2b412a41a5834a 0x95676183ca815b 0x4224423472b831e))) (q (q (w 0x1a642fd843b0016 0x27b608f83768f0f 0x10324f7c43b0819 0x1b8c24185af13ca) (w 0x235a2d7c43b000a 0x23644308875215a 0x27ce59c880693cb 0x27d621d80050dc5)) (q (w 0xcea4fbc14701d9 0x5444fb49f985d6 0x14844f949f793de 0x18cc2c18655095e) (w 0x6244a882e90ffe 0x121447881190b5e 0x1e1c3f789f708fe 0x1fc40a387c70876)))) (q (q (q (w 0x340c4f7815702a2 0x27ce4f789f502a2 0xdda4fdc35d13e9 0x2a3c6d78853138e) (w 0x2c29083e90cf6 0x23c408c85af0312 0x1e1c21d89f313ee 0x19ee4f7815713f6)) (q (w 0x214c434839d06ed 0x2a3c0c48daf0f9e 0x51c08c85af0cf6 0x27bc4f989f702ae) (w 0x16a431941478f0e 0x10ec4fa8483028e 0x51c6fd8f52828f 0xe765f4814703c6))) (q (q (w 0x2bf221dc5010495 0xf34244831304e6 0x246435486ab1c12 0x6bc40345a9835e) (w 0x18ce62f88de8b5f 0xa7233dc6e10ac9 0x15fa3c3c2b500de 0x114427849ef8896)) (q (w 0x192c35444f187fe 0x268c0c8464b8696 0xe941ab86e89347 0x27ce5de83cb079a) (w 0x27d63fe8965031d 0xf241ba83431335 0x43c117859c9337 0xe3c205410f8556))))) (q (q (q (q (w 0xdcc0258374845f 0x27ee37086e893ef 0x308a4feccb71845 0x281662989112102) (w 0x1fc2463c0eb118d 0xf041b94a07835e 0xf2a504c2e91b32 0x13f20bec3a702fa)) (q (w 0x97c757452b8a56 0x284e8108862941b 0xc341ebc40907ad 0x285e1e583cd18be) (w 0x7746f6873507b5 0x286e2a58835118a 0x12425a85130cf5 0x387c2be857f0892))) (q (q (w 0x11262a6818f152e 0x21f250ecafd0d4d 0x287e2a2854b04de 0x15fc70481670795) (w 0x2332090c1210afa 0x2aba0b3c3b50a36 0x294c42c451b8a8a 0x121c4f78474919b)) (q (w 0x288609486e093df 0x285a511c2d30b81 0x289e318862f04f2 0xf6a109c2130afd) (w 0x6c2008a2b8dc2 0x4a4294847308ea 0x143c2b2447383ba 0x14a60ee873512c6)))) (q (q (q (w 0xe441c9821d16dd 0x28b675589bf1246 0x194437085970dd1 0x75c174823d0486) (w 0x28d63728738945f 0xb663f382d90fc1 0x62251bc1c10f45 0xd7447949a19342)) (q (w 0x29164ab89e89483 0x291e0f181df17e5 0x2392527cd850311 0xf046cc4185830a) (w 0x19a44da4a5793d2 0x296637885fc936b 0x2522531c2cf0311 0x3bec3bd4a65856e))) (q (q (w 0x1dea534c19901d6 0x349c534813b0272 0x3ecc7c081b90fbe 0x67209dc1a11f1e) (w 0x3fac2944a698022 0x1cb41f84a6d91ee 0x39ac5194a738aca 0x10be096842e94ef)) (q (w 0x178253dc1290319 0xcea542c04b009a 0x34ac4574a8785d2 0x9440c44a898fae) (w 0x8b6116818884a3 0x622548cc950311 0x2b344564a93a0ca 0x146e28d857c952f))))))) (q (q (q (q (q (q (w 0x15f254fc3931fe9 0x24840c44aa58a9a 0x2aa67ed81889243 0x1fc2438c8710311) (w 0x153c44e4a119422 0x22b446b880511ca 0x192e32584f89557 0x2dc2352d09b0d49)) (q (w 0x92437043cf879e 0x1142288888956b 0x6442be83ff0036 0x22842c084fb031a) (w 0x13c2444cacd1032 0x15f42c08891102a 0x644022801b1346 0x13ec278c4f9031a))) (q (q (w 0x2af60fe8338956f 0xffc2b7872d07b5 0x1cb62be858116e2 0x3dca55fcab70ff9) (w 0x1b82562c85f01b2 0x32e40c44ac79e1e 0x80c20787129593 0x40344f1818e8e27)) (q (w 0xefc2e649e39d9e 0x2b4e5dc88568b9b 0xf2a54bc64b152d 0x50441b4ad58746) (w 0x2a1e0728a86906f 0x317c56bc507119d 0x29e443e4adb9196 0xf3a570c86d1f0a)))) (q (q (q (w 0x2ba62838a79106a 0x2002579c50714f1 0x2bde40290a712d6 0x1b844d983db1fa5) (w 0x338413f880695f3 0x374071847095f7 0x1cb448a8ecf135a 0x22946bb89149603)) (q (w 0x232a581c7fd1042 0x119a582c89518be 0x38c5634467898a 0x12dc74f83db01ba) (w 0x23e440288d71062 0x14142838f8511c2 0x20a41e788a8958f 0x2c2639688a4960f))) (q (q (w 0x2162586c2250f21 0xf4a587c8610a9e 0x7541504b179c5a 0x42b45084b1b83ae) (w 0x2c0472289129423 0x12dc420885316a6 0x2c0407289149603 0x245625b837d1082)) (q (w 0x240a580c9430261 0x2a3c8204b1d9f0a 0x214c0d287ce963f 0x394764885b101a) (w 0x1522590c3dd031a 0x3e942c046658cca 0x73401f4b239402 0x2b4e4a18ad2807f))))) (q (q (q (q (w 0x1b428384f114fd 0x13c656980e51706 0x13c43f883971d75 0x2c96283806c89e3) (w 0x2cb65778e8b1139 0x2f02597ce2306c9 0x3b144604b35977a 0x1f3c0d28858966f)) (q (w 0x69642d880d10a6 0x11b62bf846d0a61 0x1a640c180ed1641 0x1b67dd806c8a63) (w 0x159c34481f105a9 0x182c38b8085199e 0xf2c8348d608acf 0x159c1c783b5076e))) (q (q (w 0x143c03c867a876b 0xabc2948b5b0322 0x348443d83cd1bda 0x2d4c7f5886f1022) (w 0xede0ee812f0252 0x19ee5a889d91add 0x30ac33d854518e9 0x14a233dc60b09da)) (q (w 0x21bc43d88531bda 0x1cd44b345299fd6 0x219c46b89630d13 0x22d24b3c1dd1182) (w 0x8ce3b485910466 0x2c7a3b4c2e91459 0x1a6423483b70cf6 0xe9450e43b78a62)))) (q (q (q (w 0x2ef41e68ded13b3 0x348443d8eab0cd2 0x4bc5a98e8f1022 0x152c50d8868943b) (w 0x63c0c6846d0e42 0x1a6431183b7143a 0xd2c7648d98876f 0x21b450dc8ad10b2)) (q (w 0x117a1dbc699076e 0x16bc4da85a72056 0x14cc7c784230cf6 0x1dac25b812f1e26) (w 0x188c1db8f8b140e 0xede0c1853108d2 0xc1c163801f08f1 0x21d463688e3084a))) (q (q (w 0x39242e085f30c2e 0x108e43784690c7e 0xa24560850f0bf9 0x108c64d854b14f2) (w 0x84c15782b3090a 0x21ec7f58ded1292 0x251c489812910de 0x2c6c23481830916)) (q (w 0x84e1db818900fa 0x169c3278e270b5d 0x3e3c238875f0b0a 0x3c4c21380e30a8a) (w 0x12dc17881791efa 0x60c1098a070ed6 0xedc0c4807d1636 0x19ac15c820482f3)))))) (q (q (q (q (q (w 0x1d9c2fe87110b72 0xacc00e84710dca 0x10c400f8dc28427 0xdc471f873b081e) (w 0x84c4cb82898542 0x4ac09382b30562 0x27bc245894704aa 0x3e2c43688ad1bda)) (q (w 0x1f458d81791142 0x188c0c183b70312 0x184370417988d2 0x216c4308565084a) (w 0x1cd411942b983ba 0x151c6f682b914da 0xd9c7f5846d12ce 0x63c03c818d03ba))) (q (q (w 0x5e60bc835c8467 0x219c472839713d1 0xc405c810085e3 0xf3a018c1170222) (w 0x5e448a40b99f0a 0x9244cf41018d32 0x30b40708393043a 0x244c4f489bf1fde)) (q (w 0x225c42b89b111ee 0x20544358c59113a 0x227a0bcc1831122 0x21ac44e8857215a) (w 0x3484518887c8493 0x205c429437190f6 0x121448c43b790f6 0x12dc0978d530847)))) (q (q (q (w 0x10c616685c0884f 0x2c4a080c10106b9 0x1b1a22fc63f055e 0x19a41cb845f0be6) (w 0x2464203883888bf 0x14c61a58a9c88f3 0x40443686991435 0x2232080c1af06ba)) (q (w 0xf2419b8aa705c6 0x143c24689bf0a52 0x21ec4298d2110ee 0x21bc408890310d6) (w 0x169e39a86e88a53 0xe4c1c880470582 0xde44d3891311ee 0x219c46e82e906ea))) (q (q (w 0xde609788c11062 0x6c4536851312c5 0x218c41488b92152 0xde404a810106f2) (w 0x5cc42b41b18202 0x6c444c889d06f3 0x6c608086990a52 0x22b4454817310b1)) (q (w 0x40434c81b10a53 0xb0c24c891e8363 0x21ec690896a8c9f 0x6c423489148cf7) (w 0x3e1433d41b18d32 0x4040d885288cf7 0x29ca080c1af0d32 0x64c200801b0a06))))) (q (q (q (q (w 0x112c2a884fd159a 0x64e63a84b70a66 0x6c62468a170c61 0x112e0f385470989) (w 0x18b2080c10106b9 0x3fd2281c5930b2a 0x19ec43b4529848a 0x15464a1896a8a67)) (q (w 0x4ac09382130511 0xac41598b1b0322 0x84e6f689ef0916 0xa2624385590afd) (w 0x1bc4243c51113ad 0x14e21a8c28906a2 0x3ef419780cf09c2 0x24da067c74f010a))) (q (q (w 0x144643e87d112ae 0x84e44f88c50425 0x26bc36385590e09 0x84c1cb8669177a) (w 0x2c6c12a82b30562 0x226c59a8b128427 0x1dc4488815113e 0x9ba109c21300fa)) (q (w 0xafc4ef467b87d2 0x26fc70481ad0a26 0x21ec408886f06e2 0x21ac43e8d2110a6) (w 0x1cee15788c2857f 0x214c3c68817057d 0x6b215fc69910f6 0x26c47538ef71dba)))) (q (q (q (w 0x30ac16481ad879a 0x182c4de82af0d32 0x1caa164c1010e9e 0xabc164818918b6) (w 0x60c3a7860b137a 0x2392164c2bf0202 0x26fc434488d9626 0x223644688e39626)) (q (w 0x936126840f0e31 0x219c47285cd1255 0xba429847199182 0x13c248ac8691207) (w 0x1a6456944f18306 0x247c1a5892a923f 0xb244468719122a 0x1c662ea8699057e))) (q (q (w 0x230441882250f41 0x84e109848a911b 0x84c44888151619 0xafc1648719111a) (w 0x188c2ea81010a4a 0x3f3c70a8c6c857f 0x9a472a83e904de 0x26fc43d42698c16)) (q (w 0x144c1d089d88593 0x348440883710792 0xb2443d887d0cd2 0x188c080885304d2) (w 0x324a134c2bf0d32 0x30ac64f88090b42 0x215c2458189059e 0xe3c29e811913d2))))))))) (q (q (q (q (q (q (q (q (w 0x272c13786db09c2 0x182c72a83e9065e 0x17541e942c98e9e 0x1c6643388e51182) (w 0x31a419884d51c85 0xe5c38c8c5d0792 0x227443388e505d2 0x2dba198c8c11062)) (q (w 0x2c4c49482211bbe 0x21a41cb8669177a 0x30b238cc85b101a 0xe4c1c88b6f043a) (w 0x20d41a580830c46 0x24ac4df8eab118a 0x149410987190696 0x9a416483310baa))) (q (q (w 0x188c34c82bf0106 0x9a416482490202 0x84e0808699057e 0xe441e44269963a) (w 0xaf416085cd1c7a 0x237417489a7056e 0xafe460883110ce 0x1d7c164c5850ca9)) (q (w 0x12bc3ad80130dde 0x319c42885691056 0x20a42ea81830232 0x284c4318a8f0072) (w 0x1a6415f80950202 0x1aec13482130baa 0x2943358b268073 0x226c37085fd031a)))) (q (q (q (w 0x1c41c986e90de2 0xd5c248849500ee 0xa1c5328dc906a6 0x1a641bc40a59212) (w 0x84c01c8899113a 0x237458b88e48073 0x237a15fc8c110ce 0x21a2198d0a91252)) (q (w 0x1a8442d880d05ae 0xe4459742d78696 0xf241748835118a 0xb0416b86291252) (w 0x238c289850f057a 0xcc42468c5f050e 0x84c2ea8699057e 0x215a15fc03904d2))) (q (q (w 0x227c052869907a6 0x22644488815113a 0x84c2ea8039057e 0xb04597403984d2) (w 0xa82052c3930722 0x3f02025c2050096 0x2cdc58d85a91136 0x1cac07182b30562)) (q (w 0x141c03e89a30916 0xe601c835c8427 0x1e437782891359 0x9a60c889a3031a) (w 0x84e2838c5f0425 0xb040398079133d 0xafe4d38191057a 0x299216bcd910361))))) (q (q (q (q (w 0x394325433180fa 0x16a63028ce686f3 0x10e45cb81330739 0x1f940a1875c8267) (w 0x2e5c3bc80e51e42 0x51c21c887b10ce 0x40401c86990266 0x4ce305868a8073)) (q (w 0x11f201cc1af0071 0x15f21f9c3f30946 0x18162a2847d9f0a 0x3a2c4a18a550fc9) (w 0x26bc43446298afa 0x399408f89e905e2 0x18a430246a18792 0xdc2302c6990a8a))) (q (q (w 0x39413446299f0a 0x2304418886711ca 0x1a6431482491d16 0x3a2c59688dc84d3) (w 0x18142b482688e33 0x9a60d785450202 0x219c3f282e9104d 0x3aac5d5460590f6)) (q (w 0x18144ab85110d42 0x39942378f148d43 0x2abc27b89b11a42 0x28e425789190a0e) (w 0x40430286a10e9e 0x11be01c869904d2 0x9045b7808309e1 0x38e46348221068a)))) (q (q (q (w 0xba44d383971252 0x20c443d886711ca 0x279412486231182 0x1da2041c6990072) (w 0x13c64348835118a 0x216c406835716dd 0x42b44948bbd0736 0xc21cdc4f10cd2)) (q (w 0xabc2e084ab0392 0xf2c1a184551dee 0x59c36c838f0792 0xf8427184dd09c2) (w 0x1d3c5a88a390d2a 0x2464247839a8063 0x20c31488e30426 0x11bc018824913ca))) (q (q (w 0x4040c186230d32 0xafa018c2690072 0x21ec43388dd01ca 0x20e4608831113a) (w 0x84e451839f1701 0x1c3c44d848b06c9 0xe44070821d0dd2 0x3aac04c8c2d0726)) (q (w 0x218c8548a13137e 0x87644c88291172 0x9a62c9859514d5 0x29204ac0950439) (w 0x22f470483cd05d2 0x224440a89b110ae 0x3aaa04ac21d012a 0x25458e40a5814a)))))) (q (q (q (q (q (w 0x6bc01886990106 0x17f428789d68063 0x5a2041c2891bda 0x9041b940958d32) (w 0x641a3899f0726 0x2a3c5c18a9d0256 0x1a6443382e9150e 0x2304418887b11ae)) (q (w 0x19b4315421d8072 0x3aac35486ab04e6 0x214c6908581137e 0x2ca2120c8111f0a) (w 0x199c3b1816707fa 0x1b6438187cf1dee 0xe3c1c983950e2e 0xd5c4068b370c46))) (q (q (w 0x99c5e9427386a6 0xabc31f86410c2e 0x51c21882730796 0x224c2ef42bf955e) (w 0x9cc5f483cb0842 0x1e2c4b98e6f101e 0xafc0c48daf044a 0x51c35d8aaf06a6)) (q (w 0x2cdc745854508a2 0x21844068919090a 0x107a15fc50706f2 0x21a433483659bde) (w 0x3a2c2838379057e 0x1a6412086231232 0xe40808623043a 0x12cc27b421d8062)))) (q (q (q (w 0x2cdc240824b07d6 0x141c7f48485092a 0x13f2120c9191d16 0x1cf4257850507e2) (w 0x46437788511b2e 0x2a1c5478b830032 0x219c302818501ca 0x902125c83111ba)) (q (w 0x133447e8b131a3a 0x141c59b85250d8a 0x193c1a9878b1232 0xde440688630aa2) (w 0x1a64299824b0a0e 0x11a401c8101043a 0x4002018c1af0062 0x148408c84210c9a))) (q (q (w 0x40625782450a72 0x365a10ec0e10321 0x20a2125c18d0232 0xd7215fc1d51f2a) (w 0x1dc40c440318062 0x2c6c44d8bc086f3 0x61212ac18f04aa 0x21aa0c2d0a90696)) (q (w 0x25d21cdc86d149a 0x1f7a1fec48b0dfa 0x229c46b88250892 0x10c60af83d4883f) (w 0x107c1fe84498312 0x5c1ee837d01ba 0xc41cd8dab0d9e 0x236c44a41a5834a))))) (q (q (q (q (w 0x2afc47b88e08737 0x210451543dd8306 0x2dc425b807107fe 0x22942c0857d1226) (w 0xc841a043ff8312 0x8447d480090fd6 0xf54002826707fe 0x2b1c2be854516a2)) (q (w 0x38c069837d0306 0x19f427683dd01ba 0x2d4c11943dd8062 0x21cc1ee885910ae) (w 0xc433e84ed034a 0x1e320d2c6230d76 0x214c0068fbb1532 0x1bf21eec86b10f6))) (q (q (w 0xabc16783cb04ea 0xc40c189f50ee2 0xc433e84290c16 0x50c66181de84eb) (w 0x13842b58851059a 0x15a409989cb04de 0x283466489c104ea 0xc433e84290c16)) (q (w 0x9d61ca89ec8287 0xe3c428811906ed 0x4cc4e586db09c2 0x50c13a87cf0ad2) (w 0x179c11d842107ba 0x19f430584291382 0x122a099c1a50062 0x50e018818312ca)))) (q (q (q (w 0x60c44b8c6507f9 0xc421841438286 0x4cc43981430312 0x23bc5e041438062) (w 0x10c37088c111ae 0x110c6e18005003e 0x49c395853f0842 0x122c03e81190256)) (q (w 0x12bc44a884118ba 0xe3c41742759472 0x13840b386d90c76 0x28e45a8869507c2) (w 0x9d40c443dd8ad2 0x21cc0a1856907ba 0xc40d2874f0266 0xee2099c03110be))) (q (q (w 0x166c29b8159064a 0x39240678085137a 0x21ea0a1c7b90c16 0x6b20acc133102e) (w 0x50c15782cd059e 0x9f452e832b0306 0x13b42148a0d0266 0xc433e860b0bce)) (q (w 0x272c33384648287 0x8ec0ac81430ad2 0xc433e89c109da 0xc443941438266) (w 0x2294097823282b3 0x5e444741a58656 0xc41958159034a 0x69652a87dc82f3))))))) (q (q (q (q (q (q (w 0x6b61c78eab119d 0x12bc32986670db2 0x15a40d242339472 0x1d3c43982e90466) (w 0xc4099814302f2 0x15f2099c6230d76 0x3f547c2859d143e 0x21b42148cc90086)) (q (w 0x21ec33e89310872 0x50e0998031076e 0x3f542ce8a7104dd 0x434445688e10086) (w 0x10e421084291992 0x21620bcc67d1262 0x24c421c8867084e 0x43420bcc1790cfa))) (q (q (w 0x69633e89310842 0x5e40d288171159 0x19f449884390286 0x233a0a1c1330062) (w 0x108c23f41798062 0x27c42b88445034b 0x5e4119c043000a 0x217c0a181330062)) (q (w 0x39404c426f8062 0x56413781790696 0x33449a8da08133 0x12bc29d81670392) (w 0x285430b84f70f7a 0xfa450c83eb0a0e 0x12944f884810ada 0x57c0c482250f36)))) (q (q (q (w 0x22d44128043000e 0xfc2066c18310c2 0x12bc2af84f707b2 0x1bbc29e87510e7a) (w 0x149408c811f1136 0x2ad42ef411f8a8a 0x26441c98b310dd2 0xd5c07180dd023e)) (q (w 0x2cdc28d824b06a6 0x24642838e8b08a2 0x11a431186bb15b2 0x10840d240cd819a) (w 0x5e40188903019a 0x4cc0a181590132 0x204443780b88133 0x20541e740b990da))) (q (q (w 0x141c7db8b0718be 0x264467837d1232 0x3744f140cd8062 0x23e40978913002e) (w 0x11a40c18831115a 0xdf42838b0881bb 0x2284374411f88d2 0x372099c12f1136)) (q (w 0x17540668031023e 0x2b6c44c40b98172 0x2b6c44a40cd8062 0x47e018809901bb) (w 0x1d720a1c42319cd 0x50c08f41a58232 0x2e601880b9119e 0x18437084b50ac9))))) (q (q (q (q (w 0x22c44108528823f 0x24241c883931192 0x5644658dc9056e 0xcac064815f0312) (w 0x3b84052426f8062 0x217c17489bf0696 0x29646588b11042 0x9bc29988cf0062)) (q (w 0x26601880990172 0x1bc205cc57b0d8d 0x1b1c37783572056 0x20c1cb8929177a) (w 0x22c441088d10cd2 0x15ea137c0430026 0x1b2436383570ab2 0xe5c4948b13177a))) (q (q (w 0x9bc40a889f0efa 0x9be31185d5119e 0x31a462e84d51781 0x2c4c17483d3068a) (w 0x20c447288671252 0xd5c2bd42759182 0x24a45de86c7101a 0x19a48568289072e)) (q (w 0x92413a88e311a2 0x264311815904de 0xc52137c0310baa 0x23944568721025e) (w 0x37fc2a2839c84eb 0xf4c2f98867151a 0x172c21c82910bce 0xe5c58982af04ea)))) (q (q (q (w 0x1754460887b11ca 0x22bc4628ae884eb 0x9dc40c8704859b 0x1b1c73b83570ab2) (w 0x2c4c4948bbd139a 0x50c1668669072e 0x175433e827510e6 0x9bc31180990062)) (q (w 0xe5c73b88a484df 0x9d601888cf0cd2 0x1b1c3138adb12a5 0x19f423180cd1626) (w 0x9d44678669072e 0x9bc018887311a2 0x26446840cd8132 0xd5c05c426f8062))) (q (q (w 0x27341e4855906a6 0x62205cc3971626 0x209405c417182e2 0x9d600682aa8173) (w 0x4ac09381d913f5 0x9d40c489751c72 0x1b1c2ca82770172 0xf24157835306ae)) (q (w 0x188c02180131626 0xd2c42f40b9872e 0x2e41cb83c904eb 0x21cc13781790cd2) (w 0xf4205cc031019a 0x232a0bcc8d3104a 0x2ef436381790346 0x24a411088cf0cd2)))))) (q (q (q (q (q (w 0x2e446883971626 0x33404c803110e6 0x177430485e08133 0x1dbc3bb8e2106d6) (w 0x2e61c883930de2 0x2bba066c4010bf9 0x22920bcc48d08e6 0x5660188159025e)) (q (w 0x365c07285fb10bd 0x56408c88cf0a0e 0x17ea0acc0310132 0x3ef428f40998132) (w 0x1534236426f944a 0x27c42428a1884ef 0x2862155c0431232 0x60c6bb42cd8822))) (q (q (w 0xb3449642cf831a 0x2a3c58042cd8c16 0x2640ac82ce862b 0x57c0c440998062) (w 0x20c009847082b3 0x2f1c4f9415f8086 0x2ef403887330dc2 0x165c2ca86c6864b)) (q (w 0x6960d28a8e876f 0x8da04cc1af0131 0x1a4404c42378a16 0xf4658d89488773) (w 0xf321eec0e51111 0x2a9c43e42c18582 0x42fc43543fd90da 0xb061a382c087ff)))) (q (q (q (w 0x26210ec0790439 0x9ec04244118d26 0x98e7d589c104c6 0xe3c4ae83e702d5) (w 0x182c52e89bc84f7 0x49c10f80d4883f 0x3945478a87153a 0x208442f80d585d2)) (q (w 0x10441dc8873112a 0x22d41e988d88773 0x109e63488d08823 0x1b52214ca270795) (w 0x199c2578ab916be 0x20d2218c6510caa 0x75c0ed882515da 0x11b61dc83e488cb))) (q (q (w 0x87e10f81d50e25 0x11be2c08a791f6d 0xcea239c5070495 0xba46cc8127043e) (w 0x8e611c8b9e843f 0x3b0a259c9170275 0x17cc20544d5830e 0x120c5f28be089bb)) (q (w 0x11c136824c89c3 0x27a47f780db03ae 0x317444a4047802e 0x13c62898ba0849b) (w 0xcea034c4a500d1 0x134521450b9a86 0x1b2a039c073031e 0x1b9437c45218c4e))))) (q (q (q (q (w 0x28400bc01700fe 0x90c7f7407f808a 0x10e4534881e8a53 0x42044fe89e68a77) (w 0x126448d45518336 0x308a2acc78d10ee 0xff22afd081117e 0x10fc42343ff87fe)) (q (w 0x41322b6c00b02a2 0x11bc31945719f7e 0x1c6485987210a0e 0x15ee3a2847e88df) (w 0x15ea273c43909ce 0x3f4c3c6457b8872 0x2ce22cac877193a 0x21f43c687d10932))) (q (q (w 0x3efc2c0459b90ee 0x3d5c4a78cfa8b83 0x1f447958a748c0b 0x3cac0de460990fa) (w 0x189e3d8878d10d6 0x1e0464c81bd0fa9 0x157478141bd8f4a 0x6f67ab81bd1e5e)) (q (w 0x18a62af8ad10335 0x398a28ac51518e9 0x18ce5b08c6f1222 0x6222f7c5f30bdd) (w 0x97c0c44207840e 0x97612e818884bf 0x622108c2110311 0x8240c44215842a)))) (q (q (q (w 0xa9e15381888413 0xb52132c29104c9 0x96c0c442d58522 0x82e105818884b7) (w 0x622165c2cb0311 0x279c0c442a38546 0x193614889828c77 0x622350c9db0311)) (q (w 0x27840c442db85b6 0x1b1e5e981888d8b 0x622364cbdf0311 0xa445b646cb97c2) (w 0x1bce37981888d9f 0x62237cc2910ea9 0x32440c4470597fa 0x1c5e64781888e27))) (q (q (w 0x622152c2a50311 0x33cc0c4472b996a 0x1d1648381888e7b 0x6223a8cd5f0311) (w 0x270c0c44755998a 0x1da668281888ec7 0x172a3b8cdb30311 0x3ea40c445cb8522)) (q (w 0x1e064b781888efb 0x6223acc2910eb1 0xa447d647b9975e 0x98e1488262903f) (w 0x26322c6c58d0311 0xa443b648258522 0x209e66081888edb 0x3542415c29116a9)))))))) (q (q (q (q (q (q (q (w 0x3f940c4488d8522 0x16762ce81889137 0x622450ceb70311 0xa446a644d989b2) (w 0x171e2e38188916b 0x622419c2911065 0x41ec0c441b38366 0x23be649818891b7)) (q (w 0x62247bcf1b0311 0x3f540c448f9a0ae 0x240e80c818891fb 0x622483cff10311) (w 0x27140c44913a11e 0x19e633c8188922b 0x62248dd0850311 0x2340c4491f9986))) (q (q (w 0x1ade35b8188811b 0xda20dc41b0311 0x2b40c440378522 0x4161488104815b) (w 0x62202dc29100b5 0x2da40c4428f851e 0x24d67dd81889257 0x1e3a106c20d0311)) (q (w 0xc140c4478f8522 0x24de65d8188860b 0x622065c0cb0311 0x1540c444e989d2) (w 0x1c8e391818880ab 0x622006c00d0311 0x4740c449479fb2 0x1e5e3cb8188823b)))) (q (q (q (w 0x62237ac6f50311 0x6d40c448bf917e 0xd3e1a78188836b 0x6223f9c7f30311) (w 0x28440c440d781ae 0x43e0878188929f 0x6224b1ca0d0311 0xa441da4965940a)) (q (w 0x2076148881c876b 0x622034c0690311 0xa442b3450b8a16 0x1b603681888523) (w 0x6222a8c5510311 0x13840c4455f8abe 0x626314818889c3 0x26e04d80251899))) (q (q (w 0x2d846378d270ead 0x172c13589048acf 0x10e41f984ca84d7 0x464294426b84d6) (w 0x34c06f8199081e 0x5e024801687e7 0x1262c18f050b11 0x1ff2294c8bb03cd)) (q (w 0x23d42c046298132 0xac0e181c51eb6 0xabc3aa8e73033a 0xcac3394755879a) (w 0xbfe0fe82fe91eb 0x2592482cc2d079a 0x24144d289658386 0x263c3aa89ea92cf))))) (q (q (q (q (w 0x22fc1a58173016a 0x17a4b5c6290656 0x6844b7c55f1222 0x260e314832b12d6) (w 0x26364c18ee11195 0x1ce433a84d316f9 0xe4438387030ee6 0x16dc7e188210726)) (q (w 0x1c1e2c985070b6a 0x1c1c05a89110eb5 0x68423486ab0d52 0x1dce0df80f90a0e) (w 0x26346b1834b0d76 0x21cc47a86291306 0x1d544c74983919e 0x3ac5308b228eab))) (q (q (w 0x3e44c6c9110eae 0x25ac0d081bf0a0e 0x18a419588bf1306 0x260e13c860692d7) (w 0x181a4b5c96b119d 0xe4c5458a9509b6 0x141c2da8fc30e0e 0x21cc35586a91196)) (q (w 0x1aec26dc5070696 0x233c2ea88f512d6 0x23d616684808c0f 0x2062af89110101) (w 0x24447738df913d5 0x6840df80f91256 0xf2c1c78fde92d7 0x274a250c2af0942)))) (q (q (q (w 0x16cc4e5892d0a8a 0x141c35486ab0cce 0x263e25288f4925b 0x233c303834b1259) (w 0xf241cb88d08c0f 0x181c1a588731323 0x684195896e933f 0xe5c7e188ca92df)) (q (w 0x141c6a387731347 0x21cc4b78d630696 0x1dce314899f0c0e 0x103a4b7c8bf1319) (w 0x268c26d498d81ce 0x141c07c8d4712de 0x6842ea832b037e 0x21cc303899f0696))) (q (q (w 0x136e46787730c52 0x13823b9c13f0eb9 0x25be21c875d1372 0x2d0a4d1c8bf12d5) (w 0x100c2038743219a 0xac44108afd178e 0xf1c2c9866f0ce2 0x141c3558a310d52)) (q (w 0x21cc201c3970696 0x268c311860711a2 0xcac31484db133e 0x14ec0c44407919e) (w 0x13bc0fe8e7289b7 0x2be229dc3cd055e 0x4a425b84fd0036 0x1d74444886d0a0a)))))) (q (q (q (q (q (w 0x2e0c0728119008a 0x21bc3f88877151e 0x7da00dc4691022 0x4cc7d889ad0c06) (w 0x1bbc4d9837d1112 0x49c0ea80190eba 0x3945438119008a 0x1ff42348a8f1706)) (q (w 0x14ec1a383450036 0x1ff2099c40707ca 0x101c1f281330772 0x29843d8413391e6) (w 0x7f419c80d301b2 0xabc1618e730f1a 0x15ec2ca453b879a 0x1ec44b284db038e))) (q (q (w 0x297c195853b0692 0x164e2038133139e 0x3fa43e4839314b1 0x14142e68d1d0796) (w 0x15ec25c837d0a02 0x297c4b284db038e 0x24141a282c1139e 0x4cc1f2832b0b26)) (q (w 0x2b3225cc5d5080e 0x26b428a88bb01ce 0x1dcc37881e714a6 0xf2c7f487a50726) (w 0x1edc3d485cd1a3a 0x24141a483450972 0x101c1f282c10b26 0x1f8225cc1330baa)))) (q (q (q (w 0x17343df8d1d12ca 0x22e443b89050692 0x175420383e50972 0xea45f944b98266) (w 0x6660e1897f0332 0x24440cc80eb0ead 0x17341e541998386 0xb5a1d4c8910dfa)) (q (w 0x9a441084db8b9a 0x1a742ea81990752 0xcac48289cf117e 0x24141a487bb07ca) (w 0x101c43988cb07ca 0x2b42134c1330972 0x25948118d2709ce 0x295c7cd43a987ca))) (q (q (w 0x6741d4811901a6 0xf94195855f0336 0x9a40d084070266 0x6645308ee68753) (w 0x68448889eb01d6 0x14bc6698f9a8333 0x22fc1d4819901f2 0x101c09983e5139e)) (q (w 0x38f2099c2690656 0x21cc17483931042 0x37241608909061a 0x165c2c886508333) (w 0x1a74458819884d3 0x39c37043a98d76 0xf941d488ca8973 0xea620381330baa))))) (q (q (q (q (w 0x30b41c881ff1c79 0x21cc41082e90726 0x8f471e44e79f86 0xf041a3834506e6) (w 0x208445882e909ce 0x1a742ea887309cf 0x4cc46586bb080e 0xf9420341338752)) (q (w 0x101c09983e48753 0x1fc400d83b88267 0x166c0e381888037 0x1f420c4c96508c6) (w 0xffc06286330386 0xd243d8818910d6 0x21f443b801b0a76 0x6e33e81330656))) (q (q (w 0x1f141e5896512ad 0x24141e985cd0692 0x9a41e988d08313 0xba409985d507ff) (w 0x38b40cc401b8036 0x145617482690d3a 0x232a0cac1190329 0x175400d88730a2a)) (q (w 0x8ec2f7401b880e 0x33846348a33151a 0x3e2c25b82a9025e 0x40f2097c2e90b5e) (w 0x17cc1468a8d0a8a 0x8ec08c85e905ea 0x16bc1cb8c6913d2 0x19f40998a0705d2)))) (q (q (q (w 0x24ec595428d8036 0x129c0e089110f1a 0x472154c1a11f36 0x231c49c411d8232) (w 0x6844888a370fce 0x31a411d86ca8a2b 0x6fc07c89110a2a 0xba40d0832b0372)) (q (w 0xcac14688bf0552 0x237a07cc01b0266 0x34c53e41bf89ce 0x1d7c25d82c889cf) (w 0xb2637886e90dc2 0xcec1a383450402 0x8f408c84e7066e 0x31a44f489f703ae))) (q (q (w 0xba413481bf072e 0x6c07c828d10e6 0x4cc203869d0baa 0x3a3c023818c8037) (w 0x9a41e988071936 0x694403404785d2 0xabc0158e7281f3 0x5341e5896f1026)) (q (w 0x1dcc3ae89bb12ae 0x6c1d44133917e 0x6062f981808037 0x6fe2348a5f0c69) (w 0x1404519812d216d 0x29e420284b7151e 0x21b40df887d07fa 0x175443787f1034a))))))) (q (q (q (w 0x19f420384690036 0x1af431a80f8851b 0x175402383d308d2 0x9a400d867d037e) (w 0x234207cc40705d2 0xa3407c85cb02b6 0x101c00d867d037e 0x11fc2108cec81f3)) (q (w 0x21b41fe854b090a 0x19f40df887d0266 0x31d42808a768267 0x152c53c8405096e) (w 0x4cc2e5886d07fa 0x1754195886f10fa 0x6c33e81bf08d2 0x622099c0f9080e))) (q (q (w 0x12e20adc2e904d2 0xa4c374833b0142 0xd144f489f703ae 0xe5c63482b10566) (w 0x56c4688b131252 0x3e409982e904d2 0x6c2ea867d037e 0x17c207cc3a9080e)) (q (w 0x18dc3b1413396ee 0x10e46738c470bce 0x684040898682b7 0x1a653180688103) (w 0x4bc50340818102 0x21b20c4c67d025f 0x146c87d1de2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1139543211708235809),(4,98967590600839),(6,100616522113070),(7,98967590600851),(8,14161666199),(10,1115158413742489773173568690765327174625009678),(11,193141314742150814827951554575),(13,1080993118621745207),(23,8892141388778314014750),(24,136354945515551),(27,76473450479735695974989871),(28,1117021915707818015),(31,3732379362683433193840726416425094),(33,126456119214201),(35,41875103893079897487887133967468838944),(36,8671010170958088986679),(37,727925065332542500892682838022),(39,774704908217745549),(40,1135033564565282848),(41,14026506272),(42,9150517408498549981230),(45,626472622171607629907098492975),(46,111608819572762),(47,1245217),(48,409868250168680467),(49,9335043406478376927403),(52,1085481321864765486),(54,614091104866986619638005358607),(57,508950190749900811),(61,14351922699557398528015),(63,23575307996205114928005135),(64,72846451637437777228185633),(65,15053106180627580444704),(66,1139543212648005808),(67,623996742093032377855052742828),(68,1139531114798727325),(69,119309226369078),(70,6899793932026177134622),(71,113811735502881),(73,113812004331655),(74,15502589985),(76,16644522015),(77,70428415431684191532875921),(78,4243016879571070214177),(81,2312442300355490579888528234397719),(82,72544035498873317229027360),(86,1085496718316118062),(87,134700644655253),(88,544750443698991235197847158899),(89,9187428918740993122419),(90,131952066846832),(92,168799994745476686947124851219947420188706),(93,1139544861982556253),(94,119301709684767),(96,8855419025868775358496),(97,8670902070828439232627),(98,563012081130143773),(100,1117024664419754118),(101,1085497817961938990),(102,15052993573043636371527),(103,626472622171607635956560248947),(106,34759532165226851748544543),(107,71032730817071915744944174),(110,1117024664419942432),(118,10604478497),(124,8671005656369720647712),(125,9298275972385373749304),(127,14832836815),(128,626463855946241922316682879023),(130,1080943079164600352),(131,9298140877038586953744),(133,87421711753355),(134,977381185301667894),(135,460569009612011408488095957038),(142,5719008609246392991777),(143,1282428976983931286263464048971205446595592198),(144,247615816508504847537469120541),(146,9335137998013872963760),(151,5111749120251037501962995475341345),(152,1080977172481114166),(153,8670987621623938113618),(155,222846737750257574251306500102),(157,15704342561),(161,1058466322847834144),(163,14698537099),(172,1053944579668107310),(173,72846451637448225072996398),(174,8855148803290573307934),(175,38219016869295383118765064393679061002),(177,102814740168737),(179,1139543210299138205),(180,12214255649),(181,9335137985368885264541),(184,8634112156677228666926),(185,66528037232672),(186,1139543212715114672),(188,2292159900726842106442017652596763),(190,4612136397083970347034),(191,72543592777034791599390752),(192,129199931744299),(194,623996742056138865518175526967),(196,5111749121459963321577624650047521),(201,299616249814134615262965743638),(202,716156463458951195),(204,313090684633481316903372031704600127332384),(209,4612231017211802509372),(210,8670956116765028122655),(211,842266599142613106),(212,76171477202666982470475864),(213,74962256073004392680521758),(214,1117019164109103136),(216,36271943908410295394254880),(217,100066228879406),(218,614088081851533394453029871662),(219,6715317467600172531738),(221,1080983767806574704),(222,76171477148609493291106336),(223,9335174030111171952847),(229,8486430094597690875946),(233,80273610948643),(238,409870998947749899),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,1621361844134846509),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(247,1080984317696565360),(249,279804675418565553326421057570),(251,7584186385),(252,87421711761561),(253,23757471843),(257,1324083581899038726),(258,1324087979945549830),(259,100616656707630),(260,92919940833326),(261,127004935774254),(262,1035930730847363118),(264,100616522227758),(265,279804675455404998278110265373),(266,127004801294382),(267,136354877538336),(268,1035927981128999046),(270,355814609279770631),(271,2332623197969005033408737757446150),(274,3689560502618242146321),(276,3793263735438554786575352534868118),(277,1139547611097399374),(278,8892172917275247042606),(279,1139540462124204093),(280,9335174030109896728734),(281,42041866001037499677332957944678916128),(282,8634058125027982229642),(283,544997682620997665),(284,932293505068564511),(288,41210266635166051947873519849559031836),(292,76171477148625987978248224),(293,986336699053498390),(294,8486430041270303055894),(295,10994736881380184383498),(296,102815948431406),(297,66524413141017),(298,247605841431588441202698076166),(301,102815813951534),(302,129205167022126),(303,129204093018158),(305,9335137998015013797935),(306,1053936882281431087),(307,1053944578930204810),(308,7718346802),(309,39050758155080653283474821960150958127),(311,76473450479735144071774322),(312,901253294632512176744873418784),(313,23112760260768279364848613103643105664076284895286),(314,126456051998777),(315,3357663223379833077775),(317,626472924403040021617327947837),(318,139104395567159),(319,563012082002780192),(322,131953543487632),(323,544997682687893536),(324,68724778967072),(326,9298140900130680291386),(327,70730646931628243549503534),(328,5132063720829809807805934358913071),(337,97318256042030),(338,765704855117422638),(339,96768433111086),(340,102265252167713),(341,614091105974079542274680627232),(342,1117012568382341152),(348,2609434928912873720838703623447606579534487558),(351,131944549793827),(352,62126098292768),(354,842260002139848737),(355,264949393471234821048244518918),(356,19109802622429878487660797806336098310),(357,97318121644078),(358,76473708761182573487063239),(359,1035927972001079322),(362,797231703320035375),(363,36271943908416342976643104),(364,9298276037809067155484),(365,129203757473838),(366,932356181124284463),(375,11289668611578937106450),(376,76171477040503308541190170),(377,34456525933561300644003871),(378,9298240006267967348906),(380,102816485367922),(381,1116979574509649942),(383,3288711207),(384,9003069574291767058546),(385,819754100241612915),(386,9298240006267967332398),(389,74962256072979097403523103),(391,32438814507037),(394,74962256181103970360746010),(395,91263223578656),(397,9150639002935414358048),(398,1116996623853338792),(399,76473302833720013427794067),(400,139102986379445),(402,20771641853303566356222539050877313030),(403,824246153117777944),(404,74962256073004386170961950),(407,14228750536),(408,34155844108738227463258143),(414,6107562013),(415,716158662482206859),(423,6899902026120057217070),(424,2535548812342703943442091443748889),(426,25841274978329),(429,9150301219222755262584),(430,1892466),(431,1053921485226065969),(432,76473745654644329338511513),(433,1787947744971800582),(434,337590350458075879600834061618358168199222),(435,128648968003619),(438,1053962173465280683),(439,1116994969954369592),(440,76171477058551791911370810),(444,9150670557824788332590),(446,14630674533),(449,70730646931628244690362502),(460,562982392705753130),(461,8486484171882106806314),(462,8670960626971927199878),(465,168799994745461829549594220647964356182050),(474,42041866001037801945406582338802278432),(475,8389435452),(476,927843785537486879),(477,138555109113945),(487,34760307072611277567426591),(488,3689565013364695097358),(489,309519770349819125342000234528),(490,136354878382214),(491,36271648805546060654411810),(493,1747451637243011144),(494,8043298378476714983455),(498,2039922),(499,1139547609620979900),(500,139103053766856),(504,1468216364308684806),(505,67295412865847641620051436511630123014),(507,8560329705973458714759),(511,5111736707298820511167994059407392),(513,69517846858856736456368175),(515,1117021915640709175),(517,1139540462124204220),(518,120410416431258),(519,1823976541990764550),(520,623992506203507665308861448224),(522,11811536939),(524,72542264476298513800880160),(525,8670866033784344625198),(526,34758831188952601950822447),(527,626470506330021849076357005456),(529,14026743840),(531,1135033553894391850),(532,36271943912930937720291360),(533,76171514199766512648708300),(534,12175256455500821782538),(535,17614299410440977953203345825040949275),(536,626470204061646435667772457010),(538,129206509478033),(541,307039356319764444514158706716),(542,9335174027361318961352),(544,995415378242396298),(547,114906549289008),(548,9150639029329063239726),(549,2028471244718340748745637368234018),(551,126453501272111),(554,136351656902713),(555,74962256289203565623631904),(556,8855274856800871374880),(559,72845455040332552542314528),(560,103911969447968),(561,9298240006267967594703),(562,138554169499683),(563,289708195437664667596891717671),(566,1121509569395425311),(567,9298276037813228650528),(568,1841990940500246534),(569,986354840995356694),(571,247615514018885623579934867470),(572,20106906190681578869338086806879748128),(573,72846451619424479909306545),(574,1116994968343756832),(579,123315045737114001754816537),(581,355810211233259546),(587,1116996623651766304),(589,15089589792276010352650),(591,116562259992721),(592,5132063720829809803313882959585312),(595,102265050841121),(601,8633341965265518469134),(606,1080943079433035808),(607,134702188298408),(608,120410819158130),(610,1824012830304206920),(611,76473745650166570851860680),(612,116562393710707),(613,121510733349021),(616,136903761952921),(618,18438295681122415493242907),(620,1058448728715903022),(621,1338201260578116643677146349495513461001830432),(622,1139525618113151085),(623,2028389531003566467373077434023942),(624,8486434630092149047342),(626,1117019155116458016),(627,87421509443607),(628,1058472918575538222),(630,9335137998015014060238),(631,6862900427386754883622),(632,66528037380128),(641,7584129072),(645,792663774342791190),(648,9297996768450333007930),(652,981884784525885471),(653,1139477232084254752),(654,98968060395688),(655,9335038901779036323954),(656,4612194975768251957297),(657,139102919286941),(660,2028466283285891480484579008274438),(661,409868802474598422),(664,66524144877599),(665,9150666026737302192160),(666,8855256894083166601248),(668,1139531116342476954),(669,460561753584716543998931877920),(672,1117012564824948768),(673,1837530227665338408),(676,132505379938511),(679,4612203991214515150879),(680,8633913983998362730542),(681,9298212941231439978587),(682,842273747646120104),(684,9150666026734752055328),(687,71032878224376474190790702),(688,626472924366164547869290889416),(689,16443531378),(690,1747451636638908488),(691,8486488650196389666961),(693,98967590625448),(694,1058466319626756211),(695,12027795100049460543560),(696,9150666037730807644190),(698,9150404781664964435994),(701,8855495621703433289872),(706,23757406307),(707,15705333875),(708,129208120270962),(709,15705358563),(710,6936818037214422122542),(711,1103502317779632242),(716,1121498023584948377),(718,98967590600750),(719,65893357062023359596052636),(723,2028377149487147582856308617043978),(724,1139543212648259791),(726,10604134430),(727,138549069316129),(732,1621357445551554600),(733,247605841542286926641138581510),(734,9335137998013873062076),(736,8855364983771147534366),(737,8080516178031825715357),(739,6973711529760827613230),(741,8670987648569691291695),(742,284758249259471809359626248238),(743,121510599196879),(744,1117020816129196200),(745,1117024664621220008),(747,98967926169768),(749,9150436340954732814368),(758,1058448728715944075),(765,1499250),(766,1837523629186318408),(767,134704470073458),(768,139104664068210),(770,9298086840444961030176),(772,76171477058537500742991904),(774,1116994972370288697),(775,1085496717980688557),(776,76473745627647470988599449),(780,72544293987523164351414387),(781,83016886444082),(782,1099002567986659442),(783,1135037413930401964),(784,100066162573335),(786,136349911810081),(787,9150512904347959033914),(788,136354878406814),(789,33853797130285256305639458),(794,9335174030111171772494),(797,1053944578527420462),(802,626472622134709627167687671923),(803,100059182383134),(804,1139531115805499549),(805,544998782736457750),(806,833263249386504239),(807,66528037044241),(811,842271545871089778),(812,132503030833198),(813,16443138162),(814,134705409581170),(815,134704335839346),(816,15235178610),(817,124808731189362),(818,9335156015710917484658),(825,136354878374003),(826,13724936101522781667380),(827,98967590600871),(828,72844680538322124657705006),(829,9335137998014544150709),(830,15436898419),(831,9187564032779678744752),(832,1085495068377948360),(836,145657470278598398939005237911994838999050),(837,9335169523761758765171),(838,130307833077937),(839,1139540462795399282),(842,70730278001253119375802483),(843,990912328773484659),(845,5030616993863477924013934616231963),(848,15906218030),(850,2454458797984136229975747537002530),(854,9335169526510537777267),(856,9335070435223637811314),(859,1085466478256726062),(862,1085496717980950733),(866,11409891374),(867,1049465718582886446),(868,1085495618804785198),(869,1035927981262946350),(871,8670987639222432776239),(872,1103503417425625244),(880,1751918947952836614),(881,126457730384006),(882,1769933346462318598),(883,1769969634775760968),(884,14315123789751604543522),(885,2312442301262406305528384630046738),(886,14942272545964605792262),(888,15089887040847405711394),(889,6899902023371278147630),(890,6936818029516498550830),(891,113260301500449),(892,76473192009122788559372335),(893,56826413437437135541125235),(895,3186967),(897,14499591230488700059682),(898,1040428282355720238),(899,313080383055659327051934844227040525615151),(900,15089589791726120427526),(901,3187043),(902,9335169523209788039283),(903,3186983),(905,9335169526511208603694),(906,3186987),(907,837764649587916846),(908,1117024662808395808),(909,824256598410469415),(910,3186995),(911,1824026575273435208),(912,1135043460169924701),(913,9334894760748007702574),(914,2515266397298923014271456770277404),(915,16616587303057544092882480982233595910),(916,80273610948709),(917,71032730812578761746235438),(918,4243201546949619204128),(919,4612231017211802509404),(920,1121528814138679501),(921,14942074387581001416719),(922,14351814606019314769930),(923,3318087),(925,6715412023398185041951),(926,7305734899341093560366),(927,1139543211641364653),(930,129205166981166),(931,9335169523759611019379),(932,626472622134709627167352127603),(933,626472622171535567917967384691),(934,711649014735487006),(935,9335169526510470668403),(936,6789226075724130082862),(937,1058466873409265803),(938,5030631849145388532414092264456224),(939,126453636219014),(940,71032472508611135305310255),(941,1080944184179867760),(942,129207314800794),(948,15637749806),(949,136350046027809),(950,70729060223369592003510319),(952,8633913992795328143406),(956,1116972981198831736),(957,1053922586415644778),(958,1085468126920122414),(960,9298240006266691870766),(962,842273747041992818),(963,43433863757841),(964,130305953980587),(967,70729835063185730029289519),(970,70730241049186286936604787),(971,132503701921838),(975,6936818046562150465651),(981,6936818044912748806259),(982,1103481976277581939),(988,6936818045460759494702),(992,62871780418786778531545202),(997,623996742093032377856596467912),(998,544961395582771217),(1001,70730204155700336459497498),(1004,66523607801873),(1005,6899775871448783265823),(1009,71031291804385585078034547),(1013,1139531664017686696),(1014,5829855740962139463710),(1017,842259994824155166),(1021,247724370401951767),(1025,1139531116141191283),(1028,819754099772031030),(1029,927821796849270862),(1031,819735405792378934),(1035,9335137998007966294048),(1037,981864992377716826),(1038,71032915284523648157630511),(1039,626468388938625793089275478063),(1041,32439351377949),(1042,8633918497493259206703),(1043,127005405274158),(1045,797231153564221487),(1046,6899902032168378056819),(1047,11878760480),(1049,8633923006042299793455),(1051,102816485187731),(1052,2454456322104057659217396761985058),(1053,1139531114798792861),(1054,132506990739537),(1055,15089887040847741313058),(1056,7718191139),(1057,68312389427989571186147442),(1058,9334894774494520754291),(1059,986399379404505203),(1060,9335115471219240378523),(1061,1139531664151781490),(1062,1139527816330846322),(1063,7600878292667501633562),(1064,1139531116342124698),(1066,1035941174596460559),(1070,9335043393282626437235),(1074,1035947768848212018),(1080,129205166882862),(1084,1103484175300837491),(1087,539769060099315557196938428422),(1088,9335115471219240435867),(1089,1117014214227197982),(1090,100617126207534),(1091,950359589014364275),(1092,8043298378475171471382),(1093,76171182054745309906165792),(1094,8634112168221362970671),(1097,37480722140563735369343010),(1101,8486322025806873804846),(1104,581900130816564151433211117614),(1105,1837523629790265373),(1109,10671538209),(1113,1117012564825276509),(1114,76473192009125537338515503),(1115,8855419053354955046941),(1117,14942272559708702466054),(1118,74962256181103973447884832),(1119,1058472368484212782),(1121,6714970653592272502815),(1123,716158662683549841),(1126,981884784526180409),(1130,70729761325728686972256298),(1133,1062978719843835950),(1136,136354072313945),(1137,9297978734806208741408),(1139,1040451366730063895),(1140,132506990485703),(1141,62127709175878),(1142,122407096755090495409217558),(1143,1139539913509019694),(1144,13893189833),(1145,15436333089),(1146,76473708761182573487063247),(1147,132506654679086),(1148,1058470171138678830),(1149,297139765567648832940522438690),(1150,132502493650990),(1151,8043618171435868438560),(1152,720663361889706131),(1153,1085494515199189038),(1154,4243016880121228673056),(1155,127005002620974),(1156,62126165450784),(1157,1080983767806247005),(1158,1080949679992578107),(1159,32438747373585),(1160,87971601784967),(1161,851283145722650670),(1162,129205167063086),(1163,481917598943272974),(1164,8120827936),(1165,8670902060382340440110),(1166,10805518416),(1167,96768365748270),(1168,8670811918013464576031),(1169,66524144877606),(1170,68723436617776),(1171,4169414570652834480157),(1172,68723436617760),(1173,8892051306889826410542),(1174,1139543212647456824),(1175,7490080713748104462364),(1176,1139543212648317130),(1177,1139513522008596634),(1178,132502292406318),(1179,1058448726903808046),(1180,1134987379708313724),(1181,6862904954082770862138),(1182,1139531116141191322),(1183,9335137998015013806219),(1184,623996740801431490887775551520),(1185,136351656386614),(1186,102815075917963),(1187,842267148361449518),(1188,30224916589484681816432654),(1189,120409073901718),(1190,842260551895662682),(1191,4766757483693952957049290386309150),(1192,4243233054552609906714),(1193,1117005962654892064),(1194,614088989394430290376474165304),(1195,138550948626493),(1196,68722698223645),(1197,126454306676795),(1198,126456320720957),(1199,2454456318477427859907135211257862),(1200,1135035759427665981),(1201,1062978719373680686),(1202,87421711753262),(1203,614066320079673883400891383840),(1204,1080983221473689744),(1205,1085454930632097825),(1206,76471457997162163891142791),(1208,131955691233424),(1209,127007553347719),(1210,481918149437284378),(1211,30789479956497),(1212,596758434119240261596547211430),(1213,1053962173465280650),(1214,1058448720527736864),(1215,986375740105891990),(1216,8634062630277010899082),(1217,37480722275694266527842365),(1218,119856431841313),(1219,10604380193),(1220,113812741783584),(1221,102816753819802),(1222,14942110416377483509770),(1223,76473708761182573487054993),(1224,1135033553894440992),(1225,247605841542273417491121324046),(1226,544998782736703544),(1227,481917598876090382),(1228,1117021357562339383),(1229,55314481241974689728036890),(1230,114363102060679),(1232,1053944578527281198),(1234,136349642858551),(1236,1080947480969576527),(1237,990912328639144095),(1238,224307083681868),(1239,563016481593065532),(1240,1117005969499996217),(1243,129207784136843),(1247,66524144861216),(1248,1139543212648317098),(1251,139104597278781),(1252,34456525933561299637362717),(1253,1139544862318485724),(1254,4612231004563861405727),(1255,2040035),(1256,136355549470854),(1258,990912328639144083),(1262,91812912316438),(1263,37782621630646255477915682),(1266,76171477274726777544851488),(1268,517946946456313882),(1269,80273610948654),(1271,43435876941838),(1272,132505044328583),(1275,32989308665867),(1276,517944196267687955),(1277,247603725516224686323537100806),(1279,48383813828615),(1280,131955220938833),(1281,25841341964302),(1283,102265185058849),(1284,4243016879570600337430),(1285,131951059410991),(1287,91819892490375),(1290,1085481867526012953),(1292,9150670557827942711496),(1296,117571393418083533951418374),(1297,1085494517749325969),(1298,1139539913039519898),(1300,6715263390866586460175),(1303,19109640261642872821061423401869131782),(1304,563016481593032760),(1305,68725584314442),(1306,1472695771055865862),(1309,68723235094557),(1310,986391685037965471),(1311,8043708243432174190624),(1312,10604134433),(1314,76169189527141825707958298),(1315,8670951612621752713350),(1316,247615513981974117185715519494),(1317,8892267458776856264729),(1319,132502560841774),(1320,1139540460647653546),(1321,981868287690743863),(1323,4243016879569996300310),(1324,247613398103517349159771635746),(1325,8120926288),(1327,1139539913509298381),(1328,87421443293329),(1329,132503030603822),(1330,34155843964615892427595790),(1331,9298194926833399881760),(1333,62129655578703),(1335,7674750846159474008204),(1336,14831779872),(1340,68725584363552),(1341,409845160357314579),(1342,87421510402081),(1343,48383209693215),(1344,10671570977),(1345,66524144877593),(1346,58830448975883),(1347,517946396431925279),(1348,1135026963334512728),(1349,62129655373871),(1350,68726725247035),(1351,30238717501466),(1352,102815948292142),(1353,129205167005742),(1354,62128581705807),(1355,9150566908506528997398),(1357,1058466323049701515),(1359,16616587320391424984280403472357343266),(1360,76473450479738995181224081),(1361,534854176828936409132123234440),(1362,50033684906013),(1363,68725584298016),(1364,93462246834208),(1365,623996741834705890033129160819),(1366,30239791251481),(1368,120410483581133),(1369,409857804808216605),(1371,927789903897681942),(1373,1139513522008613021),(1374,91812979466262),(1375,8486430102296956502038),(1376,15089999657227509891106),(1377,109412145684615),(1378,8486484158688436879385),(1380,1058470170803527726),(1381,1085497266527469600),(1382,63228026224662),(1383,87971601793047),(1384,981886983818403975),(1386,1382809556954823307669671134374891360555909152),(1387,16644882521),(1388,7181254691),(1390,70730646945145091490701512),(1391,136905037275306),(1392,9298276025716452048928),(1393,309521584144412972091932229672),(1394,12683968544),(1395,1139544860908806301),(1397,9298240006267967471818),(1399,62128581632032),(1400,12684034080),(1401,68727597654048),(1402,76473450479739545070755922),(1403,74962256073004388922425374),(1405,76170370127768642862186526),(1406,33853797089752859659304994),(1407,100616052662407),(1408,1117024662809133110),(1409,69521278227999316228292640),(1410,1080990368231260192),(1413,120960977551387),(1415,579421831557904821953730363423),(1416,85215842402335),(1417,68723436552224),(1418,842273747042099354),(1420,481935743771099215),(1421,3154403342),(1422,9150666037732686905376),(1423,579421832443605242667394654234),(1426,9150512881253986066447),(1429,87421711761553),(1430,1117005964869599264),(1433,1139547061341741273),(1435,16643825752),(1436,68724845707293),(1437,76473450488742895968469198),(1438,1139544862318362829),(1439,508956790973792285),(1442,63226616471571),(1446,1139547609687875765),(1451,129758144053347),(1452,10470228001),(1453,8892123343588780605472),(1456,120407261962379),(1457,563012083009781839),(1464,63228026224710),(1469,1085497266461343889),(1471,121510666248348),(1472,15089945614031377539106),(1473,30238717501454),(1474,936862529195171882),(1476,76171477202680176610246688),(1483,127007486197895),(1485,990912328840241299),(1490,100616052662425),(1494,6973711533054328791094),(1502,68727597342752),(1504,14315123789751940145186),(1507,14905419600110645796898),(1509,102816485294234),(1511,1139547610761617589),(1518,120407194804371),(1523,124807925784691),(1524,120960977551507),(1525,120411087610010),(1527,1116992773347541015),(1528,6899902026121131114550),(1529,8670987648019868237962),(1531,16107626608),(1533,1049465169229701254),(1535,103366643761299),(1548,98416425255046),(1554,119856968712225),(1555,32438814482449),(1558,517946396499173414),(1559,508936997617008665),(1560,29922832695026112912244742),(1561,111607611670570),(1563,562982392168710161),(1564,120410684514451),(1565,1139531115805270173),(1566,100065759912075),(1569,1135039612953682121),(1572,8043496572600890507354),(1573,1053963823470960778),(1574,128108541304966),(1576,126458401448070),(1577,87971601817739),(1581,927828394320977935),(1582,355810211233259542),(1583,62128313196576),(1585,48384014999583),(1588,68723436568618),(1591,986376289995923603),(1594,63228093358106),(1595,16711598134),(1596,1058449279075737739),(1601,9298244509318241452204),(1602,102815008759955),(1604,986399381686542483),(1605,102816753819818),(1611,138553096110173),(1618,481935193277063238),(1619,1053944578930204827),(1621,986391685037899935),(1623,806231754809622662),(1624,9335151511563211866284),(1630,8855491084563197567006),(1631,9150666024530091565088),(1635,16711401502),(1637,5368971289),(1638,32989040082969),(1639,1139544862318485692),(1640,136899801301022),(1642,8634058098081557733406),(1643,481935743771074586),(1645,990912328639144093),(1648,1135026963468754974),(1650,15053101674829869383732),(1651,129207314809039),(1653,3691380761),(1655,1116992773347287094),(1656,1117024664621293736),(1658,16644243545),(1660,8043600158138682769478),(1661,113259898937422),(1662,128653061865561),(1664,100615917871134),(1667,1053962173465305226),(1668,9298280541963685331113),(1670,36271648783040158756298792),(1672,1080977172481056822),(1673,111611974221965),(1675,7600878300365559554063),(1676,123616354679158742280585245),(1678,3959816221),(1680,1116994974383554617),(1683,87421443252359),(1686,8120664089),(1687,1080994218401956011),(1690,120410617364573),(1692,9298086833846011641903),(1693,9150310227519171952656),(1695,623996742093032377854448730280),(1698,6107160601),(1703,8634112174271025463430),(1705,936862528054116378),(1706,824246153520562329),(1713,129208052998283),(1717,103366643605651),(1719,124806650757288),(1723,126456052301847),(1724,9150404784419448447030),(1725,65893947393870761792094364),(1726,5903665253400881897533),(1728,990912328102273181),(1729,72542264354729364227014685),(1735,544998782937538582),(1738,62129655382063),(1739,986372986695319574),(1740,517946396499173398),(1741,1139513522210095258),(1745,83572547854352),(1747,927840490828922958),(1751,8633913996085943459883),(1752,8043483057952845250653),(1754,136349106503713),(1757,126455918198952),(1758,111607678853162),(1759,130305751867434),(1760,1085495067438088337),(1761,355825057190502431),(1762,30790016876575),(1764,62126433886240),(1766,32439284318227),(1767,25840603807761),(1769,9298212913740494864432),(1772,8634062628076712550547),(1777,102815075917981),(1781,990912328505090187),(1782,66525755678752),(1784,2028374673607216617579044183277602),(1787,102815008792721),(1788,720663362091032723),(1794,824246153520488583),(1797,1085496717511073962),(1800,136349643145248),(1802,9335137998015349260457),(1803,139100838273117),(1804,55011954670742183938793606),(1808,112434676557185976996626482),(1814,563012079788089376),(1815,824252750724522122),(1816,544965794837422121),(1817,16624574905800796888358939),(1820,481918149437308975),(1822,20605468108576883489900163417705349154),(1823,8194393096125310387352883786219554),(1828,1139543212648169648),(1830,129206173704365),(1832,13893214406),(1834,1085497268072161425),(1835,139104597016669),(1836,112434676561689027270869044),(1837,1085494517279621265),(1841,9298240006262598221958),(1842,1116992773615460380),(1843,9298140897929844932640),(1844,544965794635972625),(1846,9298276019117369720864),(1847,1085494517682217105),(1849,11812519982),(1850,66523205206033),(1852,6789090952341407989849),(1853,1135020366264647741),(1856,136349106249744),(1857,126453501534287),(1858,136355548889177),(1859,1117024655157493777),(1861,8120926240),(1862,819742553691848843),(1864,1121528812259319953),(1875,1116992772810154000),(1876,9150404794860983148576),(1877,66524480462880),(1880,1135026962529230864),(1881,995410430440046736),(1885,9150404802557564420126),(1886,1135026963334766624),(1891,563012083009536042),(1894,1468222412025290758),(1900,58830449418317),(1904,544997681010171936),(1906,7674566196924947456136),(1907,10470162465),(1908,63228025741338),(1910,614066924616559864928273309728),(1911,8121024567),(1916,123616354661145993307029538),(1919,75263491412736369298186390),(1920,1139540462795194525),(1921,9150512885655724064800),(1924,9150427321111833264248),(1925,9298244509318241558704),(1931,8121122872),(1932,9150639005135377129515),(1934,8855491099955487432747),(1935,517963989624741919),(1939,10604445729),(1941,1116994972370542650),(1944,1135020366264770638),(1945,65892213210749708293578784),(1946,1135039057962598493),(1948,138548666663001),(1949,15436283993),(1952,9298086840442343325728),(1953,68727597170717),(1954,8855279415932480438384),(1957,9298244509318174343337),(1958,131951999451169),(1959,68727060914193),(1960,4612231017211802509341),(1962,1121499673859096746),(1965,131954684067921),(1967,85772108242972),(1968,9150512881256066572303),(1969,1058472920723611783),(1970,981870490338172944),(1971,130304208887976),(1972,842260551895662620),(1974,76170960693846110863327258),(1980,842273747645841542),(1986,136351924822074),(1987,1117012562409136157),(1989,119857371365409),(1990,10671570967),(1993,1135033558055477280),(1994,62125561430054),(1996,126454038732857),(1997,102264782405665),(1998,824246153520504977),(1999,100615985504289),(2000,114363102224523),(2001,842260551761551505),(2002,15436218401),(2007,9335137990317962666160),(2010,50582836740113),(2014,1139543212648112304),(2015,1080977170870444062),(2017,62126433959983),(2019,1116992773346951200),(2025,62128581246993),(2031,76473708761182573486997692),(2032,11812552750),(2033,562999986166915101),(2036,62127574745120),(2037,50033081294880),(2039,517946396431958042),(2043,716158662750683281),(2048,481917599077490714),(2050,563012078982660125),(2052,1135037413930401981),(2054,63228026109978),(2055,4612167936026800947247),(2056,10604183582),(2057,132503030800430),(2063,9335174029561348718773),(2065,87421510426759),(2068,11409866798),(2070,1035927981263085614),(2071,9150287688078612226075),(2075,1139535512979595432),(2076,486447589735653418),(2080,70730204155713530599227418),(2089,1053969871657287846),(2092,126454038192151),(2094,65289410679054060817121415),(2096,129207314800841),(2103,563012083009585199),(2108,702640715096104976),(2113,8634058125025498710151),(2116,126457729998987),(2117,8744698040578771058832),(2120,819742001720664094),(2121,100615985512583),(2123,846779544954421395),(2125,33853797089752859659329570),(2128,1134992878205534240),(2129,1135026963065995296),(2131,1116992773749678110),(2132,1117024661197946937),(2133,9150666037728257966112),(2134,563016477834666016),(2138,8855364983772758269967),(2142,1035927980054610002),(2144,1035927980457263186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10843c684a508fd 0x27a2146c28d0382 0x26141cb8c49032a 0x6045464195984a) (w 0x12dc1748c691466 0x23446b181950a96 0x6fc2e58189051a 0x6c07c80810cfa)) (q (w 0x101c1f284070656 0x2674568819e8103 0x6061dc87f081f3 0x175c1c78683199d) (w 0x8ec7de83732026 0x1af430589c1087a 0x201c41a80d4832b 0x9a40ca83d3113e))) (q (q (w 0x604174867d0baa 0x23cc00d8081080e 0x1754023818081ab 0x6c33e80d509da) (w 0x354276812f0102 0x11e33e80810036 0xffa06ac1c71255 0xba433e85d5032a)) (q (w 0x4be00d840710e6 0x1d5a0c0c2e907fd 0x6560e189111bf2 0x4bc276818110e5) (w 0x6c33e80810baa 0xcac02388bf12d6 0x11e20383e50036 0x2f1c6e6898d0675)))) (q (q (q (w 0xd140eb82430526 0x23444948c691626 0x98c43982e904d2 0x4be023801b0cfa) (w 0x15dc14c84751129 0x17cc2738a8d0676 0x8ec4f485e90232 0x10844688c69072e)) (q (w 0xba4479856d0d9e 0x11c33e826310e6 0x206097801b0102 0xd1410085291149) (w 0x139c6cc833b068e 0x75c11e89e90232 0xba44688c69072e 0x2040c4837d10e6))) (q (q (w 0x11c33e8263025e 0x6e20383e50036 0x11e402850715ed 0x11c4f5814d0eb9) (w 0x2060a38439172e 0x24142e68d1d1cc9 0xcac2ea837d12ce 0xe42998081008e)) (q (w 0x2412040c32b0036 0x246441888dd09b6 0xba413485d512a6 0x42aa097c081163a) (w 0x241409785730696 0x2060408b1d0e32 0xd142e6883115a9 0xf4c482834b068e))))) (q (q (q (q (w 0x1f0a097c2e904d2 0xe4c4fb414d81b2 0x80c38886e50e06 0x37c2db866d09de) (w 0xcdc35586a901ce 0x42440c0c50705d2 0x1fc4400832b100a 0x6c01c87f90fd2)) (q (w 0x68408e819a8313 0x97c06182da823b 0x474154405780ae 0x201a040c0810312) (w 0x30e283892d1462 0xe419588052122 0xdba08ec0810036 0x21f4334832b1a42))) (q (q (w 0x2040c4c87b102e 0x24446fc8938837f 0x1de2101c1c30216 0x42c488835b1202) (w 0x4bc0df425f8386 0x314c4b5412f8baa 0x3545ac41bf8342 0x20409781bf1dce)) (q (w 0x1147f74081823a 0x264c0f38299081e 0xe4c1c88c2d1c62 0xcdc1e380e701be) (w 0x1fa43fc82b705d2 0x201484888010fe2 0x3b8443b411d8656 0x237a097c08110f6)))) (q (q (q (w 0x3b8474289290a36 0x4bc04081bf8696 0xd1c1a283a2851b 0x23744848e2d1b92) (w 0x175414688311182 0x4be09782e90102 0x1fc1358c7510d9 0x365414e886b0aee)) (q (w 0x9e413683331516 0x39c06f87250e4e 0x1aac32583130b6e 0x6e41e3878d0d52) (w 0x129c15b8a310382 0x204443788771f0a 0x4bc040801b0072 0xa644c9407f8696))) (q (q (w 0x4641ba8fef0786 0x30b413481d514fa 0xba419b80d301be 0x20408e807f04d7) (w 0xd2c097801b0072 0xe5c20e892480ff 0x103c25d865484db 0xcec38582010b0a)) (q (w 0x8f427381e70dd2 0xdd41b989f70232 0x9ac1e08347068a 0x21ec41888c105d2) (w 0x175408e812f00fe 0x1fe040801b0072 0x20d41dd847901f5 0x26fc40b90ad0562)))))) (q (q (q (q (q (w 0x62431180810696 0xd141588e3c81f7 0x1f944118d1d068e 0x9a42ea86bb076a) (w 0x28ba08ec83105d2 0x1d7c050858501ce 0xd1414986f10676 0x24a463482b10566)) (q (w 0x47447282f11626 0xba413480fb1062 0x6c2ea832b0312 0x120207dc07f0102) (w 0x24b41b8411d894a 0x4be43d8d211f0a 0x62607382010675 0x5943128e311c7d))) (q (q (w 0xd8c2078701026a 0x27dc0eb823d0312 0x333c1c7837506e6 0x12432884bb0cce) (w 0xba42ea82690caa 0x4bc04082630b06 0x6c01c807f01f6 0x9ac06140498656)) (q (w 0x8f416440c38696 0x31a41a3834513ee 0x20c4472826b072e 0x62413480c3100a) (w 0x4bc02482e90baa 0x20400d80390656 0x201a01cc0fb00fe 0x30f2024c26b04da)))) (q (q (q (w 0xe41ae407f838e 0xadc31640398036 0x30e1548a068103 0x6e00d86910071) (w 0x87a01cc3e10ac1 0x2a3c543812b0032 0x1ff407dc0e51706 0x27a2097c8f310e6)) (q (w 0x67c08c813f12ba 0x26840fe833b01a6 0x4d6174801b028e 0x4640cf80290705) (w 0xa3c11d836d1fde 0x4d600d832b026a 0x233a10fc2e90861 0x21cc136c32b014a))) (q (q (w 0x13d41888d98851b 0x101426287751c42 0x15142bf857d1db2 0x1954328821f09a6) (w 0x1a7435d82e904d2 0x1e640e38566843f 0xb5c1a482c30f76 0x76c4658905112a)) (q (w 0xa34464869d043e 0x4bc43981350036 0x32942a380cc83b7 0x12345778b811fd6) (w 0x225416b88a5068a 0x9a44108905160a 0x232c464869d05d2 0x6c09a81db04da))))) (q (q (q (q (w 0x2912066c873025e 0x277209ac119027e 0x51c0cf89a101a6 0xaf41eb41db8036) (w 0x234416b834516c6 0x11944828b05112a 0x9b4465869d0822 0xba4097813503b6)) (q (w 0x4d6439801b019a 0x27a464b81191655 0x3d3c1cb827f1d62 0x4d4208812f11a2) (w 0x232c439801b019a 0x4640698a56819b 0x4d60d0819d0336 0x33609780cd0186))) (q (q (w 0x6c755869b13d1 0x664469412f85d2 0x33443982e904d2 0x6c06688d31dc2) (w 0x22ec78088a48333 0x23ec0f382010be6 0xadc48482c11f2a 0xe4c46580a512ba)) (q (w 0x38e415f838f0722 0x9a40cc824512a2 0x334195887305d2 0x6c46440a58d76) (w 0x4642738d768333 0x66412289511412 0x33419580a510e6 0xba41228426814b)))) (q (q (q (w 0x2940ccc8731192 0x1fc2052c01b019a 0xcac0188d210a76 0x292066c877014a) (w 0x131a066c0cd0d22 0x1f920edc80307d2 0x2694853839504be 0xd2c1958031025e)) (q (w 0x334348821f920a 0x60440040cd814a 0xc43b590a70fd2 0xba413480a50656) (w 0x29434880cd0186 0x33606680c3026a 0x29434880310651 0xafa018c0cd0656))) (q (q (w 0x1a44690418183ae 0x23ea12fc8771212 0xa362fa826d874a 0x334052832b04bd) (w 0xfa449e84c684bf 0x234c15b831a8553 0x3f1c0fc8e64857f 0x32fc1ca82b71212)) (q (w 0x6fc46e41f98656 0xafc4a8811903f2 0x132442841bf8656 0x1a440df41f987ce) (w 0xc400d80cd014a 0x31c264403184be 0x15a4428817b09c6 0x177c545801682f7))))))) (q (q (q (q (q (q (w 0x1c9416385f9053a 0x16dc33680e701be 0x3bbc7e186a90c96 0xcac43d8d211f0a) (w 0xadc00d887510de 0x6fe693893a802f 0x6e40e08691002d 0x21dc35d8a070306)) (q (w 0x3340c08031014a 0x37c0ff89fa802f 0x28247ca83910726 0x9144a88e39008a) (w 0x624134813b0966 0x11615b801b05d2 0xf0c26a84e71001 0x254471c8a090232))) (q (q (w 0xba402288d31e3a 0x6c0668181002e 0x1a441b840178062 0xc4052832b0af2) (w 0x21d400b887d20de 0x11643b801b019a 0xcac6e986910309 0x11400b801b014a)) (q (w 0x13542738806814b 0x38e48078a090232 0xc4052824512a2 0x33402282e9002e) (w 0x3340188045013a 0x9b2018c3e5002f 0xadc4848dc9068a 0x2af431d40459dc2)))) (q (q (q (w 0xd72052c0d3013b 0x233a066c873002e 0x233a12fc8cb02e6 0xd2c04e426d9dc2) (w 0x66c0ce80d30036 0x233c04c87fd0342 0x2ea164c25f013b 0xe3c5458a950be6)) (q (w 0x1aa47e186670e0e 0x233c77785070696 0x33416486bb002e 0x2ee00b835d1196) (w 0x13da16bc0df00f5 0x255457e84af07da 0xac471c82df05c2 0xcda178c6ab0786))) (q (q (w 0xb5e2dd86e905ae 0x2642018c0310175 0x33400d832b030a 0x2ee00b835d0062) (w 0x2960ce80a50335 0x61600b835d0591 0x2960d0801b0149 0xb2615b900f11a1)) (q (w 0xb2446f840311b9 0x61405d813b019a 0x5c1ae801b0062 0x1f9a00bc01707ca) (w 0xce2018c5af0406 0x120205dc0e70402 0x26e6e084a50136 0x26fc1578f8516b5))))) (q (q (q (q (w 0xcac690887b002e 0x2d6a061c0c3019b 0x5c4df82af0a0e 0x87c49a8986830b) (w 0x201400b892303fa 0x30c31482e90132 0x248c17f89be8407 0x87c06182e9119e)) (q (w 0x30e10180c3026a 0x2014101c5070a35 0x108c32042c9a14e 0xabc739877117f6) (w 0xd7413e801b137e 0x233c19580170186 0x61217fc0c306ba 0x40b2188c8cf0696))) (q (q (w 0xd740ce819b194e 0xcac17f81a11482 0x30c00b827d0036 0x429c0c288048187) (w 0x38e20c2c0990656 0xbfe3ff82e9138e 0x1bdc2108b0b19a9 0xe3c6e085df12ea)) (q (w 0x1b5436c802f0be6 0x16cc33382ff1096 0xc2838eef0d52 0x429c0c280ed130e) (w 0x1fc412288050656 0x26400b80c30ffe 0xd2c101402f8036 0xcce03d899685ff)))) (q (q (q (w 0x2f1a1b7c2ff119d 0xf346cc8d3b07e6 0x62441888c112ee 0x22ec456437385d2) (w 0xd1c0e1817b03ce 0x4640c48373134a 0x25441c783930722 0xbc04c812f05d2)) (q (w 0x20c446b88c110f6 0x59400d82ff0186 0xb9c19683328313 0xd141e58e391782) (w 0xdbc0c4835c85cf 0xe54097835c8313 0x21ec1b781890fca 0x21ca0c4c09905fe))) (q (q (w 0x26c7d2433384d6 0xd2c0d083c7055e 0xfd4772875686df 0x12040b588c70826) (w 0x33ac7d287bb094a 0xdbc1c783c3109a 0xbc1a583330342 0xdce0618189002e)) (q (w 0xd2c1e382f11129 0x4ec2838e3903b2 0x1d40ff82d685e3 0x208445888950032) (w 0xe4c1c889170536 0x9141a582f10786 0xdcc4ae40758276 0xccc439807506de)))))) (q (q (q (q (q (w 0x62401780170c46 0x1d61a580c30036 0xd7432581bf159d 0x129c7c281c10f1a) (w 0x1d40d0802f1f36 0x9ac1ae41bf8312 0xbc1a58075037e 0x38e203ac0c30312)) (q (w 0x6fe13582e90782 0x1d443d88cf06ba 0x30c00d81890276 0x1a44439402f805e) (w 0x3ec8084075805e 0x30e017869d00ea 0xcea07dc10b0329 0x1ba40fe86e101ce))) (q (q (w 0xabc15d81231ce6 0x257418789e913ee 0x3543cc80fb0fba 0x5c17482690f76) (w 0x24141a38349068a 0xf9403a80c31042 0x30e0178691005e 0x30ec04d83df0885)) (q (w 0x22940e2833f04f6 0x3fbc12a88bb198e 0xabc1498297178e 0x34c3cc87dd0722) (w 0xf241e681d50402 0x30b46cc89771046 0x5c06182e904d2 0x26e00d802f00ea)))) (q (q (q (w 0x8044108c310171 0x49c0958e330726 0x232412290011c72 0x2e617482690d3a) (w 0x22ec07581f91149 0xa6c0e18019032e 0xefc4ae81e7122e 0x38e408c838f0726)) (q (w 0x20843dd82452002 0xd1c05c8cc71192 0x9a404d83450692 0x1aec311801b05d2) (w 0x30c017801700ea 0xbc348802f07ca 0x21cc09a88f280eb 0xbc1f280750137))) (q (q (w 0x2cf2017c02f0d22 0x105203ac3df0d02 0x23445898c69055e 0x664017887305d2) (w 0x26e04d801b005e 0x28a05cc3e50131 0xcd419c83a10566 0xf92051c3c9079a)) (q (w 0xbc46840c38136 0x1524558842a81cf 0x26c1f2831081f7 0x269406a8db48137) (w 0x26a052c0a50696 0x100c467409b813a 0x188c439809b01ce 0xd7204dc0c3002e))))) (q (q (q (q (w 0x27604d80cd043e 0x36643d180d31fed 0x464472834b1cd2 0x4bc4a8839712ae) (w 0x6c01789e50132 0x3340c2809d0656 0x396431589188187 0xe4415986f10eee)) (q (w 0x238c41a88c50726 0xcac1a590ad1d56 0x39e01780170c46 0x12940fd8c3308fd) (w 0xb9c5e082490e16 0x2c4c49483991d52 0x23044728831072e 0x33412280c301ce))) (q (q (w 0x6c017801713ca 0xd7204ec09d0656 0x201440385071462 0x26404d832b214e) (w 0x29400b40c3805e 0xa6a052c09d0186 0xd340ff86ab0446 0x33656085428187)) (q (w 0xcac283837106b9 0x3392073c02f0136 0xac484d86f107b2 0x42e71c83c705c2) (w 0x1ddc2dc83d90ce9 0xe4c1c886f10ece 0x3bbc35480c30216 0xd2c41a88c50776)))) (q (q (q (w 0x2ec26f40c3848a 0x1d7c05dc1fb150a 0x25d41db81d90de2 0x31a41cc82b10566) (w 0x124061900f072e 0x188c1a580e7048a 0x29401780170132 0x5e04e801b0276)) (q (w 0xacc4ba870b0175 0x6fc5e083c50562 0x3c6480783970732 0x230447288051062) (w 0x26409d801710f6 0x29404e801b005e 0x43a00bc09b0d22 0x21e410887510642))) (q (q (w 0x5bc09c86d913d6 0x6e0cf819d02da 0x339c37180911109 0x246c0ce84390af6) (w 0x12656880c8805f 0x297c477801b005e 0x246c0cf867d11f2 0x6e31480170366)) (q (w 0xbe4008afb0fe1 0x21a442c854b04fd 0x26e00b885310c6 0x221438b8285021d) (w 0x71409c89eb0422 0x67c024819f033a 0xbc3c0809b1236 0x19f404c801b08c6)))))))) (q (q (q (q (q (q (q (w 0x1fbc0b888048037 0x217a017c099002e 0x5640644049802e 0x6e00d80490137) (w 0x26400b85fb0fdd 0x17ec0d9409d8036 0x6e00d8017013a 0x1fba04ec0170365)) (q (w 0x264052c0170d32 0x272061c01b0177 0x6c06180e78d32 0x1a4402486930037) (w 0xf8c01c401b8036 0x5a404780c88073 0x672061c01b002e 0x1a4c061410b9236))) (q (q (w 0x30e00b801b02d2 0x1544087d0890335 0x5c04a41238342 0x6e00d80c3024f) (w 0x5c34880990c8d 0x182c15540c38092 0x2c4c403412b900a 0x10c44282af0256)) (q (w 0x1fc440280c30036 0xbc06186930132 0xde2095c0c30d26 0x30c30588f50942) (w 0x4be06184490036 0x1f9209ac15b0035 0x10c47288ad1fc6 0x27ac37181390842)))) (q (q (q (w 0x2b8448d819f00ae 0x4bc33e812b026a 0x12dc6a940578186 0x2c4c39e88af08f6) (w 0x2b4415789650082 0x22144f8893511fa 0x6c57080570422 0x19f409781350232)) (q (w 0x30c095891b033e 0x30c34980c30892 0x30c34c80c30bf6 0x201404780428037) (w 0x15e0d0810b0083 0x5a402b8123005d 0x1a6404c80170036 0x1a4c00b801b02d2))) (q (q (w 0x6e00b801b02d2 0x3dc0cf8e0515a1 0x70c7cc8104805f 0x67c0b0819d038a) (w 0x324003800501ee 0x6c314867d0b96 0x3bb40ce40578092 0x3243f280f71c0a)) (q (w 0x230446e88ad124e 0x18a40c0805710f6 0x12400d867d0b96 0x10202bc0490bf6) (w 0x12402b808f8132 0x206c6c787788187 0x34c07b80f5064e 0x6c33e85cb1156))))) (q (q (q (q (w 0x15c0618d630092 0x12202bc0490bf6 0x349c2ac40c38192 0x3e5207ac4590c1a) (w 0xb7c46589090e36 0x232407a82452002 0x67c08c801b00ae 0x18a4061804901ee)) (q (w 0x10457f80c280af 0x26402480570342 0x11fc6df8a188083 0x30e48c886680af) (w 0x1e8207ac3d50091 0xda085cf191406 0x12142a28ae11c0a 0x160423e814311fe))) (q (q (w 0x18a407a80411f0a 0x48e024801b10f6 0xad461381c30fc9 0x246466587a10f86) (w 0x1f12095c485094a 0xe5c47287a30f9a 0x3e44cd8e050386 0x120467382cd0056)) (q (w 0x48c08c819d0036 0x18a407a80f7033e 0x6c09580490082 0x12407b8123033a) (w 0x3e6020862901ea 0x149409f8101125d 0x27c423482330bf6 0xac4cd839508fe)))) (q (q (q (w 0x141c27b819f0232 0x21cc095848107d6 0x3d402080f7033a 0x6c07c80490c52) (w 0x4ac23f89f10f96 0x3dc00d80f9033a 0x124020862910e6 0x15c46b402b81ea)) (q (w 0x27c4095802b1e32 0x10431480f7033a 0x12400d80f901ea 0x23c0b4402b90e6) (w 0x1f92020c0170056 0x6e46da87791f3a 0x10457f810f0086 0x5c01581a102d2))) (q (q (w 0x18c422982708057 0x1614328869f0102 0x1bc41b5875f0ede 0xe441c983571be2) (w 0x10615b8dc91212 0x15e04c80a50055 0x37244848391153d 0x1a64015408f856e)) (q (w 0x20340208852814b 0x112a07ac01710b6 0x8f41c8835708a2 0x242427882871d16) (w 0x207442c808f1b92 0x203442985d501ea 0x219c00d801710b6 0x294015801710c6)))))) (q (q (q (q (q (w 0x10e4538839c81eb 0x219c283801b0eb2 0x2bd413140f9802e 0x15f425b88690a8a) (w 0x6c07c885914f2 0x3e600b88670a0e 0x162440e82631ccd 0xac283801b01f2)) (q (w 0x1a6407a801710ce 0x36fc34540f58056 0x51c4078b9b17d2 0x25cc22f885910d2) (w 0x218c2a284850e5a 0x11a40478e8b0b02 0x15c42d880d10a6 0x5c433802b0a0e))) (q (q (w 0x2184015835d0036 0x3d400d80171b5e 0x5c0158095014a 0xae00b8c768037) (w 0x6e00d86930036 0x10e41ce906107d1 0x256186828c80af 0x29623487310c69)) (q (w 0x15c207ac69302d1 0x1fba04cc01b0132 0x1a4c00d80170772 0x2e43f740998132) (w 0x26604c85fb002e 0x2e600d80171601 0x2e400d86991129 0x2c4c4c183ca81f3)))) (q (q (q (w 0x29843d082c303ee 0x3e14280850501e2 0x123462f891919ea 0x2e400d8b2d01f2) (w 0x26a07cc5d50132 0x349c3df409b8d32 0x24643aa8a0106b2 0x2d400682db0eb6)) (q (w 0x2e404d80f911ba 0x1a5a04dc0990036 0x27404c40b98842 0x296204dc09b0d26) (w 0xc3411383931fd2 0x372431885010a0a 0x344415b81311212 0x214c406885b10c6))) (q (q (w 0x3e600d809b002e 0x224404782450081 0x5c435889d102a 0x20c421440418036) (w 0x23e24682b7050e 0x3e4349809b0082 0x243469687be8083 0x28044e88e051a4e)) (q (w 0x21dc07c88dd1232 0x1a4c020801b0132 0x17ec07c404181f2 0x5440cf40418082) (w 0x26e47980408133 0x26e04d81270081 0x5a40d08aff0191 0x26e020809b002e))))) (q (q (q (q (w 0x26a07cc23b17e5 0x5c02081690d32 0x5c02081690d26 0x26e00689348083) (w 0xe5c4d7871f178d 0x18a2080cb13177a 0x6c23640bb8176 0xac41a8410f8176)) (q (w 0x3342091cb131252 0x43e05d8017021e 0x43a093c289090d 0x2ee00b80bb01ea) (w 0x11543d7851716b5 0x3d6020801710ce 0x39cc07a821107a9 0x10405d80d514c6))) (q (q (w 0x1674424819e81ab 0x258c20f8e2f2026 0x182c27689311382 0x10405d801b0e26) (w 0x43e00d8e6c81eb 0xd6a095c0f112fe 0x70c6aa89110086 0x43e04e810f025f)) (q (w 0x4fc098cf8d1b2d 0x43c00d8cf50c0a 0x4e600d8b88826b 0x19f407a810f026a) (w 0x3d605d80d5013a 0x1e6c087c48f1231 0x28fa0a8c8d7112e 0x1de20acc01b15ae)))) (q (q (q (w 0x99c814415b8086 0x1c4c1ea80050422 0x3d405d809d0082 0x4e4097815881eb) (w 0x35404e80f5026a 0x31bc0ad409d8176 0x3c40e38d270132 0x57c69687c48133)) (q (w 0x75c12182ed1e62 0xddc1ba8b370afa 0x255c30481190a0e 0x10c07b8e05033e) (w 0x6c33e804104c6 0xd5409140d58132 0x20c444e87c311ca 0x354078c87b1182))) (q (q (w 0x19f402082630132 0x98c09580d58036 0x274024867d0082 0x424c02140f58176) (w 0x48c61b87a08247 0x151429f84211a72 0x189c0de8f03027e 0x10413180d501ea)) (q (w 0x274024801b0cfa 0x94c3de40d58176 0x146a07ac8750fbe 0x25d2091c60d1e56) (w 0x46407a812312b6 0x10c07b8e05033e 0x3d2091c099119e 0x255c304811912ea))))))) (q (q (q (q (q (q (w 0x10c07b8e05033e 0x6c04c812301e2 0x16041a980148133 0x25dc73a8787053e) (w 0x1e3403782b5091e 0x5600d886f10d6 0x3c63cd890f0fbd 0x3d63c8890f0fa9)) (q (w 0x91407a87870f31 0x52078c01b01e2 0x30ec07886270206 0x6c02180050886) (w 0x1043a780490132 0x6c7b0810a802b 0x189c09f8d5481eb 0x1e52081c01b0a22))) (q (q (w 0x1c08180f1027e 0x3d40218015000a 0x12400d80d50132 0xf5200ac0bb013a) (w 0x2e92017c049005e 0x98c09c8e6d0386 0x6c024867d0082 0x70c0ce4099805e)) (q (w 0x1f343c840d581ee 0x28fc74180d50f66 0x3d402185071232 0x12400a802f0132) (w 0x5605d801b013a 0xbe00a80e70175 0xf2c4a182e50d49 0x1b6c333838f0ca2)))) (q (q (q (w 0x160c72a83e90daa 0x5431182630c16 0x215c6f6810110d2 0x203442d802f0036) (w 0x10400b886710a6 0x2762628bc68133 0x1a5413984cd0796 0x11442a283531446)) (q (w 0x24647458203090a 0x21a43a780151286 0x6c42b8ded0202 0x214c406885b005e) (w 0x264020801710ce 0x10ea04cc0150d32 0x309c2c0857f1bda 0xad424789ef1626))) (q (q (w 0x215c433878b00de 0x6c00b885310b6 0x5429280990d32 0x284074402f805e) (w 0x11ac52586ff201a 0x2b3424283db07de 0x250c48c8e8b16e2 0x215c6f6885b0082)) (q (w 0x216400b88670036 0xbc05d8183002e 0x17a00ac0150d32 0x5a405d801b9f3e) (w 0xac00ac017002a 0x17ec00ac0150d26 0x33d46cb40178092 0x541ae80168057))))) (q (q (q (q (w 0x217200bc369002b 0x1a8c686402f8a6e 0x156c2ab862f0446 0x29ac4758c5f15de) (w 0x42a44d88e65091a 0x10e4076801512fa 0x17c42f980890842 0x97433e88db060a)) (q (w 0x3b41e54041802a 0xe3c4898149055e 0x5412e8385071a 0x233c1a5897c8093) (w 0x97404480ed10be 0x1984182406f802a 0x54020804900de 0x97421c84e08083))) (q (q (w 0xb2c500406f802a 0x2fdc02485550c5e 0xa9c21c8015055e 0xc142f888ef0be6) (w 0x97433e88db01ae 0x1042fd80150082 0x19f42fd806e8083 0x12600a84391592)) (q (w 0xbe00a802f1059 0xbc5ff80bf063d 0x20bc489402f802a 0xbc1c2838d071e) (w 0xc142f8808901da 0x5412e867d11b6 0x104349804107ca 0x225406287dc805f)))) (q (q (q (w 0x221c4c0404191a2 0x545e5838d0de6 0xb2c16f850a80df 0x2a8c36881cd070e) (w 0x2cc01e86b90a7a 0x92c27f8cfd0b32 0x1ffc54780e50232 0x15ac2e480ed10c2)) (q (w 0x371201ec01504a2 0x1c243788019068a 0x2a3c5c1824b135a 0x1f746bb85f70bf2) (w 0x177c56c885f1162 0x6421088f08033 0x1084206409981da 0x1ff404c88ca8167))) (q (q (w 0x76c01c823b007a 0x2f3c2b5821b0a46 0x19cc01788030c32 0x386201ec01504a2) (w 0x120408b811507ea 0xf8424f803b0392 0x3f4c36181f68133 0x2ee1af879b0796)) (q (w 0xcbc66d80111dfd 0x10cc0e480990996 0x13fc67e840d0b32 0x9440a480e50496) (w 0x26600a87ff10c2 0xf2c59c855d0a41 0x2ec04c89610fbe 0x177a04cc8d311b2)))))) (q (q (q (q (q (w 0x2ce46885f50166 0x46405dcd770319 0x232c11d80b301ab 0x19cc01780990ffa) (w 0x5201ec8f3007a 0xbe400a409985ee 0x39e1d680148167 0x52074c3ab0029)) (q (w 0x98400a40f184b2 0x40612e801481eb 0x52081c6570029 0x55400a410b82ae) (w 0x45e0a48014822b 0x52091c1530029 0xe0400a412b829e 0x4d60a28014825f))) (q (q (w 0x5209cc13d0029 0x50400a413d8296 0x5061c28014827f 0x520a2c3890029) (w 0xe1c00a41498716 0x53e1d980148297 0x93a0a9c38d0029 0x5c1774155802e)) (q (w 0x566128801482af 0x520afc25b0029 0xdec00a416185fa 0x5be12b801482db) (w 0x520b8c3b10029 0xdfc00a4183875e 0x6264a68014830b 0x520cac98b0029)))) (q (q (q (w 0x2fc400a4197969a 0x6f64a580148333 0x520dfc6b10029 0x275400a41c1975a) (w 0x69e0d3801483b7 0x520fbc6f30029 0x32ac00a41f98df2 0x7f6642801483f7)) (q (w 0x5210fc6fb0029 0x1c3400a42238e56 0x8ce3a28014844f 0x5211eca910029) (w 0x22400a4243979e 0x91664580148113 0x52124c5550029 0x35ec00a424f9536))) (q (q (w 0x94e644801484a3 0x1c9212acd9b0029 0x5c43f4257802e 0x4de00b813684b3) (w 0x5212dc7b90029 0x3e8c00a425d903e 0x98e162801484c3 0x52133cf090029)) (q (w 0x163400a426b9ed2 0x9ce7a2801484e3 0x5213dcde30029 0x1db400a427f904a) (w 0xa266c08014850b 0x52146c7850029 0x1e7c00a42ab8b3e 0xb163d580148577))))) (q (q (q (q (w 0x52166c8a10029 0x136400a42d78bda 0xb864d5801485b7 0x52172cdd90029) (w 0x22d400a42e78b86 0xbb6528801485d3 0x52177c5c70029 0x163c00a42f19066)) (q (w 0xbe63e0801485ef 0x5217eca930029 0x25f400a43059ad6 0xc4658a8014861f) (w 0x5218fc7e30029 0xd8400a43219eaa 0xcce30c8014864f 0x5219fcc790029))) (q (q (w 0x40dc00a434d9076 0xd66489801486ab 0x27221adc9150029 0x19e400a435f802e) (w 0xda684b801486c3 0x521b5c82d0029 0x2b2400a436f9576 0xdce307801486e3)) (q (w 0x521bac6110029 0x210c00a4377947a 0xdee422801486f3 0x52046c08d0029) (w 0x106c00a43018602 0xe06573801486ff 0x52106c20d0029 0x1cfc00a42298452)))) (q (q (q (w 0x24e04980148707 0x52116c22d0029 0x13a400a4385926e 0xe265e58014870f) (w 0x5202ac0550029 0x1c8c00a416382c6 0xe364a380148717 0x52058c0b10029)) (q (w 0x1bd400a43918f2e 0xe566fb80148727 0x520dac1b50029 0x251400a434f869e) (w 0xe663ed8014872f 0x521cec7f30029 0x3de400a40d781ae 0xe8e41b80148743))) (q (q (w 0x521d4c6490029 0x5c17943ab90e2 0xeb649f801485e7 0x521d7c9210029) (w 0x24cc00a43b192da 0xece00b86ea802b 0x232200bc0170145 0x15a403140a3805e)) (q (w 0x62031c14f0752 0xb0457785450172 0x28c11d885f112a 0x19cc031802f0072) (w 0x6646587fd007a 0x2bbc21085450511 0x23442fa88950bbe 0x28c00c88cb0082))))))))) (q (q (q (q (q (q (q (q (w 0x66479803d0476 0x90c01ec6c50b39 0x1061bd88030666 0x1ba051c0db10bd) (w 0x224076804101aa 0xe3c152815c8173 0x15140cb82c50012 0x20043fa874d15de)) (q (w 0x1bc08581150172 0x2241bd80ed0082 0x5140c1803c8083 0xf2044c1170712) (w 0x46405cc389047a 0x360a0aeca8f01ab 0x21a443087cf0aba 0x64020808902ba))) (q (q (w 0x663fe802f0ce6 0x23643ef80c5112d 0x237c0be87e08083 0x62044c8291172) (w 0x197c36f401991e6 0x15a449e88511a5e 0x31608b814f069a 0x26b41608ef906bd)) (q (w 0x394239824b0fca 0x16442fb85f910be 0x108456c85e10bbe 0x60e49e851f11e2) (w 0x23240c18119059d 0x1f820c1c0c50476 0x60c43190a906be 0x84c0f94183818a)))) (q (q (q (w 0x13c44df850f073e 0x201457b8ebb0f8e 0x1fbc40087e90ff2 0xbc00c80c50306) (w 0x21a47a187ce818b 0x3b1c472418390ce 0x3b1c43041f391ae 0x7cc23980e510d2)) (q (w 0x121454780c28427 0x1084206847f0232 0xbc02388cb0426 0x15fa061c0c50476) (w 0xb47ad80111a6a 0x1034219832f07ea 0x641f280c2805b 0x39423988ce8187))) (q (q (w 0x247a062cb01008e 0x30c062423d8596 0x217a061c01907ca 0x641f2804702ba) (w 0x5f43e740198186 0x30e406885b10d2 0x32200cc8f30031 0x57c3ca40c58126)) (q (w 0x324144c00702bb 0xb2e3228340854b 0x3cc0c68cf50b81 0x4bc0c282cb01a6) (w 0x8440ac82a50232 0x3d4446742cb8192 0xb647a080410776 0x2fdc16582a5022e))))) (q (q (q (q (w 0x6401780c50bf6 0x1540498042805f 0x32410890288083 0x643498019005e) (w 0x2b5c860401991e6 0x404c7d7853e805f 0x39c3a7856b0886 0xba062c15f0202)) (q (w 0x2ac419740c9895e 0xde2152c54913e2 0x4042c586730192 0x13042ff861c8193) (w 0xb2e47e82a50012 0x404c0ba86cd1675 0x34fa0bac6010ad6 0x5d47368a63047a))) (q (q (w 0x61401784af0c3a 0x4540ef82cb022e 0x162c339815f0192 0x32608080190722) (w 0x76c2a28ad70af9 0x5d6064838d017e 0x44c85380bd10bd 0xfac0128fc7079a)) (q (w 0x26743218481055e 0xc6410f8217090a 0x1d2c30f81f10ba2 0x1c181816d13e2) (w 0x5d420684330202 0x641c880c9025e 0x4040978288817b 0x2f60648175017a)))) (q (q (q (w 0x2f408188fd04e1 0x57c064812f02da 0x20bc1ac40bd8032 0x3260a08153071e) (w 0xf2097c3551381 0x3f820bac3910712 0x19cc06480b30d6e 0x261a05ec019017a)) (q (w 0x6408080c9949e 0x2f647980bc842f 0x13fc2688621157d 0xaec0a087ad0d72) (w 0x4547f082af15ca 0x2b7c10b80cb0756 0xf9408080491c16 0x1202024c0bd0032))) (q (q (w 0x2fac152854918a2 0x44485040cb8462 0x4460748323039a 0x44c0e781772141) (w 0x8c088814b0632 0x1ad47398219004e 0x18fc31e856b090a 0x5d403483911a12)) (q (w 0x3ce44ac8f5e8047 0x18840e7817709f6 0x2b940a583190226 0xfac6268029004a) (w 0x1a1435c86390902 0xabc80985d7032a 0x2fac30f80650046 0x5d406580fb07c6)))))) (q (q (q (q (q (w 0x1a40a380490722 0x1f1a011c019017a 0x1fa43fc880702fa 0x432012c0c3151e) (w 0x946638231151e 0xf940118119022e 0x1a44c380bd0032 0x117434a40238032)) (q (w 0x17147d7863d17d2 0xf9412a800f2026 0x342444d40258296 0x2fc2618025000e) (w 0xf940fb87951302 0xe3c41780258722 0x26043ca80bf0296 0x2f400c83e503ee))) (q (q (w 0x331a013c0490046 0x2f401381190176 0x45c5318024804f 0x8c01380ed130e) (w 0x8e00c80bd0092 0xa341b0867d01ad 0xd02012c10105b6 0x9140f683850422)) (q (w 0x9240a0812f077a 0x42c08a8fe10cb2 0x4043be82e7004a 0x81c8098e72804b) (w 0x5641d08255001e 0x24c349804103be 0x81c69f400f828e 0x1040ac800f1ce6)))) (q (q (q (w 0x8c00c8693004a 0x298c4c383ca801f 0x96c1c7800f055e 0x3e00c80230126) (w 0x31422182530f29 0xa9a013c74f02be 0x1a4c38980270622 0x81c1a04049804a)) (q (w 0x5841728d3f010e 0x940ac815f0f2a 0xa9a024c0490d26 0x1a4c02488cf001a) (w 0x924572814a801b 0x3415786592026 0x6400788f30bf6 0x77c020400d8046))) (q (q (w 0x22141c6400f8126 0x8c00681151fc2 0x3cc0c688828093 0xf341a1834101a6) (w 0xe343a583e10d2a 0x4640c282a30bae 0x454007811701da 0xabc012800d0216)) (q (w 0x12480986590492 0x8c00c86930e9e 0x42c08a815b0762 0x1248098659001a) (w 0x39b400c80230d26 0x45c076804914c6 0x340858115001e 0x17ec01180190d26))))) (q (q (q (q (w 0x2643a4400d8046 0x668418e72801f 0x512011c7ad1961 0x7040904025871e) (w 0x203442d88590f9e 0xe3c0a78eab1d76 0x141c53f885e8093 0x8f44bd81ab07d6)) (q (w 0x834024839304e2 0x153409040658202 0x23041c7814f0fca 0x149c27e40879062) (w 0x1e847e980e5151e 0x21c1c98271047a 0x219c456897b07d6 0x83403288dd100a))) (q (q (w 0x8f413840658202 0x3b44c3838b029e 0x2ec00680648177 0x82433b40658ce6) (w 0x54c0f0902902e2 0x1940d38389028a 0xc5a032c673041a 0x193c104823d1d4e)) (q (w 0x2ee024839304e2 0x8746f68a49005d 0x218c44c81dd1fd6 0x20a445c88011152) (w 0x194339800d0176 0x2bbc344818c8177 0x2274456807302f2 0x237440288672156)))) (q (q (q (w 0x232405d88c11062 0x23cc0808065001a 0x3b402488ce80cb 0x1940a2800d029e) (w 0x141c0b98e668093 0x2ee1f5852a80cb 0x22b44bd8a8f01ca 0x232c032886703e6)) (q (w 0x12411d820d008e 0x2e44798101001a 0x34024846e80cb 0x11a024c8f300ca) (w 0x1260248119059e 0x1fba032c9b70445 0x9d418740bd937e 0x20141d788668187))) (q (q (w 0x23cc02440c38186 0x11a458183e48093 0x1940fb82228197 0x3ce1f289cf01af) (w 0x210444a81791195 0x2c1458f88a5096e 0x32e06580f306fa 0x3ce45b8c5f0fa9)) (q (w 0x1243fe80cb07c9 0x46458f4049801a 0x342348b028197 0x6bc1ce40fb87ca) (w 0xbb401e40498092 0xc3a01ec1010c16 0x44e42c81118696 0xebc090caf310d1))))))) (q (q (q (q (q (q (w 0x1241c8803d0226 0x44e0808055001a 0x1fbc40390a7129d 0xf408080550226) (w 0x4ca089c0490722 0x216443484b70a96 0x4be08089cf07ca 0x1fdc67084b70265)) (q (w 0xf944e7812f075e 0xe4401e81010226 0x124064800d0092 0x19f406b403d8202) (w 0x21a408888e481af 0x44608888ac8227 0xf406b83e50185 0x12408080c9001a))) (q (q (w 0x30e17f88ac807b 0x23f42b580e704e1 0x3260c681191a9e 0xe2c42689f102d5) (w 0x32406a412f829e 0x2a92064c0e5031a 0x3563e788591286 0xb22099d0a70405)) (q (w 0x19cc09780d50192 0xf41c8820d001a 0xf7408640c98092 0x331c11583e509fe) (w 0x12400680c908d2 0x320c3b48d3e8193 0x233c1c889bf055e 0x43601e80c90092)))) (q (q (q (w 0x27342fe8e751581 0x2a9c24985130a1e 0x21a43c58a790a96 0x216c3f7886710b2) (w 0x124034810d101a 0x261c07d800d0192 0x2162034c04900d2 0x21c0a540c98186)) (q (w 0x2adc08c82df0a0e 0x21e0728a8f0a16 0x10947f589ff0571 0x219c42b89431bda) (w 0x2c9207dc80d10c2 0x2e0c0438ab714c6 0x32425880fb01ca 0x12400682c9005e))) (q (q (w 0x1592017c03d00d2 0x2c6426784891442 0x8740ee8feb19ae 0x227446b8a79154e) (w 0x230441888e50e42 0x2162024c8a51f26 0x12602488670242 0x1244028ce11d15)) (q (w 0xf4034800d005e 0x11c403c849a805f 0x3fac8608841135a 0x12dc094812d112a) (w 0x331c58f837d114a 0x1a4006802f07ca 0xf52017c8f3007a 0x4040208223000a))))) (q (q (q (q (w 0xbc006867d007b 0x353a024c02f0bf6 0x106049804102be 0x1a6017800d0092) (w 0x1e4a03cc8f301b9 0xf3a043c88f021e 0x37640a80c98a0e 0x17f41ed84b51631)) (q (w 0x37b403084710dc2 0x10941b38feb03ba 0xdf40a8808701ba 0x10c04d80130ffa) (w 0x1e4467809b130e 0x1a4024802f001a 0xbc349802f0bf6 0x25ec5618d4e801b))) (q (q (w 0x26c4101402f841a 0x26641014049913a 0x2b5c098406191ae 0x2a04034c00d0246) (w 0x15203cc00d0246 0x1b2c1c2819d123a 0xdfc24084850202 0x1b7204dc00d117e)) (q (w 0x35bc3098e4d0882 0xd540a080b30cba 0x44c56b8a7881bb 0x19417e80dd0222) (w 0x22fc1d58fe10136 0x19cc00681b30202 0x117436d409b80f2 0x341c23f8add088a)))) (q (q (q (w 0x374346840a81bb 0x666a780191a0e 0x23841dd805d08fd 0x325c2a0857d090a) (w 0x61400c81390232 0x25ec6a78029033e 0x1e404d820d051e 0x2bc40a5405d801a)) (q (w 0x67c22a861b05be 0x6b41c940dda046 0x6cc06ec67301ba 0x385c66b40fb801a) (w 0x18406180492072 0x18608c823b030a 0x4ac09c8f3304cd 0x5cc465410d827a))) (q (q (w 0x43e2838a3f149e 0x1f94088c54d19ad 0x43c45688d7113a 0x3ec08c813900c2) (w 0x26c02e80790366 0x3ac1c64061801a 0x37606e800c8137 0x39b464b8d271c21)) (q (w 0x6cc06e8139021a 0x3402e807900c2 0x66c488816280bb 0x1860d0827b16b2) (w 0xbe01783850abd 0x176006806100b9 0x102017c02f0339 0xf62fd867d007a)))))) (q (q (q (q (q (w 0x1f52020d09307a9 0x8a2030c88f1dd2 0x40a473981d12026 0x12345fb822d126a) (w 0x2bfc2fd854100c2 0x4f40ad80f70422 0x10408c81390256 0x1740068069007a)) (q (w 0x6e006805d0036 0x2f7401ecf3b1b2d 0x67c069814713d6 0x2672020c00d0246) (w 0x14f42a2804100a6 0x34091819f0022 0x3409183aa8083 0x260461c800c80a7))) (q (q (w 0x48c037834f071a 0xf940208053001a 0x34c01e40418036 0x104811803d837a) (w 0x32020c00d0246 0x14245624053833e 0x1eec04d815280bb 0x1741a780531832)) (q (w 0x6c1f2800d0082 0x1a602e87ba80a7 0x6c029902307ca 0x422a029c041001a) (w 0x40433e85e90d42 0x2441f2835b05fa 0xbc1bf835b0902 0x340958018805f)))) (q (q (q (w 0x1be63a88a48033 0x61400c8c9707ca 0x10400d802f051e 0x14c09581390232) (w 0x35c1f24019801a 0xbe00c80410036 0x1e60c48db118e9 0x4f409581390232)) (q (w 0xd473c8a3e8123 0x1ed201acd270b32 0x26e0dd87a5167e 0x32c400480af006a) (w 0xd60c28139203e 0x17cc63a839b114d 0x2be0cb82430a8a 0x2206bc0ef00d1))) (q (q (w 0x564057803511fa 0x4e408c80610476 0xd604880d700ba 0x65c1618ae50589) (w 0x15fc2a28f651216 0x71c04d40af9402 0xc9c33b409b815e 0x3f8481486c503a2)) (q (w 0xd41bd809b149e 0x4e408c80610036 0x24406b819d00ba 0x1040298019005e) (w 0x349c3c9402f801a 0x31d401ac48f0f6a 0x2440178c970afe 0x464020806100ba))))) (q (q (q (q (w 0x3400c80530272 0x66a00cc01b07ca 0x640d0800d0246 0x24406b819c805f) (w 0xbc1f281a11502 0x1a4c006801b0032 0x5b43a4400d8036 0x6e05982548033)) (q (w 0x218a017c0bd1009 0x219c43088690346 0x14e15780bc8083 0x42444038a3b0f8d) (w 0xe640d1409b900a 0x37646587fd119e 0x5641c6823d0ad5 0x3ee11d814481ef))) (q (q (w 0x43673d8ccd0f65 0x31d480684250aa5 0x1f5c5298a3a821f 0x436086810f115e) (w 0x82c089c82f1ce5 0x10475581f28243 0x1084090856b04aa 0x340ac823b081a)) (q (w 0x4b60a5838f05b6 0x1dac1a681a30b5d 0xe3c096813b01da 0x4b616d81ef0296) (w 0x39944708ab31285 0xfac09082ef19f2 0xf241e5836d055e 0x250a097c047071e)))) (q (q (q (w 0x4c667c88e11e3e 0x4be16d812f0295 0x58609883eb06d9 0x4b40978987011a) (w 0x174a046c2db001a 0x12042d884170ed2 0xe34096c21507f2 0xb6c0068587011a)) (q (w 0x3da046c00d06ba 0x44c076898701d2 0xe340a5838f042a 0x4842b540f7801a) (w 0xe3c0ac800d04aa 0x1cc10e89fa8227 0xd1415e88c11062 0x3aac4d890a90442))) (q (q (w 0x44c02083c90796 0xb6c046838f1d76 0x1060a580f7013e 0x3d340d18d7d0e5d) (w 0x31c0b280150062 0x4ec79380ed0ed6 0x3dc02081a105b6 0xc61578826802b)) (q (w 0x54c006801506b9 0x7c46789052802b 0xc0c10a83f912e6 0x106080800d071a) (w 0x10404c81010031 0x84a00cc159002a 0x1ce12981ef0842 0x404023823b02c2)))))))) (q (q (q (q (q (q (w 0x540b680410032 0x5b40ac80228033 0x5b40ac800f0202 0x1cc3ca400f8202) (w 0x64007804708de 0x540b6815f0476 0x3c00a40198202 0x2c42a2872e801f)) (q (w 0x3b43b585af1e9a 0x6400781a10276 0xd7400a816d0202 0x20bc382400f801a) (w 0x3e00780b8802b 0x661bd83890a39 0xfe42d886c90901 0x16947394023842a))) (q (q (w 0x1ce08080419e16 0x25e431c85a30901 0xa8c20684332012 0x161c0398101001a) (w 0x1ce006800f0202 0x3af44568ab30fc9 0x15ac1d181831d76 0x1cc1c7815911ee)) (q (w 0x954011838d0296 0x161c00688f70ad6 0x1ce0ac800f0202 0x1ca046c8e11511) (w 0x15ac011838d0132 0x564007800d11ee 0x3d2a039c1010b0e 0x4040ae40b1a026)))) (q (q (q (w 0xfc67a8c62818f 0x3aec0c1804114c6 0xc8c074831d071e 0x56408080b10ad6) (w 0x12bc063800705ca 0x3c0068981018a 0x404039815f02b2 0x95447b856a807f)) (q (w 0x2c3c42b404182b2 0x153c45640c590d2 0x3aac47288d7113a 0xe3c75d803f018a) (w 0x40403980410296 0x22ba01fc00d001e 0x20d446288070192 0x3a62df83f68083))) (q (q (w 0x2e0a07bc8d510b1 0x3dc745880500da 0x15141c685f3042a 0x12fc3f580990dae) (w 0x3447b80270ad6 0x4040ac823b001e 0x9e01f816d00e6 0x1e0a036c5310189)) (q (w 0x1b467087f51f6a 0x2aac10a893505be 0x15ac04c80c7071a 0x564006800f0162) (w 0x4040398027007e 0xe341d1856a804f 0x261c531882711ee 0x340ac802701da))))) (q (q (q (q (w 0x640a94027801e 0xe24056851c8033 0x34007890305b6 0x9c0a9403f804e) (w 0x1adc3638f0a80db 0x240c00c81450712 0x9c006800f00da 0x3e006835d007e)) (q (w 0x216c42c89430e59 0x11c00cc469151e 0x4b41c681150232 0x3400781010b0e) (w 0xfe2ba8804804f 0xfc18a80310179 0x4640068115071a 0x1f4a018c00f004e))) (q (q (w 0x4640138031163e 0x3b2013c101001e 0x34096838d027e 0x3b2018c1010b0e) (w 0x6bc3e9403f822e 0x9c0188119007e 0x26a013c101001e 0x23dc2b5874b109e)) (q (w 0x85401180e9126a 0x3408b8115071a 0x3c0c281590232 0xc601381010b0e) (w 0x63407281b711cd 0x2a3c0db8858808f 0x1fdc77487c680db 0x4fc018811900da)))) (q (q (q (w 0x4042c38023071a 0x8e007800d004e 0x59c1c6821501d1 0x11a036c00d027e) (w 0x23dc2b5806d0232 0x161c0138159001a 0x1f4c018800f0202 0xc4080800f0232)) (q (w 0x2a3c06240478046 0x1b48538f1680db 0x11c55580410cd2 0x3c08c80310046) (w 0x209c1c640238202 0x3b44c3813f14c6 0x3c00680270046 0xdc2011c00d06ba))) (q (q (w 0x10e408a810b03c6 0x398c0a782c4804f 0xc609f813503da 0xe3c07380150555) (w 0x3c1bd8031004e 0x56011800d120e 0x9448148be70905 0xc400a8041859a)) (q (w 0x3c0068907004e 0x16ac81440158046 0xc4020801505ea 0x3c0068907004e) (w 0x11840a040158046 0x8c3bc880f03c2 0x9e007810b022a 0x9e01383870019)))))) (q (q (q (w 0x9c03285ab0465 0x56006800f002a 0x241c4078a8f0e99 0x46400681150216) (w 0x14a013c023001e 0x9c02a8fe10032 0x6600781190046 0x3c06590a71551)) (q (w 0x5400c80270046 0x23464b8c74802b 0x298c427802e804f 0x3c08c8fe1055e) (w 0x5600c8023002a 0x3c006890704c5 0x341ae80150046 0x34348800d0d32))) (q (w 0x560da835c801f 0x2e4007800d02b2 0x56448381ea8033 0x3c09e812b001a) (w 0x3c0068019002a 0x3434c800d0d22 0x53c0768cbf001b 0xf871e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1139543211708235809),(4,98967590600839),(6,46),(7,9335169525958701400222),(8,14161666199),(11,20771499876439061652454516574141038624),(13,139100368879730),(18,11409768509),(19,9298276025714439249946),(21,9150571433550927888406),(22,39881282246199820596116015861612994592),(23,9150404802556759113758),(26,65892323841648162813632536),(27,76473450479735695974989871),(28,9335174029561348972757),(30,8486488649646298300448),(31,120407127711777),(33,126456119214201),(34,37783101313536819548405792),(36,9335169507266533113888),(37,727925065332542500892682838022),(39,774704908217745549),(40,1135033564565282848),(43,1139539913039536262),(45,626472622171607629907098492975),(46,1035947773277397017),(47,1245217),(48,8043708243430227951642),(49,1139531116073803933),(52,1035947773277700211),(55,1035947768780914714),(58,9335151512112833700045),(60,4421959005682383016582727368335386),(61,14351922699557398528015),(63,6715340009791592472715),(64,62129655578671),(65,15053106180627580444704),(66,1139543212648005808),(67,8043708236833560936480),(68,9298239962829606354970),(69,119309226369078),(71,1116954835296837664),(72,981872140344148083),(73,13893034119),(74,309521281765379586957439795234),(78,247613398103517349160107237410),(81,1035927971933904915),(82,1139547611097555151),(87,344407132413676639531403651956837981249568),(89,12148170866),(90,131952066846832),(93,896266358659178518),(94,6715326478095076294686),(96,8855419025868775358496),(97,9335169513857428676640),(100,36574249244889478529810463),(102,309518863618560933369928286242),(103,626472622171607635956560248947),(106,9150566945344731922464),(107,69521278227999868400492659),(110,41210936217137444784229658400060268577),(115,16980091061),(118,10604478497),(120,15772000427),(121,72543592885121180576186400),(122,15771984011),(124,8670987648019867975723),(125,12617728043),(127,14832836815),(129,98415552807026),(130,1080943079164600352),(131,9298140877038586953744),(134,41875428490876227051553840680497578010),(135,76170960414572903972593690),(136,481935193209544730),(139,14698127515),(142,132505044304017),(143,1282428976983931286263464048971205446595592198),(145,14698143899),(146,9335137998013872963760),(147,15053106169081298681881),(149,10671579275),(152,74961444416265147514404895),(153,76473708495427856958226462),(155,27202085446041802861789190),(156,10671595675),(158,10671579283),(160,12617924778),(161,1058466322847834144),(162,12617859226),(163,14698537099),(164,103366039781530),(165,12617924762),(166,1116976278525108247),(167,16980091037),(168,9150639016132104503328),(169,11946770586),(170,1342130966025822218),(171,1378131176279400466),(173,9150620989089345781894),(177,10402971681),(180,12214255649),(183,11611234443),(189,626463855503722754023441506419),(190,4612136397083970347034),(191,72543592777034791599390752),(192,16106512419),(194,12684976283),(196,87421577379930),(201,299616249814134615262965743638),(203,139104932823221),(204,819742553758810166),(210,8670956116765028122655),(212,76171477202666982470475864),(216,36271943908410295394254880),(221,1080983767806574704),(223,1139534965237260402),(224,851280391373021238),(229,8486430094597690875946),(233,80273610948643),(237,120960977617043),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,1621361844134846509),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(252,9335106441476708581423),(253,120409141100703),(254,10671562899),(257,139096341544992),(258,1324087979945549830),(274,3689560502618242146321),(275,1139547060938580083),(277,1139547611097399374),(279,1139540462124204093),(282,8634058125027982229642),(283,544997682620997665),(284,932293505068564511),(288,41210266635166051947873519849559031836),(289,139104932954293),(292,100617327837352),(293,986336699053498390),(294,8486430041270303055894),(295,129207314825355),(298,139100369076378),(299,307039355139001662269479469084),(300,65889777709046191922167814),(302,76473191860486407596326959),(303,1117024664418705440),(304,87421443268753),(306,1053936882281431087),(307,1116980129165262968),(308,7718346802),(309,87421577379868),(310,9150620950600331157536),(311,76473450479735144071774322),(313,1080951332146298992),(314,126456051998777),(315,3357663223379833077775),(317,10738720925),(318,139104395567159),(319,1053940179675463727),(322,8633769856713981050927),(323,544997682687893536),(328,5132063720829809807805934358913071),(340,626472924366164547868888203418),(342,1117012568382341152),(351,74962256307204764893306912),(352,62126098292768),(355,264949393471234821048244518918),(362,797231703320035375),(363,129204562944139),(366,932356181124284463),(368,120960977617055),(372,9335106444225487724591),(376,1053945678844493871),(377,4206109880624634658847),(379,134704872505458),(380,7674777883151541780594),(381,1116979574509649942),(384,1099007516392710258),(385,819754100241612915),(386,12617703571),(389,74962256072979097403523103),(397,9150639002935414358048),(399,8670789457197181001843),(400,136901815599274),(402,20771641853303566356222539050877313030),(404,74962256073004386170961950),(407,14228750536),(408,34155844108738227463258143),(414,6107562013),(415,129205234032779),(424,2535548812342703943442091443748889),(430,1892466),(433,1787947744971800582),(434,337590350458075879600834061618358168199222),(436,103364764582035),(437,819748601005752435),(439,139100167594141),(441,132506923581613),(442,9335174026812435374233),(443,120409141166239),(446,14630674533),(448,139104597278877),(449,139104395952301),(452,12148097178),(458,10671595665),(459,10738720907),(470,1139543212648317067),(472,9334876754598251790471),(473,282280554353289553171869614098),(474,42041866001037801945406582338802278432),(477,138555109113945),(488,3689565013364695097358),(490,136354878382214),(493,1747451637243011144),(498,2039922),(504,1468216364308684806),(507,8560329705973458714759),(517,1139540462124204220),(518,120410416431258),(519,1823976541990764550),(524,72542264476298513800880160),(534,12175256455500821782538),(535,17614299410440977953203345825040949275),(538,129206509478033),(544,995415378242396298),(547,114906549289008),(551,126453501272111),(554,136351656902713),(555,74962256289203565623631904),(561,9298240006267967594703),(563,289708195437664667596891717671),(569,986354840995356694),(571,247615514018885623579934867470),(581,355810211233259546),(587,1116996623651766304),(591,116562259992721),(606,1080943079433035808),(610,1824012830304206920),(616,136903761952921),(622,1139525618113151085),(626,1117019155116458016),(630,9335137998015014060238),(641,7584129072),(652,981884784525885471),(653,1139477232084254752),(655,9335038901779036323954),(666,8855256894083166601248),(668,1139531116342476954),(672,1117012564824948768),(676,132505379938511),(689,16443531378),(695,12027795100049460543560),(709,15705358563),(723,2028377149487147582856308617043978),(724,1139543212648259791),(726,10604134430),(732,1621357445551554600),(734,9335137998013873062076),(743,121510599196879),(749,9150436340954732814368),(765,1499250),(784,100066162573335),(806,833263249386504239),(813,16443138162),(816,15235178610),(817,124808731189362),(818,9335156015710917484658),(825,136354878374003),(829,9335137998014544150709),(830,15436898419),(831,9187564032779678744752),(839,1139540462795399282),(854,9335169526510537777267),(880,1751918947952836614),(881,126457730384006),(883,1769969634775760968),(886,14942272545964605792262),(903,3186983),(906,3186987),(910,3186995),(915,16616587303057544092882480982233595910),(916,80273610948709),(920,1121528814138679501),(921,14942074387581001416719),(922,14351814606019314769930),(923,3318087),(925,6715412023398185041951),(931,9335169523759611019379),(932,626472622134709627167352127603),(937,1058466873409265803),(939,126453636219014),(942,129207314800794),(956,1116972981198831736),(957,1053922586415644778),(963,43433863757841),(964,130305953980587),(967,70729835063185730029289519),(970,70730241049186286936604787),(982,1103481976277581939),(1004,66523607801873),(1014,5829855740962139463710),(1021,247724370401951767),(1028,819754099772031030),(1029,927821796849270862),(1031,819735405792378934),(1035,9335137998007966294048),(1045,797231153564221487),(1052,2454456322104057659217396761985058),(1054,132506990739537),(1055,15089887040847741313058),(1056,7718191139),(1059,986399379404505203),(1066,1035941174596460559),(1070,9335043393282626437235),(1074,1035947768848212018),(1088,9335115471219240435867),(1092,8043298378475171471382),(1093,76171182054745309906165792),(1094,8634112168221362970671),(1097,37480722140563735369343010),(1105,1837523629790265373),(1113,1117012564825276509),(1118,74962256181103973447884832),(1121,6714970653592272502815),(1126,981884784526180409),(1136,136354072313945),(1140,132506990485703),(1142,122407096755090495409217558),(1145,15436333089),(1156,62126165450784),(1157,1080983767806247005),(1164,8120827936),(1169,66524144877606),(1174,1139543212647456824),(1176,1139543212648317130),(1180,1134987379708313724),(1184,623996740801431490887775551520),(1185,136351656386614),(1188,30224916589484681816432654),(1196,68722698223645),(1199,2454456318477427859907135211257862),(1204,1080983221473689744),(1208,131955691233424),(1209,127007553347719),(1211,30789479956497),(1220,113812741783584),(1223,76473708761182573487054993),(1226,544998782736703544),(1228,1117021357562339383),(1230,114363102060679),(1234,136349642858551),(1236,1080947480969576527),(1240,1117005969499996217),(1247,66524144861216),(1248,1139543212648317098),(1253,1139544862318485724),(1256,136355549470854),(1263,37782621630646255477915682),(1271,43435876941838),(1272,132505044328583),(1276,517944196267687955),(1280,131955220938833),(1285,131951059410991),(1287,91819892490375),(1290,1085481867526012953),(1292,9150670557827942711496),(1298,1139539913039519898),(1300,6715263390866586460175),(1304,563016481593032760),(1306,1472695771055865862),(1309,68723235094557),(1311,8043708243432174190624),(1315,8670951612621752713350),(1321,981868287690743863),(1325,8120926288),(1330,34155843964615892427595790),(1331,9298194926833399881760),(1335,7674750846159474008204),(1340,68725584363552),(1341,409845160357314579),(1344,10671570977),(1345,66524144877593),(1351,30238717501466),(1355,9150566908506528997398),(1360,76473450479738995181224081),(1363,68725584298016),(1366,30239791251481),(1376,15089999657227509891106),(1381,1085497266527469600),(1382,63228026224662),(1388,7181254691),(1393,309521584144412972091932229672),(1394,12683968544),(1397,9298240006267967471818),(1399,62128581632032),(1400,12684034080),(1401,68727597654048),(1409,69521278227999316228292640),(1416,85215842402335),(1420,481935743771099215),(1421,3154403342),(1433,1139547061341741273),(1442,63226616471571),(1451,129758144053347),(1452,10470228001),(1456,120407261962379),(1469,1085497266461343889),(1471,121510666248348),(1473,30238717501454),(1474,936862529195171882),(1502,68727597342752),(1504,14315123789751940145186),(1507,14905419600110645796898),(1527,1116992773347541015),(1548,98416425255046),(1559,508936997617008665),(1560,29922832695026112912244742),(1566,100065759912075),(1569,1135039612953682121),(1573,1053963823470960778),(1581,927828394320977935),(1582,355810211233259542),(1583,62128313196576),(1585,48384014999583),(1594,63228093358106),(1611,138553096110173),(1623,806231754809622662),(1630,8855491084563197567006),(1631,9150666024530091565088),(1635,16711401502),(1638,32989040082969),(1639,1139544862318485692),(1643,481935743771074586),(1653,3691380761),(1655,1116992773347287094),(1658,16644243545),(1660,8043600158138682769478),(1661,113259898937422),(1662,128653061865561),(1664,100615917871134),(1673,111611974221965),(1675,7600878300365559554063),(1676,123616354679158742280585245),(1683,87421443252359),(1692,9298086833846011641903),(1698,6107160601),(1723,126456052301847),(1724,9150404784419448447030),(1738,62129655382063),(1739,986372986695319574),(1745,83572547854352),(1747,927840490828922958),(1752,8043483057952845250653),(1757,126455918198952),(1758,111607678853162),(1761,355825057190502431),(1764,62126433886240),(1767,25840603807761),(1781,990912328505090187),(1782,66525755678752),(1802,9335137998015349260457),(1817,16624574905800796888358939),(1828,1139543212648169648),(1832,13893214406),(1834,1085497268072161425),(1835,139104597016669),(1837,1085494517279621265),(1842,1116992773615460380),(1844,544965794635972625),(1846,9298276019117369720864),(1847,1085494517682217105),(1853,1135020366264647741),(1856,136349106249744),(1858,136355548889177),(1859,1117024655157493777),(1861,8120926240),(1862,819742553691848843),(1864,1121528812259319953),(1875,1116992772810154000),(1876,9150404794860983148576),(1877,66524480462880),(1881,995410430440046736),(1885,9150404802557564420126),(1894,1468222412025290758),(1904,544997681010171936),(1907,10470162465),(1911,8121024567),(1939,10604445729),(1946,1135039057962598493),(1969,1058472920723611783),(1971,130304208887976),(1974,76170960693846110863327258),(1987,1117012562409136157),(1989,119857371365409),(2000,114363102224523),(2002,15436218401),(2015,1080977170870444062),(2017,62126433959983),(2019,1116992773346951200),(2025,62128581246993),(2031,76473708761182573486997692),(2050,563012078982660125),(2054,63228026109978),(2056,10604183582),(2063,9335174029561348718773),(2065,87421510426759),(2071,9150287688078612226075),(2080,70730204155713530599227418),(2092,126454038192151),(2094,65289410679054060817121415),(2103,563012083009585199),(2108,702640715096104976),(2120,819742001720664094),(2121,100615985512583),(2128,1134992878205534240),(2129,1135026963065995296),(2131,1116992773749678110),(2132,1117024661197946937),(2138,8855364983772758269967),(2142,1035927980054610002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x115a00ac4570019 0x1d1c2f985e305ba 0x9d44674019801a 0x3c00c40239212) (w 0x23cc00683290616 0x1d1c14087488033 0xa72007c019001e 0x232c00cc2b710aa)) (q (w 0xc6006867d08c6 0x8e19480230615 0x1ff46bb81870325 0xadc14e88cf114a) (w 0x8c465800d06fa 0xc611d800d0062 0x232442f80dd11a1 0x3c018800d0046))) (q (q (w 0x340128cbe801f 0x2c0a007c8f3001e 0x3ec00680190eba 0xadc4618dc9071e) (w 0x1e3a011c7fd001a 0x51c154849f0076 0x1eec3cc8b030072 0x894461823b0032)) (q (w 0x30bc15b85030302 0xe3c0078145001a 0x217c00680231b92 0x79a011c8cb0ffa) (w 0xe94012c8a50dda 0x1fec4688463031a 0xb046e4829b0032 0x299403b8909068a)))) (q (q (q (w 0x660c082b70a06 0x19f46e4838f01f6 0x108408f852c8063 0x2a9c2a584950922) (w 0x118c21a885915d6 0x1e2c03b80711a2e 0x216c434822514ca 0x1ff433e8031101a)) (q (w 0x232404a88d08063 0x372448481810073 0xc634e8031056e 0xee17183450669) (w 0x3401180311195 0x5ea007c8f3001e 0x6840768f27029e 0x3aa40678aa08047))) (q (q (w 0x19f400683cb055e 0x3c3058747071e 0x19b42dc86a68063 0x1cd461885130ec2) (w 0x17742ef804d0a36 0x6440c785f30146 0xac414b82930e8e 0x3aac4df88c9071e)) (q (w 0x233c10081ff0696 0xa82020c00d03aa 0x2f1c07082c70e66 0x26fc10d833905d6) (w 0x23246dd834b1246 0xec41088b1119e 0x34311827d0082 0x3c01887fd10be))))) (q (q (q (q (w 0x22540728c5c8063 0x36ec11287991d22 0x217c13e88211162 0x34018869d2022) (w 0x1cd419c4031801e 0x205401d89bf1782 0x1c403e89b11122 0x1aa420480cc8083)) (q (w 0x11e1a58eab0d4e 0x234433489bf0566 0x188c41088b1119e 0xc4007885f001a) (w 0x121425281068063 0x1e62026c75d0902 0x1f403588951d22 0xa2c7b3832080a7))) (q (q (w 0x36ec25282d10c7e 0x1ac02988950f32 0x1ff40068b8300fa 0x23cc42f800f0062) (w 0xc6157829c801f 0xdd2029c23b0711 0x30bc04087bb0b66 0x97c12185f31196)) (q (w 0x6202ac00d001e 0xe2411d88cb0cfa 0x1ff4006800f00aa 0x407c467401990be) (w 0x24241a5838f0072 0x208446582b71b92 0x3c006801910be 0x6343ae80248033)))) (q (q (q (w 0x7fc3fd83a5112a 0xa6c1e588c30402 0x20840078307001a 0x9646887fd1162) (w 0x27e201cc2971705 0xa8403887330e6a 0x945e38bc10072 0x20840078307001a)) (q (w 0x3c02987fd1162 0x943058242804b 0x2b2a01cc019001e 0x2147ef882b0952) (w 0x9407389c10c16 0x3401c88cf0696 0x6400781f10cfa 0xe606d89f8804b))) (q (q (w 0x169a012c02510bd 0x64411f824703fe 0x1cca029c29d053e 0xd1c1d281e7168a) (w 0x12041f583cd0796 0x1ac44a8799094a 0xc1c006805300fa 0x15646888b11042)) (q (w 0x2e0c14b80390e65 0xc1c02a8065978e 0x20840068019001e 0x9446487fd1162) (w 0x65c2e7822a80ab 0x22543cc84a509ca 0xc1c029807d00d6 0x15403288b11042)))))) (q (q (q (q (q (w 0x208445887fd1192 0x9400c800f060e 0x345a007c85f001a 0x3a00cc00d0eba) (w 0x11a007cb1111e6 0x3c3fe40258cd2 0x15244748480801f 0x116c22084eb065e)) (q (w 0x61436d86d70a6e 0x270430583ad1262 0x61444040538cfa 0x13b44e0860b1262) (w 0x19640b901080ab 0x1c9a007c00f10bd 0x372416082b70a06 0xe419d83390612))) (q (q (w 0x10b201cc18100ee 0x108422684830176 0x2e12036c5e10bba 0xd1419b4073888e) (w 0x1d040368c3105c6 0x1f403b807106c6 0x340ff82990316 0x135c200846680db)) (q (w 0x2d1419b84f90ca6 0x17dc03680a70152 0xa6428180730bf2 0x340c08039052e) (w 0x1a4418540398316 0x3c547803900e7 0x7940f34039801a 0x18c3ea40858eca)))) (q (q (q (w 0x23b408d888f028a 0xd141c780850e66 0x24247708dc90582 0x60403e88911132) (w 0xafa031c18b0232 0x2a3c03180390d22 0xa6a01cc00d001e 0xd1c46082c7178e)) (q (w 0xee19c803b0696 0x1b425282791709 0xa644df83cb0f42 0x1dc399803b052e) (w 0x62c006869100d6 0x7240bd88ac80c7 0xd2c4d28ea7029e 0x4a408d83371cca))) (q (q (w 0x4640c58063014e 0x18e006869100d6 0x75c0ec81d51c65 0x18e0068a8f00c6) (w 0x22740208297137d 0xa5c19c404180fa 0x18c0c5831b1332 0xe43488041151e)) (q (w 0xe65c1800f001a 0x4ca031c6910651 0x3c01c90110d22 0x3c031800c8073) (w 0x224c6de853e80c7 0xd4c2a28859058e 0x27bc1018e8b0192 0x20340c886bb01c6))))) (q (q (q (q (w 0x3442d83d10566 0x39c3438e5680db 0x1854404832f1d16 0x215c7378b7b0c2e) (w 0x396c08c80a100da 0xf443c582af031e 0x1a444338191044a 0x216c40687ef001e)) (q (w 0x1b6006803910c2 0x3442d880d14c9 0x1fbc036808d90c6 0x76c407406d8072) (w 0x13dc2a28deb095e 0x250c1f58e8b19f2 0x129443389730902 0x345c3f78a290d22))) (q (q (w 0x3401c800f00da 0x90468c88a28133 0xa1c74584950192 0x203435d886706ae) (w 0x372418682b710b6 0x1a4404dc00d1212 0x1b468b809910c6 0x3c00680390fde)) (q (w 0x18e03180650073 0x18a02bcf6300ad 0x18c02080659706 0x1a44007406d801a) (w 0x318a036c06d0133 0x1ccc25d8b451d9a 0x60428180850e6e 0x24246e48347068a)))) (q (q (q (w 0x2167708077056e 0x18c00680650616 0x19604c806d08d2 0x205c45683b5205d) (w 0x39403285a9031a 0x34031806d0132 0x32031c00f0072 0x39c404406598ba)) (q (w 0x1cec70a8e49024a 0x215c68b808d044e 0x3c01c87ef001a 0x1b6a036c0630132) (w 0x250c2be85450382 0x216404d88630c16 0x1fbc04c806d00ae 0xe6007803900c6))) (q (q (w 0xcb411d8b570ca1 0x17cc35f829d053e 0x11415b89091b92 0x2e0c3f488071002) (w 0x9202bc039001a 0x1fe43f4802f0566 0xbe04c8025900a 0x15c3118b83100e)) (q (w 0x10202bc039001a 0x18e02b800d0132 0x372415b83a50361 0x1fd440387e90d3a) (w 0x3485a8329001a 0x188c017406d8072 0x15c031880700da 0x28ea017c039001a))))))) (q (q (q (q (q (q (w 0xa8202bcbc1068a 0x1045c14063858e 0x106006800f0d22 0x1164008cbd0089) (w 0x201c01787e9001a 0x92017c0410072 0xbc012c6230d22 0xe4403800d001e)) (q (w 0x11a4042402f8082 0x345c18073001a 0x28d2020c00f005e 0x13cc53d83f11082) (w 0x222409888e10802 0x1b8402b895880db 0x12dc40c88af04b2 0xfac1be8b4509fa))) (q (q (w 0x4640c5804d0eba 0xe40178041151e 0x2e0c035807700e2 0x12944b9404d801a) (w 0x2b3202bc7a10ef2 0x8e2039c8af0776 0x11cc46b40858776 0xec14b8958811b)) (q (w 0x15c04f840f026e 0x2b6423981470a4a 0x4642068421011a 0x1ac03b8071151e) (w 0x21400680e50322 0x11a4036403b8d22 0xec03b807101ca 0xe402086910322)))) (q (q (q (w 0x3c017804d01ca 0x50c402403b801a 0xec007802f0d22 0x2bcc3488804805f) (w 0x1fdc0078039100e 0x112017c03b005e 0xec403802f0fd2 0x201c012800d0072)) (q (w 0xe4007800d0076 0x230c5de883e804b 0x219c42d880d0106 0x21a442b86910fde) (w 0xe4012800f001a 0x6408b87ce805f 0x20343f78a65200a 0x14b200cc00d10b6))) (q (q (w 0x124463a8501085e 0x152c53c84b7080a 0x1fbc00c8859154e 0x21a4017846910b6) (w 0x662ea8039004a 0x2542db89df1d15 0x24246e48081092a 0x20342fa82b720de)) (q (w 0x2184434886310b6 0xe400688630032 0xd947454019804a 0x35e443389431232) (w 0x643118691005f 0x3c01c802510d2 0x3a00cc699001f 0xcc444a40258d26))))) (q (q (q (q (w 0x60446582b70a06 0x317a01cc019001a 0x3c40087f51a02 0x39c80f40398072) (w 0x10600c87fc8077 0xacc1a88ac10791 0x18a022c1270562 0xacc5e0870f040a)) (q (w 0x103c387804a809b 0x2c6c1598bc71782 0xa842ec86508097 0x7c00e81571b86) (w 0x7e5e0804d0e3a 0x400e81550541 0x2845e0804b0e2a 0x2c6c00f40018562))) (q (q (w 0x8ec018401d80fa 0x344e08055019e 0x19ac04e401f89da 0x7c46840318cda) (w 0x7e006867d00fa 0x12e6d3824904a9 0x12c1698c5b0539 0x13b4067823b055e)) (q (w 0x7c44f89c100aa 0x9401c800f06e6 0x7e00680190cfa 0xba402180050f29) (w 0xe6467848b0232 0x9a44a4803110c9 0x37b400281f905be 0x1f458d804313de)))) (q (q (q (w 0x233c01c848b0232 0x7c44a88d1001a 0x7e0128019001e 0x233c4a48bbd0001) (w 0x31742458b1b1162 0x1754006832b00fa 0x744a44001912a 0x1f458d88b11192)) (q (w 0x2ef462e848b0142 0x444a88cf0cd2 0x340128019003e 0x6020800f0656) (w 0x764568a7911c9 0x3c00c809307a9 0x8a000c0250002 0x2007c001007e))) (q (q (w 0x53c1484019835e 0x429c2838a30803f 0x3c4038691100a 0x1ec23b40238032) (w 0x296c4ca80df07b6 0x429c17d82370a0e 0x1fdc25b8691100a 0x1fa400081690046)) (q (w 0x1fd400688010ff2 0x8e34c80191f7e 0x1ce431784910dcd 0x3e2c12b856f04f2) (w 0x16d44038313001e 0x28c435489950b6e 0x5a48538eef1f86 0xadc0dc87f90fd2)))))) (q (q (q (q (q (w 0x20142838469001a 0x1a4434c80190002 0x3e00c88010046 0x3e00788f30001) (w 0x201c33380030701 0x4242001ca310d52 0x201428380030d32 0x400780ed0d22)) (q (w 0x600c87fd0032 0x7e2001c1df06d5 0x3e00280070606 0x66c12e81c71d19) (w 0x32bc0fc4019801a 0x400680190016 0x1e92007c00d001e 0x294c67d8cfd0222))) (q (q (w 0x6ec48480f3185e 0x48c82080911a4e 0x341ca800f0232 0xe3c25e400f8002) (w 0x32ba00cc3030296 0x6400581f9000e 0xc1200cc001001a 0x67c00682b715ca)) (q (w 0x418f8003016a 0xe3c6e485348047 0x1e2412183030296 0x1c693836b108e) (w 0x8e000800d0046 0xc012c0d7033d 0xe3c1b440318002 0xfe05a8dc90073)))) (q (q (q (w 0x3418f80230062 0x3a011c0010d22 0x9dc3d2400f8076 0xa7444a88a500ba) (w 0x349c0dd80f9056e 0x46409581230122 0x341ca800f0046 0x3e348867d0002)) (q (w 0xc1b781fd03a1 0x8e000819b195e 0xc61b5823b0395 0x3418f8023000e) (w 0xec00c40238002 0x3c50586910046 0x8ec0574019801a 0x6409181390396))) (q (q (w 0x4006800f1416 0x66a007c6930d22 0x99200cc19f00fe 0x9fc1b5830303ea) (w 0x34657827e8047 0x226479a89a88077 0x349c0cd81c514ce 0x3418f803f0006)) (q (w 0x106348800f0002 0x401f80190005 0x1e5406b4043801a 0x10c0028007033e) (w 0x10634880010082 0xdac0a9800b195d 0x1a4400081cb0476 0x10e00680411416))))) (q (q (q (q (w 0x10c0038a0b0061 0xc600686910082 0x2246e48aef1cf5 0x4640918139192e) (w 0x3c000800d0062 0x222c466400f8d26 0x77c0f081488063 0xc7c0b7888c8083)) (q (w 0x4006800306d6 0x3401f8691001e 0x8bc6e4403f8002 0x14e422281bb0bc6) (w 0x10e00683950946 0xd0c20b87ad0d71 0x4144b484ad06de 0x66c006804303a2))) (q (q (w 0x3944241800106d6 0x25c401680308087 0x10c85081c5020a 0xa40cd899d090a) (w 0x67c07780110042 0xfc0028007141e 0x460078001001a 0x3652010c1230121)) (q (w 0x3424284a309ba 0x108480688cc805b 0x24241c7802d08fe 0x3469381bb1b92) (w 0xcf43ee402d8002 0x1a443cc88a50932 0x242c63a88a88063 0x3c0168030807f)))) (q (q (q (w 0x48c09c803f0042 0x3e00881190002 0x31d445790050fad 0x4e401f800f192e) (w 0x3400881190246 0xdaa007c6930002 0x2a0400040118476 0x349c048402d801e)) (q (w 0x48c09c8ee716b2 0x3c000802d0063 0xb604788bc801f 0xf341588e851071) (w 0x20a485488dd1bda 0x3c006802d117a 0x10e1b48040805b 0x51c0018039197d))) (q (q (w 0x3a1a01cc001001a 0x42a47538ee11f0e 0x12e1e6817f1cca 0x6461e8a0b0386) (w 0xe3c021819f072e 0x40068039197e 0xdda016c02d001e 0x10641c788a905be)) (q (w 0x11545668cbf1212 0x67c06980ef19ea 0x3c000800d005a 0x6647708272805b) (w 0xa1c7c3403984ce 0x3044848e650afe 0x349c24c8ea68087 0xfc15b89091f8e)))))))) (q (q (q (q (q (q (q (w 0x48c09c80390086 0x4006802d0232 0x3c4e8402d801e 0xb40009093005a) (w 0x10e34c815a807f 0x33d46938a010a81 0x4ac09e804301e6 0xfc0918139005a)) (q (w 0x257a026c00f0002 0x20a446e88a91216 0x46402688991172 0x10c00981390246) (w 0xb401f812b027a 0x10c0498001001e 0xb401f812b027a 0x66a007c00f0002))) (q (q (w 0x4e0d080010062 0x164423400f801e 0x72a016c36b0006 0x1a440088031889e) (w 0x400680030032 0xf6348803c8023 0xfe000801103fa 0x7f401f869100d1)) (q (w 0xa008c0010022 0x3a0201fc001063e 0x150451f8049091e 0x66c07e81c31cda) (w 0x40018019033e 0xdda001c011005a 0xf24170838f017e 0x33d422a857d0a8a)))) (q (q (q (w 0x400181fd0022 0x24b400f88b2805b 0x115401681a90afa 0x7f4008800f19ea) (w 0xec00680010006 0xe00080030016 0x151485e84af05c1 0x440018672805b)) (q (w 0x408c01e80008007 0x1a4401280010006 0x22008c0010006 0x961698e550cf6) (w 0x18e4255820f07ed 0x19cc012805b05aa 0x3c4007800d019e 0x211c2f185e5086e))) (q (q (w 0xaa012c00706d6 0xae0cf8d2701a6 0x33d46cb8a310299 0x39b401781c308aa) (w 0x1084015819b1a72 0x340128007108e 0x3c00186230002 0x20f42a040258022)) (q (w 0x13b4305801f0b42 0x6a200fc00f001a 0x25040cd402b99ea 0x19f2015c02b1a4e) (w 0x9401584ed003e 0xc00780010022 0x1c002800d0046 0x1a641ea40038006))))) (q (q (q (q (w 0x424c00180118d26 0xc12001c0030002 0x960cf80eb092e 0xf841fd811d1b45) (w 0xf2c15782b50cfe 0x3ac182838f0792 0x3c0018001001a 0xfc3488731033e)) (q (w 0x94000800f0006 0x16f2012c001007e 0x12140e890a3029e 0x3bc014899d023a) (w 0x27c40cf819b0eba 0x3c0018001004a 0x3460c81f8804b 0x3e8411582ac8053))) (q (q (w 0x30f41b581090386 0xa40058397028e 0x3c00184690002 0xa6000819f004a) (w 0x64015cc1904fd 0xaa01dc001001a 0x2622015c00d028e 0x70c1fd803d992e)) (q (w 0xfe07e819b1886 0xfc00580b704fd 0x3c014800d0d22 0x400180250056) (w 0xfac0e1803c8017 0x12dc02084fd072e 0x2a5c75488e1071e 0xec311800d005e)))) (q (q (q (w 0xac0058073001e 0xa40008003004a 0x72017c0fd01a6 0x3ac67a84551462) (w 0xac0058073005e 0x94001800101a6 0xe000819f0052 0xc00280070045)) (q (w 0x44001c00d004a 0xe00080032126 0x24e402a8cd70ef5 0x36c439481d302fa) (w 0x624135880b03c6 0x4f409c812b0232 0x48c00f40078246 0x9c00086910006))) (q (q (w 0x48c09c81190d22 0x1f5a005c0010006 0x2064457801182fa 0x14c00fcc9718ea) (w 0x464007837d0016 0x400181230272 0x2a5c101814c8017 0x22b2011ccf508aa)) (q (w 0x21742a28c75010e 0x349c754838f05e2 0x8e820827d0046 0x8c0868d271cd9) (w 0x46400686912082 0x1c091813d0272 0x2c000800f0006 0x216408888608047)))))) (q (q (q (q (q (w 0x1312012c8570f9e 0xd145e3829513de 0x1ba013c3c90796 0xe3c178885d0a8a) (w 0x28fc2828501004e 0x20843dd8d270062 0x9413e806100ba 0x43c008402786fa)) (q (w 0x20840138c971eda 0x2c011837d00c2 0x464007800d000e 0xc091813d0272) (w 0x142401a40078002 0x15fc2be8c7500c2 0xcc16980968023 0x15042428573147e))) (q (q (w 0xec435680670047 0x325c1c1869304ca 0x2c01080110a8a 0x464007800d000e) (w 0xc09181390256 0x12942ed40078002 0x182c05289730816 0x2e4f8800d00a6)) (q (w 0x25cc1fc849d0469 0xe3c66687ba8023 0x3fc03a86d909a2 0x8ac359808b0d5e) (w 0x4ac00580110ce6 0x7c000812308d2 0x464007802106fa 0x400181230272)))) (q (q (q (w 0x24c03c400b800e 0x4e409e80070016 0xc08c812b0246 0x54a000c0130002) (w 0x41e43d1400383be 0xf92003c9770792 0x42fd400b8002 0x46000835c801f)) (q (w 0x215a009c51b1009 0x5a00fc7b30692 0x7c17940178562 0x4310806510ae) (w 0x33aa00fcf27001a 0x1fe43f48807008a 0x8466380128043 0x1fd43f783490a12))) (q (q (w 0x34793801f0f4e 0x2a02009c0010bf6 0x5200fcb590272 0x86005801100be) (w 0xdbc6678b5915e1 0x427686610ac6 0xb42be40278026 0x2c0088cf500be)) (q (w 0x1b0446840298026 0x741e486a91d16 0x1154013805f003b 0x84005801119ea) (w 0x80c5f740278052 0xe3c17882df066e 0xae006827d0792 0x4015835d0039))))) (q (q (q (q (w 0xd74101801c8057 0x7c014802b10ce 0x2c22a8cf5004e 0x4e00980010042) (w 0xcda00ec9091195 0x9f417882df20b2 0x3c0094021801a 0x2c22a801c8027)) (q (w 0x4400085fb001a 0xa63058aca804f 0xae3f788171009 0xa42528d450f25) (w 0x1dfc2528aca8053 0x182c0158dcf0052 0x16a405284550c42 0x4c2fd800d004e))) (q (q (w 0xbcc00640298002 0xb628c802b8002 0x1fbc3fb87ed1009 0x1e9c50a8804805f) (w 0x18840df85490496 0x44014858b004e 0x33d400080130bf6 0xb401740298016)) (q (w 0x17ec00584550052 0xc92014cf270002 0x63427c80770152 0x219c67788690322) (w 0x1884015880d10b6 0x2c22a8029001a 0x2f2014c0010bf6 0x343fc87e9002e)))) (q (q (q (w 0x1ff200bc7ef0002 0xa679380110052 0x2ab2015c1230eb9 0xb640b87a1056a) (w 0x263c01688170f85 0x4c008800b001a 0x2c22a800d003a 0x7600085fb0022)) (q (w 0x218c4c787d90f15 0x743d788671212 0x440058455001a 0x4e00080130bf6) (w 0x9c1e4838f0041 0x42fd800b08aa 0x146a009c0110026 0x1154009886719de))) (q (q (w 0x4e00085fb0016 0x208427c80ab0765 0x3642868a831162 0xac415987bb0002) (w 0x115446783c9079a 0x3400085fb0016 0xe543e7401d8022 0x25dc1e4878b074e)) (q (w 0x1154009801d10d2 0x42fd800d0016 0x4e014801f0052 0x233a00ec24d0019) (w 0x39400e401f8696 0x217c00887fd0022 0x6943fe401d8022 0x219a010c01d0022))))))) (q (q (q (q (q (w 0x2c00e80210286 0x9b200ec0010bf6 0x217c006800b0022 0x42a417940218022) (w 0x34000880110c6 0x42fd800b0042 0x4400588ce8043 0x9c40b885e804f)) (q (w 0x233a010c0210022 0x8400e801100a2 0x16b40d7800f0016 0x7c179401d8002) (w 0x2c008800d0002 0x2b8a010c01110be 0xa4c15880470d7e 0x2f475d890903fe))) (q (q (w 0x1fe43f48807002e 0x201485387ef001a 0x2014101801d0ffe 0x3c0058021214e) (w 0x443fe400f835e 0x7c19b400f801e 0x51c8118284802f 0x7e0e1827a803b)) (q (w 0x400681230039 0x643ab401d8026 0x8600982611a4e 0x9e0958123148d) (w 0x3d433186d30bd5 0xcfc127843f0ea6 0x7c009402985ae 0x2c0088014805b)))) (q (q (q (w 0x9841cb8756802b 0x3c00981c71a4e 0x3e1c7e9402f8022 0xc648c87e50f42) (w 0xc424c8ea71211 0x2c017802d0056 0xae0078015001a 0x218c3ce8e6911b9)) (q (w 0x2c006802f0056 0x349c01c819a8057 0x3c009800d038e 0x5400e804a805f) (w 0xb4015802f1416 0x56006800f0016 0x4469381630041 0x3e940078013002a))) (q (q (w 0xa00ac011002a 0x401380190206 0xe00982611a4e 0x340918b610509) (w 0x4c69381c70002 0x202c6d88cd68033 0x46409581890ef6 0x349c0e3802d0336)) (q (w 0x3c00c801304c2 0x29ba001c00f0006 0x1b8c1fd81eb1a26 0xe5408e84a5072e) (w 0x71c69382610006 0x54008800f0026 0x7a4077905c8007 0x34414182d50c9a))))) (q (q (q (q (w 0x6c28f86d70602 0xa417b868f04de 0x40068123144a 0x182c007802d0026) (w 0x2dfc7598a188033 0x6427685631396 0xf94016860b1666 0x1a00cc00f0002)) (q (w 0xe9c732401b9d4e 0x6c15a89770796 0xf9400c88d1003e 0x5400780130002) (w 0x4e008800d0006 0x1e1c1df82030f41 0x660068ea90396 0x30c01184f51631))) (q (q (w 0x240278151147e 0x94081827d002e 0x46409582df0166 0x8ec0fd81450282) (w 0x124754838f0032 0x540078001005a 0x2c009800d0006 0xb473640098022)) (q (w 0xc007800b0012 0x272c33280368013 0x3f7a005c001001a 0x16a40058b7f0bb6) (w 0xf940168003001a 0x5400480010022 0x312c36c400b801e 0xbe432d800508fe)))) (q (q (w 0x9f4242888d05e2 0x41f280d50a82 0x74754838f001a 0x3401683e50016) (w 0xc008800f0002 0x2392002c0150012 0x39941d388691cd2 0x3aa4016801b000e)) (q (w 0x4006800507ca 0xc7d28003001e 0x85fb0022 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h43 h48 h51 h55 h59 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3977,(R u1 Z8 1),(R u1 Z8 1)⟩,Z934,(R u34 Z1801 34),Z2768⟩,⟨⟨Z323,Z4088,Z323,Z323⟩,(R u82 Z1109 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3003⟩,⟨(R Z564 u107 107),Z1280,(R u48 (R u43 Z2224 43) 48),Z3445⟩,⟨Z723,Z1490,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4005 u51 51),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1852,Z2805⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2043,Z3087⟩,⟨Z622,(R u82 Z1329 82),(R (R Z2272 u107 107) u112 112),Z3560⟩,⟨Z777,(R u32 Z1513 32),(R u123 Z2622 123),Z3916⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4024,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1032,(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u32 Z1200 32),Z2096,Z3196⟩,⟨Z650,(R Z1388 u95 95),(R Z2327 u125 125),Z3665⟩,⟨(R u48 (R u32 Z797 32) 48),(R u32 Z1618 32),Z2680,Z3937⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,Z1069,(R u98 Z1942 98),(R u123 Z2953 123)⟩,⟨⟨Z529,Z4165,Z529,Z529⟩,Z1236,(R u98 Z2151 98),Z3317⟩,⟨Z669,Z1436,Z2361,Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,(R u34 Z1813 34),Z2779⟩,⟨⟨(R Z378 u136 136),Z4097,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u82 Z1119 82),(R u48 Z2016 48),Z3013⟩,⟨Z598,(R u18 Z1290 18),(R u48 (R u43 Z2230 43) 48),Z3493⟩,⟨Z729,(R (R Z1497 u95 95) u125 125),Z2525,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z1868,Z2878⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2056,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z631,Z1337,Z2285,Z3613⟩,⟨(R u48 Z784 48),Z1525,(R u123 Z2634 123),Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4029,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R u34 Z1906 34),Z2921⟩,⟨⟨Z488,(R Z4153 u51 51),Z488,Z488⟩,Z1212,(R (R Z2114 u97 97) u107 107),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z654,(R u32 Z1400 32),(R u48 Z2331 48),Z3690⟩,⟨Z814,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2693,Z3941⟩⟩,⟨⟨⟨Z305,Z4049,Z305,Z305⟩,Z1076,Z1958,Z2966⟩,⟨Z533,Z1248,(R u98 Z2158 98),Z3323⟩,⟨(R Z695 u142 142),Z1447,Z2365,Z3810⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3985,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z960,(R u98 Z1828 98),Z2787⟩,⟨⟨Z399,Z4106,Z399,Z399⟩,Z1129,(R u48 Z2025 48),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z614,(R u18 Z1303 18),(R u48 Z2236 48),Z3500⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3906⟩⟩,⟨⟨⟨Z172,Z4013,Z172,Z172⟩,(R u82 Z1008 82),Z1877,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),(R Z4141 u51 51),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1184 32),(R u43 Z2065 43),(R u123 Z3101 123)⟩,⟨Z637,Z1349,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3637⟩,⟨(R u32 Z789 32),Z1535,(R Z2643 u119 119),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R u34 Z1916 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R Z510 u66 66),(R Z4157 u51 51),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1224,(R u34 Z2122 34),Z3222⟩,⟨Z659,(R u32 Z1406 32),Z2337,Z3742⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),Z2697,Z3945⟩⟩,⟨⟨⟨Z314,Z4058,Z314,Z314⟩,(R u18 Z1083 18),Z1971,Z2978⟩,⟨Z544,Z1259,Z2166,Z3328⟩,⟨Z707,Z1464,(R Z2377 u112 112),Z3823⟩,⟨(R u82 Z907 82),(R Z1769 u51 51),(R (R Z2752 u119 119) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u98 Z1839 98),Z2800⟩,⟨⟨(R Z403 u71 71),Z4110,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1141,(R u48 Z2031 48),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z618,(R u82 Z1322 82),Z2265,Z3524⟩,⟨(R (R Z773 u95 95) u111 111),Z1507,(R u98 (R u82 Z2577 82) 98),(R Z3912 u51 51)⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z1021,Z1892,Z2904⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,(R u43 Z2077 43),(R Z3123 u128 128)⟩,⟨Z645,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2320,Z3644⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1547 u96 96),(R Z2670 u51 51),Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,(R u98 Z1932 98),(R u123 Z2941 123)⟩,⟨⟨(R u43 Z522 43),Z4161,(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1232 u96 96),(R u34 Z2132 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z665,(R u32 Z1413 32),(R u48 Z2343 48),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1720 34),Z2719,Z3953⟩⟩,⟨⟨⟨Z318,Z4062,Z318,Z318⟩,(R u18 Z1094 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z2992⟩,⟨(R Z560 u107 107),Z1268,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3384⟩,⟨Z719,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2453 48),Z3854⟩,⟨(R u82 Z914 82),Z1791,Z2757,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z940 u51 51),(R u34 Z1802 34),Z2769⟩,⟨⟨Z353,(R Z4091 u51 51),Z353,Z353⟩,(R u82 Z1113 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3004⟩,⟨Z565,Z1285,(R u43 Z2226 43),Z3488⟩,⟨Z724,(R Z1494 u95 95),Z2488,Z3897⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u51 51),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1854,Z2859⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,Z2044,Z3091⟩,⟨Z624,(R u82 Z1331 82),(R (R Z2274 u107 107) u112 112),Z3582⟩,⟨(R u32 Z780 32),(R u32 Z1514 32),(R u123 Z2628 123),Z3917⟩⟩,⟨⟨⟨Z194,Z4026,Z194,Z194⟩,Z1037,(R Z1901 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,(R u32 Z1202 32),Z2097,Z3197⟩,⟨Z651,Z1394,(R (R Z2328 u111 111) u125 125),Z3668⟩,⟨Z804,(R u32 Z1620 32),Z2690,Z3938⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4046,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1070,(R u98 Z1943 98),Z2958⟩,⟨⟨(R u43 Z530 43),Z4166,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1239,(R u98 Z2152 98),Z3318⟩,⟨Z670,Z1440,Z2362,Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2736,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u34 Z1814 34),Z2781⟩,⟨⟨(R Z379 u136 136),Z4099,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u82 Z1120 82),Z2017,Z3015⟩,⟨Z606,(R u18 Z1293 18),(R u43 Z2231 43),Z3495⟩,⟨Z735,(R Z1498 u125 125),(R Z2537 u97 97),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z1872,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2059 u112 112),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z632,Z1341,Z2294,Z3632⟩,⟨(R u32 Z785 32),Z1532,(R u123 Z2635 123),Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1044,(R u34 Z1910 34),Z2922⟩,⟨⟨Z497,(R Z4154 u51 51),Z497,Z497⟩,Z1214,(R (R Z2116 u97 97) u107 107),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z656,(R u32 Z1401 32),(R u48 Z2332 48),Z3703⟩,⟨(R (R Z826 u96 96) u112 112),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2694,Z3942⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,(R u18 Z1077 18),Z1959,Z2968⟩,⟨Z539,Z1251,(R u98 Z2160 98),Z3324⟩,⟨(R Z697 u142 142),Z1452,Z2374,Z3813⟩,⟨(R u82 Z902 82),Z1746,(R Z2749 u119 119),Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3986,Z88,Z88⟩,Z961,(R u98 Z1829 98),Z2788⟩,⟨⟨(R Z400 u71 71),Z4107,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1130,(R u48 Z2026 48),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z615,(R u18 Z1306 18),(R u48 Z2240 48),Z3505⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3908⟩⟩,⟨⟨⟨Z173,Z4014,Z173,Z173⟩,(R u82 Z1009 82),Z1880,Z2897⟩,⟨⟨(R u65 Z441 65),(R Z4142 u51 51),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1187 32),(R u43 Z2067 43),(R u123 Z3105 123)⟩,⟨Z638,Z1355,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3639⟩,⟨(R u48 Z790 48),Z1536,Z2647,Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,(R u34 Z1917 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1227,(R u34 Z2125 34),Z3223⟩,⟨Z660,(R u32 Z1407 32),Z2339,Z3745⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2699,Z3947⟩⟩,⟨⟨⟨Z315,(R Z4059 u51 51),Z315,Z315⟩,(R u18 Z1087 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2989⟩,⟨Z546,Z1260,(R u43 Z2172 43),Z3357⟩,⟨Z713,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2446 48),Z3847⟩,⟨(R u82 Z909 82),Z1778,Z2753,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1840 98),Z2801⟩,⟨⟨(R Z404 u71 71),Z4111,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2034,(R u123 (R Z3068 u107 107) 123)⟩,⟨Z619,(R u82 Z1323 82),Z2269,Z3546⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1509,(R u98 (R u82 Z2583 82) 98),Z3913⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z1023,Z1893,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1196 32),(R u43 Z2080 43),Z3177⟩,⟨Z646,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3649⟩,⟨(R u32 Z794 32),(R Z1548 u96 96),(R Z2671 u51 51),(R Z3934 u51 51)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4042,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1063,(R u98 Z1936 98),(R u123 Z2942 123)⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,(R Z1233 u96 96),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z666,Z1418,(R u48 Z2344 48),Z3769⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1723 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3954⟩⟩,⟨⟨⟨Z319,Z4063,Z319,Z319⟩,(R u82 Z1103 82),Z1985,Z2997⟩,⟨(R Z561 u107 107),Z1271,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3385⟩,⟨Z720,Z1478,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1796 u97 97) u107 107),Z2761,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u51 51),(R u34 Z1810 34),Z2776⟩,⟨⟨Z363,Z4093,Z363,Z363⟩,(R u82 Z1114 82),Z2011,Z3007⟩,⟨Z575,Z1286,(R u48 (R u43 Z2228 43) 48),Z3489⟩,⟨Z725,(R (R Z1495 u95 95) u125 125),(R Z2511 u51 51),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z984 18),Z1866,Z2871⟩,⟨⟨(R u1 Z421 1),(R Z4127 u51 51),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1176 u71 71) u95 95),Z2047,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z628,(R u82 Z1332 82),Z2276,Z3602⟩,⟨(R u48 Z781 48),(R u32 Z1515 32),(R u123 Z2629 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4027,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R Z1903 u97 97),Z2912⟩,⟨⟨(R Z483 u2 2),Z4151,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1205,Z2109,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z652,(R u32 Z1395 32),Z2329,Z3670⟩,⟨Z805,(R u32 Z1623 32),Z2691,Z3939⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1072,(R u98 Z1948 98),(R Z2963 u125 125)⟩,⟨⟨(R u43 Z531 43),Z4167,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1242,(R u98 Z2154 98),Z3319⟩,⟨Z671,(R Z1442 u96 96),Z2363,Z3799⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),Z2745,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,(R u98 Z1826 98),Z2782⟩,⟨⟨Z391,Z4101,Z391,Z391⟩,(R u82 Z1121 82),(R u48 Z2019 48),Z3017⟩,⟨Z612,(R u18 Z1299 18),(R u43 Z2233 43),Z3496⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R (R Z1499 u95 95) u125 125),(R Z2538 u97 97),Z3902⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4011,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1000 82),Z1874,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2063 u112 112),(R u123 Z3099 123)⟩,⟨Z633,Z1343,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3633⟩,⟨(R u48 Z786 48),Z1533,Z2636,Z3922⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4031,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1046,(R u34 Z1911 34),Z2932⟩,⟨⟨Z498,(R Z4155 u51 51),Z498,Z498⟩,Z1215,Z2117,Z3220⟩,⟨Z657,Z1403,(R u48 Z2333 48),Z3704⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2695,Z3943⟩⟩,⟨⟨⟨Z309,Z4055,Z309,Z309⟩,(R u18 Z1081 18),Z1962,Z2969⟩,⟨Z541,Z1254,(R u98 Z2161 98),Z3325⟩,⟨Z700,Z1453,Z2375,Z3816⟩,⟨(R u82 Z903 82),(R u43 Z1751 43),(R (R Z2750 u119 119) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u98 Z1836 98),Z2793⟩,⟨⟨(R Z401 u71 71),(R Z4108 u51 51),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1132,(R u48 Z2028 48),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z616,(R u82 Z1316 82),(R u48 Z2241 48),Z3517⟩,⟨(R (R Z771 u71 71) u95 95),(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3910⟩⟩,⟨⟨⟨Z175,Z4015,Z175,Z175⟩,(R u82 Z1011 82),Z1881,Z2898⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),Z2070,(R u123 Z3106 123)⟩,⟨Z640,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2307,Z3641⟩,⟨(R u32 Z791 32),Z1545,Z2664,Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,(R u34 Z1918 34),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,(R Z1229 u96 96),(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z663,(R u32 Z1411 32),(R u48 Z2341 48),Z3749⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2700,Z3949⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,(R u18 Z1088 18),(R (R (R Z1982 u47 47) u55 55) u167 167),Z2990⟩,⟨Z550,Z1262,(R u43 Z2174 43),Z3372⟩,⟨Z715,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2448 48),Z3848⟩,⟨(R u82 Z910 82),Z1779,Z2755,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z2802⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2040,Z3071⟩,⟨Z620,(R u82 Z1325 82),(R (R Z2270 u107 107) u112 112),Z3553⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1510,(R u98 (R u82 Z2586 82) 98),Z3914⟩⟩,⟨⟨⟨Z187,Z4020,Z187,Z187⟩,Z1025,Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1197 32),Z2083,Z3194⟩,⟨Z647,Z1381,(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨(R u48 Z795 48),(R Z1552 u96 96),Z2678,Z3935⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,Z1064,(R u98 Z1937 98),Z2947⟩,⟨⟨(R u43 Z525 43),Z4163,(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1234 u96 96),(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨Z667,Z1423,(R u48 Z2345 48),Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z320,Z4064,Z320,Z320⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨(R Z562 u107 107),Z1273,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3417⟩,⟨Z721,Z1479,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3868⟩,⟨Z917,Z1799,Z2762,(R Z3975 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u34 Z1811 34),Z2778⟩,⟨⟨(R Z377 u136 136),Z4095,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u82 Z1115 82),(R u48 Z2013 48),Z3010⟩,⟨Z597,Z1288,(R u48 (R u43 Z2229 43) 48),Z3491⟩,⟨Z726,(R (R Z1496 u95 95) u125 125),(R Z2512 u51 51),Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),Z1867,Z2875⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z630,(R u82 Z1334 82),Z2283,Z3603⟩,⟨(R u32 Z783 32),(R u32 Z1516 32),Z2630,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4028 u51 51),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,Z1905,Z2920⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1211,(R (R Z2112 u97 97) u107 107),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z653,(R u32 Z1399 32),(R u48 Z2330 48),Z3689⟩,⟨Z808,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2692,Z3940⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1074,(R u98 Z1950 98),Z2965⟩,⟨(R u43 Z532 43),Z1247,(R u98 Z2157 98),Z3321⟩,⟨(R Z694 u142 142),(R Z1446 u96 96),Z2364,Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z953,(R u98 Z1827 98),Z2783⟩,⟨⟨Z395,Z4104,Z395,Z395⟩,Z1126,(R u48 Z2020 48),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z613,(R u18 Z1302 18),(R u48 Z2235 48),Z3498⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1500,(R Z2539 u97 97),Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4012,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),Z1875,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2064,(R u123 Z3100 123)⟩,⟨Z634,Z1344,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3635⟩,⟨(R u48 (R u32 Z787 32) 48),Z1534,(R u123 Z2640 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1048,(R u34 Z1912 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨Z501,(R Z4156 u51 51),Z501,Z501⟩,Z1218,(R u34 Z2119 34),Z3221⟩,⟨Z658,Z1404,Z2335,Z3706⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 (R u1 Z1663 1) 34),Z2696,Z3944⟩⟩,⟨⟨⟨Z310,Z4057,Z310,Z310⟩,(R u18 Z1082 18),Z1965,Z2977⟩,⟨Z543,Z1256,(R u98 Z2163 98),Z3327⟩,⟨Z701,Z1455,(R Z2376 u112 112),Z3817⟩,⟨(R u82 Z906 82),(R u43 Z1764 43),(R Z2751 u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R u98 Z1837 98),Z2794⟩,⟨⟨(R Z402 u71 71),Z4109,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1135,(R u48 Z2029 48),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z617,(R u82 Z1319 82),(R u48 Z2242 48),Z3521⟩,⟨(R (R Z772 u71 71) u111 111),(R u32 Z1504 32),(R u34 (R u18 Z2561 18) 34),Z3911⟩⟩,⟨⟨⟨Z176,Z4016,Z176,Z176⟩,(R u82 Z1012 82),Z1886,Z2901⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1191 32),(R u43 Z2076 43),Z3111⟩,⟨Z643,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2311,Z3642⟩,⟨(R u48 Z792 48),Z1546,Z2665,Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u34 Z1922 34),(R u123 Z2940 123)⟩,⟨⟨(R u43 Z519 43),Z4160,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1230 u96 96),(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z664,(R u32 Z1412 32),(R u48 Z2342 48),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),Z2710,Z3951⟩⟩,⟨⟨⟨Z317,Z4061,Z317,Z317⟩,(R u18 Z1089 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z2991⟩,⟨Z555,Z1267,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3382⟩,⟨Z718,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2450 48),Z3849⟩,⟨(R u82 Z912 82),Z1782,Z2756,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1850,Z2804⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2041,Z3086⟩,⟨Z621,(R u82 Z1328 82),(R (R Z2271 u107 107) u112 112),Z3559⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),Z3915⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4022,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,Z1898,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1199 32),Z2089,Z3195⟩,⟨Z648,(R u123 Z1382 123),(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1617 32),Z2679,Z3936⟩⟩,⟨⟨⟨Z287,(R Z4044 u51 51),Z287,Z287⟩,Z1065,(R u98 Z1938 98),Z2948⟩,⟨⟨(R u43 Z528 43),Z4164,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1235,(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨Z668,Z1428,Z2354,Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3956⟩⟩,⟨⟨⟨Z322,Z4083,Z322,Z322⟩,(R u82 Z1108 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3001⟩,⟨(R Z563 u107 107),Z1274,Z2223,Z3422⟩,⟨Z722,Z1481,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3895⟩,⟨Z922,(R u34 Z1800 34),Z2767,Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
