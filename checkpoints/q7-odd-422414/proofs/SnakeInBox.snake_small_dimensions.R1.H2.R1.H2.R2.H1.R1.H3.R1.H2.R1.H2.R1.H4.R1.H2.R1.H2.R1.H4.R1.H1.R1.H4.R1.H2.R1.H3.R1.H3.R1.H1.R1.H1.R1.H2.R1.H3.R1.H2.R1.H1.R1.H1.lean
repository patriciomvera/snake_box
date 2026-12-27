import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128652524994576) (lf 90119) (lf 90119)) (lf 8486322024707362447522) (lf 1053962173263995018) (lf 132507057660081)) (node (node (lf 25840603750411) (lf 14630469667) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 1744981) (lf 1711436585663037532)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 16443154581) (lf 6241869901) (lf 3260715)) (node (lf 121508719763613) (lf 680003) (lf 1908841) (lf 3408225))) (node (node (node (lf 2617434119) (lf 128653061865496) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 15906480269) (lf 16443662515)) (node (node (lf 936845489248239752) (lf 16912769148) (lf 936845489248239752) (lf 936845489248239752)) (lf 3288702993) (lf 16443482325) (lf 3187075)) (node (node (lf 119307280490633) (lf 16107880560) (lf 119307280490633) (lf 119307280490633)) (lf 1116994424628740248) (lf 139103053766813) (lf 3473719)) (node (lf 10738720922) (lf 127007486189767) (lf 1925227) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 1712209) (lf 139104933028053)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 32439284441139) (lf 136903762043093) (lf 3178765)) (node (node (lf 50031738740763) (lf 16107044965) (lf 50031738740763) (lf 50031738740763)) (lf 103366643826858) (lf 193520355442768) (lf 3522881)) (node (lf 1400995) (lf 5973286921) (lf 68726792478797) (lf 3342709))) (node (node (node (lf 11476885643) (lf 126454441230366) (lf 11476885643) (lf 11476885643)) (lf 7315234829) (lf 132505178579089) (lf 1117025763931635894)) (node (node (lf 117108525703317) (lf 12483076154) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273753084066) (lf 12765570287955625001034) (lf 3359007)) (node (node (lf 120409073901723) (lf 138554169589866) (lf 120409073901723) (lf 120409073901723)) (lf 8389107741) (lf 1908965) (lf 3490127)) (node (lf 56628003282983) (lf 58829979639883) (lf 132507057627309) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 7315497035) (lf 132506722107568)) (node (node (lf 43432789794823) (lf 1876131) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688294) (lf 6241853525) (lf 139104664527069)) (node (node (lf 118208171532435) (lf 15369617486) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 51133398229021) (lf 3457327)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 44535523139599) (lf 1099011914909499570)) (node (node (lf 1204243) (lf 113261375242286) (lf 1204243) (lf 1204243)) (lf 7583703057) (lf 14564384967) (lf 3260675)) (node (node (lf 7969822190145161576584) (lf 14630559834) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487979) (lf 995415378645057692) (lf 3391803)) (node (lf 88521357631633) (lf 118211393151111) (lf 1630362445917470794) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 5436465169) (lf 9150688575524852891828)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 63225475784723) (lf 136903762043033) (lf 3178773)) (node (node (lf 87421711769739) (lf 16643981413) (lf 87421711769739) (lf 87421711769739)) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 1384611) (lf 15638012103) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 9887797121270329483274) (lf 136350046027806) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906218155) (lf 1728595) (lf 206716307144808)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 4094074931) (lf 121510733439179) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 136355683172466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399599773) (lf 57731273482311) (lf 3277139)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 95667712540696) (lf 89070240874630) (lf 89070240874630)) (lf 10920940892388331929608) (lf 14027432139) (lf 64329148555315)) (node (node (lf 1187857) (lf 15704809578) (lf 1187857) (lf 1187857)) (lf 11745444006) (lf 7852433429) (lf 139104597410012)) (node (node (lf 7896026202252887867526) (lf 133054732320846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146124410372118) (lf 8389369933) (lf 3162419)) (node (lf 17044242358287) (lf 1876181) (lf 108807751488355205353373736) (lf 3359079))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 12322848423588720590862) (lf 66528306159669)) (node (node (lf 3422740499) (lf 15369355310) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 972895731106496662) (lf 3350935)) (node (node (lf 17044376608779) (lf 131956025983066) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001626) (lf 778271) (lf 3522875)) (node (lf 88521290514576) (lf 1646665) (lf 130307900137643) (lf 3285391))) (node (node (node (lf 1812062219) (lf 95668115193886) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 5436416017) (lf 2040023)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 92484965266054652776169490) (lf 977398781112287384) (lf 3293463)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 1089997568963535010) (lf 3162439)) (node (lf 1482921) (lf 14027399305) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 918828891648401546) (lf 12214255651) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 12470404363979179180050) (lf 16712114393)) (node (node (lf 30238650327059) (lf 13825065027) (lf 30238650327059) (lf 30238650327059)) (lf 11363716799950764785684) (lf 120960977617098) (lf 3260709)) (node (lf 10478164998020038606860) (lf 139100905906333) (lf 1612345848116068390) (lf 3359067)) (node (lf 88859811120682653817520134) (lf 129206509478091) (lf 62129722695729) (lf 95667175669776)))) (node (node (node (node (lf 4764803079) (lf 14362542104) (lf 4764803079) (lf 4764803079)) (lf 15637749927) (lf 14832771277) (lf 1666395641519816754)) (node (node (lf 114910844559501) (lf 16241680498) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 14295916693) (lf 1139544861982818492)) (node (node (lf 1261056275853262856) (lf 1753189) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 101717107974297) (lf 139103053766869) (lf 3391797)) (node (lf 88521357615255) (lf 56630151012359) (lf 136905372803273) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 14362574876) (lf 84122371432583) (lf 84122371432583)) (lf 90068884532266470469812234) (lf 114363102478534) (lf 112434676543674628493180980)) (node (node (lf 5570453523) (lf 133052584837166) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 8120901705) (lf 3514795)) (node (node (lf 32437673615379) (lf 15435874405) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 6241853521) (lf 3408193)) (node (lf 352291) (lf 5973352521) (lf 129207784521898) (lf 3482023))) (node (node (node (lf 5033385995) (lf 14362591262) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 114912858316945) (lf 1990839)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 1794139) (lf 3244315)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 4094074909) (lf 860261) (lf 3195211)) (node (lf 1876149) (lf 1663051) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 17043571204103) (lf 13825064995) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349391) (lf 120410953375891) (lf 68727329366109)) (node (node (lf 87421443301523) (lf 15435874371) (lf 87421443301523) (lf 87421443301523)) (lf 16443154611) (lf 990912328639266970) (lf 3211559)) (node (lf 86322065875085) (lf 21475328048) (lf 128108608413863) (lf 3244381)) (node (lf 100616656707719) (lf 129206509461643) (lf 1657386792527921200) (lf 14362476560))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951059927056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 1679437) (lf 132506990739664)) (node (node (lf 43432789794827) (lf 14631067738) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 5973385299) (lf 1711436585663037500)) (node (node (lf 100615582834823) (lf 14362984526) (lf 100615582834823) (lf 100615582834823)) (lf 9002857885867424759956) (lf 8389369947) (lf 3309867)) (node (lf 6936696433977169445004) (lf 811075) (lf 66528037642343) (lf 3440993))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 936845490254913676) (lf 100067235512366) (lf 936845490254913676) (lf 936845490254913676)) (lf 7583703085) (lf 16443416725) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 16242098290) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628641944) (lf 139103053717661) (lf 3506487)) (node (lf 10738720918) (lf 113812943986823) (lf 59930565173323) (lf 3391851))) (node (node (node (lf 110511187435657) (lf 128653330300956) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 5436465229) (lf 139104933028021)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (lf 63225610018867) (lf 119311441764505) (lf 3211535)) (node (node (lf 50031738707979) (lf 16108003440) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826842) (lf 193520221225040) (lf 3547567)) (node (lf 1466531) (lf 7047028745) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 13624369291) (lf 128653464518686) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 132505178546321) (lf 2039929)) (node (node (lf 954862087250813074) (lf 15369453626) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929043885775664726162) (lf 12765570287955625000986) (lf 3408159)) (node (node (lf 120409073868947) (lf 133057014022256) (lf 120409073868947) (lf 120409073868947)) (lf 95509714816837451367415836) (lf 1941733) (lf 3211601)) (node (lf 56628540153895) (lf 50033081278475) (lf 139104127393965) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 43433863536647) (lf 15435874339) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688294) (lf 7852466261) (lf 139104664527037)) (node (node (lf 100615985488007) (lf 126457662455886) (lf 100615985488007) (lf 100615985488007)) (lf 170427993702438) (lf 68725718605853) (lf 3506479)) (node (lf 8117414155484147122316) (lf 1679561) (lf 66528037642313) (lf 3162467))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 43435743043599) (lf 2007157)) (node (node (lf 1812111379) (lf 14362722350) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 14430134471) (lf 3285391)) (node (node (lf 7969822190145161560200) (lf 15369715802) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 1135028616360984732) (lf 3440955)) (node (lf 88521357598865) (lf 127007486173319) (lf 1630362445917470762) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 138548935098396) (lf 900812294652559497) (lf 900812294652559497)) (lf 6862972516324592599178) (lf 7583965261) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 136903762026649) (lf 3277077)) (node (node (lf 102815008792731) (lf 16644874360) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 1417379) (lf 13490512009) (lf 110016382146554406048989228) (lf 3506553))) (node (node (node (lf 86321394720907) (lf 138549069316126) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 63228026200147) (lf 206716307144792)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 7852171315) (lf 121510733439131) (lf 3178789)) (node (node (lf 8043618172539877081226) (lf 138554706460786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139100906021037) (lf 57731273482279) (lf 3293523)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 14832738507) (lf 64329148424243)) (node (node (lf 26939175854093) (lf 16107044899) (lf 26939175854093) (lf 26939175854093)) (lf 1450033) (lf 14564368595) (lf 139104597409980)) (node (node (lf 7896026205551422750854) (lf 136353267253326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 100617327796375) (lf 6241755165) (lf 3277107)) (node (lf 1288081172555055126) (lf 125358554317000) (lf 136905372803303) (lf 3408231))) (node (node (node (lf 891803995751907463) (lf 102265050841116) (lf 891803995751907463) (lf 891803995751907463)) (lf 58827831861259) (lf 12322848423038629232654) (lf 68727329415221)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 1777753) (lf 3416479)) (node (node (lf 32437673631771) (lf 133055537627226) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 6376087631) (lf 3277117)) (node (lf 88521156264080) (lf 5436416071) (lf 129758144512202) (lf 3375473))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 7583965201) (lf 2039991)) (node (node (lf 46732801187861) (lf 133053121708086) (lf 46732801187861) (lf 46732801187861)) (lf 92487031319405306755432466) (lf 1117012018962530456) (lf 3375385)) (node (node (lf 102814874558603) (lf 131956831289446) (lf 102814874558603) (lf 102814874558603)) (lf 8389107771) (lf 1089999767986790562) (lf 3211591)) (node (lf 1876137) (lf 15638143177) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 918828892453707914) (lf 12215148598) (lf 918828892453707914) (lf 918828892453707914)) (lf 8707709976289488486540) (lf 12470512450370236071954) (lf 136905641107641)) (node (node (lf 30238650327047) (lf 1753155) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 990912328639266970) (lf 3309861)) (node (lf 10478164998020038557708) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3391835)) (node (lf 100617059377319) (lf 129207314784459) (lf 62129722499121) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 119856968712216) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 15906513101) (lf 1666395641519685682)) (node (node (lf 114910844690577) (lf 16643981347) (lf 114910844690577) (lf 114910844690577)) (lf 26941189333009) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 84122774184073) (lf 1876182) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 121510733455517) (lf 3359031)) (node (lf 87971601793174) (lf 12027628456416746422278) (lf 136905372803241) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 119857237147676) (lf 110510650499207) (lf 110510650499207)) (lf 102816082665643) (lf 13960339658) (lf 139104933028083)) (node (node (lf 10403094675) (lf 136351119769646) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 5973286937) (lf 3547567)) (node (node (lf 50029859659795) (lf 15436914790) (lf 50029859659795) (lf 50029859659795)) (lf 103916399583387) (lf 1585318752055656528) (lf 3440961)) (node (lf 417827) (lf 7047094345) (lf 1941613) (lf 3359091))) (node (node (node (lf 5033517067) (lf 119857371365406) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 132505178595529) (lf 1892567)) (node (node (lf 99516339626131) (lf 113262180548666) (lf 99516339626131) (lf 99516339626131)) (lf 102816619585683) (lf 51133398278219) (lf 3375389)) (node (node (lf 120407194820755) (lf 131957099724906) (lf 120407194820755) (lf 120407194820755)) (lf 8389107765) (lf 893029) (lf 3244363)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 25840603766799) (lf 13825761358) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 981902380739747986) (lf 68727329366077)) (node (node (lf 118207768879251) (lf 15704342595) (lf 118207768879251) (lf 118207768879251)) (lf 12685090997) (lf 120410617757850) (lf 3326247)) (node (lf 121506572230805) (lf 2621488) (lf 15504007367) (lf 3342685)) (node (lf 100617059360903) (lf 129207314768011) (lf 1657386792527724592) (lf 119856431841296))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 5436448843) (lf 132506990739632)) (node (node (lf 43433863536651) (lf 1876003) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510375) (lf 6241820755) (lf 1711436585662906428)) (node (node (lf 118207768879239) (lf 119860592590926) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 6241869853) (lf 3359023)) (node (lf 8117288054694580748428) (lf 630857) (lf 62129454243913) (lf 3490145))) (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 1695823) (lf 16309313747)) (node (node (lf 936845490254913672) (lf 102266258800686) (lf 936845490254913672) (lf 936845490254913672)) (lf 3288670225) (lf 119311441748167) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 16644751480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424494424216) (lf 139103053652125) (lf 3522871)) (node (lf 10671571094) (lf 118210990497927) (lf 59930564976683) (lf 3441003))) (node (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 5436465225) (lf 139104664330421)) (node (node (lf 14161207443) (lf 14362787894) (lf 14161207443) (lf 14161207443)) (lf 32439150206995) (lf 136903762043081) (lf 3244303)) (node (node (lf 85232590957988797898440714) (lf 16241279077) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643761306) (lf 1859683) (lf 3178821)) (node (lf 1859747) (lf 14027399367) (lf 59930564993069) (lf 3375481))) (node (node (node (lf 13624500363) (lf 131951999451166) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 941365585509941392) (lf 66528306077785)) (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061901273685835922) (lf 12765570287955624935450) (lf 3440927)) (node (node (lf 120409073868939) (lf 136355548954736) (lf 120409073868939) (lf 120409073868939)) (lf 103916399665309) (lf 2007269) (lf 3260753)) (node (lf 30239724199943) (lf 58829174300683) (lf 9298240007368016167116) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 7315529805) (lf 1990771)) (node (node (lf 43433863667727) (lf 15436374118) (lf 43433863667727) (lf 43433863667727)) (lf 11812593834) (lf 7852499029) (lf 139104664395965)) (node (node (lf 118208171532423) (lf 128656685744206) (lf 118208171532423) (lf 118208171532423)) (lf 170427993702422) (lf 8389369941) (lf 3522863)) (node (lf 8117414157133615890572) (lf 1745097) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 12322848423588720623686) (lf 68727597867123)) (node (node (lf 3422724115) (lf 119858445107246) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 14430134423) (lf 3293443)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 778331) (lf 3473723)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 1630362445917274154) (lf 3309933))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 5436448785) (lf 2040051)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 136903761928345) (lf 3162391)) (node (node (lf 120407194837147) (lf 16912449637) (lf 120407194837147) (lf 120407194837147)) (lf 4094124085) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 1482915) (lf 14564335817) (lf 110016824868412175078228012) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 11677319203) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 63227623530515) (lf 206716307046488)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 7852236853) (lf 121510733373595) (lf 3195173)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 1612345848116297798) (lf 3342675)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 1974385) (lf 86871082516496)))) (node (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 15906480331) (lf 63228563054643)) (node (node (lf 10035389090457605750796) (lf 16107462768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288719405) (lf 14832804051) (lf 139104597278908)) (node (node (lf 1253401) (lf 138552290541646) (lf 1253401) (lf 1253401)) (lf 12282388647) (lf 8389369885) (lf 3309875)) (node (lf 1288081172555055118) (lf 1630279) (lf 132506789404873) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 90067113590792198824411146) (lf 114912858300615) (lf 68727597867061)) (node (node (lf 3422773267) (lf 128654538260526) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 8120901717) (lf 3449251)) (node (node (lf 50029859676187) (lf 136354072559706) (lf 50029859676187) (lf 50029859676187)) (lf 11584825526706189451290) (lf 6376087583) (lf 3350935)) (node (lf 1335331) (lf 5973286983) (lf 129758144512170) (lf 3441009))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 101553901283135817486237712) (lf 1990887)) (node (node (lf 10182981059645284720658) (lf 136351656640566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619602099) (lf 1117012018962432152) (lf 3490073)) (node (node (lf 120407060603019) (lf 133056342933606) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860085) (lf 1876069) (lf 3342663)) (node (lf 1482925) (lf 14564270217) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 17043571204107) (lf 12482723875) (lf 17043571204107) (lf 17043571204107)) (lf 1433647) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 10256524826167014998022) (lf 14630469699) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685058227) (lf 120960977617050) (lf 3326245)) (node (lf 103914654638235) (lf 21475328048) (lf 15638257863) (lf 3473755)) (node (lf 96218610196615) (lf 129207314800843) (lf 62129454063665) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 10201374744) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 14027432077) (lf 1666395090623021106)) (node (node (lf 792721505079361672) (lf 16644333688) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719377) (lf 16443449557) (lf 3129438)) (node (node (lf 101715094462613) (lf 15436791910) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 139103053766861) (lf 3408183)) (node (lf 87971601793174) (lf 12027736542807803314182) (lf 132506789159081) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 10469810204) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 13960339654) (lf 139104664576213)) (node (node (lf 12013707411) (lf 138550143057966) (lf 12013707411) (lf 12013707411)) (lf 1080961228892078224) (lf 8120901657) (lf 3383707)) (node (node (lf 32437673615371) (lf 15704342629) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 193520355475544) (lf 3473729)) (node (lf 811043) (lf 5436416009) (lf 68727060930667) (lf 3391859))) (node (node (node (lf 10403029131) (lf 10604027934) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 114912858284177) (lf 1892535)) (node (node (lf 117110136283283) (lf 14362820666) (lf 117110136283283) (lf 117110136283283)) (lf 133603213631667) (lf 51133398278171) (lf 3391773)) (node (node (lf 102815008776331) (lf 133056611369066) (lf 102815008776331) (lf 102815008776331)) (lf 4094009373) (lf 958565) (lf 3359055)) (node (lf 1368103) (lf 58829174317131) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 43432789811215) (lf 1753123) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 1089988771796639890) (lf 68727329235005)) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (lf 16443187381) (lf 1810525) (lf 3424553)) (node (lf 121506572230797) (lf 581699) (lf 15504007335) (lf 3318163)) (node (lf 127005875364007) (lf 981897982156300426) (lf 1657386792259289136) (lf 9664503824))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 6241755211) (lf 132506990543024)) (node (node (lf 25840603750407) (lf 1335397) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 7852433491) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 13825253454) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 51133398294557) (lf 3408175)) (node (lf 8117414157133615939732) (lf 696397) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 44535523139655) (lf 16309182643)) (node (node (lf 7674638256168252833928) (lf 11677491246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703081) (lf 14564384979) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 16913186940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 1135028616763703500) (lf 3359035)) (node (lf 88521357631641) (lf 127008023109831) (lf 58830516477995) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 7583965263) (lf 9298276040563618513076)) (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 119311441666201) (lf 3457297)) (node (node (lf 87421711769747) (lf 16242221170) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 63229100089443) (lf 3195205)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 909820593553113227) (lf 133051511095326) (lf 909820593553113227) (lf 909820593553113227)) (lf 11611234445) (lf 1080978823225868432) (lf 1693419988130267224)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 12765570287405265141786) (lf 3490079)) (node (node (lf 8043492070650799079562) (lf 138554572243056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100906021045) (lf 1892455) (lf 3162451)) (node (lf 56628540203047) (lf 58829979607051) (lf 8855504637150434525356) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 7046766601) (lf 7315628109) (lf 64329148555347)) (node (node (lf 81605370723237347941498886) (lf 15704342563) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11812593830) (lf 6241820693) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 131955220676686) (lf 118209782210711) (lf 118209782210711)) (lf 170427993604118) (lf 6241820701) (lf 3211569)) (node (lf 1302559) (lf 1745101) (lf 108807456308923179341512744) (lf 3342691))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 12322848423588720623630) (lf 66528306159701)) (node (node (lf 1812127763) (lf 11677769774) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14430036119) (lf 3326211)) (node (node (lf 17044376608787) (lf 128657491050586) (lf 17044376608787) (lf 17044376608787)) (lf 1414163272303001642) (lf 778319) (lf 3506491)) (node (lf 88521290514584) (lf 1035945575462789254) (lf 1630361895557480490) (lf 3342701))) (node (node (node (lf 1812045835) (lf 10940039198) (lf 1812045835) (lf 1812045835)) (lf 8633913990596238000266) (lf 7583965257) (lf 2040039)) (node (node (lf 15944596496403) (lf 128655075131446) (lf 15944596496403) (lf 15944596496403)) (lf 63225610002451) (lf 1117012018962530504) (lf 3211543)) (node (node (lf 102814874558611) (lf 16913309820) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 1053968771944571042) (lf 3342661)) (node (lf 1417385) (lf 15638077641) (lf 110016824881924623227781164) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 11678277678) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 63228026183699) (lf 16712114409)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 7852171285) (lf 120410684874907) (lf 3227941)) (node (lf 10478020865789331144716) (lf 139100905971869) (lf 1612345848116297766) (lf 3211609)) (node (lf 88859811084653856798556166) (lf 120410416455883) (lf 62129722695761) (lf 9663963152)))) (node (node (node (node (lf 2617319431) (lf 113259898847256) (lf 2617319431) (lf 2617319431)) (lf 11342766217) (lf 13758980237) (lf 1666395641519816786)) (node (node (lf 10035389090457605750792) (lf 16241279011) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 26941189365777) (lf 16443416787) (lf 139104060407996)) (node (node (lf 1261056275853262868) (lf 14631485530) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3326259)) (node (lf 1288081172555022350) (lf 56630151028807) (lf 132506789404841) (lf 3457383))) (node (node (node (lf 9740205152083657170950) (lf 113260167282716) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884478223274941366282) (lf 114363102478534) (lf 66528305913909)) (node (node (lf 5570256915) (lf 131953073193006) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 5973385241) (lf 3482023)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 1414162721943142426) (lf 6375989279) (lf 3375425)) (node (lf 319523) (lf 7047028807) (lf 129758144315562) (lf 3457393))) (node (node (node (lf 2885902347) (lf 113260301500446) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 132505178595533) (lf 1990871)) (node (node (lf 10182981059645553156114) (lf 138550679928886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816485367955) (lf 1117012018828214424) (lf 3522841)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 827491) (lf 3162443)) (node (lf 1876141) (lf 8560262142083443769480) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 25839664226315) (lf 12483584058) (lf 25839664226315) (lf 25839664226315)) (lf 26941189349415) (lf 133605361361107) (lf 2072701)) (node (node (lf 10256632912558071889926) (lf 1876035) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12148170901) (lf 120960977551514) (lf 3162407)) (node (lf 121506840682651) (lf 2621500) (lf 15638257831) (lf 3490139)) (node (lf 127005338443943) (lf 120410416439435) (lf 1657386792527921232) (lf 113259361976336)))) (node (node (node (node (lf 4764852231) (lf 126454038577176) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 15906611405) (lf 16443662547)) (node (node (lf 936836693155217544) (lf 16912449571) (lf 936836693155217544) (lf 936836693155217544)) (lf 7583703087) (lf 14564368533) (lf 3162371)) (node (node (lf 119307817394327) (lf 15705227370) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628740264) (lf 121510733389981) (lf 3424567)) (node (lf 87971601793174) (lf 118211393167559) (lf 9150634525732254580904) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 15369207836) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 13893189830) (lf 139104664576181)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 12691900403601361141784) (lf 3326217)) (node (node (lf 50029859659787) (lf 15705350250) (lf 50029859659787) (lf 50029859659787)) (lf 846779546229620890) (lf 193520355475536) (lf 3506497)) (node (lf 1368227) (lf 7047159881) (lf 62129722712109) (lf 3424627))) (node (node (node (lf 11476770955) (lf 15369224222) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 132505178595473) (lf 1761463)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 133603213598867) (lf 51133398212635) (lf 3490077)) (node (node (lf 120407194820747) (lf 136355146301546) (lf 120407194820747) (lf 120407194820747)) (lf 8389107757) (lf 1876195) (lf 3457359)) (node (lf 30239724216359) (lf 58829979623499) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 43433863553039) (lf 1753251) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 1089990970819895442) (lf 68726792364093)) (node (node (lf 100615985504407) (lf 16241279043) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 6241869909) (lf 3162411)) (node (lf 121506840682645) (lf 614467) (lf 15503777959) (lf 3375457)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 132507057856689) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be223852f0859 0x25c61be83830ad9 0x25ce0db81bd0add 0x10ea4bac3cd0725) (w 0x15b24bbc43f078a 0x1f743704979872a 0x1cda4bdc7370dc3 0x12f4411497d8fba)) (q (w 0x5040c9497f92ca 0x23b44c1c52d1303 0x10ea4c2c93510d2 0x1aec3a0498788b2) (w 0x1cfa4c4c37b0e83 0x262e373837b0d72 0x1f1a4c6c12d0685 0x264639d898f8f92))) (q (q (w 0x1ed24c9c37b0cd2 0xe4a3dac7c70f92 0x1f243c14995898e 0x19ac2a089978f8e) (w 0x266e29885409333 0x65c4cec6e10efd 0x1f963f2869c933f 0x268e37389a18d72)) (q (w 0x1f6c34e49a5832e 0x26a63e289a78d7a 0x26ae35a87c70cd5 0x26b63bf87dd0fb5) (w 0x26c62a089af8d3a 0x1bca4d9c7dd0e4d 0xe240e3874d0efa 0x26de4d4866a936b)))) (q (q (q (w 0x15cc4dcc6b70f2d 0x26f63e286689377 0x13c24dfc97d0e09 0x26a433449c187ea) (w 0x271620889749387 0x271e3ed87dd0f65 0x272622c845d0725 0xca4e5c9970cd5)) (q (w 0x1aec37449cd87a2 0x1d243e187aa8dd3 0xa422e6c3890b9a 0x79c13e49cf848a) (w 0x274e113834493a3 0x21124eac29f06f5 0x1f9a4ebc9310a0a 0x21124ecc69d0d76))) (q (q (w 0x3f40d149db86a2 0x277e296891693bb 0x216a4f0c1410329 0xdea4f1c52d0a62) (w 0xe9c49649e58e6e 0x1f3438849e7922e 0x43e08781a48e23 0x27a61e485790b3d)) (q (w 0x1224f5c35306e9 0xd2c4c640498052 0x27b60778196931b 0x27be13282690d25) (w 0x180a4f8c9b30e6d 0xfd442149f38ba2 0x16ca4fac83b106e 0x21fc00849f78ba2))))) (q (q (q (q (w 0x1e163c3878493f3 0x27f629f89fb8e7e 0x1d823afc7b90ebd 0x1c2e38587618f0e) (w 0x14fa4ffc6b50e3d 0x1f5439c4a01933a 0x5540084a038fa6 0x1f743b84a0582a2)) (q (w 0x1cba503c77f0ee3 0x1f543944a098d72 0x282650487769417 0xde2506c8830021) (w 0x228400849fd93fa 0x52443b8010941f 0xe9c21b4a11828e 0x1f863f0869c9427))) (q (q (w 0x13da4ecc9d90e49 0x265250ac51d07de 0x7f414444c38986 0x285e4fd8378932b) (w 0x10fa50cc6b70e11 0x14dc42c4a1b895e 0x22240084a1d9206 0x4250fc3931113)) (q (w 0x288e0ad8a2182be 0x24da512c52d1255 0x1f7438d4a278a5a 0x1a42515c7371453) (w 0x1b92516c5630aca 0x21cc0084a2f93fe 0x28ce3dc87e29463 0xa04384c69d0e12)))) (q (q (q (w 0x1c3635d870c946b 0x1f4a51bc51d0725 0x1ae43734a398faa 0x1b9e0ae80108d73) (w 0x1bc416986ab0e25 0x246c43f81da8d57 0x28f63a283889477 0x28fe2b185650d25)) (q (w 0x29064a788a103b5 0x1ac60e386b10de9 0x13d237ac3f709ed 0x3e40cf4a43818a) (w 0x1b9a523c159148b 0x5840d246e790fe 0x5740ac8a0c9493 0x5740d24a4b82c2))) (q (q (w 0x5740ac8010949b 0x2946505871c949f 0x1d724e5c9cb0a85 0x1f543b9475d8fba) (w 0x29561cf843c94a7 0x295e49085931239 0x296642c8535122d 0x212a52dc3f709e1)) (q (w 0x1f6a52ec35306a2 0x1f6e34e837912fa 0xd444204a5f86c2 0xd444754a6191ca) (w 0x160c2b84a63908e 0x262e4c5819694cb 0x42533c86f0021 0x14c442c4a6990f6)))))) (q (q (q (q (q (w 0x29b6298886094d7 0x219c537c54710c5 0x14c442f4a718a62 0x213e298884e90bf) (w 0x80a539c2430519 0xf3c2cf4203837e 0x182253ac6070c0a 0x1eda53bc3cd07a6)) (q (w 0x9bc2db47b78d6e 0xe3c2334a7984ca 0x1f743d04a7b871a 0x1ed63da866c94fb) (w 0x8bc1994a7f8bee 0xc8c0e883209503 0xc8e14e837a8643 0xb8a541c4690961))) (q (q (w 0x2a161a08345018e 0x1002543c7c90f7d 0x2a2621e843f0822 0x1cdc3eec7dd0f75) (w 0x106c2f44a8b8c32 0x74c11086090c0a 0x4040d3819e951b 0xddc4be87a0951f)) (q (w 0x73c0ea831e92fb 0x13ec20983fe9523 0x12ac21f4a9389ea 0x278c42b84fb152b) (w 0xca54bc5310a5e 0x2a2c1bb4a998752 0xd842a3862d059a 0x1a1450183769517)))) (q (q (q (w 0x2a6e28a83611407 0x160c2fb4a9d906e 0x1af443287b30b7a 0x185c1c987bb08b6) (w 0x12c4220846908ea 0x18b41d48105087a 0x2a7e261865710ce 0xb3442a81570691)) (q (w 0x16bc30c8227057e 0x1f1435e87a10f76 0x2a7c40684bd0cd6 0xea421f83d907de) (w 0x197c429852f10ae 0x14c432b88670c5a 0x29f653e87d09543 0x21942de86810b52))) (q (q (w 0xe4c1cf843d08b6 0x11e427a84fd0a36 0xf641fb83ef0022 0x278c5508a05152e) (w 0x14bc42b884f10be 0x219c316865b14da 0x2a862988a6b0cae 0x2a8e3de87d50e39)) (q (w 0x272a552c3a9087d 0x10f44068441097a 0x14bc42b83a9153e 0x14c432b88670c5a) (w 0x1f1433649cb8a2a 0x4340848010953f 0x13ec0d283f7154f 0x248432b89629553))))) (q (q (q (q (w 0x17a62b185e89557 0x2ab632d865712a9 0x2ab448e86551245 0x16f42c18a7e955f) (w 0x3040868a2094ff 0xd0a510c1a30342 0x2aa2558c2f305f6 0xcc2554c1a5095a)) (q (w 0xb34559c37713e2 0xd24132824c956b 0x1f3434f4ab78686 0x71c00186eb1573) (w 0x2af611482311577 0x19aa55fc5810cd1 0x12f43354ac18c5e 0x2b161a583769587))) (q (q (w 0x1ef2563c62d10d1 0x2a8c1864ac98faa 0x193c4924acb8c32 0x2abc493891d0c5a) (w 0x2b3e149837a959b 0xc42568c7370645 0x2492551c6191546 0x2b564ab8ad38cb6)) (q (w 0x2b5e32786511239 0x2b1c4354ad995aa 0x19343288922958f 0x25a432b892495b7) (w 0x19644914add95b6 0x195c4694adf918a 0xde256fcadf0cbe 0xa4dfc27f137e)))) (q (q (q (w 0x2aba570c6a10d3e 0xeba571c1e7059a 0x10ec32e8ae5878a 0x2c1fb8111087e) (w 0x41c0084ae7800a 0x26ac3eb4ae98216 0x2b3456c8685097a 0x282c3c94acd924e)) (q (w 0xb342b7832f15d7 0x150c25e8add0a8e 0x181430385810882 0x1a1c2dd85bd1242) (w 0x9f2576c77f0fa2 0x1c6c1864aef8526 0x1c1c5774af18d7a 0x1ca435e86b315da))) (q (q (w 0x8bc0f383330e4e 0x2b9e57381a495db 0x692577c02f0879 0x2b9a521c15b1486) (w 0x33c5704ae782be 0x1dc0e3816f0dd6 0xa0c14b829b0126 0x18b430d407784fa)) (q (w 0x10fc572843a8127 0xa5e131824e82df 0xa6e07f8ae715d1 0x2494572c62d1535) (w 0x2ba6182865315be 0x1fe42c480350421 0x26c0e380f50dfa 0x10f437586cf0d6a))))))) (q (q (q (q (q (q (w 0x1a84352873b061e 0xddc14981dd0062 0xa34148869f0d46 0x2abc56e88ab0006) (w 0x89c117822b0466 0xccc16682c10596 0x246438d87270662 0x2314009887d11e6)) (q (w 0x84639b8376806b 0x63c0d180350d7a 0xa5c147403586a6 0x2bb4455869f8522) (w 0x3f40168819159a 0x145457488c5006a 0x4446e883906a6 0x57c0b0815b029a))) (q (q (w 0x249c43f891f025a 0x277c535852f1206 0x77414b8290806b 0x21fc08a830f15ce) (w 0x12542954297864e 0x10ec27d84f70832 0x3f407c89f907ee 0x1a960d081a5034e)) (q (w 0xa5c1868ae31155 0x1cdc35e871b061e 0x22aa14bc29306f2 0xa3c37ecaaf03ce) (w 0xc3c18681dd059a 0xddc39b86bd0e36 0x1fe214bc353052e 0xd8414e88390352)))) (q (q (q (w 0x1af439b837706f6 0x2adc15f830d0e36 0x2b12566c87f1156 0x1af41a18ae38e6e) (w 0xc3c088871b0186 0x44607381dd005a 0x6cc2de82b51241 0xd2c27e81810d0e)) (q (w 0xacc1b281da95db 0x16f404d89210366 0xf6401785ad087a 0x2bb452184f713f2) (w 0x1f4c18682bf0686 0x1af4359871b0f42 0xa4c1bd87370e72 0xa44147822704c6))) (q (q (w 0xa5c46e8acd0222 0x2314352881915ce 0x6940d080e70536 0x21fc4938903006a) (w 0x277c535891f1236 0x70414840358a5e 0x1a7e34f8297837e 0xd4c19a89f106ed)) (q (w 0x2b744b688ed059a 0x27c419943358ca2 0xd4c4f8c3770d4b 0x23ac5728832959b) (w 0x25f42d74acd959a 0x23bc2a3835115db 0x25844ac896b1096 0x195c32d8335159a))))) (q (q (q (q (w 0x2b3446a4335806a 0x194432f833511ae 0x89c19ac0350cae 0xa3404d81b2959b) (w 0x10fc21e83d9159a 0x56c0a680110752 0x2aa4096815f02c2 0x2b3601a82971442)) (q (w 0x21da579c1bf0401 0x223444c882d1516 0x4444e889110e6 0xf440254a8b941e) (w 0x22da025caf31532 0x23a257ac8b314fe 0x2bd411788e514fe 0x23b411788ba94ff))) (q (q (w 0x257a53fca7f15eb 0x29fc4ae884315ca 0x195c32d8651066a 0x8bc19a4a7f806a) (w 0x29fc4b088ef117a 0x110422f84b10966 0x10f40d983d909de 0x4341d48a21087e)) (q (w 0x56c0a68a8b0012 0x197c096815f02c2 0xd432b865b0ca2 0xb345514335959a) (w 0x79c2a3862d10ee 0x223444c886f0692 0x2274450889110e6 0x2aa407381c10386)))) (q (q (q (w 0x197c5668335034a 0xd432b865b0ca2 0x251c572894e866b 0x12c4261894b107e) (w 0xea421f83ef09de 0x5840ad814d1516 0xcd408081a502be 0x195c32d86510cbe)) (q (w 0x14bc54e4335806a 0x14bc488483f8c5a 0x29fe29788c29143 0x2452545c52f1225) (w 0x20fc5454a9d8a5e 0x20fe32b88a10ca2 0x236c2a382cd1595 0xd14297890d1216))) (q (q (w 0x60428f83ff00ca 0x39c25684f509f6 0x20fc0a681a50342 0x18b432f8a7f0cb6) (w 0x195c45086511516 0x2a8e03284fa907f 0xd419a883f1539 0x14b42978904866b)) (q (w 0xafc0328348907f 0x424565843f141a 0x69407384af021a 0x24cc32f88c70296) (w 0x1cac1984acd8cae 0x1efc0d286b5025a 0xd4c565861901ce 0x20ec56688df059a)))))) (q (q (q (q (q (w 0x24d42a3862d1536 0x24bc463892d1266 0x196c328865f0a5a 0xcd4513883f0cae) (w 0x29f42d74335806a 0xd241a582270d0a 0xd2c4e94a7d8686 0x1f443d286850b5e)) (q (w 0x1eec3df86bd0d6a 0xf6453e82bf0c32 0x1eee27a84fb09fa 0x150a4e9c3ef087d) (w 0x20a435a85150f06 0x11043358aa10f8e 0x215c25984a9087a 0x1944434862d0a5e))) (q (q (w 0x1f1e32b853110ce 0x20a41a585150d09 0x21543dd81570682 0x29f629882bf059a) (w 0x7740f3829110a1 0x39c1ca84b09543 0x1c743c983110ae6 0x18643de86b31542)) (q (w 0x18b432f885314fa 0x14c4433865110d2 0xd5c42a47bd8cae 0x44342882902c6) (w 0xea403084fd140a 0xf6421f8a9709e2 0x1f5c3de82270b5e 0x29b442789e30f4a)))) (q (q (q (w 0x18b429788570cb6 0x14c4433865110d2 0x272a3dec7c70cae 0x20a41d4843f07de) (w 0x58c0ab81650022 0x186416688550f76 0x278c3de86b50f7e 0x196c536884f10be)) (q (w 0x197c429852f10ae 0x219c32888690c5a 0x21923ddc6570a62 0x1e9422d85a90b7a) (w 0xf641f786b50726 0x185c21f843d0f7e 0x1eec23484ab08ea 0x218c43488670c5a))) (q (q (w 0x14bc298885710d6 0x278c42f8a6d14e2 0x194432d8657066a 0x116c1c94035806a) (w 0x107c21b85eb066b 0x13ec27b84ab08ea 0x1eee16683368f4b 0x1eec35dc6bb0e61)) (q (w 0x58c34088550fb2 0xea4278801109fa 0x4b4030843f0956 0x16ec13482270f4a) (w 0x219c2d985b90c5a 0xfd42a8885310d2 0x197c328865b0cae 0x217c427885710d6))))) (q (q (q (q (w 0x14bc01a8a6b13c6 0x16ec34347318a62 0x154428a83570b66 0xeac48d89271072) (w 0x1a123dec43f0752 0xd5c54587c78c5a 0x2a7441b86510a2a 0x443de87d79206)) (q (w 0x14bc01a815b029a 0x20ea3dec60d0e62 0x2834341814706ae 0x16cc1d4862d0b76) (w 0x196c2a8843f126a 0x2894513883f0ca2 0x14b401a87bd13be 0x1a123dec60d0e62))) (q (q (w 0x19aa3ecc51506ae 0x4341d484b10966 0x1f6441d8147141a 0x24d4316861b08d2) (w 0x277c513883f0ca2 0x1f1416687310a5a 0x1efc39386bd0fa2 0x1f5a4e5c72b0d6a)) (q (w 0x1ef44e583f5029a 0x1cc4297803500c2 0x1c9c35e87d10382 0x240c32889128f7b) (w 0x20dc55488388faf 0x694073830c9397 0x1c7416687310f7a 0x16ca3dec7290d66)))) (q (q (q (w 0x2a8c0084a7d8a8a 0x4340848a97895a 0x2a860e08731034a 0x2a865508353144d) (w 0x4b45508353124d 0xb343de87bb065e 0x15ec2a847bd844e 0x107c20c85b3086e)) (q (w 0x67c1a181810a56 0x125423e80c50196 0xfd40b084fb09ee 0x277c48d890311ba) (w 0x606398852f006a 0x604295c1090349 0x1cc40e0860d0f7a 0x2a8e0d287309543))) (q (q (w 0x2a84551810d152d 0x70430687bd0302 0xfd45524a978e62 0x56c46d80111543) (w 0xd454b816100c2 0x1ef40c087310a5e 0x20ea54bc1c10c1a 0x24d4316814b1536)) (q (w 0x692551c6510a5a 0x39c0d24acb8202 0x1f1435e871b061e 0x2a8c565881b1586) (w 0x18b412288ad03ce 0x289c49a892d11be 0x604328865b152e 0x1cc429680350f7a)))))))) (q (q (q (q (q (q (q (w 0x231a0c0c60d0382 0x423dec9df0cbe 0x1e94030815b154a 0x15441fa85b304d2) (w 0x196c46588c30f4b 0x20e254bc1c10cbe 0x2314493814d15d2 0x14bc398860d152e)) (q (w 0xd429681810f7a 0x11f408381a4954b 0x2a9427d84f7092a 0x2a5c48188c507ea) (w 0xd430681810f7a 0x606398852f0a5a 0x17ac1c9845b0875 0x18942d98269083e))) (q (q (w 0xfd427d84f708ee 0x29f42b64a97806a 0x1f6434386650b76 0x1dfc3e887930a86) (w 0x1c9c39486bd0d66 0x10ec19983950882 0x20e428a8357087e 0x4b40b0814d11ba)) (q (w 0x240c49183f5152e 0x14bc01a891b124e 0x2b7455782270e62 0x251c3d247938302) (w 0xd43c986571222 0x159c0e087310a5e 0x24ca3c9c181155e 0x1e4c3d2c9df0cae)))) (q (q (q (w 0x16e20c0c52d0302 0x251c44c83f50aa2 0x79c2b947939222 0xa443c888ab14fb) (w 0x1f441ca80310d7a 0x27e41ab8687087e 0x57c27e88dd1072 0x13c40b0815b029a)) (q (w 0x151431285bb09f6 0x240c1fa85b90b6e 0x1e943c98657124e 0xd45578adf0ace) (w 0x604398852f0a5a 0x15442bd843e8f23 0x21fc48183f50b72 0x60429780351236))) (q (q (w 0x15423c9c7910c1a 0x69254bc1c50abe 0xfd443d8aa5954e 0x16e4565c3fb0a5e) (w 0x1e44306865b152e 0x1cc43c980350302 0xcc44d987d0959b 0x20dc16683570fb2)) (q (w 0x4b40b0814d11b6 0x2a74489862d159a 0x2a5c2dc83f514fe 0x1e4c32f86510cb6) (w 0x604398852f006a 0xcc23c9c7910c1a 0x1f4435e872706a6 0x2a8c46f82cd025a))))) (q (q (q (q (w 0xd4c34147d98a5a 0x2a8c46f87d9153b 0x14b432889350c5a 0x16ec1fc8aa7034a) (w 0x196c2a885b50b72 0x289c41f88830f7a 0x18343c989df144a 0x14b439881810f22)) (q (w 0x1adc3904035806a 0x18403185b88303 0x1e461fa843e8e63 0x1e4e2208acf0c11) (w 0x14bc4ef83f51205 0x1c9c1a8832e8fb3 0x2a7a513c7b30d7a 0x2b2c3ec4a9f8b06))) (q (q (w 0x2b2e2e885b49547 0x2a92566c6091261 0x20fc1fc852d1106 0x215a551c7d91546) (w 0xfd4552c52f0a62 0x18ac3484ae593c6 0x774113829095d3 0x1c6c393830b066e)) (q (w 0x2bde018828e8e4f 0x14a257cc3511565 0xa3257dc6970942 0x87454c4afd848a) (w 0xd9c0ed421d8426 0x16d41a0821d0bb2 0x1a4a54cc24515fa 0xfd44414afb95f6)))) (q (q (q (w 0x2a9c0d14aff90f6 0x14b42978aff1603 0x2b943ec8aa300c6 0x18ac1a586949607) (w 0x1f143948ac30662 0x1c6c38e86bd0d66 0x2c1e1668af8960b 0x534584c8db106e)) (q (w 0x20fc53f88a102c2 0x4b43ec86570cbe 0x2c2e5728aa30a5e 0x1c9c586c6bd13c9) (w 0xa4c12288df059a 0x79c456828f0522 0x17f2393c52d03ba 0x160456647b58f6a))) (q (q (w 0x150c336844108a6 0x1af427e877f0f8a 0xb34185871b160a 0x2b2a566c4bd0a5a) (w 0x26c4e68467044e 0x22b421e820104fa 0x292c54c83a9043a 0xc2c15f82cd11be)) (q (w 0x1cdc35e87050e36 0x2a5c32f829306f6 0x1c9c51283f10cae 0x1e94096865b125a) (w 0x2bfc5538b030f7a 0x2b9455180630a5e 0xfd429680350fb2 0x174434842019616)))))) (q (q (q (q (q (w 0x125424b8a7b043b 0x10f426184b108fe 0x5640a583a90366 0x20ea54cc6571496) (w 0x2b3457c881b034e 0x1fec54c88df059a 0x24b43938a2507e2 0x4b432889350cb6)) (q (w 0x2a9c58187bd0f4a 0x2a8c031852f15fe 0x14b401a87d915ca 0x1c9e1008b0b07ea) (w 0x24c42c1829f0f69 0x22b421e844108be 0x237c5258afd0752 0x206c41d84bd160e))) (q (q (w 0x80439381ab0352 0x1ef43d28935125a 0x196c3288b0b07ea 0x2c0c3ec852d025a) (w 0x2032100cae51546 0x194446247278a62 0x197c46a47b58ca6 0x14c442947d9924a)) (q (w 0x16e40e08a209533 0x288632b865b152e 0x1542551c2cd0c39 0x1542566c64f0c9a) (w 0x1542572c6590cba 0x1845804af9838a 0x237a57fc1a10382 0x4b4525883b160e)))) (q (q (q (w 0x12bc23381a50352 0x10fc21d83a9073e 0x14b43de87a515fe 0x17442dc883f13c6) (w 0x195c57c85b30bae 0x80451289df0cb6 0xe7c2334aff806a 0x16e2580c43f0876)) (q (w 0x195c5548a970382 0x199430b4b038cb6 0x4457b824a9617 0x13dc5218ae702c2) (w 0x119c28c81ab0136 0x17642e885d70726 0x16e42d981c10ac6 0x2b9e21f843b078a))) (q (q (w 0x13c451bc519146d 0x15ec330862515ef 0x7142af8acd15ca 0x10fc21d83c515ce) (w 0x146428e8a1e8af7 0xea4278815f02b6 0xf142bd84ab1606 0x80401a843f0876)) (q (w 0x288c27d457b95fe 0x17da312c4ab074a 0x160c1668453144e 0x20dc48788db0fee) (w 0xa14050852f1216 0x12c41e683d50066 0x664039824b0022 0x13ec0af816102b6))))) (q (q (q (q (w 0x1944545865f14fe 0x89c290857b1142 0x18942e885d90b76 0x14642d985630726) (w 0x16e40e080350a3a 0x2bfc32b865b152e 0x12b40d241998402 0x66657f819909d6)) (q (w 0x5840a6852f1611 0x22840cc84f7025a 0x80432f865714fe 0x240a0ccc57b15fe) (w 0x15ec0cc8a1f8a5e 0x13c428c83928333 0x2a9421f84ab073e 0x195c57c85b30bae))) (q (q (w 0x15ee535885f0cb6 0x2bfc10080350332 0x8042bd80348333 0xbc4fc457b95fe) (w 0x288450f4a23895e 0x57c0ad8a23087e 0x8042bd81a10346 0x420ccc19915fe)) (q (w 0xf342584201909e 0x75432489ee8af7 0x289e24e86489443 0x93c25881d513de) (w 0x195c32881630182 0x2bb443149ef88f2 0x196c5368a710a62 0xd2c53586570332)))) (q (q (q (w 0xddc515830c959b 0x148450284f495cf 0x130c07d84b0940b 0x2a1417c869495db) (w 0x9a41264a858682 0x2ba257cc697150a 0x2bfe30b8ae98b76 0xb8a581ca210499)) (q (w 0x2adc5818a8506ce 0x10fc1fb84ef09d2 0x197c255847908ea 0x10f2542c6570ca2) (w 0x30c1c9839f0af6 0xd2427a82e30a32 0x15ee32b865f142a 0xe4c348845b0bcd))) (q (q (w 0x14c44284b098c92 0x218c4be85a8961f 0x29c434885bb0a62 0x10fc1ec865b14da) (w 0x66455286570752 0xdd24beca6b006a 0x160411283758526 0x1adc39b87970ade)) (q (w 0xc8438d87210d7a 0x4140168027061e 0x25f424e84b101ce 0x10f41f784ed1612) (w 0x58c10083a9087e 0xdac0ed824d0af6 0x29c4328834b06ce 0x197c54c81e70cae))))))) (q (q (q (q (q (q (w 0x2a1432d8a6d161e 0x278c42f884f154a 0x9e01a819914d6 0x15ee27e862b0d29) (w 0x1dfc3e285431586 0x58c27a497d897a 0xe4c10085191623 0x10f41f7839f0752)) (q (w 0x278c53580350876 0x802589caa510be 0x130c57684b1020a 0x278c53583ef086a) (w 0x80258acaa510be 0x13ec21f81630752 0x2c5e55289e314d6 0x13d41a285191605))) (q (q (w 0x2c642768af89633 0x194432f8027162e 0x213c5528a850cae 0x66453589e310be) (w 0xfdc27d4027806a 0xd4542802702ca 0x217c4f18a6b0332 0x296a013caa5109e)) (q (w 0x10fc255839f146e 0xe7c51b4a5b87ee 0x256a542c43f09e2 0x16a42b7895f0b06) (w 0x1acc35b87a30f2e 0x16ec187871d0e42 0xd40ea86490d26 0x29b4538865110be)))) (q (q (q (w 0x2a6432b81990cb6 0x218a57cca6b0cbe 0x2b0c57a4b178a62 0x1acc3e287a30b5e) (w 0xc3c38d871d0d7a 0x2be42f386930c56 0x195c5388651006a 0x2a640f38199162e)) (q (w 0x196c5368b0f0cbe 0x10f422d83d9004e 0x217c1c98a6b073e 0x1c9c55289e307de) (w 0xc3c528832e8e4f 0x219c42a82cd045e 0x39c393834b0a62 0x10f458a89c50962))) (q (q (w 0x195c28c8393073e 0x79c0cc8b1714b6 0x29b4587865f1532 0x2a141f780270cb6) (w 0x278c01a8a6b10be 0x1ee43d34727954a 0x16bc57cc72d14a3 0x215458ac22f0f76)) (q (w 0x13d4096853110ce 0xd454283d90e4e 0x29c4552885f13c6 0x2a6432b865b14da) (w 0x66458b8a6b0cbe 0x2c22013c027161e 0x273457981cf03a2 0x8041f784e90726))))) (q (q (q (q (w 0x11e423a843f087a 0x66401384ad0956 0x195c32d86510cbe 0x278c42f8aa514b6) (w 0x1a42013c03514d6 0x179c393c69705fe 0x27361c9845b1612 0x1924146826d0d21)) (q (w 0x10f44e681d51442 0x12ac23a84e9139b 0x29b61f786570ca2 0x19441c9839f1399) (w 0x9b414649cd8cae 0x9ac1464a7184d2 0x1a5c579c2651533 0xcec1484b0994e2))) (q (q (w 0x304100802d0d3e 0x1a5c348849d0962 0x217c5528a5b0332 0x13d4013803514d6) (w 0x12742584b0f93c6 0x80419d802d0d2a 0xa3414789ef049e 0x10d458785e70c02)) (q (w 0x29b427a8a5b109e 0x2a944f183ef139a 0x2c240cc8a6b10be 0xa32100c035004e) (w 0x93c10289cd8426 0x10f458983a90d3e 0x197c4278b090402 0x9c5368a5b0cb6)))) (q (q (q (w 0x29ac4f1885f154a 0x812100c0350332 0xa341488213005a 0x1a4c17c864893df) (w 0x179c1278acd0686 0x12c44f782271442 0xe7c21e89c508b6 0x80428c84ed0726)) (q (w 0x6641ec83ef14da 0x196c328865f109e 0x217c5528a5b0cae 0x9c01a8a6b13c6) (w 0x10fc2558a84804f 0x278c42f8aa5004e 0x2a12013c03514d6 0x12ac0af815b1112))) (q (q (w 0x8061d484af034a 0x20ea427c52d1105 0x28340a3885f960e 0x237c3de812d004e) (w 0x217a441c52d0f4a 0x1e9446f88830292 0x293c096852d0f7a 0x9c25781a5109e)) (q (w 0x217e0308290909f 0x6043cb48838d3e 0x213a0c0c5730616 0x9c01a83a90402) (w 0x242431283928403 0x146428e852f10f6 0xd4100883f09e2 0x1922100c4ab004e)))))) (q (q (q (q (q (w 0x105434b869105fe 0x2424276838f0c4b 0x66401a883f07fe 0x213e03186570ca2) (w 0x10041c784130c49 0x19440cc8035144a 0x2bac3dd46258cae 0x151c0f3822f0ae6)) (q (w 0x226414b886f10ee 0x444488873111a 0x14bc42783a91496 0x196c32f81990a5a) (w 0x56c09683950cae 0x69410080630c4a 0xcc2100c027095e 0x2294396886f859a))) (q (q (w 0x18043d3828d0d6e 0x9bc2f385a9049e 0x1a54348834b0b76 0x43425889c5093a) (w 0x58409681990012 0xfbc01a8a2d004e 0x13bc297884f087a 0xf64031862509da)) (q (w 0xa5c533487b8402 0x56c43d88898022 0x21ee01380630c4a 0x18c40588abd00ed) (w 0x1c74335830f0616 0x81c36d87c50e0e 0x1fd402586bd0d66 0x16a422f87a10f46)))) (q (q (q (w 0xd2c2dd826f0bce 0x127440a86950d22 0x12c425984c3138a 0x23640088aa70026) (w 0x20cc476887511c2 0x9d40f38b1510ee 0x194432f819910f6 0x56c0b0812d0cb6)) (q (w 0xd45168027029a 0x14bc427843d07de 0x18c31284ed09de 0x22d2025c20107b2) (w 0x93c30081e7051a 0x2c1413785e70616 0x127441086950d22 0xb3425884c3138a))) (q (q (w 0x257c03bc8e7154e 0x19440cc804b1122 0x28b40138161025a 0x213c21e83ef006a) (w 0x189427684ef0a5e 0x21ea025c20100c6 0x12c4a888e5162a 0x4b41ec865b0332)) (q (w 0x9c031862502c2 0x1e9c11785ac8097 0x1cb414686b71166 0x179c198824f0c02) (w 0x1a441a585bb04de 0x12c44e2849d0d2a 0x22344728aa7059a 0x4b432d81990a8e))))) (q (q (q (q (w 0xd4516802702c2 0x14bc427843d07de 0x18c31284ed09de 0x12e025820107b2) (w 0x22444af807712a1 0x196c32881990096 0x28b40138161025a 0x213c21e83ef006a)) (q (w 0x189427684ef0a5e 0xcca025c20100c6 0x22e411785ad15f2 0x179c1278601051a) (w 0x1a441a585bb04de 0x12c44e2849d0d2a 0x257444c88eb154e 0x58409686570332))) (q (q (w 0xfbc01a8a2d004e 0x13bc297884f087a 0xf64031862509da 0x1cb454040778402) (w 0x1e9c14686b71146 0x179c2d4824f0c02 0x1a441a585bb04de 0x12c44e2849d0d2a)) (q (w 0x233445f8aa70a8e 0x1dc02588cf10e6 0x14bc42783ef087a 0x58427684ef145a) (w 0xd409680630c4a 0x196c32f80270332 0x1ef2025c3d90402 0x21cc53f8aa90a5a)))) (q (q (q (w 0x2ba203bc65f004e 0x150c56185a909fa 0x1acc3bf87c50f46 0xc3c38d871d0d7a) (w 0x151c25e81e70882 0x24b440d88ad087a 0x20fc49787a5126a 0x196c3288199006a)) (q (w 0x2af22a1c52d0402 0xbbc067820f0032 0x2b0c33685af0ae6 0x1e8c3cb81170232) (w 0x1acc35b86d30f8a 0x1c6c38e87210d7a 0x151c25e81e7061e 0x241c48588171152))) (q (q (w 0x2284486887911e2 0x2aa450289cb1516 0x66401a852f0a86 0x39c1ec86570ca2) (w 0x27bc03b8101095a 0x434084801100ca 0x196c013804b034a 0x1f543d140cf8cbe)) (q (w 0xc3c2d7871d041f 0x299c43b81e7045e 0x226414b83490a8e 0x7040e18891111a) (w 0x43403b80cf001a 0x12c0d280e70212 0x196c013819907b2 0x12b427d404b8cae))))))))) (q (q (q (q (q (q (q (q (w 0x14bc5344077834a 0x162411581c6819f 0x19b43dd86eb0c62 0x1f1439486a11586) (w 0xe6c35e86b30ea2 0xc2c0c0871b0e3a 0xec41ea803303ba 0x12cc2618393102e)) (q (w 0x13c4258849b0a3a 0x241c47888790026 0x14bc48585471212 0x606166843f0cb6) (w 0x1ad439583510661 0x604234861d0f7e 0x236c41b8547059a 0xd4297890d1216))) (q (q (w 0x197c53f865b0332 0x195c45086511516 0x4340a68161025a 0x1dc0af815b019e) (w 0x12c21f883f004e 0x1c74185404b8402 0x33e19b87290d66 0x60628c847709e1)) (q (w 0x106c278861f0d21 0x6060c083930a3a 0x22ac0f3822f019d 0xeac1668883123a) (w 0x5844fc88dd0062 0x290c27b812d02be 0x248c0cc891f004e 0x10fc1e2891b0302)))) (q (q (q (w 0xd44ef8a1f0876 0x2be42d540cf8096 0x151c455822f0666 0x24741a585bb1106) (w 0x197434a86910062 0x231424b89f911ba 0x11f4096815f02c2 0x13c452184f7019e)) (q (w 0x246c0c08923146e 0x9c0cc8035123e 0x10fc21d83c513be 0xcca067c04b143e) (w 0x1adc396818186a2 0x125c23e42018f4e 0x80610085ac85df 0x179a1eac45b0879))) (q (q (w 0x1a4c14784778c02 0x150e0ea82f9049a 0x183456e8af112f9 0x2064220854305c6) (w 0x288c07e802d087a 0xd1415f80c30022 0xfbc0cc80350686 0x2314073891b07ee)) (q (w 0x21fc0b081a50536 0x287c4ef8027019e 0x117451b45438096 0x3f421e84f50366) (w 0xb8c0088a230c4e 0x68448d83f70186 0x21fc0b081a50536 0x287c4ef8027019e))))) (q (q (q (q (w 0x150c1b683670096 0x3e40084625806a 0xac4147462781fa 0x2adc31381b30222) (w 0xd9c1b68a3b0c4a 0xa6c462854306d6 0xd40b081a1034a 0x33c1fb80270332)) (q (w 0x12c43f89df143e 0xb3434f86fc8223 0x150e187830d03ba 0x13d434a861f05dd) (w 0xd4441c85211486 0x1af439b83770696 0x66401a85430e36 0x2314073811111ba))) (q (q (w 0x287c1fb887f0536 0x9c02580cf13be 0x2b742a385ae8c3f 0x22ac4be822f15b2) (w 0xb421e869f0882 0xf6401a80111446 0x44446e8199123e 0xfdc43f86271032)) (q (w 0x9c06789df143e 0x1e8c38d86bd0096 0x2b72312c71d0d66 0x2b0c350cad90a8e) (w 0x16bc2dd86930c56 0x1c6c35e87c50b5a 0x1ade38e86b30f46 0x2b6421e844112f9)))) (q (q (q (w 0x22ac4f785670742 0x28dc35b8227045e 0xf6401a86251486 0x237448d8199123e) (w 0x189c40c829b0222 0x277c50f83f710fe 0x1af40258027019e 0x1ca419943a18e36)) (q (w 0x1c741d086b30696 0x1a7c455822f0a86 0x4b40ad8011005a 0x39c14d88c50c3e) (w 0x287c06783f7004e 0x21fc0cc891f13be 0xa6e025811111ba 0xd2c1d0c5bb0d2d))) (q (q (w 0x1e8c39483330b5a 0x76c23b87268a87 0xa3401881f5087a 0x8bc45588831612) (w 0x21fc48d891f044e 0x1acc39c8ac48c3f 0x56c008861f0a86 0x287c1f783f710fe)) (q (w 0x69409689df09da 0x44446e80270536 0xf640cc804b123e 0x8022a1c035019e) (w 0x187c2a186970b76 0x53427680111072 0xa6c0d2812d02b6 0x247c43f811111ba)))))) (q (q (q (q (q (w 0x33c1ec83ef07ee 0xd402589df143e 0xcba013c0270332 0x1c7c18540358d76) (w 0x2c34382404b8d6a 0x18244ad40cf84fe 0x66625086968223 0x1d14100c7cd0ecd)) (q (w 0x1d143e687568537 0x24521f4c38907d2 0xfd427d45438c5a 0xd240e08ab68c3f) (w 0x22dc14e88028c4b 0x1a1a313c275053e 0x16f42fd46b38b7a 0x1ade3e487948d6b))) (q (q (w 0x10da35ec3a7087d 0x56c0d246db873e 0x1c160ea82bc8dfb 0x180c303821f0b3d) (w 0x1c6e57f85a88e0f 0x1d1238fca510b59 0x1c861c480031572 0x1ca616082cb1575)) (q (w 0xe4a0e4c1c90021 0xb741a4472b879e 0x1cb61a5869685bb 0x24723a2c49d0d21) (w 0x157c2a7475783ce 0x1d9e50b853c8a9f 0x10da3cac4530a81 0x1ec3f947a187ea)))) (q (q (q (w 0x1e9634a88bc8f47 0x13d2355c6ab038d 0x1b8a3d3c4fb0826 0x18b44db47bb8faa) (w 0x1efe4d7853c8f7b 0x13843e4ca530fbd 0x14b4281883f8d3a 0x195c32d8550909f)) (q (w 0xf6c1f187208aa3 0x8461b0821087b7 0x13d4278806307fd 0xc34517819687c7) (w 0x21de1b0837690e7 0x21ee17c86230c91 0xcb62d7832d0c39 0x182243fc5bd0b51))) (q (q (w 0x1eec3b948838b26 0x1dce0a084e51302 0xa4c3ddc5810c11 0x1392450c37b0cda) (w 0xd024bec3e1026a 0x15024e2c2f905fe 0x4cc0c9499d933a 0x277e28184e49397)) (q (w 0x10ea4e6c9cd0521 0x1f7c34e49e380c6 0x138c503853c8fbf 0x26864d08776940b) (w 0x68a50bc5d70b65 0x113c2fb4a1f8356 0x27641864a218b0a 0x1f8e3f1869c93b3))))) (q (q (q (q (w 0xd12511c9a30325 0x28bc1864a258696 0x1f44d24a438326 0x26764ce8192949f) (w 0x150252dc4470bed 0x268c4c04a6b888a 0x268e28a87be9303 0x141445e836d105d)) (q (w 0x140c3d28a6d8a06 0x1f4c3ea87de8f4b 0x140c3df47d38d02 0x1e9627e87a494ff) (w 0x1e5a3a7c74f0711 0x160c2b6869d1466 0x1aec3f34797916e 0x1c92519c69d066e))) (q (q (w 0x26bc29d47258e86 0x2a9632b88aa9517 0x15b24e3c9c70d39 0x1d241c44aa78b06) (w 0x2aa60a083368e93 0xe2255bc14109c9 0x14d434e474d8e9a 0x173612e85cc9573)) (q (w 0x15b42b9820b0b21 0xa6e14d83888417 0x13ea3bbc7870eed 0x1e5c4594acd82ca) (w 0x16cc03283fc8f2f 0x26441bb4ae98b6a 0x2bae34888bc9323 0x140c55c89ad0a7d)))) (q (q (q (w 0x2ae64d7853e935b 0x1f2634e87c909c5 0x122578c07d0329 0x7142a74049842e) (w 0x153e2b28648842f 0x154a324c5650c95 0x70c1714553838a 0x92e0e0824a85c7)) (q (w 0x932127c1c1049d 0x6fc102424d8382 0xb960e182e4840b 0x191a325c56113d1) (w 0x70c17046478aca 0x179e2b185e685c3 0x17922f5c5630bd5 0x15842cf45e58ac6))) (q (q (w 0x27a62b28a268b3f 0x21ea513c1c515c9 0x7142a8487b8aca 0x8de0dc82368aa3) (w 0x18e22c7c5590b1d 0xdf41ce46398aba 0xfb61bf83ec873b 0x8e21f5c37f07d5)) (q (w 0x15642c842398372 0xb4e0dd82d28b23 0x7b2168c1bb05a1 0x156c2e741ed836e) (w 0x172e2ad85ca8b9f 0x11ca238c38108e1 0x6e411a44738702 0x7c60db81f0846b))))))) (q (q (q (q (q (q (w 0xe6a0f7c1b703dd 0x6f42a5439b86fa 0x15260de85488a97 0x27b22a6c1bd0a99) (w 0x158c23b49ed8a62 0x277e29689de88ef 0x278214bc29713dd 0x6e455e49e18a62)) (q (w 0xf6e1bf83da93df 0x267253fc52d14fd 0x14b4502499d8a62 0x2af60e08b02940b) (w 0xa4d6c5311359 0x1abc00146ad8d5a 0x1a8e35180028d5f 0xa353c6a70005))) (q (q (w 0x1bac0e340038d52 0x1bae37681c68d53 0x71a376c6ef038d 0x1bcc0e346ef8de2) (w 0xbc638c82f0838f 0xe22378c7470711 0x1f9c34e43898e96 0x1b763ea86dc8d3b)) (q (w 0x1b1a178c7d505e1 0x1e1c36a46c78f72 0x1b7e3c386de8dab 0x1e2a36bc7430dad) (w 0x1f343a846f38f9a 0x1b363e686cc8e33 0x1bfa37bc7cd0ded 0x1f3c3ac46ff8f9a)))) (q (q (q (w 0x1a8e3e786a28e87 0x1bc2375c7cf0dd5 0x1f0c35346f18f9e 0x1bb63e186ec8d4f) (w 0x1c023a3c7c30e91 0x1ec43b247018f62 0xe3d880028e93 0xe22377c7b10ddd)) (q (w 0x1df436843898f62 0x1d2e3be876a8da3 0x1d32356c77d0d59 0x1cd435f474d8efa) (w 0x1bee39a86fa8d7f 0x1aba38bc7350e2d 0x6fc00846af8e6a 0x7360e68010837f))) (q (q (w 0x420e2c1c50021 0x70400841b5836a 0x70e0e180108383 0x420e5c1cb0021) (w 0x22340084735910e 0x1d6644c80108ea3 0x423b2c8950021 0x2274008476b905a)) (q (w 0x4644880108efb 0x76a004c00903b5 0x3c0ed400d801a 0x76e1c1854a801f) (w 0x15322a4c3830a91 0x155c0ed454b8706 0x15262ab854883b7 0x154a2a5c5570a95))))) (q (q (q (q (w 0x864325454d8abe 0x192e24b887a8aa7 0x1dca23bc41b08ed 0x282c19847738a6a) (w 0x73c2cf86088f0f 0x70a3c5c5e904da 0xdda3d8c00d0012 0x16244da47b986a2)) (q (w 0x18412647c38b0e 0x2c06486248f9b 0x1f564d387368f9f 0x10ea3f3c6ad0e29) (w 0x1e1c371482d87de 0x21ee2ee87068f0f 0x180c304826d0bd1 0x21fc52887e2910f))) (q (q (w 0x179a446c8b5116e 0x1ac2448c69504de 0x271c2fb489586be 0x22763ea837a9133) (w 0x1ac24e3c0c508f5 0x245334ae5841a 0x5a257cc00d001e 0x11bc1ed4aff800e)) (q (w 0x2c0e3ea837687b7 0x138430b85a30d01 0xebc21e45a39472 0x10ec582c401000a) (w 0x2c3e24b8694961b 0x2142521c2cd1485 0xd2c3ed4b138326 0x2c5e13485ea962b)))) (q (q (q (w 0x2c0a58cc5b30b72 0x17445744b1b8696 0x172c3a687ac963b 0x196c4594b1f84be) (w 0x1bac3cd858e9643 0x2c8e277843a8f37 0x2c96576810514cd 0x2c9e2e485c71369)) (q (w 0x2ca60af815b14cd 0x1904448c8910d21 0x2cb609684f49657 0x2c62597c6410d21) (w 0xcec1254b1987ea 0x2cce1a987da9663 0x2cd609a850b09c5 0x2bae315862d15d5))) (q (q (w 0x153a59bc2ff0d2d 0xafc1a14b3985fe 0x2ec0714b3b825a 0x20fa59ec18d0312) (w 0x2ce434b4b3f87c2 0x104c2d94b398d22 0x16a412b85ce9683 0x2be25a2c5af1687)) (q (w 0xa6c2394af99162 0x13f45368696968f 0x2d2655288b894db 0x25bc1cec01f0739) (w 0xcca4b7c447085e 0x71c452834b04a6 0x18ac31887a50d2a 0x2d2e27e886d115e)))))) (q (q (q (q (q (w 0x15245a584db0c2d 0x1e344b783e109be 0x162c378874d0ea6 0x17dc2fd85830b1a) (w 0x13fc28088a7115e 0x2a1c34e86bb088e 0x1ecc3f287610fc2 0x2bac4db496f934e)) (q (w 0x22ec4b785bb15d7 0x2bac45d4b4b89fa 0x111c5454aeb89fa 0x2d1430789b69517) (w 0x2cfc23587470f56 0x2d363ef820f07c2 0x22d41f085470b51 0x22cc5a7c5bb0ba2))) (q (q (w 0x22dc455865b15d6 0x22a43ef820f1696 0x180c2c0866c95d7 0x110c5a688b50ba2) (w 0x1e1429d8441088a 0x22bc3f087e5131e 0x2a2c45b88bd114e 0x22a45a48aeb1176)) (q (w 0x1a5a575c8bd115a 0xe725a5c4fd158a 0x16a4217842d0a8e 0x22dc2e888b507c2) (w 0x1d845a585bb12de 0x1f7c3f28741041e 0x1bc43a988bb0d3a 0x229c45785010a72)))) (q (q (q (w 0x25be45d84b50972 0x2d3629185250725 0x14fc2208acf0c0d 0x2d4e223853e96a3) (w 0x2d4c45b8b4f16a1 0x83c3c2865b1166 0x1a743ef87e50e82 0x22b4454896f1152)) (q (w 0x25be45e8b491156 0x2baa5aac6571171 0x1ac43d7496f92de 0x2d5e55188a495d7) (w 0x2be23a2c49b0e89 0x139a57cc2b9056e 0x1d4c1ce432d865a 0x14e4378842f085a))) (q (q (w 0x16343344b598972 0x19a42c1854896b7 0x2d6c0e382e90c32 0x17242e3874d0f1a) (w 0x12e425a86810d0a 0x2a2c543898f1472 0x2a2e31687e10fbe 0x2a2c5adc5bd0d01)) (q (w 0x1f7c51c85030c5a 0x1364212896e9517 0x229c43688bb1516 0x1e145a9496f915e) (w 0x8240e34a8b8fca 0x2d462e88b5096bb 0x1a04342825f0b95 0x2d4445e862d04bf))))) (q (q (q (q (w 0x14fc22187470f56 0x1d0445b88a7115e 0x12e43ef8a390d3a 0x2d4645a88bb096a) (w 0x2d125afc7ab0b95 0x83c32d88b30a8e 0x196c3834b618fbe 0x16ec55f860296c7)) (q (w 0x22dc5b0862d0d02 0x1f7c51c87e1131e 0x1d1c3d588bb07c2 0x2d4429f84410886) (w 0x22bc45584b9096a 0x1f943c2896f114e 0x2d6255fc7bf1176 0x17445a788b507c2))) (q (q (w 0x13fc28088a7115e 0x22f25a7c503117a 0x83c5a785031696 0x1a743ef87610e82) (w 0x22dc55f88bb0fca 0x11044504abf92de 0x2d2e3f287850a82 0x1f843a0898f1176)) (q (w 0x2afc4b788b70d3a 0xf14301496f9692 0xf3c30243c98792 0xe742164abf8c0e) (w 0x2be4232439d885e 0xe341c786030c0a 0xbfc33385811672 0x22ec34b86910c56)))) (q (q (q (w 0x2be620a83fe88cb 0x1de63a387790a2d 0x186430b80b908e1 0x174c1f985b29693) (w 0x2d4632d88aa969f 0x10c4216805507d9 0x22e43de88ba87db 0xca5acc8ab0cae)) (q (w 0x2ca408683a50076 0x15cc0ca81dd10a2 0x112421384290fe2 0xf6427b812d0a82) (w 0x196c45985470b52 0x22d41f184750726 0x11942dd85d10bba 0x22ac27e84251162))) (q (q (w 0x263c35b869d0dd2 0x1e143ef820f0fc2 0x22b45ac88bd0fca 0x150201dc60d12de) (w 0x1e1401d88b7088e 0xee4558b550fca 0x151c1f685690cd1 0x1d1c3ad85391642)) (q (w 0x12e425a88a7115e 0x1d845a4862d0a22 0x1f843f28a87131e 0x14443168a3d0402) (w 0x12d425c88a7115e 0x39c0808b1287db 0x15a659088aa88cb 0x17dc2fe840f0b99)))))))) (q (q (q (q (q (q (w 0x2cc427a45cd8b06 0x16d424b826507f6 0x87459c86970b66 0x16842e688b70ba2) (w 0x13f445d88a7115e 0x1d6e2b38a97117a 0x18ac589cac50d29 0x28f41008b491653)) (q (w 0x2cc62a388a7115e 0x2d5620784070b51 0x2a1c34e87411661 0x151c5aa88b50fc2) (w 0x1edc2b4875b116a 0x22f43ef87e3041e 0x22ac27e860d07da 0x12d425c896f115a))) (q (q (w 0x22e445d803b0a72 0x1e7a01dc8ab0cae 0xec3df43ed8d62 0xddc4fd853c8ad3) (w 0x1d343d6825e8eb7 0x97c221853e84bf 0x12e445388af0b42 0x2cc631685ed096a)) (q (w 0x170414dc29b1691 0x1a0459888b50a8e 0x1f945438a390f0a 0x196c45987e10fbe) (w 0x229c45788b90c5a 0xec32b84b50972 0x22ec2b4896f1156 0xcec132824a9663)))) (q (q (q (w 0x12c25acc4f50d2e 0x2d6451b83c9164a 0x13a459c4b259162 0xfcc1fd8b2508ea) (w 0x196c54b85b30b6a 0x17142d444e98ba2 0x8d2592c6a907ba 0x16a42d785c500a6)) (q (w 0xe2422183dd085e 0x2d2416687690e02 0x1c0645388af0c32 0x2b82592cb251479) (w 0x276453382cf009a 0x229c07380fb020a 0x13ac59c4b5990da 0x2af42d483490b76))) (q (q (w 0x2b84452804d07ca 0x187415f82cf059a 0x2d64258846908ea 0xe541cc81e3164a) (w 0x1994318856d0ade 0x151c32f88a30e02 0x83c3b0865b1166 0x1f7c3f286b7150e)) (q (w 0x22e427488b50fc2 0x21b445388af1162 0x22ac25a84b90966 0x22ec2b484bd1022) (w 0x2cc445e896f115a 0x2a2a2b4c8ab0cae 0xee2b488b70076 0x9322b4c62d16b5))))) (q (q (q (q (w 0xd0a380c34906d6 0xd0a311c6950c46 0xd443b3496f82ae 0x2af617a82e29517) (w 0x2cc61a48b25868a 0x27ca500ca010325 0xd121e9c3cd07a6 0x2d6e1248b5982a6)) (q (w 0x2d8608280fb14cd 0x2d9627b80c908f9 0x1f3e23e80cb0f9d 0x26da5b3c3ff09ed) (w 0x1cb41bc4b699652 0x147c28d83928e5b 0x16e420f8b168a37 0x19444554b178b66))) (q (q (w 0x16a201dc03b16d7 0x12942794b6d8cf2 0x11a41ec871a894b 0x16ca279c4f509ee) (w 0x16641c9471b8ba6 0x1314260839296df 0x176c030824a898b 0xe4a2edc5b30b72)) (q (w 0x25d2265c4cd0996 0x13c25b8c49b0832 0x29e434b4b6596ca 0xd4c1bb4a798bb2) (w 0x109c5b68b4896e7 0xfcc50b4b6d8416 0x190c1b38694942f 0xd1406382e296eb)))) (q (q (q (w 0x2a1c30b4b778682 0xbfc3244b798fc2 0x19261b8869685ff 0x11bc35745d98bb2) (w 0x1d3c452832d0466 0x22bc28084ff14da 0x16ec2d7886d114e 0x11ac1ed432d8b52)) (q (w 0x1d9e1a9876687b7 0x13f428285d9105d 0x22961a786a88bb3 0x67a5bdc4410c11) (w 0x3bc0c94b7d825a 0x107c20a84f096ff 0x2e0e20c83929703 0x6825c2c5df0d25))) (q (q (w 0xe3c5b24b878352 0xfa25c4cb19162e 0x124c4e043e980b6 0x2d961f78b649717) (w 0x26d25c6c2690495 0x1bac3874b8f8412 0x17d41bd42ab8556 0x128424b89c08e1f)) (q (w 0x2cae59583929723 0xe4a5b2c38f16c9 0x2ae2597ca37165e 0xfd45c44b938882) (w 0x2e5628d84f69713 0x2e5e31982c30c31 0x1a625c5c49b1715 0xfc438d4b998c96)))))) (q (q (q (q (q (w 0x270459184f68e37 0x265c29e4b9b87ea 0x1d4c22586f0932f 0x2e7e2c1866c973b) (w 0xe6a5d0c6f10ea5 0x1ac25cec53f173a 0xdec5d1c2a3054e 0x22bc29f844b0e9e)) (q (w 0x19a4318886d114e 0x269c39b877f0f8a 0x22dc2c184b50972 0x14fa5d2c65b1166) (w 0x1f44340825f081a 0x17b445388af0efe 0x22f42d0862d134e 0x10d45b1425f9176))) (q (q (w 0x11a441f4ba7873e 0xfe45b08ba70962 0x13a42d988ad07b2 0x12e4259825f0ba2) (w 0x2e9425e8811096a 0x22e45b588bb0f7e 0xec45488b10aa2 0x15bc0128b9c84bf)) (q (w 0x22bc45b87970b06 0x1dfc2a3803b114e 0x12e43f086b7134e 0x196c45987bf096a) (w 0x16240f1856e89d3 0x16043c9853e907f 0x1f143bf87370cd2 0x10fa274c9a709d2)))) (q (q (q (w 0x1bac2e285a907b2 0x941cd87530de2 0x19942b6856f072a 0x12d441f84e90c62) (w 0x1adc10787bf0972 0x22d42a387e10fbe 0x196c45188b304be 0x21b445388af0cbe)) (q (w 0x2dac45d803b1152 0x10ea12fc8ab1172 0xfe421d44e987b2 0x117421e83a314ce) (w 0x1e4e1f889868b8b 0x171645885c50726 0x21b62b780250735 0xcd2533c4150c05))) (q (q (w 0x116c36d433588ae 0x1aa405a8ae08db7 0xf4c3a2839296c3 0xe3c26743d38ba2) (w 0x10543c547458716 0x299e53388868f17 0x97a3c5c78b0e0d 0x26a4336425f954a)) (q (w 0x2dae38982d09353 0x1edc2d58a2107d1 0x1f7c3f1888d041e 0xec45388af0a8e) (w 0xfa645a88b70b7a 0xfbc2b68581110d 0x221e21e843b072a 0x2c621f4c3e91641))))) (q (q (q (q (w 0x55c32d8a970bb6 0x13f41f483f509ee 0x145441785110a1a 0x97c45e8503115a) (w 0x22ac45c803b1152 0xe4c23a88aa87d3 0x2e6c4e0845708b6 0x140c45684fd1162)) (q (w 0x176e01d88a904be 0x1adc2a08441110d 0x151c4d387e10efe 0x140c456865b1166) (w 0x22ac45a88bd04be 0xa6a417c03b1152 0x194445d862d0972 0x22cc2a387df1592))) (q (q (w 0x22bc455882f0cb6 0x140c288850d114e 0x176c45a88bd04be 0xa6e45e88b907d2) (w 0x29521f4c2330b5d 0x195c14d45db88b6 0x2e7c45d429b9156 0x269c3e288b30ca2)) (q (w 0x92a417c8ab116e 0x29b42d985b507f2 0x16a22ecc5d10bb2 0x160430185bb09d2) (w 0x110421e83950ada 0x1dfc10786b70a82 0x151c4d387df0fc2 0x2a5c41785d9116a)))) (q (q (q (w 0x22b445c8b511166 0xec454825f0536 0x14e425c85cc905f 0x223632888ba910f) (w 0x22dc4d387b3110e 0x196c4598a970bb2 0x19dc45388af0b42 0x22a412f88ad09fe)) (q (w 0x1e5c44645d98076 0x22323cbc8b30a8e 0xe6c012856f0b06 0x1e5c1da8a3d0e32) (w 0x140445388af116e 0xec455825f09fe 0x22cc3f086b70a8e 0x65c03c832c8f2f))) (q (w 0x404232885109be 0x2d5c451432d81ce 0x197c23484970f4a 0x12f4408832d0962) (w 0xe4c32888bb0972 0x117c22b845b0fe2 0x12cc45688b1087a 0x196c8b50a8e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(19,95),(26,1950091627960090666),(29,95663820496942),(36,109962371203209),(37,231450889044006),(59,986406529451417754),(73,13651153631026661179442),(103,26391433527310),(135,118209782210714),(136,8634121175970641477738),(183,1035945575932575878),(192,1414162721406165018),(204,1139545411738575036),(218,80273610948643),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209362531),(246,10846928735012546469894),(247,10847144907794660253702),(248,10847144912192706764806),(256,3187027),(257,1035923583082487942),(258,1035927981128999046),(261,7302553858654636807934968194465862),(263,3416427),(264,27649875997),(267,15705358563),(270,1139544862318485724),(282,10994520702001000833034),(283,10994736874783114616842),(284,10994736881380184383498),(293,837765199746654346),(294,1053937981860438154),(295,1053944578930204810),(303,95663820603438),(331,1035927981598785687),(333,138550142812206),(341,2271877479334687806636249575604240),(360,11289668611578937106450),(361,11289920815357093109778),(366,1094477526070542490),(368,1089973376620331187),(369,1089971177462849682),(370,1089973376620322962),(375,1103514963975757970),(376,15385107008019447037972),(383,1135041812513849533),(400,136351858475160),(401,21475221521),(406,1247046468894925627438339974829193748191562638382101275190597354463278),(410,1085492868750647503),(442,21476286524),(452,14794739153262386675778),(461,1468216364308684806),(462,827042477460491789297842208840),(464,139102986403949),(484,132506990485703),(489,9335137998015148269772),(490,132505044328646),(493,2332724719933924086383570313297926),(497,8634067138824709456076),(500,13355924648406880313355),(501,12175328513094859710474),(502,13318999609771288756258),(568,1522266157712302098),(569,1522279351851835410),(571,1067481768574460076),(594,66499000730108219589451930),(609,1026940026482163865),(610,1121521666105204940),(613,1121521666105114777),(628,13960339531),(633,7505387898412236316570225952514146),(653,1026942225773822109),(661,118208171557011),(673,9298086821201158496334),(676,194620672491619),(677,194621209395299),(678,16242262243),(679,1117027414004367540),(680,15302680791),(681,136355079839911),(692,114852565094406983399596124),(701,139100838338653),(711,13282160193960348811304),(712,13282196226605859799080),(719,1117020816129196200),(721,567652471836953652352421959925243681923154),(738,71032214254187507040264238),(741,13429734148749316948012),(742,4103505916690493054526937070523963172245274690),(743,13429788193594314162220),(748,5132048863735322392456890835214382),(749,132505581248713),(754,1135039063399416012),(755,1080994218401956012),(756,1135037413930401964),(757,1135039063399170220),(783,1058466323049865370),(785,76473524199153047258488986),(786,8633918497494601515146),(787,131951059410991),(796,13724936101522781667380),(803,1135043461982863540),(804,1139540462862180509),(805,136355885244595),(846,3539038),(847,1053944579131490442),(848,8053940323),(849,14499438098204019736582),(850,1445688469694529562),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,14020088508102268911676),(858,13577366650333239574576),(859,3449191),(860,3514655),(861,3547451),(862,127008023109834),(863,3350793),(867,3481873),(870,3186967),(872,3318039),(874,3514649),(875,3547417),(877,1085485721589465289),(878,3416349),(879,3514653),(880,3383583),(883,7896048724099583852678),(884,3547423),(885,14499591230488700059682),(886,14647165183078376472610),(887,14794739135668052885538),(888,14499591248083033849922),(889,3187043),(890,990912328437547147),(891,3186983),(893,3350823),(894,120407194779795),(895,3186987),(896,626468389012561405766419038346),(898,1080963428250878096),(899,74962293209726508034818248),(900,2482270),(901,2744623),(902,3547439),(903,175929444606033),(904,3186995),(907,3350835),(908,3187015),(909,1085496717980852429),(911,1914089222441615402),(912,2028448957264014187361744988487686),(914,3547447),(915,139104060407989),(916,16616688732438838669006218255830958086),(917,1049464071731683532),(918,1441290984818966576),(920,129207784136843),(922,80273610948709),(928,3547457),(929,3219787),(930,136354006221005),(931,14647165200672710262850),(932,3285329),(933,3318099),(934,14942313105852063088706),(935,15052993570294320398402),(936,1035908187906162790),(939,1035945565730758695),(940,1089951383434608754),(941,51683221241916),(942,3383631),(943,3481935),(944,3514703),(946,1080944184179867760),(947,4612109407375801671728),(949,702641815480746012),(952,3383643),(953,3394610777814538117142),(955,3514715),(956,2515266406971510306941989988876316),(958,1116972981198831736),(962,3514721),(963,1292566082363998234),(965,5111781311226121239412233716981960),(968,129207314800838),(969,129206509478033),(970,1585329197550338065),(971,4868347809886988562983959485161518),(973,2271889873848535090615370251567138),(976,1058466322915647686),(977,6715263390866586460175),(979,120410617782426),(984,8412526043962317013138),(986,2039862),(987,3481969),(988,21475319837),(989,132505111232617),(990,563016481593081944),(991,6308986968),(993,20106703344301110340738612848971055138),(995,14020088512500852293692),(996,423388948615282714),(998,1053937981860438171),(999,73148646126798443791212718),(1001,563013732344250460),(1002,2629726),(1003,13825409102),(1004,16643981366),(1005,6308724784),(1006,3383667),(1007,3407966),(1008,3440734),(1009,3473502),(1010,3506270),(1011,11326598117525976858630),(1046,120410483581133),(1047,8929206012058010320942),(1055,13208413748962376736809),(1063,68725584314442),(1071,96218408771723),(1078,886463599420017561080022237255),(1079,11585073225236054728730),(1081,3468235611326772330510),(1083,21475860509),(1085,626472622171585122908373622984),(1087,13356005721448725102666),(1089,1121528813870252208),(1092,80273610948654),(1096,9335151511563212128460),(1098,123617277192007761833295906),(1100,508966138500857936),(1102,770096),(1104,13873392827815452155992),(1106,117269494126185788209430562),(1207,986391685037965469),(1208,196819561537603),(1209,196819561537571),(1210,1026940026280878284),(1211,13893189833),(1212,1612398074985767010),(1213,2629919),(1214,856686849419560108616812060701),(1215,1117024659184681049),(1216,423388396711567382),(1217,1288079525166702614),(1218,86447346669393529881427990),(1219,113813212446865),(1220,3547184),(1221,423364755332448270),(1222,102816283074587),(1223,3449209),(1224,3088444),(1225,66528238960688),(1226,1040432131049119914),(1227,207264250822744),(1228,544999332895195216),(1229,193519952723999),(1230,396360749754302486),(1231,1589822347588845582),(1232,2842718),(1233,68725785690141),(1234,51679127060494),(1235,3383390),(1236,66527433572440),(1237,231455318769752),(1238,68725584298015),(1239,2891870),(1240,6308954192),(1241,3383611),(1242,2028448957264014187371642338213922),(1243,66528238878808),(1244,3481959),(1245,1914086473058533414),(1246,226507516444776),(1247,270242369075757070),(1248,1058466873409683663),(1249,66528238960734),(1250,134702725243050),(1251,981902380739747991),(1252,1026937277300465809),(1253,10551960980964509982742),(1254,11745444009),(1255,129205167055014),(1256,11142297321521979711530),(1257,120410416455878),(1258,21475762223),(1259,1080983767806247005),(1260,51680737902614),(1261,1080949679992578107),(1262,87971601784967),(1263,1558314196654440474),(1264,1288079525166702606),(1265,114363102093451),(1266,3375152),(1267,981898531575742554),(1268,1117027414004408500),(1269,175930249535536),(1270,1288059732078305294),(1271,2170465435547780508135207559380998),(1272,32989308600346),(1273,1139543212648366288),(1274,7490080713748104462364),(1275,1139543212648317130),(1276,117657543196806),(1277,2892097),(1278,423388947876905008),(1279,3449143),(1280,3468402261005659488278),(1281,68727262117948),(1282,414381199403401242),(1283,2892123),(1284,2842939),(1285,3416379),(1286,981864992377716826),(1287,1134987379708313724),(1288,6862904954082770862138),(1289,1040449725382910154),(1290,1139531116141191322),(1291,1139539913509396685),(1292,3481903),(1293,118211393175703),(1294,117661569892447),(1295,87421443293329),(1296,1657386792527913033),(1297,51679127093270),(1298,102815746965565),(1299,15302680759),(1300,3383607),(1301,2629943),(1302,16980418780),(1303,2547999),(1304,819735405792378934),(1305,423370803921633306),(1306,423364756406321166),(1307,1139536064883155144),(1308,3416445),(1309,117659825176744),(1310,14315123807345938333762),(1311,16980418748),(1312,1135006073687965820),(1313,34760085567549062833717270),(1314,720663361889706131),(1315,842261101920067731),(1316,120409073901718),(1317,842260551895662682),(1318,102815008735371),(1319,423381797762678801),(1320,3481963),(1321,3416411),(1323,1121524414682103910),(1324,119861130018911),(1325,1657386792527921231),(1326,138548934582331),(1327,68725785362461),(1328,1035930179346415677),(1329,1089973374874959933),(1330,13208413754460270542886),(1331,9298244509318241714379),(1332,927821796849270862),(1333,1585318751787147337),(1335,8633787858466026315806),(1336,15906234541),(1337,102816149790859),(1338,74962293209726508034556072),(1339,132505715417264),(1340,1139539913106604205),(1341,131955691233424),(1342,13208332681418425950255),(1343,8389353560),(1344,11585037196439035699226),(1345,972895730300797011),(1346,76472970792329436844384458),(1347,3449203),(1348,1053962173465280650),(1349,3468402265405585227805),(1350,76171219020309195453202601),(1351,968361341596418201),(1352,136351858475181),(1353,8634062630277010899082),(1354,118211661652170),(1355,16242229475),(1356,103915594293418),(1357,8389558301),(1358,1711436585663037499),(1359,1855549574514270296),(1360,1058466323385409671),(1361,13651108582383788974135),(1362,16308879406),(1363,13208413754460270772294),(1364,11584965138294637936671),(1365,16107061360),(1366,14429339750),(1367,933990),(1368,102816753819802),(1369,32989308665882),(1370,517946946456313882),(1371,104575551798932479471476767),(1372,6308986960),(1373,2028404384168011861222355525255174),(1374,1089975025887764626),(1375,132506990485680),(1376,1693419988063027285),(1377,206716307144729),(1378,2621629),(1379,9298275992726473170974),(1380,3416435),(1381,1139543212648317098),(1382,986403780672577675),(1383,2621617),(1384,27649237009),(1385,16644890744),(1386,16643981414),(1387,2039910),(1388,983142),(1389,2039922),(1390,983154),(1391,933942),(1392,14351864145614343323654),(1393,3375293),(1394,123616539322239865447612450),(1395,32989040230422),(1396,8707921672962785788108),(1397,13466573562360965169186),(1398,68916704763853643288092819),(1399,114363102060679),(1400,10551960991959626235921),(1401,12685009069),(1402,9150422825756194070571),(1403,9335079442422691348680),(1404,1067481768373346442),(1405,9335115470669551730844),(1406,129205167063215),(1407,8043618171440365387911),(1408,8855405543113614770320),(1409,770108),(1410,4746653365566915466453483746058440),(1411,517946396431851546),(1412,139102986297517),(1413,111830102944390724457275474),(1414,579425459663930110651060027592),(1415,1139531666299707580),(1416,990912328639144083),(1417,175938840985820),(1418,12684345392),(1419,9298240006267967611082),(1421,1548382),(1422,76473450479738995181469900),(1423,2271899778577775247328590166507581),(1425,986404330831208603),(1426,73146911988722182323912850),(1427,20771479616325677961960456857401491490),(1428,175938840789109),(1429,626472924366164552817562976456),(1430,120960977616923),(1431,76473745632148873740386504),(1432,8929066404872709161106),(1433,68725785452592),(1434,104576695506072249255059485),(1435,1139545411738632373),(1436,9335169527061367455956),(1437,103366642786331),(1438,544757697290793403921059741836),(1439,3948026620722459328591),(1440,1062978719844114637),(1441,7383693401798483610300883088785451),(1442,901329760961728956335557017674),(1443,282280555201983913344918634514),(1444,111838108835827811588194388),(1445,13873392827809613463640),(1446,1139536064882999453),(1447,1085496717980950733),(1448,15503573038),(1449,1585329197550370895),(1450,1630361895557636173),(1452,846779545692643467),(1453,1058449279075721355),(1454,122105197364106410166902818),(1455,14610325769466728251436),(1456,16616688715106468934918845048620662790),(1457,74962293209725407650775240),(1458,8929215044004330725581),(1459,70730278001249820706291850),(1460,11807055738834237767768),(1461,14757656497436332810258),(1462,10215804678950112822160356924273177021203743819307332139276236253135757384),(1463,9187564044325960188108),(1464,125359158403281),(1465,21475860539),(1466,1139547609687875765),(1467,8929070911221921120426),(1468,522480785271013458),(1469,132506721845329),(1470,87971601760283),(1471,10551960978765486702617),(1472,130306826453197),(1473,1026942225304133832),(1474,1139544862318100653),(1475,87421711761553),(1476,623994928667413969166757707983),(1477,1058466323519676623),(1478,1067455377946534026),(1479,16617053857906804222948496783695994914),(1480,1103511116020621519),(1481,14026522716),(1482,8412701696994047139994),(1483,13651153627726985224245),(1484,76473708738656327737770163),(1488,12064621030353373036610),(1489,15089945614031377539106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199430b84db1689 0x1d343ce87ad0416 0xcb41ca856d077e 0x2b2435b87970bda) (w 0x1f8435c8777041e 0x22cc2a387e50fbe 0x20bc2ec88b50cb6 0x22a445388af1156)) (q (w 0x140414d86770076 0x97c45688b909fe 0xcb63e286668417 0x2ce2232c34b06f1) (w 0x22da2ecc38f0bba 0x15b42c085ef0c06 0x110421e85bb072a 0x83c35b85410b52))) (q (q (w 0x269c3ef87e10efe 0x27041ec88b50a8e 0x22a412f84fd09e2 0x2d44459820b0076) (w 0x110459147979172 0x83c564854109e6 0x151c4d387df0efe 0x2a5445544f3916a)) (q (w 0x82c01d88a907ea 0x13f43cb84f30f2e 0x22a4105829b04be 0x22e45a888b30076) (w 0xbbc2e28b0089e7 0x92c19d86951722 0x16cc39880c90ba2 0x285c53c84f70b72)))) (q (q (q (w 0x22a427e89c107ea 0x2a5c14d820b0076 0xe4a14dc25f16a2 0x21b42b645c58836) (w 0x1c641008b490cca 0x194445d84b9147a 0x2d5445388af1156 0x1f841078ac90d6e)) (q (w 0xa6c45a85470fbe 0x22cc105803b09b2 0x13cc24488b916a2 0x179a01dcaa504be) (w 0x1c3c336420b871e 0x1e144c787370a82 0x97e3f287e1134e 0xcca14dc9a7153d))) (q (q (w 0x1c5c3a744f39412 0x3bc439470f85a2 0x1e96065847c8f2f 0x141446b836d1061) (w 0x140c3b347f18a06 0x204612385b68ecf 0x28c2417c2430689 0xd443ed4851828e)) (q (w 0x21ce080881290db 0x21ca443c2450691 0x21ce46a88c5097a 0x2c9a446c2270519) (w 0x21422c5c58b0b1a 0x9241a448518292 0x22be08488c49153 0x1d6a458c25d0d0d))))) (q (q (q (q (w 0x4f4357475b897a 0xd6c1bb48b38272 0xa5414c86a8916b 0x4ec09f86ac9177) (w 0x270620685ce917b 0x71a50bc34d06ed 0xd2252ac2950532 0x29e61a28a6d85ea)) (q (w 0x28c254ac6010879 0x2a7e465800f001a 0x2a7a552c1570689 0xabc1464a9f8012) (w 0x273410282909603 0x2c8617a86949633 0x2c8e27b80c909e1 0x2c9e10b86290cc1))) (q (q (w 0x2d160ae81591461 0x16e42da841507f9 0x134c1c684d496a3 0xdb431184f489a7) (w 0x2a7a26ac52102ae 0xb7c1a14a9f9196 0x2e6e0a7818696af 0x23525cec65b1189)) (q (w 0x2e6a3dac4bd0f6a 0x15fc10240db81b6 0x62405d818c9737 0x2e9610c8204973f) (w 0x2e9e1a280c70681 0x652135c26b0c0d 0x10f25d4c1350a6a 0x28dc27a4bab8752)))) (q (q (q (w 0x2ebe1668618975b 0xb8a5d8c5bb0b55 0xabc53a4bb385f2 0x42437e4bb5839e) (w 0xa441898348976f 0x2eee06181c29773 0x13ec27b84951705 0x8140e7824e9707)) (q (w 0x2c64030869f1632 0xa1e1498286977b 0xa425dfc2431661 0x2c625e0c1c1037e) (w 0x10f421d83a700ca 0x2f1608681a29787 0x16ca5e3c35106f1 0x67a5c6c5b9171a))) (q (q (w 0x148441c4bc98212 0xf145c14bcb86a2 0x6825c1c43f0876 0xfd42dc4bcd82be) (w 0x7a40f08aba979f 0x2f4637f86a883c3 0x2e861be8ba10735 0x186a5e9c41908cd)) (q (w 0x1c3413e4bd59592 0x2f66166830a97af 0x2aea5edc2f90d25 0xcba5eec3830aae) (w 0x1a3417f4bdf859a 0x1a36316866885ff 0x13da4f5c29d13d5 0xd0a5f0c14d0a42)))))) (q (q (q (q (q (w 0x125427b47018e02 0x11f2566cacd08fa 0xa743fc4be3892a 0xf561d183d497cb) (w 0xe3428c8b0f1759 0x2c3e0a481a08a33 0x18625f3c57f0521 0x16643014be98a8e)) (q (w 0x16d420a85b897d7 0x1fc04687ec97db 0x215c03d87f697df 0x1c241414bef97de) (w 0x2fc604689a48e13 0x23a443281331089 0x17562ea85b497e7 0x1a725fac447085d))) (q (q (w 0x2fde1a98035806a 0x8d611a86ad0e05 0x251c00680090eb1 0x2fee0ad8a4497f3) (w 0xa225fec60711a1 0x245ffc1c1037e 0x1a5c46b4c01801a 0x3002601c4fd0a16)) (q (w 0x8ec1464c01801e 0x13ac24a847e980b 0x1a4c250854e980f 0x106c2f44c098d2e) (w 0x692605c6050c12 0x19aa606c0f902b2 0x32c27d4997932e 0x304617d8340981f)))) (q (q (q (w 0x11ea609c36b16ed 0x6642a7447b892a 0x30562ef8bb48333 0x305e11d8af30689) (w 0x191a608c2f31821 0x114c48741998332 0x141442546478892 0x12f44054c198a06)) (q (w 0x12f440d480b9092 0x1414419481b926a 0x30762e886049837 0x2f22216c3e10859) (w 0xab43d84bc9828e 0x69260fc93f1002 0x5841a24c21821a 0x2ac417183429847))) (q (q (w 0x20ec28a8936984b 0x150c4884c279832 0x30ae31d86929853 0x1ca616c5471199) (w 0x107604e80a5083a 0x2d42617c41f0bcd 0x9142dc4b51848a 0x2c9e32a8b269863)) (q (w 0x18a41228655042d 0x30ce5ab80c9174e 0x30be3498c2f0d29 0x13ac23d4c3585fa) (w 0x13ae0fa828e88f7 0x14a261bc02d051d 0x12845a68419146e 0x14a611e85d48833))))) (q (q (q (q (w 0x30e610d8215051d 0x4922fcc5830bf1 0xdb45524c3b8086 0x30f638c86a8954b) (w 0x10c41e08019006d 0x6622480970a82 0xde2e88b370439 0x25e34984190d2d)) (q (w 0x1a4a1e0c5930c09 0x216220cc64306ce 0x9c3df44318ca2 0x30fe2e88692966f) (w 0xe4a620c3e109c9 0xa4c4c44c4388c6 0x311e0ab84f4988b 0x1d9a44cc5bd1131))) (q (q (w 0x8bc2d54767804e 0x312e281885a9893 0x10ea626c4fd0d2d 0x26ec3f14c4f87ea) (w 0x12f440c49bb8a8e 0x203625e880c98a3 0x27e2629cc511249 0x197c42c4c558cbe)) (q (w 0x3166123828c98af 0xa3a62dc42100e1 0x25da10cc21f0432 0x300262ec38b0802) (w 0x85e2af821703ee 0xd0c1a282431775 0x13f41d085fa98bf 0x234422388c298c3)))) (q (q (q (w 0x319606f812a98c7 0x1aba633c08d1185 0xe4a634c74f0102 0xd444fe4c6b8c8a) (w 0x3e407e8a3093fb 0x289e2af8a2698db 0x11da2a8c55f0aa1 0x128417f447784da)) (q (w 0x301e0648c0685ff 0x31b25cdc0311735 0x14d455b4c6d81fe 0x22be08388ae956f) (w 0x1ec206dc36501b5 0x116c5f547b1801e 0x2fae07e8a1e88b7 0x2c0260ac1d71829))) (q (q (w 0x14cc4be423d847a 0x14d629a8b3492fb 0x2f72578c53715e1 0xe045a34b35837a) (w 0x2d8e3288b62968f 0x8d25e1c0051785 0xe4428c42358372 0x162e2ac858a8a33)) (q (w 0x1f0a0f0c1b703c1 0x14bc00c47c38ab2 0x2f762978bf48033 0x30ca5a9c52f16a5) (w 0x75c5da42df85be 0x2efe0058bbe976b 0x179a59fc533167d 0x1b140474bf584d2))))))) (q (q (q (q (q (q (w 0x13b420046c58d4e 0x13f427a4c3380c6 0x31c62a3856e98df 0x2e0a57fc00515fd) (w 0x15e45d24c7387ea 0x940f645798062 0x2454224880898eb 0x1fac224883698ef)) (q (w 0x194134824e98f3 0xe2c2f442698b62 0x15842b186048bd3 0x9944ca8bb498f7) (w 0x17a42cf426f84de 0x265607f819e8bd3 0x31f62d980650495 0x42c5e04c7f8b6a))) (q (q (w 0xfd434f4107820e 0x16d45f685ea9903 0x25542c189688bd7 0x25442c1895e9907) (w 0x321e0078bc0990b 0x24006800f0ef9 0xfe40b74c899296 0x18b44934c8b800a)) (q (w 0xf842d74c8d9246 0x32460608166991f 0xd0a649c42100e5 0x6645c24c958182) (w 0x18b44a741998bbe 0x2fe24a7c94b128e 0x3c3be8a0f0c5a 0x253e4a78009001a)))) (q (q (q (w 0x24006800f0389 0xb543d84c978abe 0x326e00781be9933 0x32764b3862d12c5) (w 0xc0a377c6ef0e65 0x2352399c499092e 0x18c0b34c9f8c5a 0x19a20b3cba7068a)) (q (w 0x303c1a14ca18b06 0x4bc3574c0f82c6 0x55c27b412f8262 0x32961b086b29947) (w 0x3262653c2b50519 0x32a61a4834506d2 0x32ae1b282d5067d 0x1d3a034c06902e5))) (q (q (w 0x75461a4cad9746 0x192c6038694986b 0x3024105854e8c97 0x54c655420b985e) (w 0x17a62f48c0a9957 0xc32657c3d909f5 0xd9c1a14cb1859a 0x89c1a58c229967)) (q (w 0x32d611d8ba69847 0x32de00780090381 0x3c006800914d1 0x79c46149099212) (w 0x4cc41d4cb99216 0x32f62a3892c9977 0x244265dc1411975 0x3bc40c4cbf80fe))))) (q (q (q (q (w 0x22fc11788ce9983 0x1dac2828a0c9987 0x61c02e8070998b 0x93c146405d831a) (w 0x5044144071800a 0x33044624cc7826e 0x3c00487509983 0x2fe249dc93b001a)) (q (w 0x1c2c2174bf9801e 0xf642d6470b84fe 0x2f5c34e4cc98b76 0x23540f3895697af) (w 0x333622f86089997 0x267e5a9808d133d 0xde25bfc13316fd 0x4140e04ccf853e))) (q (q (w 0x1bc29340fb81f6 0x163a082c1870306 0x1ec4c54527877e 0x15ac5ec498b853a) (w 0x1a743e287250cd2 0x13cc2724cd1934e 0x23146608a4289e7 0x334e03d88589487)) (q (w 0x172a66ac027134d 0x14343a645cb8f5a 0x22561ad889499af 0x33660d0814913f1) (w 0x14fa66dc14b0341 0x12e43a7844b0b9a 0x2e8c3e04cdd896a 0x19a425a82ed0c72)))) (q (q (q (w 0x8e266fc3770cda 0x14343a74ce180a6 0xfec2dc4ce38a22 0x9f4670828087f7) (w 0x29ae25c8a6a99c3 0x22aa66bc51119ad 0xb5c1a14ce5853e 0x33a601081ee99cf)) (q (w 0x2912675c14f13f1 0x11a430b4a45828e 0xdac1b38a3a99db 0x2a9c63a856e99df) (w 0x1bdc0f74c758b06 0x1f1466f41ef8d52 0x33ce52885aa99e3 0x10ea67ac1fb051d))) (q (q (w 0xd4c5814cf787ee 0x33ee09e8ae099f3 0x2d7a5fbc02717ed 0x33cc3f146ed8dda) (w 0xabc51d4b5f8b7a 0x14c45814cfd8566 0x3406202874e99ff 0x28ea681ccff10b1)) (q (w 0x4b40d24d0580da 0x26cc658833101ce 0x1cda683c2cd1452 0x342e1bb8d0999aa) (w 0x343e46e8d0d86a6 0x1fe2688c06113f1 0x30dc6884d138892 0x1392688c0c1051a)))))) (q (q (q (q (q (w 0xcca2d2c6870b4a 0x26c268ac6bb111a 0x1efa68bc02718a6 0x9c3268d1998a6) (w 0x34760798ae09a37 0x28ea68fc2270515 0x30721b8c36f06e2 0x2afc5a64d218b2e)) (q (w 0x2272691c5df0d2e 0x16ec6264d258526 0x1edc3c285fb0a7e 0x114c1bd873d0e7e) (w 0xcac57889029a4f 0x774304830b066a 0xe4c51d828f0b3a 0x18fc2ee86e90e4a))) (q (q (w 0x1a5434b869d0c7a 0x249c46288dd1236 0x19541024d299a1e 0x271c0934d2b83a2) (w 0x85c0228c390c52 0xa3c0388d2b1476 0x29dc55f86890ba2 0x14842918b4d02fe)) (q (w 0x246c6918b031a52 0x349458d8d0f124e 0x9c0d687f910b2 0x24841548d2682ff) (w 0x9c3fc8b1b02fe 0x5fe6878927035a 0x85e3348583155d 0x114c2fe86651335)))) (q (q (q (w 0x263c3db8785042e 0xddc39d873d0e7e 0x248432687f9124a 0xd2c1b882b30562) (w 0x85e149860d10b2 0xdc62908a591a49 0xacc51d863f0d2a 0x271e6878927055e)) (q (w 0x1fe43db84530bf5 0x28ec1bd82b10e7a 0x1a5c31f85bb04da 0x24841b882930d2a) (w 0x343c4938217138e 0xdc61a58d02842f 0x4a409580d90225 0x30e453b804500e2))) (q (q (w 0x17742e883931476 0x1a5434b863d0c7e 0x246c68789271a46 0x2e945c98608808b) (w 0x174414780710caa 0x14845a68a59157e 0x246c691804509fa 0x270a022cd0f124e)) (q (w 0x183455747b78b06 0x249401387b71387 0x1a54490862b0c76 0x32b23dbcd0f124e) (w 0x1cdc67849c78896 0x270c44e89a70b06 0x148452c864d124a 0xdc402289210f6e))))) (q (q (q (q (w 0x21f448c817f042e 0x1163068d0f124e 0x21b20bfc6551239 0x20e41498217804e) (w 0x1a721b8c8dd008a 0x20e409983511a2a 0xdc442c802711ba 0x2afc51b4045808a)) (q (w 0x1ede0138d2486e3 0x26da436c0271635 0x18ac31d892518a6 0x13f468d49c3804e) (w 0x249c43689c30d2a 0x292022c0451a1e 0x9c3ed4a598086 0x1aa261cc2931727))) (q (q (w 0x9c44e4cad8dee 0x8410481ee99e3 0xd3c166830b1962 0x22345194d03869a) (w 0x33446814d158282 0x21f448c8925113a 0x2b2430c869d0e4a 0x231449182cd0fbe)) (q (w 0x13c42d8828c99a3 0x1a8448f8d15122e 0x186c2348cd10cc6 0x9d43ef8ac90c32) (w 0xb3434a862b0d2e 0x249c1a588c51246 0x1edc68588dd1a1e 0x33460228859004e)))) (q (q (q (w 0x2aca681c0270fbd 0x6b462d4d158266 0xbe40c3818b0d36 0x2c06380bd03aa) (w 0x1a52063c2e505c2 0x20e406382e58c42 0x3344685834b06a2 0x31e687892711ba)) (q (w 0xafc16680451245 0x2b9a310c8c511ba 0x2b9e46288591982 0x1e1e099878716fd) (w 0xd2c49382e50089 0x343c31080c715ce 0x24740ff828a808b 0xcdc4fc8547044e))) (q (q (w 0xfd40968151123e 0x287427a84f107ee 0xb9642c8983122e 0x11a41728b2d1485) (w 0x1a5431586190c36 0x282c5648983122e 0x32c4391871d0d72 0x20e43db80451246)) (q (w 0x3304573834b06a2 0x249c46288dd018e 0x11631088591a1e 0x31e24184050e41) (w 0x14fc07880f300aa 0x278455b84e30a7a 0x1ae43bb87851306 0xec40a083310e5e)))))))) (q (q (q (q (q (q (q (w 0x9c2908b4d122e 0x21f448d891911e6 0x20e2172c4fd10b2 0x216446282e51a2a) (w 0x3cc02980c685cb 0x138c29e853f01e2 0x64c0ca8337156e 0x1b844d987710f0a)) (q (w 0x31e0a087370e7e 0x15419b8a09156d 0x3c40798ae100a6 0x28260a08193032a) (w 0x24840d6846314b1 0x1aa415282a70ff2 0x21f448c88f31412 0xf8422a4a098526))) (q (q (w 0x2e8c3b18237054a 0x1d3c3788703038e 0x16c24184050e9a 0x2adc271853d0a7e) (w 0x282c529877f066e 0xdec50486e30dc2 0x245c1d88141018e 0xd3441c8521169a)) (q (w 0x23cc172834f06a2 0x231443e891b1232 0x9c27e885904ea 0xd3c2418b8e80b7) (w 0x101427183090a7a 0x1dfc1bb8a1706f6 0x31c5008a5313fe 0x1dcc37186e50dc2)))) (q (q (q (w 0x245c1d881411306 0x24644798521169a 0x31e27e887d1236 0x31c41c83510f0d) (w 0x9c02d88191982 0x231446e8621008a 0x11642c8d0f124e 0xdda02dc0270d39)) (q (w 0x277466c40c78e82 0x34440d042e5948a 0xb960d382e48613 0x270c34a4621808a) (w 0x8723c3cd0f124e 0xc240d149838c56 0x270e0ee828e8613 0x9c34e872517b2))) (q (q (w 0x50e0a18a329413 0x1edc3c38a091245 0x342c1a588c50c42 0x127434a462191ba) (w 0x20e41a88b028f0f 0x188601388dd0c42 0x1c1a50ec3511a15 0x240c21e83c90aea)) (q (w 0x27f422084490c06 0x1e222bac91b004e 0x1104013853f018e 0xc22063c4fd0c0e) (w 0x14fc22987f90356 0xddc40c873f0f0a 0xcba3adc9250eb6 0xb3434e86bb111a))))) (q (q (q (q (w 0x9c68c4a4395b6 0x29645048ada94b3 0x231446e82e50f6e 0x282631084fd008a) (w 0x174414880650d3d 0x343c49385751736 0x15d631084fd11ba 0xa4456d822717bd)) (q (w 0x10f421d8b9b0aea 0xacc3fc84491206 0x27f422088c5056a 0x26cc31084fd004e) (w 0x20e41a883790e6e 0x15d614988dd1412 0x30427689e302d1 0x296621d81a30342))) (q (q (w 0x6ac6298d0715b5 0x111c3fc890314b2 0x1cdc2ba892108a6 0x27f4545844106f2) (w 0x13f402288c5004e 0x282441c83510c42 0x2e922bac29311ba 0xa3c30480710aee)) (q (w 0x31c22085d10bbe 0x248439f87850a7e 0x249c013875b06ee 0x188427e80451a1e) (w 0x2374504883906a2 0x290c46240458aea 0x1142ba88dd06a2 0x1165048839004e)))) (q (q (q (w 0x31e4bb8bd30875 0x2cca2bac5051571 0x8bc2a54621853e 0x6c01182830ae6) (w 0x22ec37986cd01ea 0xc3c5ec82c10596 0x249a160c1e70616 0xb2e46e802719f2)) (q (w 0x15bc2b983b70b21 0x29dc20f83928eb7 0x77c18549fd8c0e 0x4e609c8cfa9413) (w 0xd2521c0f11a39 0x190419a4035845e 0x1efc246863894b3 0x1f0416084bd1586))) (q (q (w 0xa6439486b10102 0xca4141827d0036 0x1adc185830f17b2 0x1f843868725131e) (w 0xd341a781e70d3a 0x342c492817f0583 0x22ac1658677004e 0x21f446e88c5008a)) (q (w 0x50a0bfc8f31232 0x2cc23886ad045a 0x2b2430c861d0c5e 0x16b20a1c74b0fbe) (w 0x16468b89d51382 0x2bc07a86ad022a 0x15241178a330272 0x1b4437987af0286)))))) (q (q (q (q (q (w 0x7940e386a90d62 0x1d043928bd91412 0x1f7c34e89d9041e 0xb040bf8923059a) (w 0x231443e891911e6 0xb2c33b80451156 0x342c1a6834f004e 0x248a0a1c92511ba)) (q (w 0x1a74392864d17b2 0x50c56b802703ce 0x11445588c511ba 0x15243188618808b) (w 0x1ab20a1c78d038e 0x1a520bfc0870102 0x1744303422d8c7a 0x18e666088588583))) (q (q (w 0x11224dc49b13f9 0x1845c146d18cb2 0x166c51d47af8b72 0x1bc43b784be8f83) (w 0x18242f08b6e897f 0x118462145e18c0e 0xcba2f0c5e10edf 0xadc51d49fd845e)) (q (w 0x30dc4fc4a098572 0x2b9e03680a29517 0x28ec0cc82af04dd 0xc5a137c3190636) (w 0x13cc073834b17b6 0x28ec01b84fd0ee6 0x174402282b3050a 0xa1646e8141044e)))) (q (q (q (w 0xc6617e82fb0d25 0x1cdc4928c531695 0xc6e01389a70f8a 0x29d42dd888d0b55) (w 0x151c3ef820f03a2 0xdc5e589168ee7 0xa4c67e82850fb6 0x86453a428591ba)) (q (w 0x16cc1ec8285183a 0x305448d85d11596 0x2c0e0f9828e850b 0x247c56787731476) (w 0xc6c39b826f050a 0x2b7c48e8c15134e 0x216432e8659144e 0x11401383051236))) (q (q (w 0x2afc04b426f9242 0x1ee441c42858c0e 0x269c18d873705ca 0xb2c01388dd04de) (w 0x9be02286531242 0x1cdc3e28cdf06f5 0xd343588cdc8637 0x1dce33682a70546)) (q (w 0xa8c1a68cad18e9 0xdec1bb8547054e 0x1f8439b831b0d6e 0x246448e8583134e) (w 0x2494022830510fa 0x1dcc67f431b91ba 0x1f143d9877f0b06 0x21f448c88f3134e))))) (q (q (q (q (w 0x314c33647738b42 0x1f143fc83090356 0x269c14982a910b2 0x24742c1889d0ee6) (w 0x19dc01388dd0cba 0xc2649280451156 0x197433b80270635 0xb2c0228309123e)) (q (w 0x11432988ab04de 0xc263ea89d484df 0xc6e31f8b150d25 0xc6c54b8c7d1595) (w 0x7440ea8a750526 0x174413a80271236 0x66218dc26f0596 0x16cc032824b04ca))) (q (q (w 0xc6c3688a971596 0xb2c2e8826f04ea 0x33c2125c0450cba 0x1dce490831b853e) (w 0x112125c26f0496 0x2bac2e747d58cba 0x12041cb874695d7 0xe4c3d5856d1206)) (q (w 0x173c2c0845f08c2 0x18143038abf0ff2 0x2274149829d052a 0x31242d785bb0812) (w 0x17b436889230a8e 0x19dc48d891911e6 0x1f7c107891d045e 0x237401387e10d6e)))) (q (q (q (w 0x248414f89e488c3 0x247c01389a708c2 0x1654231860888c3 0x92c3ea846088c7) (w 0x114329826f0596 0x1f7c10785ae8497 0x1e7c3ad426f8a8e 0x118627485ac8597)) (q (w 0x302a274c7e705a5 0x90c5ac46d18476 0x1a9c36c81448eb7 0x9ec147803a828b) (w 0x13a2353c29303ba 0xdea274c1bb016a 0x1bbc1b146d9854a 0x512377c2e906c7))) (q (q (w 0x200a3eac0830112 0x191e32387f7088e 0x24123f3c9a715a1 0x150428187f78892) (w 0xae430448038a7a 0xa3244ec45f0b36 0xe4a156c23b055a 0x319c4294ad180de)) (q (w 0x2cb60468196962b 0x32da5a5c29f0fb5 0x79c51a4b59801a 0x10140438c68946b) (w 0x13945d4846f0906 0x294c1dc86e909c6 0x1f7c55c869d0f7e 0x2fe25b7c1350a0a))))))) (q (q (q (q (q (q (w 0x111c4d84b7f928e 0xa7403f89be971f 0x2dee2c08b7a974b 0x2be603285b115f1) (w 0x2ee05d84a301c9 0x2f2e40485030ff5 0x259a5e9cc4b10d5 0x27525edc84506c2)) (q (w 0x1ea25efcb5313f6 0x143c3a74bf995c2 0x3ec09345138a26 0x31261ac86b09887) (w 0x2c7a625c6b91751 0x2c7e3408685081a 0x1392573c2b715cd 0x1f7c55c8a53080a))) (q (q (w 0x2dbc41c4c5b8a02 0x23cc48c887d122e 0x54c6754c679246 0x31d6220809e98d3) (w 0x2f6e1bb89d517b5 0x31f60068c991965 0x235a65bc89519c5 0x50445f4cd194fe)) (q (w 0x2bd657a895e99b3 0x3da66ec0b502fd 0xf6c27146cf8d9e 0x16f448743db89ca) (w 0xd9451d4cdf921a 0x33e6290869699d7 0x34004800f0ec9 0x220447a89b499f7)))) (q (q (q (w 0x23f44da48f59252 0x24ba683c8931282 0x272687c9610a06 0x13f427c4d1184da) (w 0x8bc5544d1587b2 0x25f6282897c9553 0x345e10f826316b1 0x3466473897d1065)) (q (w 0x23b268dc1e718e1 0x347647288e91942 0x348e474822f12b5 0x349647789e110d5) (w 0x6628986bf0031 0x3c00680091419 0x28364a18cfa8d7f 0x205e40b84bd1225))) (q (q (w 0x23b235fc92b0d7d 0x12f43f4492b897a 0x14fc40b8449100e 0x12f44b64cfb8a7a) (w 0x24ac40a4d27904e 0x14f42818c769257 0x140c6934d298a82 0x25fa695cd2919f6)) (q (w 0x14f429f8817088e 0x24946468684902f 0xfd45c64d2d924e 0x31fe2e88c7e971b) (w 0x311c1a185190f49 0x200a28cc1570a42 0x34ac5e589371036 0x349449b47a599f6))))) (q (q (q (q (w 0x23bc0a089369007 0x135e1c784d69037 0x349648884491009 0x34ae4b387bd12c5) (w 0x112c22784b70e9d 0x34c61a581869a5f 0x34ce32f86531249 0x326a695cd2b12c9)) (q (w 0x237a64dc00d0012 0xc41014c1b9836 0x256c64e8be88407 0x114c35a4d3592c6) (w 0x34e62de87d29a6f 0x201269dc5150ad1 0x104c6194cbf997e 0x9c61388c929867))) (q (q (w 0x30d205dc3010175 0x14cc2164c3585f6 0x324e0d38a44885b 0x325269ec1a9161d) (w 0x14bc53540c38186 0x29d663d8a7494d7 0x1bb20ccc1d50331 0x156c57546ed8ab6)) (q (w 0x14c62988a0095d7 0x1ca2297c52f133d 0x6ac0cd47298376 0x17860eb85e08337) (w 0x146229bc53717e1 0x14b45b7451986da 0x267e2998c408a5b 0x178224dcc7b0935)))) (q (q (q (w 0x14cc1ed42b7856e 0x259469a895287b7 0x12541c78b668a67 0xd2223eca9308fa) (w 0x17e449845e18386 0x1a542ec8c6a8bf3 0x932500c1d9146e 0x2b242d1426384c6)) (q (w 0x160430545a394a6 0x2d9e16d81c28c17 0x29d25b5c00316d5 0xba43e145e98bd2) (w 0x15bc0128ba096df 0x1d563aa839a97e3 0xcc2620c54712c1 0x17e449a4c6b8266))) (q (q (w 0x77434f45f9925a 0x34d61ca8aa6992b 0x17aa69fc23b16b1 0xa7c13e4d418382) (w 0x351632f89209a87 0x2c8a6a3c65f0495 0x31f258bc3f5162e 0x31f2591c34506d6)) (q (w 0xea591cb23047e 0x28541c943098612 0xd2c4df4c7d873e 0x352e5b383429a93) (w 0x1dae0ac814b0ed5 0x2d4a184c3091a89 0x240c48b88390a0a 0x90c58d83449a9b)))))) (q (q (q (q (q (w 0x91c1fd4d4f9a8e 0xc266a7830887f7 0x1dfc32f816f1a99 0x18c0a98165134e) (w 0x352a184c3091a8e 0x35364d38737158a 0x351a6a7c65f1239 0xd226a8c3091a9a)) (q (w 0xd226a9c24505b6 0x3da0e1c1c30382 0x288c51e801b0d9a 0x20e442c8c5b1752) (w 0x1f9435c89171232 0x12d425c865f01ef 0x1adc4b8829b097a 0x353c18285830fc2))) (q (q (w 0x4b40b1814f02b2 0x35441848c550152 0x148427a43099a8e 0xc261848d4492e3) (w 0x1f6c5d4c293051d 0xd14591834b03e6 0x11e449047db8486 0x353e32f892488f3)) (q (w 0x148442443098612 0x1d044c788a09aa3 0x14f422f87890f06 0x69407f8c530366) (w 0x66c68941b38342 0x1efc629890301fe 0x20e207fc1b31572 0x3fc0cdc9170a0a)))) (q (q (q (w 0x1fe43a0832281ff 0x6ce69e88ab0d3a 0x153c02f84a30315 0x1a541a2834305f2) (w 0x1efc69484fd06da 0x265234ec9a70efe 0x1945dc4995834e 0x3fc0b781b3034a)) (q (w 0x314c69e869d0612 0xc2432c80ff132a 0x32ac15786be8367 0x1a761218a73139a) (w 0x1fec34e87e71159 0xc2407f8d3d0366 0xea07fc65f10b2 0x1f6c49341b398ce))) (q (q (w 0x269c48d88390422 0x1d3a0d9c6590366 0x6f430e42118a02 0x89c5d8469d8376) (w 0xdb41a286970d7f 0x248c48f89270a8e 0x14f453f84fd123a 0x1f7c10787e50f0a)) (q (w 0x11bc206870e8fb7 0xd6c2d187d30c32 0x1f7c6968927191a 0x269c3e887e1150e) (w 0x168e491891911e6 0xd140e886bf1811 0x26b2387cb2306da 0x1c3c49385030b46))))) (q (q (q (q (w 0x246c491891f0a8e 0x1f6c25a84b9123a 0xc9c18287df041e 0x140c69645a38cb2) (w 0xd2c4d387d1124e 0x168c1248b5b1596 0x2a5c07f83090366 0x3fe32f89170cb2)) (q (w 0x17820d9c0650875 0x35322d1cd53048a 0x197c48b40ff81fe 0x1c3e43d83928bc3) (w 0x6623edc2b31605 0x99663f8acb04ca 0x1c3a07fc0ff0495 0x3fa387c38f08ae))) (q (q (w 0x7cc14440ff8cbe 0x1cdc5b447df8566 0x2c566487b934e 0x20bc6a548ad80ca) (w 0x352c4568344905f 0x3fe32f80ff1636 0x31ec1b8c68f06e1 0x3fe07f8d468d1f)) (q (w 0x49a456c2f91641 0x3fa1e5c3c70796 0x66c3df40ff8cb2 0x31540a9819b8cbe) (w 0x53c0cd47bf81fe 0x138a0cdc0ff0f7e 0x141451187770166 0x20e442c87e501ee)))) (q (q (q (w 0x3de32f891711e6 0xc1462a815d02a6 0x12d425e80ff025a 0x3da3dfc19b0972) (w 0xc143df8159029e 0x12d425e80ff025a 0x315207bc19b0972 0x3fc07b816302ca)) (q (w 0x3fe3fb87fa81ef 0x3de32f80f70495 0x5ba0cdcc450f11 0x151c64747bf80c6) (w 0x265622f843c8fef 0x33da4d3c0f71a9d 0x1a945e34b0388be 0x2c6e0fd869e8d4b))) (q (q (w 0xa3c148821b1a7d 0x2d6e16d87009643 0x2b32177c2ef1121 0x1bd2566c00b02ca) (w 0x158453346f582be 0x158c301478b8f16 0x2ca433445618ac2 0x2b361fb8acc9653)) (q (w 0xc2a254c4a9086d 0xb0c1854b6983ce 0x2ee60808a1e9763 0x2da64688b6912a5) (w 0x280a5e3c1cb1a81 0x31161b08a038c5a 0x22da5e3c1c5178d 0x73c5cd48b796d2))))))))) (q (q (q (q (q (q (q (q (w 0x249a5b4c69f049e 0x20e448f8921194a 0x319e1218b1898ab 0x24da63fc0bf01c5) (w 0x32964b08915133e 0x2682599c0271665 0x13ca4d0c99f004e 0x32ae013813706ae)) (q (w 0x1c2601381e70e11 0x24c267bc1e3061d 0x21fa689c905088e 0x174455f4d2987c2) (w 0x215c22388649a5b 0x1ffc0f387f29a7f 0xb6411d87b09a83 0xa3a6a5c3450686))) (q (q (w 0x53c5ff4d4d83fe 0xacc2754bff82a6 0x243466f85aa9a9f 0x52c6104cdf922a) (w 0x355612181c09aa7 0x23426abc2930519 0xd8a6acc95303ce 0x9c3f04d5b85da)) (q (w 0x355e6ab837a8fc3 0x205e01389af102d 0x1c1a3e4c0270f91 0x26be51f85d1012e) (w 0x265a614cc291225 0x9c0c94997804e 0x65e01381968327 0x14f22a0c0270a81)))) (q (q (q (w 0x9c0ca453d804e 0x139601384e4832b 0x1382271c02709c5 0x9c29f44e1804e) (w 0x14ee013853a8a7f 0x10ba273c02709cd 0x9c219442f804e 0x269601389a48867)) (q (w 0x1e5252fc02714bd 0x9c3de4795804e 0x272e01389ca8f7b 0x26da4ecc02713b1) (w 0x9c3f249b7804e 0x1f8e01387e28fcb 0x28ca1cec0270739 0x9c5114a33804e))) (q (q (w 0xee013803a9447 0x22624d8c0271361 0x9c4dd4899804e 0x2de60138b789377) (w 0x2ae24ccc0271331 0x9c3854ab9804e 0x1f4e01387d28e17 0x2d7a279c02709e5)) (q (w 0x9c2d24b5f804e 0xd601380348b4b 0x15d2310c0270c41 0x9c1374575804e) (w 0x2f5e0138bd684df 0x1a9a51ac0271469 0x9c62d46a7804e 0x262e013898a98b7))))) (q (q (q (q (w 0x33ea527c027149d 0x9c3cb4cfb804e 0x2d2e0138b4a8f2f 0x34aa14dc0270535) (w 0x9c69c4d2b804e 0x1e9601387a49a73 0x268a4d4c0271351 0x9c07b49a3804e)) (q (w 0x1f9e01387e681ef 0x2e3a184c0270611 0x9c12f4b8f804e 0x2606013898084bf) (w 0x21ea596c0271659 0x9c4d3487b804e 0x269e62587e4804f 0x32aa590cb210075))) (q (q (w 0x4dc2794c4b8a16 0x334e66987f89957 0x16e26aec23b1475 0x284a0b3c24502ce) (w 0x8ec1394a1387de 0x12dc25d874e84e7 0x110c280853e896f 0xaf404d81a09abf)) (q (w 0x358e09981949ac3 0x32a26b2c0e90d5d 0x107c0c64ca982ae 0x13441c9811f0842) (w 0x121405b8720823f 0x123c05587209acf 0x123e44a83768157 0x177c135472199c6)))) (q (q (q (w 0x52c0d4819e84d7 0x67c0a387589ad3 0x35ae66a877e833f 0x46c070876f013d) (w 0x3f407c87588237 0x3f621b891081f3 0x16a04cc0990319 0x5744544d6d8dd2)) (q (w 0x35be51c8d029153 0x1bc0c28121014d 0x35ce1178a329ae3 0x1e826bac34b1725) (w 0x13923d0c3cd078e 0x82444a4a07940e 0x2a4a6bbc37b06ee 0x326bcc163018a))) (q (q (w 0x35ee12189cd182e 0x1a52192cab10649 0x10c443442fb85f6 0x35f62a3895e8863) (w 0x28ea6bfc2b30075 0x173a6c0c24b16ea 0x104c1fe4bf997f2 0x340048c869b07)) (q (w 0x10ea11ec23d001b 0x2dda643c1b30802 0x86c3044d859822 0x16645864d878b36) (w 0x181c44186090bba 0xb344744b0d8582 0x166c6c386749b13 0x361e146803a8ceb)))))) (q (q (q (q (q (w 0x173a6c5c2910075 0x8ac5fc4d8d8f52 0x289c5934bf98466 0x39409246298c52) (w 0x19262ef864881cb 0x652593c6510495 0x151c4694d8f80f6 0x36462b8856d03ce)) (q (w 0x2c3632887b71619 0x16646c9c7b70c11 0x116e22d8b2e9b2b 0x28dc32086751b01) (w 0x20b422d85df0726 0x33fa22dc5610ca2 0x4b451146758696 0x2c346ca845a905b))) (q (q (w 0x2c362208ab888b7 0x116a4fdc9fb0a7d 0x159452c4b2f961a 0x3606436869494b3) (w 0x116c59784fd14b2 0x29662e8809688b7 0x2ba62d9841115d1 0x3012540c1371501)) (q (w 0x33543d94b2f855e 0x9146ab45fd8bfa 0x365615485fa980b 0x27626cbcac91a05) (w 0x35bc3414d99859a 0x2f565ea8d029b37 0x181a6cec75f0fc5 0x1e7c2934d9f88be)))) (q (q (q (w 0x149e44a87bd0cd2 0x13926d0c29d1725 0x334c0ca4da387b2 0xe40524da590b2) (w 0x27e46348ce69b4f 0x1c7e38f87e299cf 0x288a6d4c5030a79 0x4b4172885901ce)) (q (w 0x1dfc2598da89b57 0x14fc44a8d009b5b 0xddc49284b50972 0xc746d4850313be) (w 0x1cdc3bf8dad0252 0x246437186e114a6 0x245c09688f310fa 0x31a401e820702ae))) (q (q (w 0xea371cdab0496 0x71c0bf8d01851e 0x24641bb88b506be 0x342407888f310fa) (w 0x81c462821b042a 0x4b442c81950326 0xd7c45883789b5f 0x28e435688b5038e)) (q (w 0x1e243c080550e82 0x1dc46d4850313be 0x36bc09484b31b5a 0x1b8c0ca819301e2) (w 0x2164479887d1232 0x2314009812d05ca 0x36ac634803d040e 0x1b8e1258157122e))))) (q (q (q (q (w 0xf1c5a68787099d 0x3694275803a878f 0xf1c0bc8124899f 0x246c01984cf013a) (w 0xf4172886d025a 0x85410d824b18d2 0x249c6d58d6d063a 0x1e5449047878dc6)) (q (w 0x12cc48d84cb0bba 0x22c433589249163 0x22c6259877f0f8a 0x84c0198671078d) (w 0x1fe445886e1099e 0x1a5c094812d1236 0x48c0bd86950c56 0x31a401e8dab0f0e))) (q (q (w 0x1b8c49382e510da 0xf342e243c78496 0x5ec34b83c7013e 0x48c09480e102f2) (w 0x36ac37189270f0e 0x21b4634891b007a 0x344451d403d8496 0xc7a1e3c0df02f2)) (q (w 0x29a18fc67305fa 0x28ec13685e312ea 0x133e48d80df02f2 0x133437289ab1249) (w 0x48c073811f0326 0x18ac24e831f099e 0x47e259812d1236 0x5f429e819b014d)))) (q (q (q (w 0x47c34a84fd16e2 0x12cc63480391236 0x824309830a823f 0x1da4354837b08e6) (w 0xc521848706be 0x15434088b50d0e 0x13943a08a3901e2 0x1e243c081950326)) (q (w 0x28143708a290ee2 0x249c2818dad1b52 0x21f448c84b3023e 0x245c096885911e6) (w 0xb94436801302ae 0x92c634803d118a 0xf1c092411f8b76 0x11ce096819301ce))) (q (q (w 0x11041bd82931b4d 0x248224ec5030a7e 0xe41e344cd99ca 0x63417e8d04878f) (w 0x13f434a83c70256 0xa4c6d384410a7e 0x1274493837b0072 0x11cc37087370efe)) (q (w 0x55c48b8859023e 0xe401e82e510da 0x14fa08fc24b18d2 0xdec39f878518ea) (w 0x5ec34b89270a06 0xe40ab891702f2 0x25ec0c943c798d2 0xf1c09280e706f6))))))) (q (q (q (q (q (q (w 0xf1e6348039025a 0x1cfc49387851b51 0x12cc18f837b0d26 0x249c0be869688e7) (w 0x1b842208dad013e 0x21640738193133a 0x21b40ab8917025a 0x92c634803905ca)) (q (w 0x1e2224ec4b3023e 0x249c6d484cf9312 0x1274091817b0d2e 0x21641e384b308e6) (w 0xb944368157122e 0x92c6348039007a 0x1dbc266417b823e 0x5e451d80a704e6))) (q (q (w 0xe448d80e101be 0x2492053c29318d2 0x1aa4265820d0cda 0x274521835f00de) (w 0x263c02a8377116a 0x6540c989df0e82 0x1b843b887890f06 0x1a4c4938dad1b52)) (q (w 0x12cc24e8123063e 0x2164479887d1232 0x23140ab8917025a 0xa4c48d8c690072) (w 0xf408f817b014e 0x48e12582e510da 0x5f42818697124d 0x39c220809d0a62)))) (q (q (q (w 0x29c09181251b4e 0x216408f817b0526 0x21b40ab8917025a 0x31a401c803d05ca) (w 0xda4675403d8496 0x47e0d6803c814f 0x1822091c3d715a1 0x97c492417b8b2e)) (q (w 0x27c03784cb02fb 0x6b448d85410882 0x9ce14984cf0082 0x15042208123013d) (w 0xbc4ea873f0f0a 0x4a407080d90226 0x87c45582730256 0x6b448d82b10436))) (q (q (w 0x47411241238082 0xf3c1e281f50066 0x38406c83930392 0x4ac18e817c84e7) (w 0x246c4ea803b04e6 0x11044cd87890e82 0x9ce698837682fb 0x2dc41e6839301c2)) (q (w 0x266c3c4874102fa 0x274220806b00de 0x6b448d8123014a 0x48e42c811f0082) (w 0x5f648d8b7104e5 0x8540738b2d1641 0x1ba40be812b024a 0x38448187890e82))))) (q (q (q (q (w 0x11043b7845f1336 0x48c4908a09014a 0x1040e881ad1236 0x48e42c811f008a) (w 0x7402882e916c1 0x1c940cb830d061e 0x14fc29887890dd2 0xd2c12c818709fa)) (q (w 0x8420bec37b06ee 0x14405a81450d5e 0xc34187853f003a 0x28a43c281970326) (w 0x5f439b873f0dc2 0x29425c84b50882 0xc7410d80e7124a 0x21f448c812b024a))) (q (q (w 0x5b419388c511e6 0x1140208207035a 0x48c2598859023e 0xe4c1e28032823f) (w 0x274035806f0392 0x6b408e821b042a 0x47606c80e10082 0x274112806f0e55)) (q (w 0x1cdc3708b2c813b 0x22ac4e489d51206 0x44c016809d0562 0x248408e812901ce) (w 0x1040d6891b0ede 0x38409184b310b2 0xf5a04ec11f01b2 0x4a40e48393005e)))) (q (q (q (w 0x86c10f806b00de 0x36404e80a5013e 0x48c259811f01c2 0xb9402081ad1236) (w 0x13f42598b36813b 0x2ac40c38c65023b 0xb8c06f8045014e 0x6b448d83431a96)) (q (w 0x1c022809d014e 0x47e0d6803d0072 0x1d6c1a28ce71ab9 0x29c0d6803d023e) (w 0x240a08fc045013a 0x1dbc4e4892117be 0xe4c021809f0247 0x27e411f80670826))) (q (q (w 0x62407080d909fa 0x29c48d806d0306 0xf44558045013a 0x292033c1ad023e) (w 0x12cc5b8853d0336 0x1ac673412989fa 0xf451d80df0306 0x11404e80a7035a)) (q (w 0x2ac451d406780ce 0x6b401e818300da 0x4ae022809d014e 0x28ec095812918c9) (w 0x246c0c3818300da 0xf4022809d014e 0x4ae0338039035a 0x2724490852f1205)))))) (q (q (q (q (q (w 0x62404f811b09fa 0x38406f8a3b00da 0x216448d80e70256 0x11404e80a705ca) (w 0x6b408f803d1156 0x48a08dc0670072 0x1b40c4809f09fa 0x246c07080df1476)) (q (w 0x4a4092406d835a 0xe408d806d030e 0x274053891b00ce 0x47c01e88ab008a) (w 0xf34072403d835a 0x29443f14067871a 0x2762de8d9a80db 0x1f8a053c26d15f9))) (q (q (w 0x1b9c0d040e59372 0x46e60681ab17d6 0x14fa08fc31b1155 0x114c29f41239a5e) (w 0xba405886aa824b 0x1c941bb830b061e 0x16c15382a30e82 0xc9c43e891919e2)) (q (w 0x26ea094c045118a 0xba4025412b872a 0x96415383630fc2 0x335439b837706f6) (w 0xc9c43e891902da 0x11ac3a6404b8cee 0x316c29f84e3089e 0x5f66818a530a0a)))) (q (q (q (w 0x1541378d4d1239 0x27e442c81951486 0x23cc43e816302c2 0x18542734183825a) (w 0x245a0cdc3e1191e 0x184113818302fa 0xafc1a18341025a 0x27fc35c830b061e)) (q (w 0x71c35487e10fca 0xd6414982a7123e 0xdec602834b04b2 0x246439b877f06ee) (w 0x12c41c88f310fa 0x114462811f0252 0x3424602404b99aa 0x39c6b486388253))) (q (q (w 0x1fe4187803d02fb 0x21dc15487251072 0x335439b8cf100b6 0x114462804b124e) (w 0x249c28a8c548097 0x198c35041839072 0x33c42f9853e8423 0x16ac2dd869709fa)) (q (w 0x1f8c5288b77044e 0x190c6174215808a 0x84410a421b83aa 0x19342f685a10436) (w 0x144c2258ab88423 0xd640e386b10e9a 0xa9c15184b50972 0x2494678825f06ee))))) (q (q (q (q (w 0x856479887d1232 0x1502091c123166d 0x85210dc44f0976 0x2b8c3bf87370422) (w 0xba40be89d88423 0xddc15382a306c6 0x84441c803d19e2 0xc9c462887d1232)) (q (w 0x84633b8737008a 0xaa42298c610249 0x1ecc3bf82110ff2 0xaa469b412595c6) (w 0x48c10d87208423 0x20646788d77054e 0x60c10887f9007a 0x21f448c8125124e))) (q (q (w 0x168402585ed11e6 0x1f443d9877f0e6e 0x7744e7412399aa 0x47c091891f0096) (w 0x7dc147404b808a 0x48e51d8cfd023f 0x27e415f82430681 0x4960ee81ff0616)) (q (w 0x60e1b389c50d25 0x26a20fbc2451595 0x314410ac9b116f6 0xa3c2bf843e8437) (w 0x2ac417e86951866 0x7dc548812306ce 0x896022804b1242 0xb5c32280dd0605)))) (q (q (q (w 0xcd42ef812306ce 0x15dc4fc86090c0a 0xa3c539891b03fe 0x12c4908663044a) (w 0x3766788293008a 0xc2a091c20d0f35 0x110c308874d16ba 0x13f42dd8ab90b56)) (q (w 0x12d431586950d26 0x29ac09189a90cd2 0x23cc43e891905ce 0x1c943e2877f0ace) (w 0xd2c3f18a5100b6 0x335439b837704b2 0x89c11d811f1476 0x240c66a87371aae))) (q (q (w 0x247c49188c501ba 0x114025892103ee 0xa1206eccf10526 0xd2c11385ab0b76) (w 0x1cdc52883771aae 0x24742a38cd50fc6 0x246c678829301ba 0x24840fb891f1246)) (q (w 0x181206ec0450096 0x16ac2dd84190f82 0x1146ab82270476 0x1f8c5288cd50e6e) (w 0x1cdc567804b1242 0x247c48e854719aa 0x7dc06e89250c9e 0x12c49080451246)))))))) (q (q (q (q (q (q (q (w 0x47e2b38ad881bb 0x24840fbc5ff0519 0x180457e41ff8096 0xa42112c2450b6a) (w 0x1a0c1a58ba7024a 0x1cdc39c8a291472 0x16ec462829306f6 0x49602282450b6a)) (q (w 0x4940ff82250c11 0x248402282450b6a 0x1edc14641258096 0x8fe66a89bc83ff) (w 0x1edc60582738b02 0x323409281ff0476 0x12c4908045023e 0x15ba08fc0dd124e))) (q (q (w 0x1f8c2c089b91386 0x8ec48f8c0b0a8e 0x248c3db828d048a 0x3740258921008a) (w 0x153206ec11f123a 0x37602280dd0252 0x1d34096850909c9 0xb3c241834908e2)) (q (w 0x80430c8617057e 0xefc2c787990f3a 0x23cc48c866b0cd2 0x13f429f411f87b2) (w 0x249408f862b043a 0x1dc43ee898f0f0a 0x1cdc39d873f0c9e 0xa4c41c844106f2)))) (q (q (q (w 0x34841a5836d13e6 0x28ec5bb82070b2e 0x248c46281831826 0x16dc54b85670a8a) (w 0x24842a685d1008a 0xaec696411f8096 0x264a092c0970ede 0x181c30182930b02)) (q (w 0x190c49281250253 0x1284315891b1476 0x24842e886930d2e 0x193c60441258096) (w 0x153454b81d10ba2 0x8745c889168607 0xcd429f84fd0a0a 0x20e439f89030f0a))) (q (q (w 0xd2c1b68379174a 0x27cc3fc84410606 0x153448d85970572 0x492181c293152e) (w 0x4960228a3b06ce 0x22ac09283031a41 0x2a5c025892101ba 0x11408f8241044e)) (q (w 0x13c0a2411f8a9a 0x185c04a853f09ba 0x1e1407980f11b4a 0x262c37087dd0d8e) (w 0x334c39b873d0e7e 0xb9414e832310b2 0x2664628803d0ff2 0x11419388f310fa))))) (q (q (q (q (w 0x151406e88ab1246 0x20e408f8c8d118a 0x323449384411536 0x11044d8404f823e) (w 0x13c1398d92812b 0x12c4908925191a 0x13e54b864f023e 0xf440c848f096d)) (q (w 0x246428885151072 0x2c4a08fc8f310fa 0x312428941458c82 0x29ac1bb803d1072) (w 0x249c0a2892518a6 0x246414c8295023e 0x1dbc45588f310fa 0x13f402589211236))) (q (q (w 0x1dfc39b8cf1023f 0x11044d88ab919aa 0x1f9c3fc414581ba 0x22ac481814504e7) (w 0x5846d2414581ba 0x1f9c45542e5825a 0x51422f87f901ba 0x4920a2c04b1242)) (q (w 0xb044f98241043e 0x12c49080451596 0x8fa181c0dd009e 0xb3c185431d991a) (w 0x22c14c8295166a 0xb9c13e856f010a 0x295c51d81e70e12 0x160418e89250b36)))) (q (q (q (w 0x248c0258921118a 0x26e402d87250e1a 0x37445589030fc6 0x89c120827d9b26) (w 0xc0c0258921008a 0xc0c13e431f828a 0x12c49085d5028a 0xc2a13ec04f063e)) (q (w 0x1d3420587d30c22 0x1c9413c8a55085e 0x33c43f2876100b6 0x15c42b78481072e) (w 0x28ec0f3839305ce 0x24942cd8a570b32 0x21f448c8581063a 0x248448d88c511e6))) (q (q (w 0x1f8c4dc89230096 0x364c49380dd1156 0x514481830304fa 0x2fb402589210baa) (w 0x16d42dd85b907b2 0x16a2027c04f063e 0x13f41f08b3f0c1e 0x19145008695122e)) (q (w 0x28ec1c9823f06ce 0x295c0bd8595124a 0x17742ef8d1b123a 0x182430385810b76) (w 0x246c46280450f6e 0x514491804b1242 0x1f8c52889b9123e 0x3744558903009e)))))) (q (q (q (q (q (w 0x346c52b892484fb 0x12c4628581063a 0x1f8c4dc88ab1246 0x247c13e8d9301ba) (w 0x5140258921009e 0x12c6c98920809f 0x33bc349427d828a 0xc0e094862b191a)) (q (w 0x20e4296811b10b1 0x1a543fc8b4d0436 0x280432287e7122e 0x24642ef8a3b06ce) (w 0x248c48d88f310fa 0x17fc18e89251156 0x51406e80450606 0x24942ca85970b02))) (q (q (w 0x12c490827d0b26 0xc0c2ee831c8237 0x164c492811b0726 0x246c02285970b2a) (w 0x16040a2804b1242 0xe5421e411b84fa 0x13c3f189b90ae2 0x23140f3827d0b02)) (q (w 0x22ac0a2811b123a 0x11ec314404f81ba 0xb7c0e882d91a96 0x46e1f0871e81bb) (w 0xa3412184eb13f1 0x174406e8a3b19fa 0x246c34a869305be 0xf440d8806681bb)))) (q (q (q (w 0x51631184f880cf 0x5840b18a8b00cd 0x46c48b814502ae 0x266448183ff18a6) (w 0x182422083350ede 0x177434483930b3a 0x18ac492891b0b76 0x247c12182270c7a)) (q (w 0x18fc67e828d048a 0x18fc51d8cfd050a 0x114027891b01ba 0x13c326804b1242) (w 0x65c079812e80cf 0x21b403340dd832a 0x14fc561801880cf 0x1fe403f8a6b053a))) (q (q (w 0x263c36387851206 0x110419a876f0eba 0x1cdc39d873d0e7e 0x1a2c1bb88390252) (w 0x23cc48c834b06da 0xc8a00cc62b1236 0x11043b787f913f6 0x246c34b812909fa)) (q (w 0xa4c3b7860880ff 0x3424191837b0ff2 0x1774094c3930b3a 0x18f4492801900fe) (w 0x248448d862b0c76 0x22ac022804f0096 0x4a200cc20700ce 0x1a4c34a841f1236))))) (q (q (q (q (w 0x5ec3ab41299156 0x1c9422082930616 0xafc02d8ab919e2 0x198c09484950c52) (w 0x1a4c2e8869509fa 0x21b43068add1156 0x23140258921009e 0x660338a3b0032)) (q (w 0x32cc094c7cd0681 0x74416c8367024a 0x19c022804f0032 0x19e09483428033) (w 0x18f4455807f1249 0x2e145978c2b0c56 0x248400c836b0bbe 0x66022804f0096))) (q (q (w 0x249c03fcd0910ed 0xf413941258032 0x276201ec1251072 0x295451189a519ba) (w 0x13a2094c8b506f6 0x19a4028801d0c6a 0x64c0cb830d061e 0x1cec3708a29131e)) (q (w 0x246466081290e6e 0xc9c46288f310fa 0x64493804f0c1a 0x4a64928581008a) (w 0xd0c0a581251071 0x20e2092c86d008a 0x1fe439b88771ad2 0x276407387e719aa)))) (q (q (q (w 0x4a442c8125057e 0x11400c8927118a 0x35b40ca4125807a 0x91432a85e88253) (w 0x49401d8b2f051a 0x12c4908019009e 0x51610c8125808a 0xc3c3fc817d1071)) (q (w 0x79c3f3803d10ee 0x1c9466a8737118a 0x11400c892700b6 0x165c48e81451156) (w 0x1934092804b1242 0x47a01ec7b7009e 0x2ae44d887370efe 0x3334481827519aa))) (q (q (w 0x1fe422087b7007a 0x18240258921053a 0xf4025892119e2 0x1b44146404f8f6e) (w 0x248400c803d15fa 0x13c45587b70096 0x35bc3434019808a 0x10ec2098b04807b)) (q (w 0xcec4f888be808b 0x12e096834b044e 0x13e39b87c51141 0x28c208fc4fd166d) (w 0x195c0868109177e 0x2efc32a8296824b 0x49400c41458486 0x620bdcb45034a))))))) (q (q (q (q (q (w 0x13920bec1a5021a 0xd4c3bb88d7189a 0x4b44f8804b0fca 0x9142d888bf044e) (w 0x5f400288c71512 0x10fc1ec802d0522 0x584640404b805e 0xb4017843f0096)) (q (w 0x10ea025c17d000a 0x16c42e8897708ce 0x1d9c46b86970bae 0x5d40d388130f6a) (w 0x231c0b481770352 0x68c0be8007000a 0xa3c14982910096 0x1a920cbc9cf117e))) (q (q (w 0x65c0a6883106a2 0x273c1138293117e 0x5f40968291051e 0x1414503853e832f) (w 0x231c22083d9025a 0x52c4188791087e 0x65c018843d02fa 0x204c3da89b08363)) (q (w 0x11040d88169034e 0x65c018843d0f22 0x68c0be8007000a 0x145455c404b8096) (w 0x1c423b872682d3 0x1a7c0fa8b09153e 0x5a446b4071800a 0x5344188071032f)))) (q (q (q (w 0x10f454484ed0882 0x1434f8031087e 0x65a038c04b02fa 0x232c2208477012e) (w 0xa3c0a5883118ba 0x2a2401882910676 0x1c4025800502c2 0x19343c5419782fa)) (q (w 0x151c2de88d311a2 0x1dd452885af0b5a 0x1a5c60184e511ae 0x10ec022841507b2) (w 0x89c19d8197190e 0xeac01888cd0522 0x2a2462e88310752 0x1c40b0814b118e))) (q (q (w 0x5f4096804b119e 0x2f9c58c4045800a 0x69425780188097 0x5ec0258b6900c2) (w 0x2e741024071808a 0x194127869f039e 0x1140bd8071087e 0x65e32d801880e3)) (q (w 0x1c602280711632 0x35820d8c09b0579 0x16d43008a71139a 0x10f41488b190afa) (w 0x114038804b051a 0x3040d881a28437 0x29c43008a310436 0x10fc21e85b507f2))))) (q (q (q (w 0xa444e6804b0afa 0x1c4022828d1632 0x56c2ba88c68097 0x91c51888511062) (w 0x110402280710096 0x56c45781a482b7 0x1c402582471462 0x42400c415b808a)) (q (w 0xd2c57d41b19462 0x14146258cab11ae 0x69210dc8c71062 0x22fc10d81470362) (w 0x91c518822702f6 0xfc41ec8c4f008a 0x12c0ad843b0b62 0x2e3c468404580e2))) (q (q (w 0x30dc3da82b50097 0x3046368a311026 0x230c0d08bcd0346 0x11244d84071808a) (w 0x6408081a282b7 0x231c03887f282f7 0x2cdc2a085050892 0x204c3da80451186)) (w 0x20c466a877f02f6 0x645e281a110a2 0xe3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682832433320),(7,1026919682631073939),(8,1053922586415644778),(12,1753270),(19,136354878382214),(26,481918149437308975),(27,1139543212648267957),(29,1425454),(30,68726725247036),(34,932345190169174070),(36,109962371203209),(37,1080963972033273910),(39,1855615551587426392),(45,432),(46,544755279439118145865691332752),(51,8633923006042299809964),(52,47193029763942231168648880212066566154),(54,363),(56,819751350187581494),(59,986406529451417754),(63,1024029),(73,13651153631026661179442),(74,1712216),(75,9335115476167445512380),(76,544756790596415182150296567953),(78,563013732679901244),(83,1067482316853862573),(85,16617236399593237087901235419493253126),(93,134700644655253),(97,103366643605651),(99,1080985420496978064),(103,26391433527310),(109,8117409665079062012051),(110,1012721392766761445256419581966),(114,359),(123,1117019163707097209),(124,8928940288138948984946),(125,968367938397724810),(126,8929160991461878939726),(127,981897978128842833),(130,5111707026057354508643886771110033),(131,824254949747777674),(135,118209782210714),(136,8634121175970641477738),(141,486447589735653418),(142,1810649),(143,1810520),(145,2271889873848535090615370587144226),(146,532370740890183562307117965366),(148,2080587790),(149,896279554946818086),(151,123615100178952994481725446),(156,117570471193471488694116358),(161,549957784193497929607120731413282958934050),(162,6899902034917157167243),(173,5906227217),(179,581900130816564151434351984796),(180,8389263389),(183,1035945575932575878),(190,100066229698695),(191,122406174417886809864421391),(192,1414162721406165018),(193,1139540460647653546),(201,157232243359766),(202,157232243359758),(203,1892534),(204,9335169527061702738093),(205,7343088965789655503642497999257626),(207,599211341913680401271933157490),(217,114363102224523),(218,80273610948643),(223,91819019944070),(224,94018043199622),(225,842257802512646278),(226,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209362531),(240,2089335797133173826439968242941962),(246,10846928735012546469894),(247,2069053383298060412922936460328966),(248,10847144912192706764806),(251,1085497817961980074),(255,1433770),(256,3187027),(257,1035937327380496551),(258,1035927981128999046),(261,626472622208523650349258932396),(263,3416427),(264,1657393389933256721),(266,132502963298392),(267,3959816221),(268,15637799081),(270,1139544862318485724),(274,8892389113699277168815),(278,1139544311153205436),(282,163425616307353245215308726278),(283,10994736874783114616842),(284,10994736881380184383498),(286,8892389114796842541224),(287,8121122920),(293,1753274),(294,1053937981860438154),(295,1053944578930204810),(303,8121098328),(305,1053939631262097546),(306,626472622208528154501192302766),(308,130305752514731),(309,1139543210836074669),(311,517972787932512298),(312,130302598029450),(313,14362476591),(323,96218677297201),(333,66528037625944),(341,2271877479334687806636249575604240),(342,102816082665617),(347,1121528812594897041),(352,1139543212648169648),(357,1010267275345448851108805279782),(360,11289668611578937106450),(361,11289920815357093109778),(366,1094477526070542490),(368,1089973376620331187),(369,1089971177462849682),(370,86446276740223405772636207),(375,5132048865247069985325532231336082),(376,15385107008019447037972),(381,1139544860908789941),(383,134706416558269),(388,1117024664419754118),(396,139104060121269),(397,925743),(400,136351858475160),(401,21475221521),(402,9150427335406357004440),(406,1855549574715605080),(410,1085492868750647503),(433,2515266397298923014271456770277404),(440,76473450448211049077776560),(442,21476286524),(452,14794739153262386675778),(461,1468216364308684806),(462,100957333674368742474727496),(464,139102986403949),(480,1121528814205984944),(484,132506990485703),(485,7416487435122425118868),(489,9335137998015148269772),(490,132505044328583),(493,57491443542417847953778846112267059206),(497,8634067138824709456076),(500,13355924648406880313355),(501,12175328513094859710474),(502,13318999609771288756258),(509,1058470171944280203),(524,1139547610761617589),(526,53199082463666751790989448),(534,12322906976431257542726),(535,1504246261309063182),(536,10604183582),(537,1504245711217672206),(557,1139547611097399503),(560,13356379571894910541866),(561,1085494517279621265),(562,21476384816),(568,1522266157712302098),(572,1080984321253335152),(574,599233709255209296722970951818),(589,1085489020795486384),(594,66499000730108219589451930),(596,977399330599723210),(603,15052993573043099418649),(607,297135835857880420980431011864),(609,1026940026482163865),(610,1121521666105204940),(617,136354006220952),(618,1139544311085883549),(619,1117012018358452376),(624,1558296054712647754),(626,1558296054712582170),(627,1558295504352788506),(628,282270278373146871828672757766),(633,27808651491857247890653210),(649,15052993575241854238749),(652,9335142492817742848157),(653,1026942225773822109),(659,511805451490984387251145705099331652354082),(660,1085496717980590253),(661,118208171557011),(665,7505115550093248009750285254524978),(666,12765709898993713274909),(667,43433863667734),(669,193520221225040),(670,23623073880),(671,23623073872),(672,23623041104),(673,9298086821201158496334),(676,194620672491619),(677,194621209395299),(679,1117027414004367540),(680,1859799),(681,136355079839911),(688,16175112400),(692,114852565094406983399596124),(698,6107562013),(700,128106460790951),(701,139100838338653),(709,2535600816102142132265419658395682),(711,13282160193960348811304),(712,13282196226605859799080),(719,1117020816129196200),(721,71031291808897980798419078),(722,7708172341677700124820318760296474),(738,1067478470241165512),(741,14905473674646081077292),(742,4103505916690493054526937070523963172245274690),(743,13429788193594314162220),(746,1085496717980573866),(748,9335169527061703000269),(749,132505581248713),(752,14631231578),(754,1135039063399416012),(755,1080994218401956012),(756,623996742093032377854448730280),(757,9298240006267967209642),(764,911198831170329092483483123760),(766,62129386946608),(773,1085497266528452713),(783,1058466323049865370),(784,68727060521007),(786,8633918497494601515146),(787,131951059410991),(803,131955220938833),(804,1139543211641249949),(805,76473708765672976156090523),(826,1548319),(838,1693422187489157224),(839,9335137990317962666160),(846,203417369329699),(847,1053944579131490442),(848,8053940323),(849,14499438098204019736582),(851,3288653839),(852,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,14020088508102268911676),(858,13577366650333239574576),(859,3449191),(860,3514655),(861,3547451),(862,127008023109834),(863,1630433368712503394),(866,1582191371073917348503010435743750),(870,3186967),(871,14462490561363849658374),(874,3514649),(875,3547417),(876,21475172369),(877,1085485721589465289),(878,3416349),(879,3514653),(880,3383583),(884,3547423),(885,14499591230488700059682),(886,277331515939561726010775109666),(887,2515266397298923009767857142906908),(888,14499591248083033849922),(889,3187043),(890,990912328437588107),(891,3186983),(893,3350823),(894,120407194779795),(895,3186987),(896,76473192009122789901680778),(898,1080963428250878096),(899,74962293209726508034818248),(900,463901001343385614),(901,24181431311148993462222862),(902,3547439),(903,626472622171585122908306514120),(904,3186995),(907,3350835),(908,3187015),(909,1085496717980852429),(914,3547447),(915,139104060407989),(916,2028404386284037923462673126735878),(918,1441290984818966576),(920,129207784136843),(921,7859263338288086687922),(922,80273610948709),(928,3547457),(929,3219787),(930,136354006221005),(931,14647165200672710262850),(932,3285329),(933,3318099),(934,14942313105852063088706),(935,15052993570294320398402),(936,1035908187906162790),(938,1837511533753065478),(940,1089951383434608754),(943,3481935),(944,3514703),(946,1080944184179867760),(949,6899798441129537486876),(951,1085492868750647441),(952,3383643),(953,16107880495),(955,3514715),(956,2515266406971510306941989988876316),(958,1116972981198831736),(962,3514721),(965,623996742093032377856596467912),(968,129207314800838),(969,129206509478033),(970,193521630511121),(971,247725469376651278),(976,1058466323519627465),(977,6715263390866586460175),(978,106394770402113085169139856),(979,120410617782426),(983,71032804635591001771688075),(984,1026919683100868776),(986,100061531258905),(987,177),(988,21475319837),(989,132505111232617),(990,68727597850712),(991,8486466158036507517062),(993,2454431560583041301546289728946210),(995,14020088512500852293692),(996,50583642456090),(999,73148646126798443791212718),(1001,68727262249052),(1002,14955417426364607916704153666395979791),(1003,13825409102),(1004,16643981366),(1005,132503433502889),(1007,1085468127255675049),(1008,420),(1009,424),(1010,428),(1011,385041),(1016,6973711533054328791094),(1019,109412029908202684592807978),(1025,86447494243346119557873678),(1029,1116978479696125980),(1030,711652312129151006),(1032,1062978718233125003),(1035,1117024662808887388),(1037,9298140900131283918875),(1046,10402127894),(1047,6936818045462168944774),(1055,13208413748962376736809),(1063,68725584314442),(1064,6715331001493094449206),(1071,96218408771723),(1078,189),(1079,11585073225236054728730),(1081,9150404803113427607606),(1083,21475860509),(1085,139102985855064),(1087,13356005721448725102666),(1089,1121528813870252208),(1091,1058448728716075162),(1092,80273610948654),(1094,11812593707),(1096,9335151511563212128460),(1098,15089999657227509891106),(1100,563012083009781840),(1102,1121528812259319953),(1106,117269494126185788209430562),(1108,1058448728715944075),(1110,139102986346675),(1113,123615100291544634567647238),(1114,21475860533),(1115,93700606493217123155705906),(1117,14315123789751940145186),(1118,122407096840658888262115334),(1146,539769061058762446553242501160),(1156,927840490828922958),(1173,1116994972370542650),(1181,1035926881885814886),(1191,76171477310752275358351477),(1207,986391685037965469),(1208,1139531116342124698),(1209,196819561537571),(1211,13893189833),(1212,1612398074985767010),(1214,12765628834200219279389),(1215,1117024659184681049),(1216,50031738740758),(1217,1139543212648267893),(1218,86447346669393529881427990),(1219,113813212446865),(1220,3547184),(1222,102816283074587),(1223,3449209),(1224,3088444),(1226,132505044304017),(1227,66528238862424),(1229,193519952723999),(1231,12765628834750780792858),(1232,481935743771074586),(1233,8389328925),(1234,2080555022),(1235,50029859676174),(1236,8121024600),(1238,68725584298015),(1239,76473708761182573486997692),(1240,720976),(1241,3383611),(1242,2028448957264014187371642338213922),(1243,8121122904),(1244,3481959),(1245,517972787932479526),(1247,270242369075757070),(1248,13429788193594314203180),(1251,2292159898610926742703633380810786),(1252,1026937277300465809),(1253,1288061931101593622),(1254,11745444009),(1255,129205167055014),(1256,11142297321521979711530),(1257,120410416455878),(1258,21475762223),(1259,1080983767806247005),(1260,3691397142),(1261,1080949679992578107),(1262,87971601784967),(1263,1558314196654440474),(1264,1288079525166702606),(1265,114363102093451),(1266,3375152),(1267,981898531575742554),(1268,1117027414004408500),(1269,1441220604195102737),(1270,1288059732078305294),(1271,2170465435547780508135207559380998),(1272,32989308600346),(1273,1139543212648366288),(1274,7490080713748104462364),(1275,1139543212648317130),(1276,117657543196806),(1278,11585037196439035723823),(1279,3449143),(1280,626472622208528145703354466485),(1281,563016481593065532),(1282,414381199403401242),(1285,3416379),(1286,1080962878159519856),(1287,1134987379708313724),(1288,6862904954082770862138),(1289,8523382168583667310797),(1290,1139531116141191322),(1291,21475319861),(1292,3481903),(1293,118211393175703),(1294,483357),(1295,87421443293329),(1296,1657386792527913033),(1297,2080587798),(1298,102815746965565),(1299,1859767),(1300,3383607),(1301,2629943),(1302,16980418780),(1303,2547999),(1304,819735405792378934),(1305,32438948806682),(1306,463901001410535438),(1307,1139536064883155144),(1308,3416445),(1309,117659825176744),(1310,14315123807345938333762),(1311,16980418748),(1312,1135006073687965820),(1313,117570471175457090184601610),(1314,720663362091032723),(1315,842261101920067731),(1316,120409073901718),(1317,842260551895662682),(1318,102815008735371),(1319,43432789852177),(1320,3481963),(1321,3416411),(1322,14905419600110645796898),(1324,76473450479740094089068732),(1325,1657386792527921231),(1326,138548934582331),(1327,8389001245),(1328,1035930179346415677),(1329,1089973374874959933),(1330,13208413754460270542886),(1331,9298244509318241714379),(1332,927821796849270862),(1333,193522167308361),(1334,851283146058317978),(1335,8633787858466026315806),(1336,15906234541),(1338,9150670557827942449320),(1339,132505715417264),(1340,102816485294234),(1341,131955691233424),(1342,13208332681418425950255),(1343,8389353560),(1344,94904624852840719457837085),(1345,972895730300797011),(1346,76472970792329436844384458),(1347,3449203),(1348,1053962173465280650),(1350,76171219020309195453202601),(1351,968361341596418201),(1353,8634062630277010899082),(1354,1085497816217338033),(1355,16242229475),(1356,103915594293418),(1358,1711436585663037499),(1359,819754099772031030),(1360,1058466323385409671),(1361,13651108582383788974135),(1362,1139531114798727325),(1363,13208413754460270772294),(1364,94904624852840169098043423),(1365,16107061360),(1366,14429339750),(1367,933990),(1369,32989308665882),(1370,517946946456313882),(1371,12765561280205473407007),(1372,753744),(1373,2028404384168011861222355525255174),(1374,1089975025887764626),(1375,132506990485680),(1376,1693419988063027285),(1377,206716307144729),(1378,2621629),(1379,9298275992726473170974),(1380,3416435),(1381,1139543212648317098),(1382,8929210537655454359691),(1383,2621617),(1385,16644890744),(1386,16643981414),(1387,2039910),(1388,983142),(1389,2039922),(1390,983154),(1391,933942),(1392,14351864145614343323654),(1394,123616539322239865447612450),(1395,8892267487368991449233),(1396,8707921672962785812686),(1397,307042983687456028022492430370),(1398,68916704763853643288092819),(1399,114363102060679),(1400,1288072926217846801),(1401,12685009069),(1402,9150639005139001606187),(1403,9335079442422691348680),(1404,130305953980587),(1406,129205167063215),(1407,981886983818403975),(1408,132502896615594),(1409,1085487920612253835),(1411,517946396431851546),(1413,111830102944390724457275474),(1414,1712220),(1415,87971601817739),(1416,990912328639144083),(1418,7600878300365559554063),(1419,76171182131347190535807123),(1420,1035927981598785670),(1421,8633913996643820191879),(1422,76473450479738995181469900),(1423,517249969260297448407461202620828797698114),(1425,76472970648196653763477643),(1426,73146911988722182323912850),(1427,2039994),(1428,13873392834413327229032),(1429,626472924366164552817562976456),(1431,132503701938349),(1432,8929066404872709161106),(1433,8389091376),(1434,29922832695026112912244742),(1435,753752),(1436,9335169527061367455956),(1437,103366642786331),(1438,544757697290793403921059741836),(1439,481935743771099215),(1440,1062978719844114637),(1441,7383693401798483610300883088785451),(1442,6899902026121131114550),(1443,34458075586179676921987090),(1444,111838108835827811588194388),(1445,7583793199),(1446,1139536064882999453),(1447,1085496717980950733),(1448,71032730812578761746538634),(1449,193521630543951),(1450,1630361895557636173),(1451,1094478076094660755),(1452,1026919682631098536),(1453,626468388938756412872705859722),(1455,563012083009732650),(1457,8892393618398818992328),(1458,8929215044004330725581),(1459,842273747645841542),(1461,1338782651207984607975840436797446),(1462,10215804678950112822160356924273177021203743819307332139276236253135757384),(1463,20106703344296274342267210407799521314),(1464,125359158403281),(1465,21475860539),(1466,1139547609687875765),(1467,8929070911221921120426),(1468,63779392733266),(1470,87971601760283),(1471,1089970077414260850),(1472,130306826453197),(1473,1026941125456904346),(1475,87421711761553),(1476,623994928667413969166757707983),(1477,1058466323519676623),(1478,71032730817082911062605962),(1479,7584022607),(1480,1103511116020621519),(1481,491568),(1482,8412701696994047139994),(1483,13651153627726985224245),(1484,76473708738656327737770163),(1485,109413622153383),(1487,8117414157133615882380),(1488,30226244894692669781499910),(1489,15089945614031377539106),(1491,103366643761299),(1492,11745411121),(1493,118211460325511),(1494,9335079442422691332250),(1495,13651113095330338922551),(1496,1396179110094872614),(1497,1103514961828012178),(1498,9150670557827942441133),(1499,120410952949907),(1500,118208171548817),(1501,98416425255046),(1502,70730646787499311108415622),(1503,8929066404873044705419),(1504,96217066455174),(1505,7933036814229268979851),(1506,118208238706823),(1507,9298240006262598221958),(1508,968361891486474387),(1509,1135026962529230864),(1510,120407261962379),(1511,1058470171944542378),(1512,11031603344631304355874),(1513,1135026963468754974),(1514,63779392602162),(1515,26391433527334),(1516,1396179110363324454),(1517,1441290435331063855),(1518,1504264403250921486),(1520,1139531115805270173),(1521,1089992620221554834),(1522,117657408249903),(1524,13651113095330943262770),(1525,87421443252359),(1526,129207784546474),(1527,927828394320977935),(1528,59485062437019639940388342522091995207),(1529,8855274911783164182555),(1530,1080994218401956011),(1531,68723436568618),(1532,168798665395774055638519414805783537401862),(1533,986376289995923603),(1534,8707800051580771631158),(1535,6899875013319594303622),(1536,8412526042313250930856),(1538,175937632559279),(1539,133055739748507),(1540,9335169527061367193780),(1541,9298244509318241452204),(1543,986399381686542483),(1544,102816753819818),(1545,76473487157030168680571050),(1546,9335169526511208620205),(1547,102816082665626),(1548,138548934844507),(1549,981886983817895994),(1550,1139543212648366256),(1551,4746529559774594979481672800354320),(1552,118208171556999),(1553,986391133402144811),(1554,73146948904731627220058258),(1555,138553096110173),(1556,9298276038911934242894),(1558,8486321992267675230262),(1559,9335151511563211866284),(1560,1058470170803527855),(1561,128657693171867),(1562,1139542662825058485),(1563,96768768532615),(1564,1450044),(1565,65289410570967669760229521),(1566,12064621012759039246370),(1567,1139544862318485692),(1568,9298212923639857995875),(1569,534855083523260583858530238600),(1570,563016481593065501),(1571,990912328639144093),(1575,129207314809039),(1577,136353804386393),(1579,12282216478),(1580,129204428857483),(1581,6107537434),(1582,1053962173465305226),(1583,6936818041062713122950),(1585,1080977172481056822),(1587,8486344547104015343750),(1589,11584825526706189361181),(1591,120410617364573),(1592,13208386729564038815782),(1593,1058471271456170138),(1595,1135020365459718225),(1596,927827294809628700),(1597,16175112368),(1598,626466576730762747728709083290),(1599,954879131560116373),(1601,9150675058121249792105),(1602,9150639029324163661929),(1604,1116991675178483832),(1605,1058472370632253579),(1607,13355924648408021327914),(1608,8043492070650799120522),(1609,87421711753363),(1610,1053944579131260967),(1611,124806650757288),(1612,8412557571359201657000),(1613,1026919682631073959),(1614,9298249016208954138736),(1615,9150404784419448447030),(1616,1693419988130340967),(1617,990912328102273181),(1618,856730678146176996341057290266),(1619,132502896590993),(1620,68916852234211894783967389),(1621,27808651491857247890653213),(1622,10884029392041627942946),(1623,120410617364555),(1624,1396179110363324438),(1625,1139513522210095258),(1626,846779546028318867),(1627,309515236398254127625273671714),(1628,8486430115490425069607),(1629,981870484633411611),(1630,8486484121854260568154),(1631,8929151952371149299727),(1633,8633913996085943459883),(1634,8043483057952845250653),(1635,711654509138894875),(1636,1630433370859986986),(1637,9150620988537844391975),(1639,175929444237359),(1640,1135007167763120182),(1641,963857191339941903),(1642,413),(1643,14942425704639981224002),(1644,6863008500583537827867),(1645,102815075917981),(1647,896344759624742151614636867626),(1648,747805852612901954708832616486),(1649,15053106169082238533698),(1652,10847144907794660253719),(1654,1666447868389384290),(1656,48),(1657,1914089222441812010),(1658,100617126535303),(1659,1396172513025007638),(1660,1139540462795194525),(1661,12987624833859011608668),(1663,491551),(1664,11812519982),(1665,416),(1667,594245071879327059109264850984),(1668,321),(1669,60),(1670,1024059),(1671,1135035763588415581),(1673,1080983771161509969),(1674,986403777450582091),(1675,1049464069583937707),(1676,856725236208822013031818412063),(1677,108203104088588605979025455),(1678,113648177709826069249294394),(1679,96768768655403),(1681,8855491099955487432747),(1682,1089984369185931345),(1683,1135043455740772441),(1684,109412398870107956041179215),(1685,9298276038914215903320),(1686,1139543212648112304),(1689,1499256),(1690,13208765039629923311714),(1692,563013732679901276),(1693,114852565094406983399596061),(1694,87421711687819),(1695,1080977170870444062),(1696,8486322008206566809616),(1697,1360149213027319846),(1698,16107626608),(1699,1523895),(1700,851206721006551054),(1703,132502896582791),(1704,9335169515515353694236),(1705,968376734893449351),(1706,842269349062525062),(1707,21476270250),(1708,8855473083357954695207),(1709,2515308499047396165929477815418908),(1711,193520154042445),(1713,1288061931101593614),(1714,1012654900665982928595003195398),(1715,16617236416925606785221221818539524102),(1716,842260552030011537),(1717,353),(1718,287),(1720,36558171682014199202284711022618157201),(1721,481917599077490714),(1722,1548336),(1724,70730241049204429214081162),(1725,8412557569709665632395),(1726,9150638968851158327395),(1727,132503030800430),(1728,16980541660),(1729,995415378242396298),(1730,8929070911222122463402),(1731,11812552750),(1732,8855274888140710928435),(1733,11409866798),(1734,14315231909132372639788),(1735,1288055334031802385),(1736,886438214855515747064765530159),(1737,16175136976),(1738,1657386792527724561),(1739,371),(1740,63225878470678),(1741,68727262249020),(1742,335),(1743,1085497266461343889),(1744,4026916881),(1745,1558357077675171866),(1747,7674638256168789745799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4428289a1119d 0x287445f8161118e 0x1402288c30aa2 0x6408681a5025a) (w 0x1fcc3da815a82f7 0x6c60d381a91026 0x114461817b1062 0x6c4461417b80e2)) (q (w 0x692022c071008a 0x287445f8b45024a 0x640bd80451062 0x234c32b88c4808b) (w 0xf61a9803c80e3 0x28f2092c62d0fa5 0xd220bdc44d08a2 0x54c3b241b1862a))) (q (q (w 0x30d4105421b829e 0x9f61a984f2848f 0x23a2036c06d0b5d 0x2c92142c9310282) (w 0x146214bc8a90492 0xabc01d42d989aa 0xc0e1668a3285bf 0xc566588a2b16e5)) (q (w 0x1aa218ecd6d13c1 0x6445218331069a 0x16c35d872913b2 0xc2c1948376863f) (w 0xfd43d743318412 0xfe01f812686d3 0x27ca1d5c1ad1875 0x25da10fc2c1043e)))) (q (q (q (w 0xdb467c43c587ea 0xa3410989ce878f 0x26c04c4213848a 0xf3604684328133) (w 0x1ec21e7cb710935 0x1f7c14482af855e 0xa7c35a43d185aa 0x284133824c87af)) (q (w 0x107e12183d087e3 0x2ae2219cbe9125d 0x9142da446797a6 0x68406081a288e7) (w 0x11ee0188a8888ef 0xeba247c6530f15 0x143df449b8cbe 0xaf630082bc893b))) (q (q (w 0x10f225dc6530611 0x10f2265c43f0822 0x14745b242038406 0x133e0ea8c12899b) (w 0x274a26acbf50bce 0x11d45d644dd8752 0x166c30444e3871a 0x42e08581a489d7)) (q (w 0xe40d744f382c2 0xea27cc0a30142 0xdb44b7451993aa 0x14be0ae876a8a5b) (w 0x1762120c2410ba9 0x2c6bc45318a3a 0x15f60058b5a8a9b 0xf3a053c0a708e5))))) (q (q (q (q (w 0xe4427143cf98f6 0x164e2b0870689c7 0x48a04bca3f012d 0x13542f241238ab2) (w 0x16561c08d6689ab 0x35c22cbc15d1af5 0x2c14b4599835a 0x166e0dc8bf8852f)) (q (w 0x325a07bc66301ed 0xb4a1b5c36b06ce 0x171421d459d81e2 0x5a441c45b792ee) (w 0x22b43d845c5924e 0x181c68b86028bab 0x175e5f685d315d2 0x215c482814111b5))) (q (q (w 0x17962248ab88bc7 0x2c72241c483168d 0x2e3c4b245d78bae 0xd8447745e79226) (w 0x48a2ffca5d1066 0xacc15741238f86 0x13dc5f184fa855f 0xd4c166896a8c03)) (q (w 0x23a2301c333066e 0xacc275460f888e 0x15042228ce289d7 0x96c0b946238a7a) (w 0x1d3c36586b101aa 0x177434b40d58712 0x2a220b9cb4d0726 0x194c00c425b800a)))) (q (q (q (w 0xf8421746298ca2 0x4d466388328c6b 0x20da31cccbb11be 0xa7410b463b86a2) (w 0x18fe66c88c68c7b 0x17ea320c6271311 0x2fc42b64643853e 0xbee17e82fa8c9b)) (q (w 0x26c463c850501fd 0x10342d440ff966e 0x106c44142fd880a 0x148c11643c18782) (w 0x239c2a388e4845b 0x106e61688ce881b 0xa4458c803104b5 0x148e11789d084b7))) (q (q (w 0x19565c587a10725 0x16e2338c3bd0155 0x1e7c2c846738aa2 0xb0410f82ba8d13) (w 0x1a2e38182388577 0x2c72352c4fd1571 0x2ae2355c5d11682 0x16044bc46c7888a)) (q (w 0x9bc2de89588da3 0x1edc14746e38b5a 0x9fa373c1fb0dcb 0xd2c1a2822719a6) (w 0x16c386803b1726 0x1f9435c82e50216 0xec5f286e70076 0x2e4434a42e58dce)))))) (q (q (q (q (q (w 0x158c2db833b146e 0x117c2d985b91712 0x313c1e28601152e 0x1c1e32c83f50cba) (w 0x28dc32c82ef15ed 0xcc0fd851885df 0xce62981030072 0x1d0422089211362)) (q (w 0x116451b8b2b00b6 0x146622e870708be 0x1c1c28c843505dd 0xbbe22c845d08be) (w 0xbbc55c84fd1459 0x328c2e242ef8882 0x194c019892088b3 0x1e142a0805b0e82))) (q (q (w 0x117c22c84350fca 0x110417786a50882 0x98e13183f08067 0x10f401587b70149) (w 0x98c5128b4a85df 0x1b8c5bf42638076 0xab41588227183e 0x14cc1318291051e)) (q (w 0x294404882bf05aa 0x19746818ac90fc6 0xa3c158832484c7 0xbc1318625062e) (w 0x194c21e80310056 0x98e32c82ef035a 0xf6413183d5091d 0x1c1c32e81570c02)))) (q (q (q (w 0x98e17280330cb2 0xf54329878b0875 0xd8442042ad8cba 0x28b42ea42b192b2) (w 0xbbe67a803a85ab 0x33c43a0829317b6 0xcc13182ad00b6 0x98e00380050e0e)) (q (w 0xa4401d89d51241 0xa4c27c807304ce 0x1401984f319e2 0x16c3a08263099a) (w 0xf1a133c659000e 0x1c1c1338aa517ea 0x196413184cd000e 0x9c43db84f884cf))) (q (q (w 0xf54329859305b2 0x197401984f304ce 0x98e1318007000a 0x98c0fd81f90405) (w 0xb94003865d0066 0x7e6320805a8067 0x9cc01d42038076 0x140c09242638dce)) (q (w 0x10042e8892704cf 0x245c2c985bb082a 0xf5421d89251246 0x117c32c8033000a) (w 0x197401d877304c6 0x2c6a019c6530dce 0xfe44084263800a 0x9ce0028c6684e3))))) (q (q (q (q (w 0x2ccc55c85f30079 0xab621385ac807b 0x49216cc1d10e09 0x33543bf853b0bde) (w 0xc963de884885cb 0x2d242a488950139 0x32842c687e1150e 0x80466a87c50cd2)) (q (w 0x338c66b8a3d0f1a 0x143428883250972 0x20d4415883d1832 0x806424862d0cee) (w 0x16342c582e90285 0x172431686691942 0x49454385c70e9a 0x20ac41e87e11406))) (q (q (w 0x1f143168d39106a 0x212425a84b919aa 0xb9419641438402 0x18b4100814319aa) (w 0x29c2f541439092 0x434084877c814f 0x165c1218a6c8403 0x194400c42e598be)) (q (w 0x6f4647888e864b 0x196c125432d8372 0xfc668688ec878f 0xfe60dc81bd0b55) (w 0x33a22cc15d0eb1 0x914053445d997e 0x2fac22c81a0814f 0xda45c64459948e)))) (q (q (q (w 0x1f8c5288460891f 0x2fec5e6875888c3 0x22e227cc9dd099b 0xeec09145198636) (w 0x26a41768259091a 0x102c6858cf1136e 0x225c6b5853d0a82 0x209428c84bd11fe)) (q (w 0x12362908ca28247 0x2b72091c12315b9 0x11143a7453b897a 0x12dc59b89b109fe) (w 0x162e3f287851abe 0x139a2c6c29919e1 0x1ddc09d8a230166 0x1ac20045c58fca))) (q (q (w 0x181c0d685dd0146 0x14144b588470582 0x117c21d84d90a06 0x1eec6c845c78246) (w 0x22e41d389550cbe 0x313c4ae8923072a 0xd1a1d3c45f087a 0xd9416b86070b62)) (q (w 0x1ac3ac8b7f0802 0x28c01c804100de 0x211c0d68ae7014a 0x1394475812d026a) (w 0xe9c49985c7156e 0x10ec1ec8cf10526 0x1adc3f287770246 0x14644b1845f0fc2))))))) (q (q (q (q (q (q (w 0x10643681868073 0x28a1d3c1ad1b4d 0xe9e1d3875900d6 0x110427e804101b2) (w 0xa4c3c289b10a7a 0x654096805b1312 0x22e401c8911011a 0x48c0d687e50d72)) (q (w 0x3843b783a68b8f 0x3860d6894701b2 0x225408284810e9d 0x1b1c4b5834b0886) (w 0x146c5a68d0b1572 0x3841d5804109fa 0x251c0d685c70966 0x39c28c89630246))) (q (q (w 0x262414c82930a6e 0x251444b805b11fe 0x24440468195025a 0x1f9435c88b90072) (w 0x34c1ac80688083 0x1d3c2898a550d82 0x110c09786ad15c2 0xf3421783b30046)) (q (w 0x4c40578295011a 0x1a1424580d480d3 0x15ca069c8b506c2 0x1f3a06ac2830b4e) (w 0x3540f388d30cbe 0x34b4231895d12aa 0x109c069896b146e 0x2cdc55c86c70886)))) (q (q (q (w 0x13dc27d84fd092a 0x24cc475806907b2 0x10442381351ac6 0xa4c14c812d015e) (w 0x23429b8989032a 0x28e439b80391222 0x1ae43b086b71432 0x340c66a805b0dbe)) (q (w 0x225c3f287e10fc6 0x22e44a3894511fe 0x258c0488123022a 0x1f9c40240398a32) (w 0xe645c80390083 0x1a615d826b0331 0x22e2048c3d913bd 0x3e40cf40d38fce))) (q (q (w 0x48c5f581ab1a7a 0x211a06ac03910ce 0x34c40280d50aea 0x2fac26640d38882) (w 0xe443381230356 0x219c27c812281c3 0x41606989330072 0x23ac5c98c2308b9)) (q (w 0x384402829d0c7a 0x211c45c80d31266 0xe44338105034e 0x3e40d241158246) (w 0x13f40b086f501f3 0x11045c98ab914c6 0x24cc0708805053a 0x4140d388b901a6))))) (q (q (q (q (w 0x454091803910ce 0x211c0d38cda81a7 0x48c1a9836111d6 0x2012082c03910ce) (w 0x342a08ac0e11b42 0x2a044754105820a 0x35435d8459108e 0x20144ae805b0356)) (q (w 0x48c149829d0582 0x25ac069803910ce 0x2d2c4b18933020a 0x22e408a8b931172) (w 0x4141d0896a822b 0x4be27e81150696 0x10645c80e10081 0x48c1a281b301f1))) (q (q (w 0xd2c069803910ce 0x14146d140e1822a 0x4b40a588470876 0x34c01c886701c2) (w 0x1043f287771266 0x324c587875881c3 0x298c07cc1a713ba 0xe4433812301c2)) (q (w 0x116453140e1822a 0x219c09181ab01aa 0x18d201cc1150072 0x24cc4888d25197e) (w 0x22e43f287610072 0x1064ae80e10082 0x27cc61f866f00d1 0x1ecc097864280d3)))) (q (q (q (w 0x258c2298cd51572 0xe4402804100d2 0x4144b581150696 0x2aba01cc8b901a6) (w 0x43449140418ace 0x1d64084892280d3 0x14172406980d2 0x1a40ae8039128e)) (q (w 0x44c32d827280d3 0x1a4002800b0072 0x356232833e81a7 0x335439b80d30626) (w 0x90c14682930522 0x1a4433882d0072 0x2eec06a40d381ce 0xa341488293005a))) (q (q (w 0x33545118737025a 0x213a06ac0e70072 0x11841ec85c10906 0x11044ae89450876) (w 0x24cc53f89ad0772 0x357c2418b3e81c3 0x140c1dc80e11222 0x251449989ad14fe)) (q (w 0x38666a877f12ba 0x1abc3b1807908a9 0x1704245874f0de2 0x16b434286b30772) (w 0xf641a58b371572 0x10945c18c5f09fa 0x225c070854d1622 0xe44a3894511fe)))))) (q (q (q (q (q (w 0x2a406a822712ba 0x34c3ac80c50182 0x1f8c5288cd50fa2 0x39c51189a500a2) (w 0x16b203cc06910ce 0xf644b18ab90be6 0x2c4427d837109fa 0x211c14981351266)) (q (w 0x317c1a5836d1726 0x288c528807912d6 0x1d6406080c50fc6 0x25740738039128e) (w 0x219c06980d5044e 0xad44b1407980d2 0x2bbc4888d2516a6 0x1dfc01c8ab90882))) (q (q (w 0x16ec39640c599aa 0x13f427b83d90b5a 0x1cdc528812d018a 0x39c66a87e31446) (w 0x34c06a822712ba 0x30dc149806910ce 0x10b2070c03900f2 0x28f40ed8445072e)) (q (w 0x2444570878d00da 0x140445e84ff09be 0x225c4998a890276 0x1d844ae894511fe) (w 0x19fc5c941058fca 0x25ac1ec85ad0227 0x13f408280e109ee 0x314528812d00a2)))) (q (q (q (w 0xa4c3f18a23134a 0x1e4009802f186e 0x89c4ae80e70072 0x1a443380d301aa) (w 0xb601689ce80d3 0x1d645dd80c1110d 0xe40698069005a 0x1e6223816880d3)) (q (w 0x3065c9829315f9 0x2962062c3710439 0x25c30340d39a5a 0x19454440d5957e) (w 0x19462e40e1887e 0x2092082c3af02de 0x359425b41158a76 0x1a443158ca08247))) (q (q (w 0x25a464185f70b76 0x33543d987e1131e 0x2b6c4aa8ab909fa 0x2254685412f8082) (w 0x26c41df8ce30277 0x226410688ff1572 0x25ac66a87b30d6a 0x225c4a2895d025e)) (q (w 0x71c1aa88ea825f 0x17c4341825915fa 0xe44a28897041a 0x1ecc08985fa833f) (w 0xdda089c96b19aa 0x1cdc089819f0cfa 0x335c0978cd50fa2 0x25ac4a28ab911fe))))) (q (q (q (q (w 0x17dc33f8d0a8227 0x33543d98113033f 0x67a089c96b1572 0x1ecc4b58113077e) (w 0x44e55c89b119aa 0x25520cfc4b915b9 0x25a42e681ab8082 0x1ecc4a288ff15b6)) (q (w 0x67c33b85a119aa 0x44c4d88ab90912 0x19bc10e4113825e 0x2dcc475412f983a) (w 0x1cdc0cfc039180a 0x310c56541b399aa 0x2ce42a882210946 0x4bc2cf822318b2))) (q (q (w 0x34b410e81150cb6 0x6cc4b58c1d0ba2 0x26c425980391246 0x44c4b18ab909fa) (w 0x4be2c08b28822b 0x15ac2038b6f0615 0x19a444685ab0b5a 0xd2c12c86950c56)) (q (w 0x23fc44b8cf106ee 0x1f844ff898f0072 0x1f8c5288cd50e6e 0x4bc30285bb09fa) (w 0x335439b87e1131e 0x257455c848909fa 0x26c40898963022a 0x25a44918aad15be)))) (q (q (q (w 0x1674185411395b6 0x4ec67b81e316e6 0x27fc4a28897116a 0x234c66a87370fc2) (w 0x219c02089550cbe 0x335c67180f90e2a 0x12f425c8923104a 0x5a44238adb12d2)) (q (w 0x251447f811312d6 0x1063db8ab91362 0x255207cc30515bd 0x7741ca857f14ca) (w 0x111c488828f087a 0x2442089c4410072 0xa3421e8227055a 0x15dc2a989550ae2))) (q (q (w 0x16ec3f18a510072 0x258c30485810c0e 0x1f8435b89690226 0x3f208ac0410882) (w 0xf642208395084e 0x3f42b88aae81fb 0x45414482270b5a 0x16ec3f18a510072)) (q (w 0x1604160895d0c0e 0x25a408989630c12 0x10422087e10d6e 0x26d208accf10526) (w 0x9641dc84b505da 0x263c1bb89a90cd2 0x4be66a87370fc2 0xa2411385ad080a)))))))) (q (q (q (q (q (q (q (w 0x160408a81dd0412 0xb0430485bb12ba 0x25a408989630c0e 0xe44a288ff112e) (w 0x1f8c52887e10d6e 0x33c414980410882 0x12d459b411395b6 0x11340e38cd70e9a)) (q (w 0x22d436c82a108a2 0x3da08accd50e6e 0x6aa0d9c1fb03fa 0x964155820d0ae2) (w 0x9d414781dd06ee 0x17b414987e10d6e 0x335439b88b50072 0x25ac56d8969022a))) (q (q (w 0x25140208cf10226 0x8d20d5c89711fe 0x2cec2d6819500a6 0xc3c07980f10cf6) (w 0x82443386690616 0x1a41558d69041a 0x211c475834b04b2 0x257443b8b7306ee)) (q (w 0x251447f8897033e 0x27fc4c7803904ea 0x1ae43f18a510fc2 0x335439b88b50fca) (w 0x6cc1474069900a 0x6ac07e806911a6 0x17b456d8969022a 0xe44a288ff112e)))) (q (q (q (w 0x25ac67882930082 0x67c4ae40698226 0xa341ec82270b5a 0x111c2f989110876) (w 0x44c4b5806912c6 0x1cdc01c8cf10526 0x11043f18a5119aa 0x15e421e40398082)) (q (w 0x34c1604041851e 0x106020860880d3 0x2762069cd9d0859 0x3f65118d0b0656) (w 0x44e1c585dd0b25 0x1d1c164846d0c39 0x2bac3d487ab15c2 0x97410685f10b9e))) (q (q (w 0x2f5c1db8055003e 0x16c3868c710506 0x340c56487e31372 0x67e2a3806d0812) (w 0xe204ec62d0139 0x151c69441ab8cae 0x5240a381c083b7 0x7f6281827c828f)) (q (w 0x88627f85011479 0x88e3f9807d1185 0x49c1e5802b008d 0x151c01c402b8962) (w 0x9144af865700da 0x10fc1ec8957044e 0xaf2023c1ff0752 0x154404d85b504da))))) (q (q (q (q (w 0xa3410081a3139a 0x1c002879102d6 0x25b2135c3a9087a 0x16ec33d862b0d32) (w 0x2a1c52885a90c32 0x2ad41a587e10fc6 0x235401c82cd0a8e 0x257c61982630cae)) (q (w 0x10fc1ec812d12ae 0x25b2136c8ed0752 0x5d40bb869703fa 0x89c13482010346) (w 0x9ac49a8aff02d6 0x4b4476826d0f22 0x10fc1ec8007000a 0x302023c0470752))) (q (q (w 0x126a060cba70696 0x2c640b5ca8918ba 0x58c00580070182 0x257a060cad50ace) (w 0xe454b89bb1862 0x10fc32c81dd072a 0x255c03182730522 0x1df4023892482eb)) (q (w 0x3222023cad302ea 0x3045d38a791532 0x2bcc64440c1939a 0x5d64e68a79068a) (w 0x11e0ba80c1008d 0x2e4a060c60d15b9 0xd2c55e81fb050e 0x5d61a280070182)))) (q (q (q (w 0x5d60ba8ba70ef9 0x76c4b282af0519 0x5de3f18a511296 0x29a0bac86d02e9) (w 0x5dc4af8213047a 0x11c489894b12da 0x2244d34177926a 0x11bc087823510d2)) (q (w 0x18742d4892504ae 0x257c2a383e1191e 0x2c8c42481f3139e 0x2a1c528817706da) (w 0x240449a87e10fc6 0x244c13a83271296 0xd1453c804d152e 0x11c01c82bf177e))) (q (q (w 0x5de0ba80c112ae 0x2c8c0f98c39051d 0x76e1a2834b1296 0x7f63598d1510fd) (w 0x8c059820d1575 0x26ec63882511726 0x7746008869149e 0xabc3ed8597100e)) (q (w 0x7f44b28ca7083e 0x11a40ed896d0c66 0x1f44528861d0c32 0x33543f186b7150e) (w 0xfec4af85470fc2 0xd145df834b02ee 0xafc0ba804d14f2 0x252c44d89491202)))))) (q (q (q (q (q (w 0xe402389571226 0x3061a480c1152e 0x2e4a0bac12d0251 0x4a20bbc8e913b6) (w 0x32144ad4129811a 0x7f632c801883b7 0x8064748aa711c9 0x12f44db857b166d)) (q (w 0x9464068868847b 0xb8a134c60d0a9d 0x183423f426b8c1a 0x9f6306866084db) (w 0x2a5a143c60d05c1 0x18344f442918c1a 0xaee3068b38855b 0x2e22160c60d0bb1))) (q (q (w 0x18345df42c98c1a 0xb8e30682fe85c3 0xe2172c60d180d 0x183461242ff96ae) (w 0x66630681988627 0x253a195c60d1939 0x1834604433f8c1a 0x82e306820a86ab)) (q (w 0x34aa1b8c60d0c95 0x183450043978c1a 0xe9e30685328743 0x14c2132c60d04c9) (w 0x183456643ab8c1a 0xece3068c28875f 0x11f216ec2dd0071 0x18346c244058c1a)))) (q (q (q (w 0x109e3068b76883f 0xa5a216c60d1765 0x183426a42978c1a 0x11763068b3088b3) (w 0x1802230c60d099d 0x183430144638c1a 0x8b6116803888cb 0xe2123c60d048d)) (q (w 0x276c474403983fa 0x141d48a8883fb 0x1f5c3508c8e88db 0x141c3e1447d926a) (w 0x23c441b8c710a12 0x11fe0dd819b1216 0xa945aa8aeb0b55 0x1fec1b085470552))) (q (q (w 0x6ec23f883b125a 0xf74575448384b2 0xaa415285af0b56 0x24143fd83610a8e) (w 0xf7612c883b125a 0x242c1ef87c30cd1 0x13941c0846b0c26 0x120c1ee87c90336)) (q (w 0x1ddc66a87c508fa 0x1f8c52889b90fca 0x326a0cdc2590376 0x9b613683910e66) (w 0x11fc20583bb11e9 0x33543bf853d1362 0x29444dc87e50eee 0x26a4560820d0fc6))))) (q (q (q (q (w 0xc8413684b10966 0x342c12c819b143e 0x8ec19d847d19e2 0x196c0968d57044e) (w 0x33543e2873703ea 0xb0c15f87e314a2 0x1944018846d0616 0x27fc003810d1aa6)) (q (w 0x77461081610fc2 0x6ac32f80450dca 0x9b653583da8337 0x24bc421890d0a0a) (w 0x6ec0cd893d12be 0x354c009846d0616 0x1b940ee8651025a 0x1f943bb8cd50efe))) (q (q (w 0x197c02287e113fe 0x66e61081610356 0x10f4538809b0579 0x66c57e8b5108e6) (w 0x1544372803103ea 0x68c6108161000a 0x73c546409b821a 0x5646aa81fe8337)) (q (w 0x26c0e181ff8136 0x26c0ff852a8137 0x70e43683428137 0x26c08781451499) (w 0x1694199409b83fe 0x43e09b850b06ae 0x33ca09bc4410a7d 0x24340a2c7e30a8e)))) (q (q (q (w 0x32f42d541ff9216 0x46e3f18a510236 0xaf647389bb11c9 0xb1c4fe82ed17a9) (w 0x31c2163c05b0d76 0x346c45f43218b06 0x271a199c8e711ca 0x2e3c46d4357889e)) (q (w 0x2e3c461439191d2 0xf761668d7287b7 0xb9625882e50355 0x1f943bb878504d9) (w 0x11b6602803a84db 0x11f641884b31345 0x235423e887b11ad 0x11f6328811d0966))) (q (q (w 0x1b223fca1d1061 0xe2c26b4483844e 0x11f623e80188917 0xd0a24ac7bd11a9) (w 0x2fc071849b85ee 0x124c23e8157030e 0x128e2598494817f 0x61425184170989)) (q (w 0xdb41b288d718fe 0x328c6238493017e 0x47c23e81571196 0x182a05fc4b30032) (w 0x2e4c33388d10526 0xdb446b8c9f013a 0x233c0c487c50696 0xfcc20a841719aa))))))) (q (q (q (q (q (q (w 0x147c5ca88d50822 0x232c26184c70992 0x2fc23e81570966 0x48404f40bf8032) (w 0x1e543f9806f031a 0x13f43f882c111a2 0x26c459b88d70882 0x13243f2878514fe)) (q (w 0x12cc46580190986 0x2cf204fc8c708fa 0xe3c245806f16ea 0xc0434a411f86da) (w 0x2e7c0c6849f01c6 0x126a090c47d06da 0x230a0bcc36d02f2 0x3a457080831756))) (q (q (w 0x61c0968a23032a 0x36c518801302f2 0x1ac1b688c110e2 0x16c37484d30242) (w 0x204c25989b10882 0xeec110406b88fa 0x18ac156866700d6 0x26c466a87c50d2a)) (q (w 0x12cc46088c911aa 0x11f41b680bf118e 0x47c262406b89fa 0x11f446584fd00d6) (w 0x1ae2598b370032 0x1a5c5ba84211679 0xdb426284c10a4a 0xc040ea805c81b7)))) (q (q (q (w 0x122c08e8695055a 0x232c1b6806b01b6 0x27c668801908fa 0x214c25980bf118e) (w 0x1f1433688d480bb 0x33c2035ccd50966 0x342c3a7834f15ca 0x26dc04fc62f0c62)) (q (w 0x2cdc205806b0776 0x235466a877f1336 0x12cc46088711192 0x1ae02e88bf10a6) (w 0x26c42208b8f17f9 0x2fac42840bf8966 0x140c55c40db8342 0x47e4368696823b))) (q (q (w 0xc92090c3050031 0x11043524179860a 0x23b42918956830b 0x6260d58018830f) (w 0xd2c06a418d860a 0x6862ef87b71a16 0xc2a156c9910cd1 0x214a208c30d19d2)) (q (w 0x105645f88c7063a 0x22fc46b86211145 0xfbc23e851f1946 0xfbc22b843a882f) (w 0x19e46768c468843 0xf6413785a91986 0x13f4543820f0876 0x106c59b87e11a06))))) (q (q (q (q (w 0x233c23e84b3119a 0x108646584210caa 0x124e259864f0929 0x234424980950841) (w 0x131400c40958966 0x27c6ad44219196 0x26dc10682590776 0x23541bd83771352)) (q (w 0x108453f85010e6e 0x231c59b8cd51362 0x230443888c90966 0x1de204fc47d02da) (w 0x128c56089a90776 0x11f40b688c11192 0x26c420587e1131e 0x136446a84b3166e))) (q (q (w 0x1aa04fc421013e 0x122c23e81ad01b6 0xb04468406b813e 0x26c403587f308a6) (w 0x27c23e85250966 0x2a7c15c80be81b7 0x19242ee869706de 0x11f4292844711a2)) (q (w 0x194406d40bf813e 0x128c06dc8d70032 0x27c20b83da8583 0x36c53f88c70cee) (w 0x124c20d436f8966 0x231c04f8545169e 0x234425980db14fe 0x2db446643db86de)))) (q (q (q (w 0xb0433188cf0926 0x83c3f08a870d6e 0x335c3ce83db1a06 0x230c22283890ed2) (w 0x231c451836f012a 0x143446489b114fe 0x100c06d84b3166e 0x108a160c8c1013e)) (q (w 0x1bc16083f30ba6 0x25446184490fe6 0x13f4220836f11a2 0x29fc59b89b1118e) (w 0x228c04f847d0966 0xad41e0409581b6 0x122c32884d081b7 0xb0604f838f0716))) (q (q (w 0x235c65b811506f1 0x132446a870f0db2 0x114446188d10032 0x26c439b844908a6) (w 0x23242598b3719aa 0xe2c46588c110e2 0xb040d687f3013e 0x196c3a2436f88fa)) (q (w 0x132400c43c1813e 0xb06160836f0782 0x112446880db0fe5 0x17206dc8c3088e) (w 0x554518405d8582 0x16646d382c182a2 0x23443f982b5035a 0x2cdc27e8b8f0892)))))) (q (q (q (q (q (w 0xdbe25989b10882 0x1e4c30a806d119d 0x1fcc461833709ce 0x1d4041805300aa) (w 0x340c5298a0b0282 0x5ec3624075863a 0x1d43578ae10b16 0x260427f80ed01d2)) (q (w 0x232459b89b1063a 0x27c25988c110e2 0x22fc429809504ea 0x64264881300ba) (w 0x110450980da81db 0x1abc31188d681b7 0x230c1118083017e 0x64c00984dd01d2))) (q (q (w 0x232409682c1032a 0x27c23e88c110e2 0x64264881310a6 0x12cc4d880ed118e) (w 0x1f9435c8cd50efe 0xa2c02480a0817f 0x2d3c15a82b7049e 0x2e3c3f988d100de)) (q (w 0x1426e88c302b6 0x26c4220838f0716 0xad4102828e8093 0xfbc4c3406f89d6) (w 0x1bc4688b8f1186 0xfbc252843680df 0x1bc3f984491186 0x36c14880bf0092)))) (q (q (q (w 0x231c28f89b10882 0x12cc00c84c901da 0x17404a809f08fa 0x230c1f784a88093) (w 0x1d1404a847d06de 0x26c4220809f0916 0x88a037c4b30092 0x26c4220806b0876)) (q (w 0x17445f8853063a 0x12cc024806f118e 0x5ec2e28ae08143 0x1ac05087f307b2) (w 0x260403a84ff0036 0x26c403788c7063a 0x17445f8049166e 0x21c446484b310a6))) (q (q (w 0x254022809f1182 0x17610c800c8093 0x230a035c2f5050d 0x21b4349404b8096) (w 0x31ea037c5630aca 0x16f40a240758f6e 0xec14f89d0812b 0x250c04a893f08e6)) (q (w 0x238c213822700ea 0x342c386834b06a6 0x29042b1855f00b6 0x193c49d806f15b6) (w 0x232c0ec81d303ae 0x76451d40758ca6 0x328204fc1d703a6 0x1bc19f87e1131e))))) (q (q (q (q (w 0x252c0ec81d703a6 0x28622085611286 0x28405fc1ab1475 0x7640eb81d31276) (w 0x196c51d40a180ea 0x36e0eb81d303b2 0x75c0ec81d3017d 0x4ec2c48668817f)) (q (w 0x263c25c874f01d3 0x1f844d8850d0a22 0x24ec05f833f1572 0x23dc442855501b6) (w 0x1d44a5806f1482 0x1be0eb81d903a6 0x27c037865b0141 0x1d627e869a80df))) (q (q (w 0x365204fc3571571 0xc6c47440a188a6 0xce019824a817f 0x219206dcbcb0a7d) (w 0x69c58740ed8636 0x74e117870882f7 0x130a0ebc06f0725 0x1bc54241d980de)) (q (w 0xa2e0378aec8447 0x22007c06f001d 0x1bc5b1400980de 0xade03783d2851f) (w 0x2d3217ac06f0a35 0x1bc5c1433f80de 0xe2e0378af686df 0xcd21c7c06f1759)))) (q (q (q (w 0x1bc64c433580de 0xf060378b588727 0x31f21e9c06f0e1d 0x1bc3b743db80de) (w 0x36037800c87e7 0x2722201c06f1951 0x1bc1b4441780de 0xf4603783d086d3)) (q (w 0x5ca210c06f0b6d 0x1bc157417380de 0x108e0378c72855f 0x123a224c06f0bad) (w 0x1bc062445180de 0x1a60378068818b 0x17a202ec06f00b9 0x19c408c406f8336))) (q (q (w 0x23ca0cdc40b022e 0xd2c03444538cb6 0x11f61bd83770526 0xd2c19f89830559) (w 0x18140348d2d0b02 0xe0c55142ad8ba2 0x23ca1c0cd970702 0x123e1c0848b8356)) (q (w 0x91423981f71b25 0x122c148848f11b2 0xe0446c41f788a6 0xe0414882248703) (w 0x7de229848b03ee 0x229c0f380e50ae5 0x23e41c1837d03ee 0x194447941f788a6))))))))) (q (q (q (q (q (q (q (q (w 0x1edc30242259202 0x1f8435b856d0b02 0x29442d485bb06fa 0x7dc47d83830fc6) (w 0x7de1bf845311f2 0x1f8435b8aa70449 0x7dc47e838306fa 0x23020fbc45311f2)) (q (w 0x7de47981f70cbe 0x6fa112c35118d5 0x7ec1fd85a302c6 0x20c09f8194837f) (w 0xdfe0d481a286fb 0x15b430e83951505 0xe0e221853e8703 0xfd421f84ab0445))) (q (q (w 0x75c23a838a8447 0x305c53c800c87f7 0x1a5a109c2450426 0x117c5d5445389da) (w 0x122e25e8b3688e7 0x141404fc1f7013d 0x123e15182a706c6 0x97414f829915d5)) (q (w 0xa5417486b08927 0x162c4ec8d0b0b1a 0x243a24ac1f719e2 0x214570449b8636) (w 0x23a224fc1f70116 0xca611383290682 0xba445d849f0506 0xc2c67882bf0162)))) (q (q (q (w 0x224c4688d59061e 0x27fc24d831b1282 0xd2c3f18a190fc2 0xd2c194449b9a16) (w 0x275c2724329857e 0xdfc0fe8a491262 0x6c570805500a2 0x80c4a983290e12)) (q (w 0x39c0588d0314a6 0xba445d8d59061e 0x342c3f089ff116e 0x234413a8cf11282) (w 0x652101c1f71126 0x290c0bf828300ae 0x22ec52a820301da 0x22dc18780b105d2))) (q (q (w 0x33c44ff8a190d72 0x1f843f187e51a16 0x224c4a082751ab2 0x3b60cb81f711a2) (w 0x161c2b683b50ccd 0xca6234802a8407 0x2b2a1bfc6ab006d 0x290c11042498492)) (q (w 0x2cdc35c844506fa 0x11160fb87e51362 0x14e411083b501a5 0xdfc22440d383ee) (w 0x2e9c2a3848286ff 0x28bc0c942ff85fe 0x1ab42e543b5861a 0x6c204805504c2))))) (q (q (q (q (w 0x13940b886870166 0x1b7451c81930a6a 0x1cdc39c86e10ee2 0x342a0b8c1f70a16) (w 0x9e46b1426183fa 0x1f940bb89f10d72 0x7f442288e910ca 0x5440b1826082ef)) (q (w 0x25944bf899682a3 0xd4c4b889668893 0x1e7c2c7448383fa 0x128e259853c893f) (w 0x208c5db80ef10c9 0x128c25883ad0796 0x196c27a84fd061a 0x27fc4688151000e))) (q (q (w 0xbcc66a87e10efe 0xafc490865f050e 0x1c0058bbb017a 0xe9a05ecaab0196) (w 0x19442dd806b0d26 0x13ec1ec85a90cbe 0x340c2a38a511592 0xafc32d89530fc6)) (q (w 0x2f430f895b1556 0x259a035c0cb02a2 0x1ac49040bd86a6 0xbce17f895280d7) (w 0xa2a17fc9cd1419 0xbd42248921073e 0x1e9c5558c45108a 0x198c58884fd02a2)))) (q (q (q (w 0xa2e4b38aab0656 0xa2c4b2864f05e5 0xf6417f83390d26 0x11644ad82d709f6) (w 0x2aac3d382db0c3e 0xa2e065806b02a2 0xa2c65a823b1531 0x3b401d428b80d6)) (q (w 0xa2e03582db0516 0x12ea179c73708d9 0xc2217ac65d000e 0x259a17fc6530cba) (w 0x54423c897117ee 0x2344166803503fa 0x2aac01d8d2305ea 0x54423c861f12b6))) (q (q (w 0xdd4146403591d2 0x1cdc241832f044e 0xc4438e8a291416 0x694073869f03ba) (w 0x54423c861f0016 0x2aac47482cd006a 0x39c6cc88e88017 0x3bc18a40359556)) (q (w 0x1ac17c8286851b 0xa34411406b9556 0x2aac01a80cd01b2 0x1ac005886511d2) (w 0x11e44b88967060a 0x2342005c26102a2 0x70a005c00b05ea 0x254a01ac00b02a2)))))) (q (q (q (q (q (w 0xd14113864f04de 0xb5c17184a104d2 0x187c4ad80350516 0x13ec1ec8b111556) (w 0x2e0a884790016 0xea01ac54712b5 0xb341da406b9752 0x323a066c8e9050a)) (q (w 0x27ba06cc3e11686 0x7dc001415183ee 0x9860fb86ac8007 0x1732134c1f70d5d) (w 0x7dc3bc426f83ee 0xa2e0fb8746850f 0x1d32146c1f70711 0x7dc51e42e383ee))) (q (q (w 0xbe60fb874e85eb 0x2b8218ac1f70de1 0x7dc351437583ee 0xe7e0fb88bc8713) (w 0x8d21d6c1f71165 0x7dc0f0423583ee 0xf2e0fb87c283c3 0x338a224c1f719ad)) (q (w 0x7dc0bf447983ee 0x120e0fb8a4282ff 0x144a09cc1f70271 0x7dc58f44a383ee) (w 0x12a60fb84e8894b 0x166a25bc1f70fa9 0x7dc05544bb83ee 0xc7e0fb831e8157)))) (q (q (q (w 0x12fa06ec1f701b9 0x7dc36244bf83ee 0xd5e0fb83568983 0x162a261c1f70c45) (w 0x7dc5b544c583ee 0x4be0fb812e898f 0x4520cfc1f7033d 0x7dc65b411583ee)) (q (w 0x8860fb82208993 0x66a091c1f70245 0x1c94187419b83ee 0xec6ac81f780b6) (w 0xd7c1e544cd91a2 0x13464c68d0a899f 0x62269c18f0c71 0x197c1d744d58136))) (q (q (w 0x27c21d7c0f91a8e 0x73c10244d78266 0xdbc1b48bbc839f 0x1435e82730aa2) (w 0xdba102c3af07ee 0x5bc21f857f10be 0x8161fb8005040a 0xda64b08b7311cd)) (q (w 0x13dc27e8b0d086d 0xfdc27d84ab07ee 0x10dc1d78018886f 0xfdc3398c8a886f) (w 0x21aa030c43700c2 0x1ffa255c82902d2 0x363c4008d411376 0xe2c3f286b90956))))) (q (q (q (q (w 0x110419a81ab08ea 0x25dc21d816f072a 0xfdc0028b03087e 0x57c0aa812d075e) (w 0x81401d8061086e 0x10dc0d5849c82df 0x20c40c088be893b 0x1aec0aa812d1986)) (q (w 0xebc21b816500b6 0x606102803b00c2 0x9a42c287551375 0x239443a833303ce) (w 0x210a26fc3dd11d2 0x3c426f88e7160e 0x1adc0ca801b0302 0x1f943f08a230d72))) (q (q (w 0x4b40268425093a 0x5bc102803b02aa 0xebc21b816500c2 0x21541ee818882ab) (w 0xc420b7c85310c6 0x5540b74181859e 0x81401d83af00c2 0x10dc0af8165025a)) (q (w 0x18435e801880c3 0xbd2030c3af07ee 0xc3456082cf06ea 0x16a412b823482ab) (w 0x31c20afc3e1191e 0x101c55c40e581ca 0x5de5f9817682df 0xbc2102c3e507d1)))) (q (q (q (w 0xd3431b80d1058a 0x1be41c483150dd6 0x27743b240d183da 0x208c54781a70292) (w 0x219405480eb0496 0xd34354848306ea 0x224c4a088e903fa 0x8cc198831e81d7)) (q (w 0xc0c18e87370e4a 0x25046788cd500b6 0x342a0a4c95b1126 0x3cc4988149069e) (w 0x3364748285019a 0xef400a85010155 0x46408b853d0a82 0x14439186d50f0a))) (q (q (w 0x3bc3cb830d076a 0x5409f819a80a3 0x64c4f6853d0a82 0x1b5435c87850232) (w 0x184c502401581de 0xa34169813f0a02 0x1b24365871106ea 0x5c056849101ae)) (q (w 0xbac08c81170786 0xeec0aa84a8802f 0x150409f801d0a02 0x1e240c989ed0a7a) (w 0x5c36986d70dc2 0x2b0c336830f05d6 0x14400a87cb0e46 0x1aa200ac4bd01de))))))) (q (q (q (q (q (q (w 0x11dc5e0401786ea 0x12c2028cb0f13ba 0x67c0a240ab81ce 0x93c0e7869e815b) (w 0x3be2dd814481af 0x23ba08bcd8911a1 0x46627e8503006e 0x11bc17c83e704d1)) (q (w 0x1f2462d84e50036 0x1ddc09a89a71446 0x13440ca41358fca 0x1f9435c8cf10d4e) (w 0x55627e887a8293 0x1d84221816f085d 0xba41bb416f8fca 0xe24367419b85a2))) (q (q (w 0x111425a82f4833f 0x1f9435c837d0906 0xd3c10482aa839f 0xddc678830b069a) (w 0x201c25e89a883db 0x93e1c4875283fb 0x50e42581431089 0x71a146c1dd0621)) (q (w 0x1a7c01d42c58892 0xbae2ff8ab485a7 0xbc614986070c4d 0x2a7218ac3f112d9) (w 0xad401d43898c5a 0x39c0f381f6875f 0x196c01d81a30ea2 0x34f45e28a311782)))) (q (q (q (w 0x68e32f81a91792 0x7de03184ef0801 0x73a1dac65b123d 0x33543bf89811abe) (w 0xeb604483ac8777 0x18ac316869512c1 0x15ac2a443bd89fa 0x14041b18b4917b2)) (q (w 0x1d2c171878f0946 0x25421e1c1c70d62 0x18642b583b5876a 0x13241e182c30616) (w 0x223c1de8669041a 0x2b2466a87c5127a 0x12e402d87251a06 0xef612c834b096a))) (q (q (w 0x19a42c085f50221 0xed2088c4410526 0x1c9418586110ade 0x19943f086b700b6) (w 0x79c32d8950876b 0x824097844d0556 0x1994318809f076a 0x9641de8ab90222)) (q (w 0x12d41bd891f1a16 0x1f1439b893d111e 0x7c4dd411199aa 0x164036401d803a) (w 0x8ec01d401f80ae 0x5560aa8b36825f 0xea11dcd570075 0x2c0401d42138426))))) (q (q (q (q (w 0x21a412f8864876b 0x242c5c78952877b 0xf9622789b08787 0xfa60dc81b70505) (w 0xc2a1f8ccad0821 0x10a427243f7857e 0x6ac12544079572 0x22fc53581ce885f)) (q (w 0x1e146af88e111da 0x120c06941cf8fca 0x252446a895f088a 0x10de3f286b906fa) (w 0x1ea42ab80d91279 0x11be16681ec889f 0xbd41f085c506e9 0x1ae41be88c9119e))) (q (q (w 0x120c22744778fca 0x13fc53584770776 0x1e146af8407086e 0x224511837d065a) (w 0x101e3f286b9032a 0xd3c1048233063d 0x33c41818bd901e6 0x230c4c0831d156a)) (q (w 0x21e446d85e3121a 0x16c392818f120e 0x236c5b98914886f 0x23b43de88ee889f) (w 0x124624186a888ef 0xd3c1a68053054e 0x28cc678831d1302 0x23544b282cd1566)))) (q (q (q (w 0x12760a089491136 0xeee1dd84b90889 0x23b2154c2a913c9 0xeec4c0444584be) (w 0x110c288853e8777 0x31424b838e8887 0xeac0348d2d03ae 0x17fc28a8a02818b)) (q (w 0xfc21c7c8ef1066 0x12a61a7834d054e 0x13460f880570505 0xa9c0418089063d) (w 0x22667889a50546 0x2ae226fc5d10575 0x13a646d88e9088e 0x235442482cd0449))) (q (q (w 0x2534237422591da 0x2e8a237c8d7113e 0x296a275c4a306b2 0xdda277c5590ab6) (w 0x12d426144a98952 0x110e2218a6b05f2 0x358c4e580830905 0x224a261c28705ea)) (q (w 0x288a27cc1b71a86 0x9a21d6c9a5075a 0x13ee1d680f301e2 0x141e46f8d1911b5) (w 0x171400983750f51 0xf841be80f701b2 0x239c45f840d1abe 0x237c43a88db11da)))))) (q (q (q (q (q (w 0x1f9435c8cd50efe 0x142e08d81fe8a13 0x231c461863f080d 0x1ddc10785091a8e) (w 0xa441bf87e51a06 0x14262f68677078e 0x144e45f865f11b9 0x27c226bc35109ad)) (q (w 0x125c1a58971025a 0x148426f821d0d2e 0x144c6a384d71062 0xa442e88acb044e) (w 0x20c210ec509078e 0x19d434a44978f72 0xf8c23486170c56 0x351c20d847f0a42))) (q (q (w 0x8743f08a870a26 0x8761e385090756 0xeea23fcd0908f9 0x18ec0dc883b107a) (w 0x8944378303143a 0x1ddc18284d30a0e 0xeee02d86bb0fca 0x20fc4ec82530ddd)) (q (w 0x73c67883770fee 0x23b447388e5081a 0x237c470887511b6 0x1adc66a8737060a) (w 0xf1c681820f0fc2 0x101a0e7c3bb02da 0xeee3f287770282 0x1f42f2816f0985)))) (q (q (q (w 0x10cc0f68a6b0c5e 0x22044948935125a 0x1dfc39b83050776 0x27fc3f286b919aa) (w 0x1f616687e1150e 0x74a203c4371209 0x1f4496892f011a 0x73c20383050776)) (q (w 0xf1c681820f060a 0xb8c251838280fb 0x74e1ac81c70d62 0xd8c31882e90c31) (w 0x96425a81d30707 0xddc5358155107e 0x23b4472840d19e2 0x19dc470887511b6))) (q (q (w 0x1adc66a877f0e6e 0x5a1ddc7e1150e 0x78c0f5820501e2 0x151c07e834d069e) (w 0x20ac41e83770616 0x335439b88411086 0x287416687e113fe 0x186c3158d80886f)) (q (w 0x1f8454383e308d2 0x148421b883687c7 0xeec1668a1d07c6 0x340c107807d0756) (w 0x19dc1e3821d08fe 0x306c272421d8bda 0x13821ddc8df09a6 0x46418c80df0652))))) (q (q (q (q (w 0xad440a800d01f6 0x5b415680150566 0x11f439b87710776 0x23b46a388bf0496) (w 0x2b2c46f88e110ea 0xf6413282710a52 0xfd438d85d1056e 0x8741e3829113ee)) (q (w 0x14141a88caa802b 0xacc02e8c1c81bf 0xa442948037153e 0xdc2ed833e806f) (w 0x231c06f88310496 0xf64565822704ca 0x351c14889f707ea 0x26cc39b847c806f))) (q (q (w 0x164a02ec4d3066e 0x137c258838d086a 0x139c07384fd08d2 0x1ae43bb8193156e) (w 0x50419b824b0e5e 0xadc1ec8acb044e 0xa444fb871b0ba2 0x4e445240df859a)) (q (w 0xcbc17381e303d6 0x26cc006830b066e 0xab439b82b31452 0x24a449a892d08fa) (w 0xb3402e80df1102 0x89c1fa8015006e 0x994565852913ee 0x5610e83c70522)))) (q (q (q (w 0x117c21d81130801 0x98c01d87e70fea 0xde47680f7000a 0x238460d81351065) (w 0xe0a02ec8df10ea 0x12d425c805d02da 0xddc1498259042a 0xdc45f8cf1107e)) (q (w 0x21d4470821d0cee 0x1d0420688e511ce 0x2a1c35b88ed00b6 0xde1e380150fc2) (w 0xf6402ec6db07f5 0x237406a85bb0b52 0x33c41bb82930696 0x1d0410780370756))) (q (q (w 0x239c206805b1a06 0xde00a821d078e 0x1b42d485c50975 0x37e4c0831d0036) (w 0x15b409183bf097d 0xcd41ca89b10902 0xf9c21d843f0882 0x1adc10780df07b2)) (q (w 0x1f846818c5b0036 0x50418e89810a8e 0x226c49a895712be 0x4662f683c71292) (w 0x48e21f83a90495 0x141ea83d30802 0x19dc1e3811901ee 0x4d601b8015043a)))))))) (q (q (q (q (q (q (w 0x26c42b684db1615 0x10fc22083951572 0x83c06f83d90876 0x340c62d86b7150e) (w 0x18fc467841b0fc2 0x46409a88cd118e 0x8742f68677078e 0xea06fc037002a)) (q (w 0x2aa418181359a3e 0x16c35d82cd0282 0x151c33283808327 0x4440c9892d0866) (w 0x85412581dd0966 0x2a1c14980e70616 0x33c407e89ff0d6e 0xf1c08c82cd0fc2))) (q (q (w 0x37c00a821d0cee 0x85c42440df806e 0x29d439382930a42 0x16ec3ef8c151912) (w 0x1b42d4822715ea 0x354427b411992be 0x92a099c12d0266 0x47a10bc3d900ba)) (q (w 0x4642dd82250a42 0x1aec10782170b52 0x257c2a3805b1a06 0x4661d583c712ae) (w 0x1f9c40084730495 0x233c07b82630076 0x2a7c6a782c0823f 0x148415d872709c6)))) (q (q (q (w 0xec5da87b91062 0x1b42d4822f0b76 0x335439b865f0836 0xeac10b811f0496) (w 0x16b41198b34823f 0x16ec02e83d90b52 0x35408880f10496 0x55407e80210412)) (q (w 0xa4c1a5834d069e 0xb3467883770616 0x1cdc4ff820f023e 0xf1c66a87e11a06) (w 0xdc06f81190756 0x123a00ac21d002a 0xddc68e84b50c62 0x1cdc3e2844519e2))) (q (q (w 0x23b447488df19aa 0xf1c01bc8e110ea 0x9ba02ec0150cee 0x2d4c53584b5088e) (w 0x230c464804b11a2 0x1f64125865f119a 0x1ecc3bf80150cee 0x24d2025c3c719aa)) (q (w 0x13bc35440df893a 0x63c2f182850272 0x46468f83028233 0x7740db80210412) (w 0xa4c07e834d069e 0xec67883770616 0x12c18282cd0936 0x33543d98737002a))))) (q (q (q (q (w 0x12e1e387e113fe 0x98438189d5046d 0x2ad40788053069e 0x6c69988d50606) (w 0x25944c28141063a 0x1cdc0c7889b126a 0x4663f286b919aa 0x185430982030c99)) (q (w 0x2adc2738a3309fe 0x33543e2805500a6 0x1f8435b87e50eee 0x1b0c3a183ea823f) (w 0xc6c260808f0b8a 0x316c154801b023e 0x23442c1831d1302 0x232443888c70c7e))) (q (q (w 0x6e1e38cd5119a 0x50409c89290d51 0xc0c13d8134811f 0x84104808f032a) (w 0xd341a781dd036e 0xddc185829301fa 0x351c00d82cd19e2 0x1ae466a87370232)) (q (w 0x10943f089ff0fca 0x1742d080150096 0x4e404181948037 0x342c1a686a90906) (w 0x22415182a701e6 0x92c32f88d519e2 0x23b444d89491226 0x1763f286b912ca)))) (q (q (q (w 0xe2c24c809919e9 0x313c21085210612 0x212446a834b078a 0x135c18189f1100e) (w 0x4cc2dd82270142 0x11441fa85b30b72 0x259466a87b300ba 0x9ba02ec29111da)) (q (w 0x2863d984b50972 0x238466a84e9171e 0x19dc47488db088e 0x5400d805d0b42) (w 0x313a08cc3c711ca 0x1ecc08fc5f70882 0xfd42d985bb19aa 0x23a447285830232))) (q (q (w 0x5400d805d0522 0x4f40754119878e 0xd3c07981e315e2 0xddc07e8bd903da) (w 0x197c24d88d1022e 0x224c4a089530496 0x1ae466a8737121e 0xf1c3f089ff0fca)) (q (w 0x3cc1a681ee822f 0xddc18582a3054e 0x23341668cf10112 0x1cdc48589391116) (w 0x2263f089ff19aa 0x2d4c53584b504dd 0x4ce2778447171e 0x12e404f835704dd)))))) (q (q (q (q (w 0xddc12f834d096a 0x25cc099890719e2 0xc6c6a380890b06 0x1742d08677022e) (w 0x1dfc39b80150036 0x1f8435b8cd50f66 0x1d9204fc3c70232 0xfd4030800b0246)) (q (w 0xc0c09684228017 0x160c08f4117919a 0x89c0058d47022e 0xfd42d985b90b76) (w 0x46466a87b3013e 0x5400d805d0522 0x37c476400b878e 0x19dc0e788be8037))) (q (q (w 0x1f4468405d8016 0x1f600580150cee 0xbe406884830759 0x15b45aa839905ea) (w 0x6dc15182a7040a 0x33c425a85830a8e 0x2e3c5a980890642 0x174025807d09de)) (q (w 0x126c203801b14d6 0x33543d9877f1a8e 0x340c10787e10d6e 0x6e1e380150016) (w 0x8cc26086d9063d 0x3c41ee83030456 0x23540a0831d01e6 0x226c49a895f130a)))) (q (q (w 0x335439b818f1292 0x2342025c7e50d72 0x1714260405d819a 0x2a2421f804d07b2) (w 0xea026c42504ea 0x741ca804d0636 0x231c20d8415154e 0x63c46788cd10e2)) (w 0x17415487e10d6e 0x351c33b80370096 0x2c66a801b084a 0x26c015078e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(5,9335169523209720455199),(6,98967791960232),(7,98967590600851),(8,1053922586415644778),(10,9335169526508255338527),(11,247603725516224686323537100806),(12,1753270),(13,76473708657583836185387039),(14,517972787932028935),(15,58830448975883),(19,136354878382214),(21,4381532852081048213366829793575056),(22,1058448728514551943),(25,117661637206151),(26,8855491060922825105507),(27,614090803521209654988512321594),(28,1753202),(29,1425454),(30,68727060791355),(31,65289410679054060817121415),(32,8892267506062165672111),(34,100067303481398),(35,9150517408498885935224),(36,119309226369078),(37,41210814492977725445090440650848428063),(38,76473708657572836303880223),(39,1855615551587426392),(40,788217906391654553),(45,432),(46,594281949061048173489631920159),(48,14698537099),(51,8633923006042299809964),(52,1139543212648005808),(53,11140472878),(54,58830449360938),(55,623996742093032377855052742828),(56,12214747190),(58,1139544861982556253),(59,986406529451417754),(60,68727060684829),(63,1024029),(68,4665464295146437826746543826649119),(71,4421711386238358975924283461820422),(72,1558357079889764378),(73,13651153631026661179442),(74,4612203994514123972650),(75,1139540462124204220),(76,66498631664601462463430801),(77,118210050777247),(78,4612231017211802509372),(80,68457757101329665834318442233238069328),(83,9298240006267967332527),(85,972895731106496535),(86,20605366676720917908702815054700265506),(93,134700644655253),(94,1135039055009390651),(95,131953878057007),(96,74961887160650264221007992),(97,103366643605651),(98,626472622171607635956560248947),(99,1080985420496978064),(103,26391433527310),(104,312047499297970129331802322202770304161591971738107910),(105,117269752556261899925921871),(106,1139543212715114672),(107,579425458483194356601214550150),(108,7383693401798483610300884095459404),(109,12987642854854053462032),(110,123623216840922668260892686),(112,1053962173465280683),(114,517972787999858726),(116,1012748595774715857770793173026),(117,39880612679050762345827399152898752518),(118,131953610063919),(119,1067416340786896938),(123,126456119214201),(124,1499250),(125,968367938397724810),(126,32439284260886),(127,981897978934591576),(130,579425459663930110100767072390),(131,824254949747777674),(133,100615985512583),(135,940939013525403961419945697309),(136,8633621225280014852151),(137,9335169526511208890573),(138,37783396425427495667646481),(141,69521277926230652866912298),(142,8389353552),(144,1753143),(146,563016481593196636),(148,43433863667738),(149,896279554946818086),(151,102815948431406),(153,911230258961503497657531555919),(155,23624032348),(156,14351832620417824284678),(157,1842040973782482978),(161,9298276037809067155484),(162,517973337956999210),(163,770202957992124550),(164,102816282894367),(168,264949393471234821048244518918),(170,16979533912),(173,5906227217),(175,60149737269758787654810196241998233606),(179,581900130816564151434351984796),(180,8389263389),(181,70730646931628243616350342),(183,5302231054),(184,436943330585811472800078864689168600219663),(185,9335137985368885264541),(186,10402127886),(187,8855274911783164182575),(188,2039863),(189,87421711753355),(190,100066229698695),(191,14942074387581001416719),(192,11437499269896189689875),(193,1139540460647653546),(194,1810641),(195,6125901788082387373775800200724527),(196,1491058),(198,933943),(201,435805068493200936020306485279),(202,157232243359758),(203,1892534),(204,9335169526508390031475),(205,11807294340549549907986),(207,16321753051493542756696070),(208,16980517037),(209,118208171581585),(213,1761394),(216,842273747042099354),(217,100617059360889),(218,80273610948643),(223,71032730817071915745009831),(224,94018043199622),(225,12550815898),(226,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(233,58488060263494469116297070870102556701),(235,14228750536),(236,119311441690777),(237,9150666053128802877545),(240,255045873156951779398740230154),(248,10847144912192706764806),(251,1053958324973297819),(252,16107307055),(254,1116971879404609552),(255,70730646877534465519370282),(256,886437612163849164542370693178),(257,113652235457531251960594505),(258,13355924648407215857675),(261,626472622134709627167352127603),(263,3416427),(264,1657393389933256721),(265,129205166882862),(266,132502963298392),(268,15637799081),(269,8855279414832968810608),(271,1139543212648169641),(272,1747451637243011144),(273,1139539913039601871),(274,777501304935043455967577399327),(278,1139527816330846322),(282,17531121683048928624328710),(284,10994736881380184383498),(285,21476229166),(286,139100838371353),(287,8121122920),(288,1085496717980688557),(291,626472622134709627167687671923),(292,9335137998015013806219),(293,1753274),(294,1053937981860438154),(295,1472695771055865862),(296,1116979579207753758),(301,70730646931628243549544618),(303,8121098328),(304,1823976541990764550),(305,1053944579668435079),(306,626472622171607639805522198643),(307,563016481593196635),(308,1841990940500246534),(309,819754100241612915),(310,2454456318477427859907135211257862),(311,500916249596007452945182747866694723174472),(313,1035930730847658123),(318,1117019165787865203),(323,307039356319764441765379637276),(325,1787984033285242952),(326,1396207697397170198),(327,1085497266998477000),(328,15436898419),(331,71031291804385585078034547),(333,66528037625944),(340,27649777681),(341,2271877479334687806636249575604240),(343,1085466478256726191),(344,1135033560404377661),(349,9335169523761758765171),(350,70730646787462470421659686),(354,309515236398254119927551426594),(355,4243233067197262110767),(356,623994324019996184869802205299),(357,1010267275345448851108805279782),(360,11289668611578937106450),(361,1053944578527281198),(362,1139531664017686696),(364,131953543487632),(366,842273747041992818),(367,132503030833198),(368,6899902034917157068915),(369,1824012830304206920),(370,8154433776309922652310),(373,76169189527141825707958298),(375,100617126207534),(376,1062963870932803631),(377,226515167436846),(380,1837523629186318408),(381,139102986379445),(382,1630361895557537869),(383,16107626630),(385,517946396431958042),(388,1117024664419754118),(393,56826413437437135541125235),(394,138555109621880),(397,925743),(400,108203325485551235583762470),(401,21475221521),(402,2039990),(405,9298239943588489093232),(406,1630431714076123171),(408,96725502816238651771805737),(409,7261682063565781206096727329161263),(410,132505379938511),(426,9335169523759611019379),(433,2515266397298923014271456770277404),(436,1441290434928656490),(437,1139535512979595432),(439,120410416431258),(440,76473708626048742719709299),(442,1751918947952836614),(446,1288079526508879883),(447,9335137998015014060238),(448,61484056442545548688442607980019204146),(452,14020088512500852424763),(453,1139531116342493384),(455,9297996768450333007930),(456,1080977172749549626),(457,842273747646120104),(459,9298276037806315667544),(461,1468216364308684806),(462,100957333674368742474727496),(463,14942272545964605792262),(464,626472622171535567917967384691),(467,7505115550093174195750185911320626),(469,9335169526510470668403),(471,132503030603822),(473,9298276019114752237646),(474,132502762373166),(478,1117024659587137566),(480,98967590625448),(481,1080990368231374936),(483,1892538),(484,132506990485703),(485,299613227610234533879222730786),(486,12322780866295170981919),(487,132505983983792),(488,72844680538322124993282214),(490,132505044328583),(491,13577366650333239574575),(493,76472638732920062094139546),(494,4243233054552609906714),(498,7584022601),(500,166029410197518),(502,13318999609771288756258),(504,51509653890049695051188111275354030114),(505,132505379938449),(507,170436315242534),(508,199018853261347),(513,8080516178031825715357),(514,579422134970316159343226077299),(518,8634112156672665083962),(520,93702598165046504173453352),(523,116562259992721),(524,1139547610761617589),(525,8634112154473641828406),(526,53199082463666751790989448),(527,6936818046562150465651),(529,129207314800794),(531,6936818044912748806259),(534,1103481976277581939),(535,1523826),(536,10604183582),(537,916146359274931756155043266610),(545,15054128499943426261071),(546,1116994969753288762),(548,1824026575273435208),(551,1441290433049608270),(552,8670987648569691291822),(553,9335115471219240435867),(556,72544293987523164351414387),(557,1139547611097399503),(558,6899902032168378056819),(560,9334894774494520754291),(561,8080637785666051260531),(562,94909974516707936260407322),(563,1135026963468648478),(566,175937632559150),(567,53175408002350557433918336049447550992),(568,1522266157712302098),(569,1085485721588998279),(571,9298276008119501520954),(572,1837537374155546696),(573,8634058125025498710151),(575,16980517099),(577,14351814606019314769930),(581,8120926233),(582,1139531115805499549),(584,2028377149487147582856308617043978),(585,37480722140563735369343010),(586,247615513834305575259969101846),(587,1441251946786152502),(589,1080990368232030255),(591,15053047625036465766440),(593,1837523629790265373),(594,63140865388219903370051416335550390344),(596,435612939535802753929169949410265670205474),(597,1134993977985597470),(603,1825612476385536330874805383479311),(608,193132550029904561722414415878),(610,1837523629656104985),(611,143617366974359995321851920390),(612,37782621630646255477915682),(613,13893214406),(614,8855473083362115977238),(615,2535600813684069037527286237528098),(616,50184320121860138040179832348880232454),(618,102816552444063),(622,986406529787338887),(625,1139531116678127770),(626,1558296054712582170),(628,1080977172749582394),(629,279804675455404998278110265373),(631,202317723639887),(633,986391135013560455),(636,1360219032015683619),(637,123615579906902096089440266),(645,579425459663894030720105799722),(659,511805451490984387251145705099331652354082),(661,118208171557011),(662,1139531114798792861),(663,842260551895662620),(667,43433863667734),(671,23623073872),(673,9298086821201158496334),(676,194620672491619),(677,194621209395299),(678,8634062628076712550547),(692,114852565094406983399596124),(702,76473192009125538680750227),(711,13282160193960348811304),(712,13282196226605859799080),(713,9150670557827942711496),(714,2028471242300489109506482273075206),(719,1117020816129196200),(738,50032745373715),(752,14631231578),(755,1117024662808625240),(756,623996742093032377854448730280),(764,911198831170329092483483123760),(766,62129386946608),(767,138550948626493),(775,1080966170586767418),(786,8633918497494601515146),(788,249),(803,131955220938833),(806,7261360160768999016160686343028808),(826,1548319),(836,15053083657681976754216),(837,14905446625006609326090),(838,1693422187489157224),(839,9335137990317962666160),(846,203417369329699),(852,14315123789751604543522),(856,15089887040847405711394),(859,3449191),(860,3514655),(861,3547451),(863,1630433368712503394),(870,3186967),(872,1612416773058781282),(876,21475172369),(877,1085485721589465289),(884,3547423),(886,277331515939561726010775109666),(889,3187043),(891,3186983),(893,3350823),(894,120407194779795),(895,3186987),(896,76473192009122789901680778),(900,463901001343385614),(901,24181431311148993462222862),(902,3547439),(904,3186995),(907,3350835),(908,3187015),(914,3547447),(920,129207784136843),(922,80273610948709),(928,3547457),(932,3285329),(933,3318099),(936,1035908187906162790),(943,3481935),(944,3514703),(952,3383643),(953,16107880495),(955,3514715),(958,1116972981198831736),(962,3514721),(977,6715263390866586460175),(978,106394770402113085169139856),(987,177),(988,21475319837),(995,14020088512500852293692),(1007,1085468127255675049),(1008,420),(1009,424),(1010,428),(1011,385041),(1016,6973711533054328791094),(1019,109412029908202684592807978),(1025,86447494243346119557873678),(1029,1116978479696125980),(1035,1117024662808887388),(1037,9298140900131283918875),(1047,6936818045462168944774),(1055,13208413748962376736809),(1064,6715331001493094449206),(1078,189),(1081,9150404803113427607606),(1083,21475860509),(1087,13356005721448725102666),(1091,1058448728716075162),(1092,80273610948654),(1096,9335151511563212128460),(1098,15089999657227509891106),(1102,1121528812259319953),(1110,139102986346675),(1114,21475860533),(1117,14315123789751940145186),(1156,927840490828922958),(1173,1116994972370542650),(1181,1035926881885814886),(1208,1139531116342124698),(1209,196819561537571),(1214,12765628834200219279389),(1215,1117024659184681049),(1216,50031738740758),(1220,3547184),(1223,3449209),(1226,132505044304017),(1231,12765628834750780792858),(1234,2080555022),(1239,76473708761182573486997692),(1240,720976),(1244,3481959),(1245,517972787932479526),(1247,270242369075757070),(1248,13429788193594314203180),(1254,11745444009),(1255,129205167055014),(1256,11142297321521979711530),(1258,21475762223),(1259,1080983767806247005),(1260,3691397142),(1262,87971601784967),(1265,114363102093451),(1267,981898531575742554),(1269,1441220604195102737),(1274,7490080713748104462364),(1275,1139543212648317130),(1276,117657543196806),(1279,3449143),(1281,563016481593065532),(1287,1134987379708313724),(1288,6862904954082770862138),(1290,1139531116141191322),(1291,21475319861),(1292,3481903),(1293,118211393175703),(1294,483357),(1296,1657386792527913033),(1297,2080587798),(1299,1859767),(1306,463901001410535438),(1308,3416445),(1314,720663362091032723),(1317,842260551895662682),(1320,3481963),(1322,14905419600110645796898),(1327,8389001245),(1328,1035930179346415677),(1331,9298244509318241714379),(1332,927821796849270862),(1333,193522167308361),(1335,8633787858466026315806),(1339,132505715417264),(1340,102816485294234),(1341,131955691233424),(1342,13208332681418425950255),(1343,8389353560),(1347,3449203),(1348,1053962173465280650),(1351,968361341596418201),(1353,8634062630277010899082),(1354,1085497816217338033),(1360,1058466323385409671),(1363,13208413754460270772294),(1370,517946946456313882),(1372,753744),(1378,2621629),(1379,9298275992726473170974),(1381,1139543212648317098),(1383,2621617),(1387,2039910),(1388,983142),(1389,2039922),(1397,307042983687456028022492430370),(1400,1288072926217846801),(1404,130305953980587),(1406,129205167063215),(1416,990912328639144083),(1418,7600878300365559554063),(1419,76171182131347190535807123),(1427,2039994),(1431,132503701938349),(1433,8389091376),(1434,29922832695026112912244742),(1435,753752),(1439,481935743771099215),(1442,6899902026121131114550),(1448,71032730812578761746538634),(1449,193521630543951),(1450,1630361895557636173),(1455,563012083009732650),(1459,842273747645841542),(1465,21475860539),(1468,63779392733266),(1470,87971601760283),(1472,130306826453197),(1475,87421711761553),(1479,7584022607),(1481,491568),(1483,13651153627726985224245),(1484,76473708738656327737770163),(1485,109413622153383),(1488,30226244894692669781499910),(1491,103366643761299),(1493,118211460325511),(1495,13651113095330338922551),(1496,1396179110094872614),(1500,118208171548817),(1501,98416425255046),(1505,7933036814229268979851),(1507,9298240006262598221958),(1509,1135026962529230864),(1511,1058470171944542378),(1512,11031603344631304355874),(1513,1135026963468754974),(1514,63779392602162),(1515,26391433527334),(1516,1396179110363324454),(1518,1504264403250921486),(1520,1139531115805270173),(1524,13651113095330943262770),(1525,87421443252359),(1526,129207784546474),(1527,927828394320977935),(1531,68723436568618),(1535,6899875013319594303622),(1541,9298244509318241452204),(1543,986399381686542483),(1544,102816753819818),(1546,9335169526511208620205),(1552,118208171556999),(1555,138553096110173),(1559,9335151511563211866284),(1561,128657693171867),(1563,96768768532615),(1564,1450044),(1566,12064621012759039246370),(1567,1139544862318485692),(1568,9298212923639857995875),(1571,990912328639144093),(1575,129207314809039),(1577,136353804386393),(1579,12282216478),(1582,1053962173465305226),(1585,1080977172481056822),(1591,120410617364573),(1592,13208386729564038815782),(1595,1135020365459718225),(1596,927827294809628700),(1604,1116991675178483832),(1608,8043492070650799120522),(1610,1053944579131260967),(1615,9150404784419448447030),(1618,856730678146176996341057290266),(1623,120410617364555),(1624,1396179110363324438),(1625,1139513522210095258),(1628,8486430115490425069607),(1633,8633913996085943459883),(1634,8043483057952845250653),(1636,1630433370859986986),(1637,9150620988537844391975),(1639,175929444237359),(1642,413),(1647,896344759624742151614636867626),(1648,747805852612901954708832616486),(1656,48),(1661,12987624833859011608668),(1663,491551),(1664,11812519982),(1665,416),(1667,594245071879327059109264850984),(1669,60),(1670,1024059),(1671,1135035763588415581),(1673,1080983771161509969),(1677,108203104088588605979025455),(1678,113648177709826069249294394),(1681,8855491099955487432747),(1683,1135043455740772441),(1689,1499256),(1690,13208765039629923311714),(1692,563013732679901276),(1693,114852565094406983399596061),(1695,1080977170870444062),(1696,8486322008206566809616),(1698,16107626608),(1699,1523895),(1700,851206721006551054),(1703,132502896582791),(1706,842269349062525062),(1711,193520154042445),(1722,1548336),(1726,9150638968851158327395),(1727,132503030800430),(1729,995415378242396298),(1731,11812552750),(1733,11409866798),(1734,14315231909132372639788),(1735,1288055334031802385),(1741,68727262249020),(1743,1085497266461343889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c0ca82330981 0x3cc0788111011e 0xa9c12f834d036e 0xddc185830d0546) (w 0x1341668cf10636 0xdc025805d0552 0x19dc00d84251a8e 0x1f9435c8cd50e6e)) (q (w 0x5400587e113fe 0x74c143401b878e 0xddc41f84b50546 0xe445358b5519e2) (w 0x103446d84e9117e 0x23b447388e911ca 0x1dfc39b88e110ea 0x12e3f086b719aa))) (q (q (w 0x2d5428b84fb0ef5 0x2d4c2448a1d040a 0x244c2f388d50a8e 0x226c4ab895f12ca) (w 0x3aa026ccd50efe 0x20fc10280f3069e 0x23442a380fd1a16 0x1adc487895312b6)) (q (w 0xf1c681820f0fc2 0xa9c01280d080bb 0x2a9c1028b550546 0x29ac2238b530bfa) (w 0x230c464841b0642 0x83c66a877f119e 0x1f8435b858312e6 0x4442a3838080fb)))) (q (q (q (w 0x97c12580e70966 0x1f4166830d011f 0x13402e80890b06 0x19dc6a3849b0096) (w 0x1f8454386b713fe 0x540058d03041e 0x12e00d84d9078e 0x11a4163849319e1)) (q (w 0x16ac1ec840909e2 0x348c2a3852100da 0x224c4a9895b02ee 0xc6c681820f0cee) (w 0xc24131803b017e 0xe6a026c3c7031e 0x9415182ed187a 0x33c41bb8d1d0972))) (q (q (w 0x11141008321107e 0x23a4472840d117e 0x238443a88ed11ce 0x1adc66a87c50e6e) (w 0xfbc448405d8fc2 0x1874315846909e2 0x151c16685210c32 0x255c4af88d5044a)) (q (w 0x16c35d87e1150e 0x33c418d84a880fb 0x24e444588cd059a 0x27fc66a873712a6) (w 0x32545ec40898fc2 0x27fc07688d10076 0x2e8204fc0610fc2 0x2ae424084b916aa))))) (q (q (q (q (w 0x109422084171362 0x2a9c1ca8025087a 0x23243f9841b0642 0xaa4681820f119e) (w 0x1f8435b808919aa 0x23c07e4025878e 0x27c2c18025059a 0x13402e807d0112)) (q (w 0x2a1c35b804b084a 0xf1c00a800b0fc2 0x3a4221400b8036 0x23bc47288db0c5a) (w 0x1dfc470887511da 0xf1c0058cd50f8a 0x6e32f8926802b 0xaac354813915e1))) (q (q (w 0xd3c0f5820903ce 0xb341bb830b069a 0x256446b894d113e 0x351c2278cf116e6) (w 0x335439b85ed002a 0x1f844ff87e50d72 0x129200ac3c70016 0x47453f84b50972)) (q (w 0x9666a87d10a06 0x19a409285890991 0x11dc2dd84b906ee 0x9446f83f50b66) (w 0x21d447788e50c5a 0x1cdc2d0829111c2 0x1242025ccd50f8a 0xd341a780530662)))) (q (q (q (w 0x33c446b837708ca 0x200c4c0824b0cbe 0x24dc40d894d113e 0x1ae466a8737031e) (w 0x1aec3f089ff0fca 0x1cdc5b9804d80b6 0x4e4354405d99aa 0x1b64150834d01e6)) (q (w 0x11bc1bb8cb108ca 0xe244a6889f11ae 0x16e467885bb044e 0xfd46a382750b66) (w 0xc54025805d08a2 0x33543e887370522 0x16c35d87e113fe 0x542f6800b078e))) (q (q (w 0x160c316823e802b 0x23b447488ef11ca 0x1845508bc68097 0x24540268b170592) (w 0x33543bf87b30266 0xa444ac896d12ce 0x12c686804b0b42 0x5600a800b078e)) (q (w 0x2ae42e0811508a9 0x11242218cf1024a 0x1c4c38a87170e92 0xf2c17e8ab8809b) (w 0x19a41af84c9096a 0xb441bb883f08ee 0x80c30c80b9009a 0x1adc543820f116a)))))) (q (q (q (q (q (w 0x17b43a087850f8a 0x2de466a87e11a06 0x12c02d862d0fca 0x239c47788e5081a) (w 0x12e470887511da 0x1ac40c9876d08e1 0xd3c0ee80f1090e 0x276430e8619069a)) (q (w 0xddc5ec883f0526 0x6c46b8cf1059a 0x1d0439286b7150e 0x258402d85470fc2) (w 0x25644b6894d113e 0xf1c00580150096 0x8ac2e185aa809b 0x12c686804c80bb))) (q (q (w 0x2e1e3800b002a 0x56115825d0b55 0x270425a82e30f59 0x2ae459b82fd0772) (w 0x13627f828a8097 0x10f203ec50d0795 0x2c217408f866a 0x5fc52a8cf08017)) (q (w 0x27e66a8737116a 0x12da05fca5506f1 0x3364ec89a5016a 0x33545c780a11571) (w 0xe14205826e8143 0x37e153837a81a3 0x2a074c60f11b5 0x3f612580eb8ca2)))) (q (q (q (w 0x2582066c0cd1445 0x2fdc4ac41159a1a 0x22445c08690822f 0x186430e862b08d2) (w 0x227a08fc5470233 0x6e40de888f16be 0x186424384708247 0x18b456c41358c3a)) (q (w 0x254c2818d390356 0x2ae209cc92d12b2 0xf92068c44b01a2 0x117c020413d8972) (w 0x231c048843a8283 0x3c4127839a8123 0xb0c0a8417781e6 0x26941888087059e))) (q (q (w 0x1a2a0c7c7e113fe 0x28d402b825304c2 0x3c407981910e12 0x33543d980d08323) (w 0x65402c8bdc81a3 0x18b401240838106 0x2ae45dc8646804b 0x34fc2334193902e)) (q (w 0x13fc09e864c839f 0x244c2a385830a02 0x242c4838905121e 0x2fa20f6c7e10d6e) (w 0x7be48589130a86 0x34e06987190739 0x344c4b3810f1089 0x309c55c8b5301d2))))) (q (q (q (q (w 0x1aec3f287850eee 0x43e66a87d100b6 0x26c2100c22304f9 0x32bc03642179a7e) (w 0x1f84543861d08d2 0x202c0ad8836843b 0x39c1c0415b8fd6 0x1c9453782cd1962)) (q (w 0x1f8454386b700b6 0x29bc5638bae8447 0xea112c85510c2 0x91401d41f383e6) (w 0x7ee0fd803a8457 0xea0fac1f50075 0x9d412642338512 0x8fe121803a846f))) (q (q (w 0xea121c9cd0075 0xb8401d42459786 0x93e13a8700849b 0xea12ecc150075) (w 0x273c01d426396a2 0x41e083803a84df 0xea138cc370075 0x9d413242198432)) (q (w 0xa163ef803a84cb 0xea144c82f0075 0x9d4312428b97fe 0x36006803a8543) (w 0xea0b3c1670075 0x9d42be42a7910e 0x19e13a80668557 0xea022c0450075)))) (q (q (q (w 0x353c01d42ad95fa 0xad61e8803a8567 0xea157c2af0075 0x9cc01d425b84b6) (w 0x29e053803a84e7 0xea016c02d0075 0x11c01d40c18182 0x106020803a808f)) (q (w 0xea0d9c1b30075 0x2cbc01d42b79aaa 0x26e04d803a8583 0xea163c4d50075) (w 0x9d426641bf837e 0x35e06b803a84eb 0xea028c0510075 0xbb40e3403b8282))) (q (q (w 0xddc06882e30546 0x12e41bd80df0cd2 0xa6c39b87c5096a 0x160c42e884d19aa) (w 0x21a4430867710ca 0x34623f85a10016 0x21540688d0d10d5 0x79c68040d18016)) (q (w 0x1c94149830b03ba 0xc1402d8cf10112 0x80433b8037059a 0x7740354037860a) (w 0x16c3928bd919e2 0x1460d3805080d7 0x23a407480a111b5 0x1aa050c8e111ca))))))) (q (q (q (q (q (q (w 0x284074c3050936 0x28601b86770b42 0xdc05080e911d9 0x2ee43fa403788fe) (w 0xa6c00c82a91256 0x23b447488e519aa 0xdc0c440a1860a 0x1ac0c64037860a)) (q (w 0x342a074c0d10142 0x3a4050831b017a 0x181205ec03701a2 0x7d421f859f0b62) (w 0x6940a383d50062 0x34040ee830f01ce 0xa4c39285ff1b0e 0xdc678805b1a16))) (q (q (w 0x29f2074c0d1017a 0x2f641ca878f0a96 0x1adc1a6843d0d62 0x117c14a82990e4a) (w 0x33c402d87e11a16 0x25643f381e71012 0x506477889f129a 0x17fc0a3c1a311b9)) (q (w 0x34343f387f51a16 0x3442d080e90282 0x1fd205ec0bd006e 0x110c09d82a5028e) (w 0x3354685877f0bfe 0x238447788db19e2 0x1ac0c440e990ea 0x34401b80bd01d2)))) (q (q (q (w 0x68c00c413b860a 0x17fc1a988090283 0x3a409d87e71a16 0x2f401b80d1060a) (w 0x2f401b8314817b 0x155c30c403782f2 0x68c3fa40bd8aba 0xee1d7803a81a3)) (q (w 0x2f641a781e30d61 0x1cdc2628d0b142e 0x2f402d872519aa 0x3a616687e1150e) (w 0xde090865b006d 0xd3410481b707e1 0x342c6788bd9069e 0x2a1c05e805b0e4a))) (q (q (w 0x65a090c2cd0fc2 0x2774508413b860a 0x283a0a3c1a7151e 0x69c0bd89dd148a) (w 0x12cc2c1822282f7 0x21541de88650032 0xc14005886910c2 0xb120d3cb27006e)) (q (w 0x5e405041e39442 0x47c4fa40a1834e 0x10fc530835109da 0x4b40a68031156a) (w 0x39c37e81a51112 0x18416981dd0622 0x2a1c02d872509b2 0x109416680370fc2))))) (q (q (q (q (w 0xbc2578104823f 0x384181812d034a 0xc1408f825b044e 0x4cc4a8411f806e) (w 0x1dfc4ad895f121a 0x462099ccd50f66 0x64c00c4119859a 0x1f8454381188327)) (q (w 0x46427e81928233 0xc1409980890a8e 0x69c050811f0cee 0x4661828325006e) (w 0x2cc151834d002d 0x33c468581b703d6 0x16c3928bd91962 0x1f8454382cd017a))) (q (q (w 0x81466a873701be 0x1f84543861d03da 0x151c681820f059a 0x341a0f5c3050112) (w 0x20fc3188a6b002a 0x7ac4b28cf1121e 0x33543bf819316aa 0x121c681820f0d6e)) (q (w 0x2242a386190c3a 0xb343f08a87060a 0x68c32340158266 0x4640bc80148113) (w 0x69c01b8677023e 0x53417540158142 0x39c1464119825a 0xdc03081a505a6)))) (q (q (q (w 0x1dfc6378b52823f 0x151c30e846919aa 0x53616687e1150e 0x16f401e863303c5) (w 0x18640a6891500ba 0x340c10787b30a8e 0x1f8454382cd017a 0x48466a873701be)) (q (w 0x259a02ec1150246 0x335439b805d16e6 0x46402d8725023e 0xdc00a82cd034e) (w 0xb64071405d8142 0x340453d80c70316 0x424122806500be 0xc4408280d703ba))) (q (q (w 0x1445c380e7005e 0x4b41a585ff034a 0x89c0708303065e 0x1aec392830504b6) (w 0xb340d3803700b6 0xbe02e80150142 0x43c074817b104d 0x4544ac8915126e)) (q (w 0x4b45c34051806e 0xf45e58ab5184e 0x48c028821106a6 0x4540d38cd50f66) (w 0xdc00a805d005e 0x22408e403d8142 0x259c4878931021e 0x4540d3803d1242)))))) (q (q (q (q (q (w 0xdc00a805d005e 0xd44a940158142 0xd60f38bd8805f 0xd401ec31b12a5) (w 0x5402d87250142 0x8bc01a8116802b 0x4ec00a4035859a 0x1460dc84f8802b)) (q (w 0x2ae200ac0150319 0x1ac425182f9089a 0xb0c3fa88330db2 0x12e41858bb9028e) (w 0x77446e892b096a 0xa4c12c8d01042a 0x33c468587370e4a 0x21d400a8cd500b6))) (q (q (w 0x2c42a88ed11c2 0x1aa436680f480bb 0x840058d0b069e 0x276402d87250616) (w 0x1ac02e405f859a 0x12f402f405d831a 0xf7465880af042a 0x1c9442e884d10d2)) (q (w 0x2154685834d00b6 0x218c67882990526 0x17401b800b002a 0x10c0d680a480bf) (w 0x5540b983f304a2 0xd2c149805f045a 0x342c67887ed1052 0x215443483230f72)))) (q (q (q (w 0x5402e8cd50e6e 0x79c5d840438016 0x21d447088e506c6 0xc0c0d48b7c80bf) (w 0x2f6407382771a82 0x19dc182805f1962 0x1c9468587e70086 0x33c414c829500b6)) (q (w 0xc140cb816d00ba 0x544025814480bf 0x1ac42c380230946 0xccc15e80b10586) (w 0x2384473840d1066 0x2f64187830b10ea 0xdc1828a6103ce 0x1c9468580150bda))) (q (q (w 0x83c3f086b700b6 0x33c414c82951a06 0x17433b805f078e 0xc140a04015831a) (w 0x212202fc29d100e 0x10c0c3805f0f72 0x1cdc02e895f11da 0x5402d870d19aa)) (q (w 0x164200ac13b006e 0x3f4218404387da 0x5e400a405d8cc6 0x24ac0a3838e802b) (w 0x54476847711ba 0x2a1c005822500d6 0x17e01b80150fc2 0xc8c46e80d1071d))))) (q (q (q (q (w 0x17c01a801511da 0x1cdc0058369044a 0x2a1c02d872519aa 0x5601b80150fc2) (w 0x16ec33f81370c0d 0xa4c6c38227028a 0x1dfc39b837719e2 0x5e400a403599aa)) (q (w 0x127a00ac3c7031a 0x351c4294037912a 0x2222005c00b002a 0x17e03081070dfa) (w 0x92c00a80eb10a5 0x1166a38015008a 0x54035c31b11a1 0x1fca044cd47008a))) (q (q (w 0x21440ce81a90fce 0x5445f8497002a 0x2860228cd50e6e 0x21cc4d88441009d) (w 0x284027ccd511aa 0x28600a800b0112 0x27ac1a589af11ad 0x2312052c7f306ee)) (q (w 0x1cdc052845f1756 0x164a052c3d519aa 0x10fa063c43b1992 0x30841d484b103ee) (w 0x13c4d880190966 0x233c063844108ae 0x83c1ea80a51986 0x5445f8d030142)))) (q (q (q (w 0x351c0058089008a 0x10ea027cb27078e 0x17400540a194ce 0x235c08e88c68017) (w 0x1f1c2248a5480bb 0x29659988b506a6 0x125a063c0f70ef9 0x1fdc1ec88c717c2)) (q (w 0x106c4678cc30b5e 0x29ac05288d704ca 0x1cdc3bf87d114a2 0x233446a8cd50fc6) (w 0x22fc43888c91186 0x13c1488089002a 0x2e00580451a8e 0x2952022c65f0809))) (q (q (w 0xf1c005404f85c6 0x54038400b964e 0xc9c005cd470016 0x2c66a82f2802b) (w 0x1484456820a80e3 0x226005836d0a5a 0x13f455c84410879 0x138c22c83db0576)) (q (w 0x296005827d142a 0x10fc22c84ed0575 0x70432283a909ba 0xcec0b18c2f0416) (w 0x346005823f025e 0x1b4204835915d5 0x20fc0a2837706ba 0x2594422895b005e)))))))) (q (q (q (q (q (q (q (w 0x1cdc468889312a6 0x35e3f189b919aa 0x1c413e80d10149 0x10ac06e84a2814b) (w 0xafc0e140d196a6 0x3860058547043a 0xddc53584eb16a5 0x24e4420890b19e2)) (q (w 0x11a434e80e112ae 0x33543bf87371526 0xfa070c7e1150e 0x147440b80fb03b2) (w 0x11a415d838b09fa 0x1b430b85bb07b2 0x1f845438547028a 0xa8c24840e3844e))) (q (q (w 0x33c406f8a230106 0x218444589391216 0x2ec17380e3119a 0x82c0e0862b0c8a) (w 0xcec0b18247185e 0x335439b80e1025a 0x1f8c3af805b0dd2 0x19dc113808901ae)) (q (w 0x19dc09980190016 0x25c457c8b988113 0xdb4246852d0a42 0x22205dc00b02ae) (w 0x8fc0978071014a 0x1cdc11d40898016 0x22604480a599aa 0x2a9c1ec8395087d)))) (q (q (q (w 0x1f8c4dc854700da 0x2544b640e1844e 0x76c34640e392ae 0x33543e2895f12c2) (w 0x4f4264856881d3 0x24e44ac80df06ee 0x1cdc07180e11116 0x3861138cd50fa2)) (q (w 0x20fc1af85c11a0d 0x12d425c8145116a 0x25944b3802f06ee 0x384468839712a6) (w 0x26e466a873701d2 0x342070c2270fc6 0x156c46b886b113e 0x25466f806d154e))) (q (q (w 0x33543bf8547028a 0x29444dc805b0dd2 0x242a068c13d0fc6 0x346068895900f2) (w 0x5a4036842901b9 0x21944b3802f0886 0x23444498941121e 0x1ba466a877f01a2)) (q (w 0x38c4b240d180b6 0x334183821c81bb 0x24544ac85470642 0x26e426c88d710d6) (w 0x1322066c0150fc6 0x15a404e893901be 0x1cdc09e80cd012a 0x2de204accd50fa2))))) (q (q (q (q (w 0x1a7404a802f0656 0x50c0ab8a9308d2 0x3743f08a8701a2 0x8fc070800b01d2) (w 0x1c4052800b044e 0x2a044c3250112 0xd9c005409585ae 0x3361b2800a813b)) (q (w 0x2a070c22b0015 0x58c00540eb82ca 0x3ee0ab800a81eb 0x2a07ec1610015) (w 0xcf4005410582ba 0x4260a9800a820f 0x2a087c14b0015 0x53c005411582b2))) (q (q (w 0x4661a0800a822f 0x2a08fc3450015 0xd0c0054121868e 0x4de1a4800a8247) (w 0xb4209dc0150471 0x4bc0054141802a 0x51e11f800a825f 0x2a0a5c2db0015)) (q (w 0xcec005414d8672 0x54e525800a829f 0x2a0abcb450015 0x2c4400541598fe2) (w 0x5865d3800a82bb 0x2a0b1c24d0015 0x5411a4165849e 0x5b6189800a82d3)))) (q (q (q (w 0x2a0b9c2630015 0x1064005417b84de 0x62e623800a830f 0x2a0c6cc110015) (w 0x303c00541938726 0x69e00a8ce0833b 0xd8a0d4ccb30015 0xa2400541ad802a)) (q (w 0x766297800a8387 0x2a0edc28b0015 0xb7400541e38542 0x7b620f800a83d7) (w 0x2a0fac4270015 0xa9c005416782ce 0x8162a6800a8403 0x2a104c4030015))) (q (q (w 0x60c00542118556 0x19e033800a8307 0x2a10ac21b0015 0x30c005421b855a) (w 0x876236800a8187 0x2a0d8c1b10015 0xdac0054223852e 0x8ae279800a844b)) (q (w 0x2a116c2b50015 0x904005422f88ba 0x8e6230800a846b 0x131a11fc2730015) (w 0x29c0054241802a 0xb6016800a814f 0x2a060c0c10015 0x11c005424594f2)))))) (q (q (q (q (q (w 0x92e15b800a808f 0x2a126c2c10015 0xb1c005409b8136 0x6fe0df800a849f) (w 0x2a128cb670015 0x92400542138426 0x57e00a815e8493 0x2a0cdc0150335)) (q (w 0x540c8400b8292 0x36121800c802b 0x52612982551725 0x2c4059841b0c39) (w 0x5240b4419181e2 0x210c03c890c8293 0x2240c4407992c2 0x90e32f80328113))) (q (q (w 0x51c022425b8612 0xc5a131c309000e 0x314c10b4247848e 0x91c07381031446) (w 0x4b4083814f0cbe 0xc240fd812f04c6 0x249c69d80e28207 0x3ec32f814300f2)) (q (w 0x33543e8810304c6 0x96c07c82271a8a 0x3da038c08900e2 0x362a03cc0470486) (w 0x224038830903f6 0x48a038c0890ca6 0x61427a408990da 0x38e1d48475087a)))) (q (q (q (w 0xffc6bf868f09ed 0x38404e83ab0782 0x327c30b4103828e 0x288a0a1c41b11ae) (w 0x26c425584b30156 0x75c21e84750882 0xf5413e84dd0752 0xf5400483a100e2)) (q (w 0x26038824d0566 0x1b6410681fd0fd1 0x56c67d850f03a6 0x6bc1bd841d04b2) (w 0x1a7430b81270aae 0xbec234862b0602 0x12c401481ff0d2a 0x29dc68085bb05ca))) (q (q (w 0x1cdc11380d504e2 0x1f845438cd50efe 0x9f468583a50762 0x53c004824d0742) (w 0x51c07a81c101c2 0x1edc038812d01f6 0x2415983c08013 0x3d40e08071049a)) (q (w 0x2b3c2f44009828e 0x1c412680090566 0x3d40e08cd50e6e 0x62404480e1028e) (w 0x12c421a80408013 0x2a4c1578019079e 0x32c04a819d02ba 0x51c038824b1776))))) (q (q (q (q (w 0x384004814d020e 0xfbc07181d68053 0xa41ea801906de 0x1060388009020e) (w 0x6bc67d84410145 0x13f43db803f1572 0xe8425384ad00e6 0x5b405d82d50756)) (q (w 0x9ac17b81d1029a 0x51c00384051526 0x38466a877f020e 0x1ce6be8956807f) (w 0x1cc3168c4112b1 0x2f54543861d007e 0x10454984690fc2 0x384038824d0052))) (q (q (w 0x2408382bf028e 0x89456540098312 0xc9400480a48053 0x8b414881be8013) (w 0xfe070820103d6 0x73401681fb062d 0x4640148373031a 0x3d46c382df0326)) (q (w 0xa14104803f01d6 0x35fc680402981c2 0x9440d4800f03e6 0x194c03c81c1025e) (w 0x17a2007c0610486 0x4bc0078d0103e6 0x1c4329802900f2 0x70c1a58c390012)))) (q (q (q (w 0x1012007c0090486 0x51c08183ff033a 0x6c4119402d8756 0x194c12e865f005a) (w 0x7cc18b402d8052 0x52c10285e900de 0x4bc0a3865f080a 0xa601686530052)) (q (w 0xa406081b30465 0x35d409140298ca6 0xa4c16f8d7f0326 0x3c014c0f90052) (w 0x92a007c00900e2 0x3c07a8d8705de 0x82a004c7b70012 0x2240a6800f812a))) (q (q (w 0xb61258213025e 0xb401fc47b1a01 0xb6004821302c6 0x3e097800f0495) (w 0x48c00783a90031 0x2a241498b930696 0x58c0048213005a 0x3c091402d814a)) (q (w 0x58c148817310da 0x30ba007c009005a 0x3c0038041885a 0x5cc4368123025e) (w 0x2401681630522 0x3e436811e800f 0x16f41334007800e 0x774190892d12b2))))))) (q (q (q (q (q (q (w 0xbf4267402d9a02 0x4741618669096a 0xe9c1cb802f12ce 0x254c49888d10656) (w 0x294466a87c51126 0xddc3f08a870fc6 0x1be02d874101d2 0x37403787b70059)) (q (w 0x243f189b901d2 0xa4400380a7044e 0xa1c3fb8958800f 0x46c25a840f0b7a) (w 0x7bc5c78b53027a 0x33543bf83a7017a 0x1f8454387e314a2 0x37c0d6402d81ba))) (q (q (w 0xba40dd85bd0b7e 0x3441bb806f005a 0x156c06e805b0e82 0x3a016c0e90a16) (w 0x6ac01c4007800e 0x241a003c007001f 0x318c02e403989de 0x7445cd8d0080bb)) (q (w 0x324406484b10416 0x12cc01f81db0496 0x8fc678825f0526 0x64070814f025e) (w 0x854149803e80e3 0x8fc03880d719e2 0xfe33b80e1044e 0x257c544800b0255)))) (q (q (q (w 0x2401f886912ae 0x3840038107047e 0x151c69a8a888017 0x643f189b90272) (w 0x3a406e806f047e 0x38411380090016 0x13f404c400b8312 0x17e401884e5087a)) (q (w 0x362c0e682d905ee 0x4640b081f50526 0x1ecc3bb821b02ce 0x8fc66a87e510da) (w 0x16e41ec85b50b76 0x732018c12d0522 0x5840fa8d8b08f6 0x24018823f10da))) (q (q (w 0x2e0c4800b000e 0x233446387f71185 0x2ae431580748063 0x1f142f885f30cd2) (w 0x243a01fc5bb19aa 0x1be4a989310fee 0x24d201fc03f19e1 0xfc4ab89130fee)) (q (w 0x19dc099850b00de 0x89c070814f005a 0x243f18a51000e 0x1cc40b9403f8016) (w 0x584020811880df 0x1bc01f823910da 0x24003800b0522 0x94c12a8378807f))))) (q (q (q (q (w 0x3cc029819102d2 0x1740168a23032a 0x2a1c037803f039e 0x16c3f087410dd2) (w 0x1c09680090522 0x5ca003c1890016 0x1a005c06f02c6 0x17140af4007864a)) (q (w 0xfe0968212805b 0x3842e881830019 0x19a4288807c801b 0xd6c51c898f0d02) (w 0x366c39c873b06be 0x24b449b862d043a 0xfc27240419102 0xea454a403f87b2))) (q (q (w 0x84c08b8a0f1b0e 0x643b8803f184e 0x14e070821d0e6e 0x1a043e88771007d) (w 0x104029862d0a06 0xa442da85b90b76 0x11c126800d047e 0x24003818901c2)) (q (w 0xa44005400d864a 0x2e004800d0312 0xd2c11380ef01a9 0x1d0467f82930476) (w 0x24b4497805b19e2 0x1ac41618410801b 0xf7c15282f90df6 0xfe42d689390ffe)))) (q (q (q (w 0x12d406a85bb028a 0xd2c12c84b90222 0x5543928a510526 0x16c3f18cf119fe) (w 0x36113800d0076 0xf642dd80970875 0x317433a806d028a 0x344ab807312be)) (q (w 0x36052823f044e 0x110404b81591571 0x16ec1ec86db051e 0x1f8c52885ab0b5e) (w 0xec113823a8077 0x231c20d805b0e82 0x3613e800d119e 0xa4c11d86bf01a9))) (q (q (w 0x33c43a08a510696 0x29bc02d87e31a16 0x24006886110c6 0xc940c480070016) (w 0x302c10c85e8801b 0x1c1268cf10526 0xfe005800d0077 0xd446b404182f2)) (q (w 0x3402088cd119e 0xfc56d80070016 0xd615f8122801b 0x142c4af811102a9) (w 0xd2c11380d50b76 0x16c3a08cff0476 0xc41138d86807f 0x2944003803f119e)))))) (q (q (q (q (q (w 0x2c00680090fc6 0x134025403f8f6e 0x16a406c82570f56 0x1fdc53583e11abe) (w 0x218c42d885714de 0xfc42e886110d2 0x33543f1877f14a2 0x3400385ed0012)) (q (w 0xec0c486770016 0x9a003c3250016 0x38403c8173000a 0x1c00482910017) (w 0x5aa006c00701f2 0xee1218079028e 0xfe0038009001a 0x1fdc04185c50291))) (q (q (w 0x1ba432f890307c2 0x29443f2876100b6 0xc240098d450fc6 0x2d4c22380d28083) (w 0x10448583c307c2 0x1f943b0877f027a 0x33543d98d450072 0xf84041802c8073)) (q (w 0x1ba401c891300e6 0x29443f2876100b6 0xc240098d450fc6 0x4cc62b802d8bc2) (w 0x343c5a940398cee 0xe40e7802d121a 0xb66a28cd50efe 0xbe4110846b167d)))) (q (q (q (w 0x29ac2e2826906ea 0xf841968d5f06fa 0x246448f89171206 0x33543bf805b0dd2) (w 0x197c42c87e314a2 0x73201cc0f70026 0x7ec020c109022e 0x362c06083b51912)) (q (w 0x25f41138849050a 0x24d4489895f0fee 0x1f943bb886912ae 0xb401c87e314a2) (w 0xfc00680070012 0x10f2004c00701f2 0x362a380a10da2 0x1e00386530011))) (q (q (w 0x14144cf4009849e 0x17c0148308805b 0x24003822b01fa 0xa44005803a8053) (w 0x42c013400b81f2 0x240c01688388073 0x1f943bb891f122e 0x31c0fd817b0077)) (q (w 0x4b40878105022a 0xa4005809b0072 0x22003c009000e 0x233a003c0070ca6) (w 0x21dc41440098062 0xd2c01a400b90d6 0x3d407587508053 0x19740cb80068063))))) (q (q (q (q (w 0x3ac0e64007800e 0xc6c003403981ea 0x1c023c0ed007f 0x269400a81948097) (w 0x13615f8120802b 0x215a029cbd1034d 0x21b41aa405d8872 0x19a202fc04b0ba2)) (q (w 0x12e43cc86310b1e 0x1640aa8483166a 0x16ec0c885ab0b5a 0x9dc1aa89a5032a) (w 0x25441a5829504f6 0x7940ef837719e2 0x1ae40db8ccb03ce 0x33543e287370fca))) (q (q (w 0x1f8454387e314a2 0xb3c0bf4059800e 0x24f452a806f8616 0x10fc43c4071911e) (w 0xe542ac83d9015a 0x151c4dd80e500da 0x1c244e8808d00e2 0x27fc5d887e31432)) (q (w 0x15640a840718fc2 0x644079829901ca 0x1ae44d28a35002a 0x27fc5d88a870fca) (w 0x33c203ac1b90fc2 0x1c403a807984f2 0x5440bf828280e3 0xc3c1678a5501e6)))) (q (q (q (w 0x24ec1858cf1040e 0x1c4445893912a2 0x17b40d080591762 0x27fc3f18a190cee) (w 0xd5202cc0070fc2 0x1cdc0a285bb158a 0x9dc4c4407599aa 0x1c4c0cd861880fb)) (q (w 0xe0a880030c62 0x9e44d281910046 0x1f845438cd50e6e 0x15cc467823110e2) (w 0x232403e856f0b12 0x1f8c4dc841b00b6 0x233c03a8989119a 0x16c02c88cd11aa))) (q (q (w 0x89c0264059800e 0x79c03a830b0696 0x218442988631a16 0x17c3f089ff00b2) (w 0x3632026c0070096 0x1b40f4840906ea 0x1f8c50c8283028a 0x136192804c80bf)) (q (w 0xc3c04084831175 0x253467880151762 0x27fc3f286b9113e 0x5203ac1e70fc2) (w 0x28643f286b907d2 0xa418540158fc6 0x1f844ff81e706ee 0xa60038cd50e6e))))))))) (q (q (q (q (q (q (q (q (w 0x33c445d8483061d 0x27fc48388791762 0x20e040808d0fc2 0x149a01bc3bf006d) (w 0x24ec3168377040e 0x222c49c895712b2 0x335439b87c50052 0x12c11a804d0bda)) (q (w 0xdc33540298522 0x1cdc3e283770cd2 0x23542b58668806f 0xa0c02b813a8113) (w 0x1c440a086190112 0x2bc14a88bb0dfe 0x16844d281951312 0x1ae402d88c910e2))) (q (q (w 0x286466a87c50fca 0x15e3f08a870fc6 0x231c21d83d90b89 0x2c5404f842308be) (w 0x1cdc3f988b500ae 0x235c64f8cd50fce 0x21c446488cd10a6 0x13402580070052)) (q (w 0x8a4248818e8053 0x26ec41f80ad0462 0x227c4a689610a8e 0x79c5d887e31372) (w 0x71a044c7e113fe 0x346c130883f0ab2 0x3cc11882290a8e 0xfa438480150322)))) (q (q (q (w 0x1f8c4dc8a19134a 0x27fc0f38bb1150e 0x9a416540958fc2 0x644079820d0462) (w 0x2a1c4d28a350e12 0x26e40f3856f0fc2 0x156433440978fc6 0x33543e28191013e)) (q (w 0x25431687e1150e 0x224187830b0376 0x2260f387e113fe 0xe5404689951225) (w 0x1f9c53e8097100e 0x22444d807312be 0x2263f189b90bda 0x18b46788299006d))) (q (q (w 0x222c49c895712b2 0x1c66a85ed0112 0x170c02a8016812b 0x1c240a2806d003a) (w 0x76011830e802f 0x2ec4167801702a2 0x79c41f8a7d0c32 0x21a4431886b14de)) (q (w 0x213442e8861158e 0x27fc3f189b9012a 0x5e00387e1150e 0x280c341840f0b29) (w 0x15605c824105d2 0x1540f480231375 0x1ae44d28195003e 0x2a1c30c87d10fca))))) (q (q (q (q (w 0x1f8c4dc82030fc2 0x280a02accd50f8a 0x90413482e908f2 0x2e402a80870102) (w 0x327c46786190406 0x50c46b841b11aa 0x21c446488cd10a6 0x1f144dc8a87002e)) (q (w 0xa466a87e30fc2 0xa6026804b000e 0x10f4220845f01b5 0x22743ff404d8846) (w 0x1b6046807b1216 0x10a014c3250051 0x28d4384820d0452 0x83413486888087))) (q (q (w 0x3941408023076e 0x117c00640959376 0x25e58a87a3001b 0x5da04cc2270489) (w 0x27544a9409b876e 0x28e0f38bd68143 0x3c4183839f0269 0x79413d89a5032a)) (q (w 0x2a1c3f286b90e96 0x120c0c040a58fc2 0x294141808102fe 0x1f8c3f08a1913fe) (w 0x295445d86f30a92 0xa4173800719e2 0x218449c888b0b42 0x60204cc0290132)))) (q (q (q (w 0x13404140a581e2 0x29459a8573072a 0x1ec6788299052a 0xb9c00a80870102) (w 0x79c2d0804b0052 0x1f8c4dc87e50f0a 0x1c04c87e113fe 0x117c2d8843a809b)) (q (w 0x33401a40839b3e 0xa4026800b0616 0x27fc66a873703ce 0xd600380990fc2) (w 0x1a411382930145 0x26401a809d1596 0x12c0148291000e 0x13638181a6806b))) (q (q (w 0x2c540128423118d 0x16842f682e700ae 0x235400388531192 0xa419288d7193e) (w 0x9601a88cd0096 0x2c5402bc3c9011d 0xa4c322827f135e 0x1a461f8227030e)) (q (w 0x9404e8acb0ba2 0x1c01a87e31432 0x9602580290522 0x5a01ac27b00dd) (w 0x1a6012804b15ae 0x120c09881ad06ed 0xa5401a89a5032a 0x33c452a88bb0532)))))) (q (q (q (q (q (w 0x24e443080690cee 0x1ae401482e71116 0x27fc66a87370fca 0x5a01ac0070fc2) (w 0x5e0258025064a 0x28c11383f70241 0x2740f387e113fe 0xb3c011815080d3)) (q (w 0x26ec185830f015a 0x1c4426885d10c6 0x5c33b80690532 0xa4173803503ce) (w 0x1c01287e113fe 0x8a40c881e0802f 0x33c14089a50462 0x1f8454387e31432))) (q (q (w 0x1f8c4dc8096806b 0x782034c8cf10a6 0xb9c3318095052a 0x1be46488710bda) (w 0x23540a18c9f00a9 0xd40c8801f00de 0x235c03489a5032a 0x28643f286b905ce)) (q (w 0x21c43f08a870fc6 0x106c42988cd1192 0x1f44dd4069919e 0x10f41ec83950b5e) (w 0x2c543d1845f0876 0x294402d82e7006a 0x214c46688c90fc6 0x15ca01ac8cf0836)))) (q (q (q (w 0x7c13081e10046 0x1ae44d281950322 0x2a1c3f189b90fca 0x2b42b9406f8fc2) (w 0x2954037827b04f2 0x1a433b8035052a 0x2334429841b119e 0x26e400b88711192)) (q (w 0x1c02580250fc6 0x5d400bc02905ce 0x5fc0b880be804b 0x10405488410562) (w 0x24b400c84730ea2 0x1ec3ff845f189e 0x17b42d082e7004a 0x24e444582910e62))) (q (q (w 0x1c094890b12b2 0xda012c017025a 0x1b44ab8cd50c5a 0x9449d820702ea) (w 0x17b4445893912b2 0x5c0038291046a 0x1fbc3fe809e804b 0x155c04f402980f6)) (q (w 0x10f41ca8a7d037a 0x5403a802908be 0x3c43f189b90b42 0x27a014c0071446) (w 0xa448a890710f2 0x9400a8a2301e2 0x5c09680070252 0x2f4c27240158b42))))) (q (q (q (q (w 0x16e45e783d910b6 0x961488017025a 0xa4c14e80830fd9 0x1c01282270146) (w 0x3ec005402590c2 0x89c5f685b907fa 0xa4400b87310e12 0x1ddc0128cd50e6e)) (q (w 0x5400388610fca 0xc2c16782608017 0x2140458cf114aa 0x2ec401288570016) (w 0x1f943f0877713fe 0x213442e886103ce 0x242005c007002a 0x1fcc3bb845f189e))) (q (q (w 0x4a43f387e51186 0x1c005885311ae 0x132005c017025a 0x3b40bf835f053e) (w 0x168403a80511a16 0x288c07887e31432 0x4b43f286b9032a 0x5c01e800703ce)) (q (w 0x14a00ac0070016 0x333c14f80df06be 0x21ac43281e71762 0x54426885d10c2) (w 0x286466a87370b42 0x2c3f089ff0fc6 0x1c005806b000e 0x128402b81d68017)))) (q (q (q (w 0x1a4c27684131b06 0x9244fb814f0d2e 0x561488acb0ba2 0x5c003800b008e) (w 0x27dc0a784528017 0x961bf8acb0ba2 0xbc53e809b0add 0x79c3f189b91126)) (q (w 0x24e404f89588053 0x1ae40ca80071116 0x222017c12d0fca 0x288c0c8802f064a) (w 0x2c3f08a87025a 0xa201ac017000e 0x20401780350636 0x4a451181950322))) (q (q (w 0x1f9435c8017025a 0x1c00587e1150e 0x186416781508053 0x1c24021862d107e) (w 0xedc3f08a87172e 0x26e468d81e71376 0x62c255402f8fc6 0x18c61981f70802)) (q (w 0x7401740358882 0x1f8442e884d13fe 0x10f200ec1e71376 0xbe21f84cb006a) (w 0x215c21580790b5d 0x29442f6801d005e 0xe543f1886b14de 0x21840f388631376))))))) (q (q (q (q (q (q (w 0x10ac220805c803b 0x21fc1eb8a3507b2 0xe5400e8865053e 0x29bc43581e71376) (w 0x5c014886110c6 0x1f8c5288cd50f66 0x210200ec0070016 0x1d442728505022e)) (q (w 0x278c01883d913ce 0x117c239843b087a 0x1c48587ff0142 0x2b44dd4029825a) (w 0x79c33b8070805f 0x363c09480190052 0x1ba466a8737025a 0x1c3f2877700b6))) (q (q (w 0x79c03c802e8053 0xb3c01182608063 0xa0452a830b061e 0x1c943868bb10062) (w 0x26ec017823100b6 0x2174431803183ce 0x19dc0148861109a 0x2c0038017003a)) (q (w 0xe841d18038803b 0x10f421d809d0802 0x117c02c89e30226 0x12418d88d108b6) (w 0x4a44618d8f0fe6 0x16c3748017025a 0x74429800b000e 0x1adc006806a8053)))) (q (q (q (w 0xa446788cd0fc2 0x363c09487f31186 0x16c374801d10a6 0x1c00b800b025a) (w 0x544141400b832e 0x5e32e800a801b 0x4fc13484c5033d 0x197c005401d815e)) (q (w 0xd6329800a8053 0xa600380290ee5 0x25201bc05516f1 0x151c00f805f04ee) (w 0x16c38683e9015e 0x1bdc0f8800c8073 0x1342006c2991176 0x295445d82610dee))) (q (q (w 0x186201ec3e90532 0x5041e682830b4e 0x3438880230042 0x4ec141400d9176) (w 0x1bfc00080210083 0xa5405788bb007a 0x1f943b0800c8003 0x1c341f487e1150e)) (q (w 0x24a006c08d00b6 0x269404f80b7016a 0x863f08a871446 0xf605880b317a9) (w 0xd2c10f81930245 0xa4c38589bf0882 0x9406283d9044e 0x8d400389f71596))))) (q (q (q (q (w 0x18bc027404386fe 0x10c00d40478c62 0x6e0038291011a 0x10e48481930351) (w 0xae41aa8bef1a91 0x89c149804303a2 0x942e8837f018a 0x8d400d89151596)) (q (w 0xa4401a80290016 0xe200dc007002e 0x257c4ab8989052a 0x16c04681290a6e) (w 0x3dc00280448073 0xe4094812d0422 0x74219892c8087 0xafc05e8989008e))) (q (q (w 0x29ac002801302ca 0x1e1418280f702de 0x14dc3f08a870fca 0x16c386808d07d2) (w 0xe40218129025a 0xa002c0070bda 0x17c13b89bb0732 0x151c14a8299003e)) (q (w 0x25644a689611312 0xfa40578039000a 0xc1404685370252 0x16c38687410bda) (w 0xe00387e1150e 0x8c30c863102a1 0x9dc09b89bb057e 0xa5414c805f044e)))) (q (q (q (w 0x262409680af003e 0x1ae402d89a5032a 0x151c3f08a870fca 0x9e413d802e800b) (w 0x244c486800519e2 0xc485890710f2 0xa42f6800b0036 0xe01a8017000e)) (q (w 0x24e44c488b50001 0x638683e90e82 0xe1c24286ed0249 0x1c440a0809308e2) (w 0xa6452a88bb0e96 0x1c341f48989052a 0x2462002c741116a 0x2a1c18280050cbe))) (q (q (w 0x2bc02d808d0fc2 0x10200dc5370252 0xa5445d81e10dfe 0x7638683e91312) (w 0x2f42b683990481 0xdf400e85590aae 0x469988b50036 0x14dc09483e9015e)) (q (w 0x1ae42f68305011a 0x16c38687410fca 0x1c3f08a870d6e 0x4fc00240018b42) (w 0x1f9435c8195003a 0x1d0445a87e1150e 0x16010803d00b6 0xecc010803d013e)))))) (q (q (q (q (q (w 0x242c48388791226 0x17b418285a10002 0x342a000c677000e 0xa5404a81e106b6) (w 0x255c0398989003e 0x2341f4894912be 0x4a4057805b0e1a 0x344c4401b8a6e)) (q (w 0x2bc02d893912a2 0xda006c5370252 0x1c341f480050a8e 0x902002c62d00b6) (w 0x2f4638801f03d2 0x142ac8557127a 0x6c31688b5001a 0x14dc09483e9015e))) (q (q (w 0x16c3868741011a 0x363f08a870d6e 0x14010803d013d 0x241c43c89130766) (w 0x19dc000800d1216 0x1c01a80170006 0xa42f6800b060a 0x2492000c00b18ae)) (q (w 0x5c32f803301ee 0x60058001006a 0x8da001c1c1045d 0x78c117826b03aa) (w 0x196c18d8274800b 0x400381a501ce 0x2ee44bf400b8032 0x275c0fc8019166e)))) (q (q (q (w 0x2c07e810f0636 0x2e3148001000e 0x2c000810b05fe 0x5e32e80c6801b) (w 0x259449889d704d9 0xfc48789411126 0x4c08780fd025a 0x340828115002e)) (q (w 0x90c00086290016 0x340828115002e 0x2e31480010016 0xc032807708c5) (w 0x207a006c001045e 0x24e4445892d092a 0x6e65c830e8027 0x6c00981e7061d))) (q (q (w 0x83c02d87250012 0xd8463c40099a06 0x1a1c2dd82f08027 0x110463c836114be) (w 0x33543e88c271572 0x411180028037 0x349c43b880a8007 0x1e940d18c27166e)) (q (w 0x16c3a087e50f0a 0x39c0808008803b 0x1c1178227034a 0x196c00680030002) (w 0x14ac00c40098032 0x2004c0010012 0x2600480191842 0x36329865d004d))))) (q (q (q (q (w 0x3200fca2706fd 0x201a010c0010216 0x2e4c63b829d1406 0x8400440239572) (w 0x69443680c28013 0x5f400080030043 0x12bc0d240038002 0x19450d4027932a)) (q (w 0x66408f8237034a 0xa632883770696 0x12013c0270001 0x1c00080610042) (w 0x1fa45e5848a800b 0x40432887e7100e 0x1d040148027000a 0x2c003800100b6))) (q (q (w 0x40d280090006 0x42c00680038032 0x42001c0010006 0x283c3bb8025133e) (w 0x714662807f0fca 0x4b40a981d914d2 0x3f408a810f020a 0x8c0098c76800b)) (q (w 0x309c29f801d17d6 0x1f943c2865b002a 0x3f408780070ca2 0x40058003000a) (w 0x203c01840098032 0x3640e8821103e 0x20c4463802d119d 0x332c18540139186)))) (q (q (q (w 0xd2c033823d057e 0x16c392800d1a16 0xbdc015400d8cee 0x7d40f6837103a2) (w 0x3fc1a584b300ce 0x43c0068beb06ee 0x43407e805b0e82 0x19440d08105046e)) (q (w 0x1f943bb8013000a 0x3609680fd021e 0x194400d8beb0039 0x140068c27194a) (w 0x3f408787e50eee 0x240cb8019025a 0x4001800b000e 0x249c5f5801a800b))) (q (q (w 0x5c59b865f18a6 0x1c00f8653184e 0x45408781050016 0x14000800301fa) (w 0xec32f80048013 0x3f4087812d0012 0x42002c0010006 0x1fc0188a0f002a)) (q (w 0x72c0da865b1276 0x76439a81c9039a 0x414005800702ae 0x1e0008003022a) (w 0x1e1400a8c270a7d 0x10f43f284010882 0x196c1d484cb087e 0x3f40878105000e)))))))) (q (w 0x2c00280010006 0x2600c80078cbe 0x1c004803313f1 0xc0828115000a) (w 0xf0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h28 h31 h32 h43 h48 h55 h59 h61 h71 h95 h96 h97 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3913,(R u1 Z8 1),(R u1 Z8 1)⟩,Z965,(R Z1903 u97 97),Z2901⟩,⟨⟨Z314,Z3997,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),Z2117,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,(R u82 Z1334 82),(R u48 Z2331 48),Z3522⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),Z2647,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R u123 Z2942 123)⟩,⟨⟨(R Z402 u71 71),Z4016,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u32 Z1196 32),(R u98 Z2160 98),Z3318⟩,⟨⟨Z606,(R Z4120 u43 43),Z606,Z606⟩,(R Z1443 u96 96),Z2365,Z3577⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1778,Z2700,Z3801⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1058,Z2011,Z3003⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1236,Z2252,Z3372⟩,⟨⟨Z634,Z4145,Z634,Z634⟩,(R (R Z1495 u95 95) u125 125),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),Z2761,Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3975,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1095 18),Z2053,(R u123 Z3068 123)⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,Z1283,(R Z2297 u61 61),Z3460⟩,⟨⟨Z660,Z4161,Z660,Z660⟩,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3686⟩,⟨Z924,Z1866,Z2795,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z318,Z4004,Z318,Z318⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3220⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R (R Z1362 u28 28) u31 31),Z2338,Z3540⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2656,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1962,(R Z2963 u125 125)⟩,⟨⟨Z406,Z4022,Z406,Z406⟩,(R u32 Z1202 32),(R u123 Z2204 123),Z3323⟩,⟨⟨Z616,Z4125,Z616,Z616⟩,Z1452,(R Z2377 u112 112),Z3591⟩,⟨Z805,Z1790,(R (R Z2721 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u48 Z2020 48),Z3015⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1245,Z2259,Z3412⟩,⟨⟨Z646,Z4149,Z646,Z646⟩,(R (R Z1499 u95 95) u125 125),Z2511,Z3635⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2768,Z3861⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3979,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1109 82),Z2064,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,(R u18 Z1293 18),Z2307,Z3467⟩,⟨⟨Z669,Z4165,Z669,Z669⟩,Z1534,Z2597,Z3703⟩,⟨Z936,Z1874,Z2804,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3922,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z995 u28 28),(R u98 Z1932 98),Z2921⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z562,Z4111,Z562,Z562⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2343 48),Z3553⟩,⟨Z735,(R u98 Z1742 98),Z2673,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R Z1983 u55 55),Z2969⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,(R Z2218 u111 111),Z3328⟩,⟨⟨Z620,Z4129,Z620,Z620⟩,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3596⟩,⟨(R (R Z827 u96 96) u112 112),Z1799,Z2736,Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3963,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u48 Z2029 48),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1256,(R Z2271 u112 112),Z3428⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,(R u32 Z1503 32),(R Z2538 u97 97),Z3642⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2781,Z3873⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3983,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),(R Z2086 u43 43),(R u123 Z3100 123)⟩,⟨⟨Z524,Z4079,Z524,Z524⟩,(R Z1311 u28 28),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨(R Z695 u16 16),Z1546,(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z941,Z1881,Z2872,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3929 u43 43),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z395,Z4012,Z395,Z395⟩,(R u32 Z1187 32),(R u98 Z2152 98),(R Z3228 u125 125)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4116 u43 43),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1423,Z2361,Z3564⟩,⟨Z751,Z1765,Z2690,Z3793⟩⟩,⟨⟨⟨Z172,(R Z3950 u43 43),Z172,Z172⟩,Z1048,(R (R Z2006 u71 71) u111 111),Z2990⟩,⟨⟨(R u1 Z426 1),Z4031,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R u48 Z2240 48),Z3337⟩,⟨⟨Z630,Z4141,Z630,Z630⟩,Z1478,(R u48 Z2446 48),Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3970 u43 43),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z2041,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1268,Z2276,Z3445⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3663⟩,⟨(R u82 Z914 82),Z1852,Z2788,Z3879⟩⟩,⟨⟨⟨Z305,Z3993,Z305,Z305⟩,Z1132,Z2103,Z3194⟩,⟨⟨Z539,Z4091,Z539,Z539⟩,(R u82 Z1323 82),(R Z2327 u125 125),Z3500⟩,⟨Z702,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2630,Z3745⟩,⟨Z951,Z1894,(R (R Z2881 u55 55) u64 64),(R Z3907 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3914,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z546,(R Z4103 u43 43),Z546,Z546⟩,Z1337,(R u48 Z2332 48),Z3524⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2652,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),Z1955,Z2948⟩,⟨⟨(R Z403 u71 71),Z4017,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u32 Z1197 32),(R u98 Z2163 98),Z3319⟩,⟨⟨Z612,(R Z4121 u43 43),Z612,Z612⟩,(R Z1445 u96 96),Z2374,Z3578⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1779,Z2706,Z3803⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,Z1063,(R u48 Z2013 48),Z3004⟩,⟨⟨(R u65 Z446 65),Z4038,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1239,Z2253,Z3384⟩,⟨⟨Z638,Z4146,Z638,Z638⟩,(R (R Z1496 u95 95) u125 125),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z2762,Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3976,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),Z2056,Z3071⟩,⟨⟨(R Z509 u66 66),Z4058,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1285,(R Z2299 u61 61),Z3462⟩,⟨⟨Z663,Z4162,Z663,Z663⟩,Z1525,(R u98 (R u82 Z2586 82) 98),Z3690⟩,⟨Z926,Z1867,Z2799,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R u34 Z1916 34),(R Z2911 u128 128)⟩,⟨⟨Z319,Z4005,Z319,Z319⟩,(R (R Z1178 u71 71) u119 119),(R u34 Z2131 34),Z3221⟩,⟨⟨Z555,Z4108,Z555,Z555⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2339,Z3542⟩,⟨Z722,(R u98 Z1735 98),Z2664,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3941,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z1971,Z2965⟩,⟨⟨(R u1 Z411 1),(R Z4023 u43 43),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1205,(R u123 Z2210 123),Z3324⟩,⟨⟨Z617,Z4126,Z617,Z617⟩,Z1453,(R Z2381 u112 112),Z3593⟩,⟨Z808,Z1791,(R (R Z2722 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3960,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1070,(R u48 Z2025 48),Z3016⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,Z2265,Z3417⟩,⟨⟨Z647,Z4150,Z647,Z647⟩,Z1500,Z2512,Z3637⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2776,Z3863⟩⟩,⟨⟨⟨Z275,Z3980,Z275,Z275⟩,(R u82 Z1113 82),Z2070,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,(R u18 Z1297 18),Z2309,Z3488⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,Z1535,Z2598,Z3704⟩,⟨Z937,Z1875,Z2805,Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,(R u82 Z997 82),(R u98 Z1936 98),Z2922⟩,⟨⟨Z356,Z4009,Z356,Z356⟩,Z1182,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z564,Z4112,Z564,Z564⟩,Z1381,(R u48 Z2344 48),Z3559⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3786⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3945,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1043,(R Z1984 u55 55),Z2972⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2223,Z3331⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3602⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R u48 Z2031 48),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,Z1260,(R Z2272 u112 112),Z3432⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R u32 Z1504 32),(R Z2539 u97 97),Z3644⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2782,Z3874⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3984,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1126,(R Z2088 u43 43),Z3113⟩,⟨⟨Z529,(R Z4081 u43 43),Z529,Z529⟩,(R u82 Z1316 82),(R Z2324 u111 111),Z3495⟩,⟨(R Z697 u16 16),(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z948,Z1886,Z2875,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z399,Z4013,Z399,Z399⟩,Z1188,(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨⟨Z593,(R Z4117 u43 43),Z593,Z593⟩,Z1428,Z2362,Z3572⟩,⟨(R (R Z771 u71 71) u95 95),(R Z1768 u43 43),Z2691,Z3794⟩⟩,⟨⟨⟨Z174,Z3951,Z174,Z174⟩,Z1051,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2992⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1229 u96 96),(R u48 Z2241 48),Z3339⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1481,(R (R u48 Z2456 48) u64 64),Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2753,Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3971,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),Z2043,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,Z1273,Z2281,Z3451⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,(R u32 Z1513 32),(R u34 (R u18 Z2560 18) 34),Z3665⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z2789,Z3880⟩⟩,⟨⟨⟨Z308,Z3994,Z308,Z308⟩,Z1135,(R Z2112 u97 97),Z3195⟩,⟨⟨Z542,Z4093,Z542,Z542⟩,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨Z704,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u123 Z2634 123),Z3749⟩,⟨Z960,Z1898,(R (R Z2883 u55 55) u64 64),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z316,Z4002,Z316,Z316⟩,Z1156,(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,Z1341,(R u48 Z2333 48),Z3536⟩,⟨Z719,(R u34 Z1719 34),Z2653,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1958,(R u123 Z2952 123)⟩,⟨⟨(R Z404 u71 71),Z4018,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u32 Z1199 32),Z2198,Z3320⟩,⟨⟨Z613,(R Z4122 u43 43),Z613,Z613⟩,(R Z1446 u96 96),Z2375,Z3579⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1781,Z2710,Z3805⟩⟩,⟨⟨⟨Z187,Z3957,Z187,Z187⟩,Z1064,(R u48 Z2016 48),Z3010⟩,⟨⟨(R u65 Z447 65),(R Z4039 u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1241,Z2257,Z3385⟩,⟨⟨Z643,Z4147,Z643,Z643⟩,(R (R Z1497 u95 95) u125 125),Z2488,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2763,Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3977,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R Z2059 u112 112),Z3085⟩,⟨⟨(R Z510 u66 66),Z4059,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1287,(R Z2300 u61 61),Z3463⟩,⟨⟨Z664,Z4163,Z664,Z664⟩,Z1532,(R u98 (R u82 Z2587 82) 98),Z3692⟩,⟨Z934,Z1868,Z2800,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3919,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u34 Z1917 34),Z2912⟩,⟨⟨Z320,Z4006,Z320,Z320⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2134 34),Z3222⟩,⟨⟨Z556,Z4109,Z556,Z556⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u48 Z2341 48),Z3543⟩,⟨Z723,(R u98 Z1736 98),Z2665,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R Z1979 u55 55),Z2966⟩,⟨⟨(R u1 Z414 1),Z4024,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,(R u123 Z2212 123),Z3325⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1464,(R u63 (R u48 Z2385 48) 63),Z3594⟩,⟨Z814,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,Z1072,(R u48 Z2026 48),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,Z1248,Z2269,Z3422⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,(R u32 Z1501 32),Z2513,Z3639⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2778,Z3866⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,(R u82 Z1115 82),Z2074,(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,(R u18 Z1306 18),Z2311,Z3489⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1536,(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨Z938,Z1877,Z2859,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3924,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z2932⟩,⟨⟨(R Z377 u16 16),Z4010,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1184 32),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,(R u123 Z1382 123),(R u48 Z2345 48),Z3560⟩,⟨(R (R Z748 u16 16) u31 31),Z1746,Z2679,Z3787⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z1044,Z1985,Z2978⟩,⟨⟨(R u1 Z423 1),Z4029,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R u48 Z2235 48),Z3333⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R Z1472 u61 61),(R u63 Z2398 63),Z3613⟩,⟨Z830,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z2034,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z483 u2 2),Z4048,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1262,(R Z2274 u112 112),Z3437⟩,⟨⟨Z653,Z4155,Z653,Z653⟩,Z1507,Z2541,Z3651⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2783,Z3875⟩⟩,⟨⟨⟨Z302,Z3985,Z302,Z302⟩,Z1129,Z2091,(R Z3123 u128 128)⟩,⟨⟨(R Z534 u43 43),Z4083,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z700,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u123 Z2628 123),Z3738⟩,⟨Z949,Z1892,Z2878,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z400 u71 71),Z4014,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u32 Z1190 32),(R u98 Z2157 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z594,(R Z4118 u43 43),Z594,Z594⟩,Z1440,Z2363,Z3574⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1770 u43 43),Z2692,Z3799⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,Z1053,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2997⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1234 u96 96),(R u48 Z2242 48),Z3341⟩,⟨⟨Z632,Z4143,Z632,Z632⟩,Z1490,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),Z2755,Z3835⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3973,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2044,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z495,(R Z4054 u43 43),Z495,Z495⟩,Z1274,Z2283,Z3452⟩,⟨⟨Z658,Z4159,Z658,Z658⟩,(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨Z917,Z1855,Z2793,Z3881⟩⟩,⟨⟨⟨Z309,(R Z3995 u43 43),Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3196⟩,⟨⟨Z543,Z4095,Z543,Z543⟩,(R u82 Z1329 82),Z2329,Z3510⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R u123 Z2635 123),Z3756⟩,⟨Z961,(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z317,Z4003,Z317,Z317⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2125 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z550,Z4106,Z550,Z550⟩,Z1355,Z2336,Z3538⟩,⟨Z720,(R u34 Z1723 34),Z2655,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1959,(R u123 Z2954 123)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R u32 Z1200 32),(R u123 Z2199 123),Z3321⟩,⟨⟨Z615,(R Z4123 u43 43),Z615,Z615⟩,Z1447,(R Z2376 u112 112),Z3589⟩,⟨Z804,Z1789,Z2719,Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u48 Z2019 48),Z3013⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,Z2258,Z3395⟩,⟨⟨Z645,Z4148,Z645,Z645⟩,(R Z1498 u125 125),Z2499,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2767,Z3860⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3978,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1108 82),(R Z2063 u112 112),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1288,(R Z2302 u61 61),Z3465⟩,⟨⟨Z666,Z4164,Z666,Z666⟩,Z1533,Z2594,Z3697⟩,⟨Z935,Z1872,Z2802,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z986 18),(R u34 Z1922 34),Z2920⟩,⟨⟨Z323,Z4007,Z323,Z323⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2135 34),Z3223⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2342 48),Z3546⟩,⟨Z724,(R u98 Z1739 98),Z2670,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R Z1982 u55 55),Z2968⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,(R u123 Z2216 123),Z3327⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3595⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3962,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1074,(R u48 Z2028 48),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1251,(R Z2270 u112 112),Z3424⟩,⟨⟨Z650,Z4152,Z650,Z650⟩,(R u32 Z1502 32),(R Z2537 u97 97),Z3641⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2779,Z3868⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,(R u82 Z1120 82),Z2083,(R u123 Z3099 123)⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,(R u18 Z1308 18),Z2320,Z3491⟩,⟨(R Z692 u16 16),Z1545,(R (R Z2616 u55 55) u59 59),Z3726⟩,⟨Z940,Z1880,Z2871,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z999 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z378 u16 16),Z4011,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1185,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4114 u43 43),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R Z1388 u95 95),Z2354,Z3561⟩,⟨(R (R Z749 u16 16) u31 31),Z1752,Z2680,Z3789⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3949,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1046,(R (R Z2005 u111 111) u119 119),Z2981⟩,⟨⟨(R u1 Z424 1),Z4030,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R u48 Z2236 48),Z3335⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3969,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2040,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z484 u2 2),Z4049,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1267,(R Z2275 u112 112),Z3439⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1510,(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨(R u82 Z912 82),Z1850,Z2787,Z3876⟩⟩,⟨⟨⟨Z303,Z3986,Z303,Z303⟩,Z1130,Z2096,Z3177⟩,⟨⟨(R Z536 u43 43),Z4088,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨Z701,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u123 Z2629 123),Z3739⟩,⟨Z950,Z1893,(R (R Z2880 u55 55) u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3934,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R u123 Z2941 123)⟩,⟨⟨(R Z401 u71 71),Z4015,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u32 Z1191 32),(R u98 Z2158 98),Z3317⟩,⟨⟨Z598,(R Z4119 u43 43),Z598,Z598⟩,(R Z1442 u96 96),Z2364,Z3575⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,Z2697,Z3800⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,Z1057,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2998⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,(R Z2247 u43 43),Z3359⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,(R Z1494 u95 95),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),Z2757,Z3837⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3974,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2047,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1280,Z2285,Z3456⟩,⟨⟨Z659,Z4160,Z659,Z659⟩,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3684⟩,⟨Z922,Z1860,Z2794,Z3882⟩⟩,⟨⟨⟨Z310,(R Z3996 u43 43),Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),Z3197⟩,⟨⟨Z544,Z4097,Z544,Z544⟩,(R u82 Z1332 82),(R u48 Z2330 48),Z3517⟩,⟨Z710,(R u34 (R u1 Z1666 1) 34),(R u123 Z2640 123),Z3758⟩,⟨Z962,(R Z1901 u97 97),Z2898,Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
