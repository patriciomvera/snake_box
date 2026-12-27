import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 9664503824) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 129206509461643) (lf 9298240007368016167116)) (node (node (lf 114910844559501) (lf 12214255651) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849705) (lf 63227757748243) (lf 16712114393)) (node (node (lf 119309428072601) (lf 126456320278586) (lf 119309428072601) (lf 119309428072601)) (lf 11511025036863824265240) (lf 1558297154291458130) (lf 3162411)) (node (node (lf 88521290514584) (lf 16913309820) (lf 88521290514584) (lf 88521290514584)) (lf 11953940565911115726914) (lf 1941733) (lf 3342685))) (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 15906480331) (lf 132507057660081)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 7852466261) (lf 139104664527069)) (node (node (lf 12550660243) (lf 15704342595) (lf 12550660243) (lf 12550660243)) (lf 1414163272303001642) (lf 6241755165) (lf 3277113)) (node (lf 1417385) (lf 47834057990151) (lf 1044962122311188646) (lf 3211625))) (node (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 114363102478534) (lf 16443662547)) (node (node (lf 47830836387863) (lf 113261375242286) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 48934106587159) (lf 3285391)) (node (node (lf 10537312397) (lf 131955220676686) (lf 10537312397) (lf 10537312397)) (lf 4094009373) (lf 778319) (lf 3195205)) (node (lf 100617059377319) (lf 5973286983) (lf 59930564976683) (lf 3178869))) (node (node (node (lf 3154370577) (lf 102265185058846) (lf 3154370577) (lf 3154370577)) (lf 11745444006) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 100615985504407) (lf 119858981978166) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 5973385241) (lf 3211543)) (node (node (lf 2214846489) (lf 128657491050586) (lf 2214846489) (lf 2214846489)) (lf 3825606689) (lf 1859683) (lf 3162451)) (node (lf 3825541129) (lf 1663051) (lf 68726792478797) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (lf 90067113590792198824411146) (lf 8634058123378647646346) (lf 9298240007367613317292)) (node (node (lf 936845489248239752) (lf 1597475) (lf 936845489248239752) (lf 936845489248239752)) (lf 797232803100295312) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 7969822186296669536392) (lf 16644522042) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 14832853195) (lf 3408175)) (node (node (lf 319523) (lf 16644882534) (lf 319523) (lf 319523)) (lf 1679561) (lf 1612345848116297798) (lf 3440993))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 14027432077) (lf 132506990543024)) (node (node (lf 10182981059645284720658) (lf 16107044899) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92487031319405306755432466) (lf 14832804051) (lf 139104597410012)) (node (node (lf 14698373279) (lf 16241279043) (lf 14698373279) (lf 14698373279)) (lf 12550824107) (lf 121510733455517) (lf 3473723)) (node (lf 1876141) (lf 98531217785703672605851654) (lf 13282128667113555558440) (lf 3391851))) (node (node (node (lf 5033517067) (lf 10469810204) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 1712209) (lf 16309313747)) (node (node (lf 47830836371475) (lf 15369355310) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 12617996333166656897046) (lf 3416479)) (node (node (lf 14832345229) (lf 119861129461846) (lf 14832345229) (lf 14832345229)) (lf 103916399665309) (lf 6376087583) (lf 3342661)) (node (lf 100617059360903) (lf 7047159881) (lf 1630362445917274154) (lf 3252619))) (node (node (node (lf 5301854219) (lf 117658348077086) (lf 5301854219) (lf 5301854219)) (lf 62125695688745) (lf 132505178595473) (lf 2040051)) (node (node (lf 100615985488019) (lf 128655075131446) (lf 100615985488019) (lf 100615985488019)) (lf 1396146674501828646) (lf 119311441764505) (lf 3359007)) (node (node (lf 2214830105) (lf 138553095848026) (lf 2214830105) (lf 2214830105)) (lf 175925618933792) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 11342766217) (lf 58829979639883) (lf 110016382146554406048989228) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7315497035) (lf 62129722499121)) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 8929188018558074372242) (lf 68727329366109)) (node (node (lf 10671595659) (lf 14362894422) (lf 10671595659) (lf 10671595659)) (lf 1116994424628740248) (lf 6241869909) (lf 3162419)) (node (node (lf 1368227) (lf 16644915306) (lf 1368227) (lf 1368227)) (lf 1876173) (lf 15638257891) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 16644243480) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 1695823) (lf 64329148555315)) (node (node (lf 117110136316053) (lf 2031651) (lf 117110136316053) (lf 117110136316053)) (lf 133603213598867) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 981871590655541386) (lf 16912449603) (lf 981871590655541386) (lf 981871590655541386)) (lf 4094124077) (lf 139103053717661) (lf 3309885)) (node (lf 30239724216359) (lf 127008023109831) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 1663115) (lf 131951865233436) (lf 1663115) (lf 1663115)) (lf 3288719399) (lf 5436465169) (lf 13724904574675183108148)) (node (node (lf 47832447049751) (lf 133052584837166) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 118211661586583) (lf 3547567)) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 6241853521) (lf 3162443)) (node (lf 8486285992611741450374) (lf 13490512009) (lf 129758144512170) (lf 3375485))) (node (node (node (lf 5301985287) (lf 126454441230366) (lf 5301985287) (lf 5301985287)) (lf 7583703085) (lf 1080978823225868432) (lf 1990887)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 12416639143) (lf 136903762026649) (lf 3522847)) (node (node (lf 270365) (lf 15705350250) (lf 270365) (lf 270365)) (lf 680003) (lf 8929278099347788546210) (lf 3293529)) (node (lf 15637815465) (lf 99739700883462732043010058) (lf 132507057873101) (lf 95667175669776)))) (node (node (node (node (lf 188423) (lf 95667712540696) (lf 188423) (lf 188423)) (lf 129204361715851) (lf 5436448781) (lf 1657386792527724592)) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 5973385299) (lf 1711436585663037532)) (node (node (lf 14698127507) (lf 1597541) (lf 14698127507) (lf 14698127507)) (lf 1414163272303001642) (lf 68725718605853) (lf 3424567)) (node (node (lf 10773348927599370633250) (lf 138554572243056) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 47834058006599) (lf 15504007367) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 5302214727) (lf 1666395641519816754)) (node (node (lf 17044108140563) (lf 100067235512366) (lf 17044108140563) (lf 17044108140563)) (lf 3825639475) (lf 16443416725) (lf 3187075)) (node (node (lf 10478164998020239958036) (lf 13825253454) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 68723570860077) (lf 1135028616763637916) (lf 3506497)) (node (lf 56628003266567) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 7583965257) (lf 139104664576181)) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154581) (lf 1777753) (lf 3244303)) (node (node (lf 18144022470681) (lf 138552827412566) (lf 18144022470681) (lf 18144022470681)) (lf 1135011022027194524) (lf 1585318752055656528) (lf 3457359)) (node (lf 3825541159) (lf 15638143177) (lf 1941613) (lf 3359103))) (node (node (node (lf 1187857) (lf 16644292638) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 63228026200147) (lf 1892535)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 1117012018828214424) (lf 3260709)) (node (node (lf 88521357631641) (lf 16242221170) (lf 88521357631641) (lf 88521357631641)) (lf 1728707) (lf 893029) (lf 3473755)) (node (lf 1400875) (lf 129206509478091) (lf 139104396091597) (lf 13087408144))))) (node (node (node (node (node (lf 1138823) (lf 15369109520) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 129207314768011) (lf 9298240007368016167084)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 63228026183699) (lf 16712114361)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 1558297154291458122) (lf 3244331)) (node (node (lf 88521290514576) (lf 128658296356966) (lf 88521290514576) (lf 88521290514576)) (lf 1646787) (lf 2007269) (lf 3318163))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 8633913991695749628042) (lf 13758980237) (lf 132506789224625)) (node (node (lf 1466515) (lf 15436374118) (lf 1466515) (lf 1466515)) (lf 63225878437907) (lf 5973385237) (lf 139104664527037)) (node (node (lf 14698143891) (lf 15705071722) (lf 14698143891) (lf 14698143891)) (lf 172627285393450) (lf 8389369885) (lf 3309881)) (node (lf 1482921) (lf 56630151012359) (lf 1908841) (lf 3260777))) (node (node (node (lf 106507) (lf 113260167282716) (lf 106507) (lf 106507)) (lf 12684992653) (lf 13960339658) (lf 16443662515)) (node (node (lf 30238247673863) (lf 117659421818926) (lf 30238247673863) (lf 30238247673863)) (lf 7852204085) (lf 48934106488855) (lf 3293443)) (node (node (lf 12684861589) (lf 133054732320846) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 778271) (lf 3227973)) (node (lf 96218610196615) (lf 7047028807) (lf 58830516477995) (lf 3277173))) (node (node (node (lf 5301854225) (lf 10603749406) (lf 5301854225) (lf 5301854225)) (lf 1450033) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 31339772698647) (lf 5973286937) (lf 3375389)) (node (node (lf 2214846481) (lf 131956025983066) (lf 2214846481) (lf 2214846481)) (lf 175925887434800) (lf 63229100089443) (lf 3277139)) (node (lf 7046897705) (lf 50033081294923) (lf 68726792478765) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 90068884478223274941366282) (lf 1679437) (lf 1974385)) (node (node (lf 936845490254913676) (lf 1335363) (lf 936845490254913676) (lf 936845490254913676)) (lf 1080961229026328744) (lf 120410953392339) (lf 136905641107641)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 14698569931) (lf 3457327)) (node (node (lf 352291) (lf 138553901154406) (lf 352291) (lf 352291)) (lf 1745097) (lf 1612345848116297766) (lf 3490145))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 15906611405) (lf 132506722107568)) (node (node (lf 86321931657363) (lf 16107462768) (lf 86321931657363) (lf 86321931657363)) (lf 102816619602099) (lf 16443416787) (lf 139104597409980)) (node (node (lf 14698373267) (lf 16241942642) (lf 14698373267) (lf 14698373267)) (lf 103366643826858) (lf 139103053766861) (lf 3506491)) (node (lf 1876149) (lf 118211393167559) (lf 13282160193960214593576) (lf 3457387))) (node (node (node (lf 1155211) (lf 15369207836) (lf 1155211) (lf 1155211)) (lf 1433647) (lf 5436465229) (lf 1099011914909499570)) (node (node (lf 47832446984211) (lf 126455514972206) (lf 47832446984211) (lf 47832446984211)) (lf 12148170901) (lf 12617996333166656798742) (lf 3449251)) (node (node (lf 14832607389) (lf 14362124374) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 6376054863) (lf 3162439)) (node (lf 127005875364007) (lf 14027399367) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 5301985291) (lf 119857371365406) (lf 5301985291) (lf 5301985291)) (lf 3288719377) (lf 132505178579089) (lf 2040039)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 136903762043081) (lf 3408159)) (node (node (lf 2214830105) (lf 15435874405) (lf 2214830105) (lf 2214830105)) (lf 1597507) (lf 133606435250403) (lf 3490135)) (node (lf 15637749927) (lf 50033081278475) (lf 110016824868412175078228012) (lf 86871082516496)))) (node (node (node (node (lf 1597587) (lf 86871619387416) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 5167996941) (lf 62129454063665)) (node (node (lf 5570207763) (lf 14362001443) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 8929206032956583854226) (lf 68727329366077)) (node (node (lf 12550660253) (lf 14630469699) (lf 12550660253) (lf 12550660253)) (lf 1116994424628641944) (lf 6241869901) (lf 3277107)) (node (node (lf 1400995) (lf 138554169589866) (lf 1400995) (lf 1400995)) (lf 1876181) (lf 15638257863) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 954862087250813074) (lf 2031779) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929043885775664726162) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 981886983818330250) (lf 16913031292) (lf 981886983818330250) (lf 981886983818330250)) (lf 4094124061) (lf 139103053652125) (lf 3350935)) (node (lf 56628003282983) (lf 118211393151111) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 13624500363) (lf 133051376877596) (lf 13624500363) (lf 13624500363)) (lf 3154468903) (lf 62127843434513) (lf 13724936101521842143284)) (node (node (lf 47832446984199) (lf 16644423726) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 14430134423) (lf 3383707)) (node (node (lf 1288081172622204950) (lf 131955757547606) (lf 1288081172622204950) (lf 1288081172622204950)) (lf 139100905971869) (lf 6241853473) (lf 3244363)) (node (lf 8486322021408760414342) (lf 14564335817) (lf 129758144315562) (lf 3391869))) (node (node (node (lf 5301985311) (lf 128653464518686) (lf 5301985311) (lf 5301985311)) (lf 3288670225) (lf 1728595) (lf 1990871)) (node (node (lf 7895918115861830975622) (lf 12482797626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828762948696850582) (lf 136903761928345) (lf 3178789)) (node (node (lf 2214797329) (lf 16107044965) (lf 2214797329) (lf 2214797329)) (lf 811075) (lf 1876069) (lf 3359067)) (node (lf 15637881001) (lf 99740291179273090748661770) (lf 132507057873069) (lf 100065222246416)))) (node (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 129205167022219) (lf 7315628109) (lf 1657386792259289136)) (node (node (lf 10134659219) (lf 1876003) (lf 10134659219) (lf 10134659219)) (lf 63225475784723) (lf 6241820755) (lf 1711436585663037500)) (node (node (lf 12550643851) (lf 1876163) (lf 12550643851) (lf 12550643851)) (lf 1414163272303001642) (lf 8389369941) (lf 3506487)) (node (node (lf 1384611) (lf 16644980850) (lf 1384611) (lf 1384611)) (lf 56630151028807) (lf 15504007335) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 95667980976156) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 12322848423588720623686) (lf 1666395641519685682)) (node (node (lf 30238247673875) (lf 102266258800686) (lf 30238247673875) (lf 30238247673875)) (lf 4094074931) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 10478164998020239958028) (lf 15369617486) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 68723570860061) (lf 1135028616360984732) (lf 3522881)) (node (lf 56628540137479) (lf 8486466154191170060422) (lf 9150634525732254580904) (lf 3482023))) (node (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688294) (lf 5436416017) (lf 134706483601589)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (lf 9002857885867424759956) (lf 5973401685) (lf 3490065)) (node (node (lf 2214846493) (lf 14630559834) (lf 2214846493) (lf 2214846493)) (lf 4094107697) (lf 1585318752055656480) (lf 3490127)) (node (lf 7046766631) (lf 14564270217) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 5436088337) (lf 138549069316126) (lf 5436088337) (lf 5436088337)) (lf 97318524526737) (lf 63227623530515) (lf 1761463)) (node (node (lf 48932092846101) (lf 119859250413626) (lf 48932092846101) (lf 48932092846101)) (lf 3825655833) (lf 1794139) (lf 3309861)) (node (node (lf 88521357631633) (lf 2031717) (lf 88521357631633) (lf 88521357631633)) (lf 1859779) (lf 958565) (lf 3490139)) (node (lf 32438747504683) (lf 129207314784459) (lf 139104396091565) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 8043708269824413548682) (lf 8855504637150434525356)) (node (node (lf 792721505079361672) (lf 12482723875) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030833297) (lf 102157552558725185994768402) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 1558297154224275530) (lf 3309867)) (node (node (lf 88521156264080) (lf 131956831289446) (lf 88521156264080) (lf 88521156264080)) (lf 1679555) (lf 1892455) (lf 3375457))) (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14832771277) (lf 132506990739664)) (node (node (lf 1728659) (lf 15704342563) (lf 1728659) (lf 1728659)) (lf 92484965266054652776169490) (lf 7852499029) (lf 139104664395965)) (node (node (lf 12550660235) (lf 16107044931) (lf 12550660235) (lf 12550660235)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 1876137) (lf 56630687883271) (lf 62129454243913) (lf 3309929))) (node (node (node (lf 352267) (lf 117658213859356) (lf 352267) (lf 352267)) (lf 15906349229) (lf 13960339654) (lf 134706483716275)) (node (node (lf 47832447000599) (lf 119858445107246) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 47834326425623) (lf 3326211)) (node (node (lf 14832345237) (lf 16644685902) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 6376087639) (lf 3260741)) (node (lf 127005338443943) (lf 5973352521) (lf 1630362445917470794) (lf 3309941))) (node (node (node (lf 5301985297) (lf 13087522846) (lf 5301985297) (lf 5301985297)) (lf 3288719405) (lf 132505178595529) (lf 9298276040563618513076)) (node (node (lf 100615582834823) (lf 15369420854) (lf 100615582834823) (lf 100615582834823)) (lf 30239992635415) (lf 12691760790363645214744) (lf 3490077)) (node (node (lf 2214846481) (lf 133055537627226) (lf 2214846481) (lf 2214846481)) (lf 175925887434784) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 11879653543) (lf 58829174317131) (lf 68727060930637) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 16644177936) (lf 1335435) (lf 1335435)) (lf 90068884532266470469812234) (lf 5436448843) (lf 62129722695761)) (node (node (lf 936845490254913672) (lf 1597603) (lf 936845490254913672) (lf 936845490254913672)) (lf 1080961229026328720) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 7969822190145161560200) (lf 13826023502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 833265998702641304) (lf 120960977617098) (lf 3522863)) (node (node (lf 417827) (lf 131957099724906) (lf 417827) (lf 417827)) (lf 1876169) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 891803995751907463) (lf 131951596797976) (lf 891803995751907463) (lf 891803995751907463)) (lf 4094042157) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 16241279011) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 14295916693) (lf 139104597278908)) (node (node (lf 14698373259) (lf 2031683) (lf 14698373259) (lf 14698373259)) (lf 1548349) (lf 121510733389981) (lf 3522875)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 5436465225) (lf 2007157)) (node (node (lf 30238650327047) (lf 128654538260526) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 15369683030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399599773) (lf 6376054815) (lf 3211591)) (node (lf 127005338427527) (lf 14564270279) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 3154370567) (lf 10604027934) (lf 3154370567) (lf 3154370567)) (lf 7583703087) (lf 132505178546321) (lf 2040023)) (node (node (lf 100615985488007) (lf 133053121708086) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501730326) (lf 119311441666201) (lf 3440927)) (node (node (lf 2214830097) (lf 15436914790) (lf 2214830097) (lf 2214830097)) (lf 581699) (lf 8634112179769926238370) (lf 3539287)) (node (lf 12416589993) (lf 58829174300683) (lf 110016824881924623227781164) (lf 9663963152)))) (node (node (node (node (lf 873787397950750854) (lf 10200834072) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 3422740499) (lf 14362632278) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 8929206034056095482002) (lf 68727329235005)) (node (node (lf 14698143901) (lf 14631329882) (lf 14698143901) (lf 14698143901)) (lf 1531963) (lf 8389369947) (lf 3309875)) (node (node (lf 1466531) (lf 133057014022256) (lf 1466531) (lf 1466531)) (lf 1026937276964864194) (lf 15638257831) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 11879686315) (lf 5436465227) (lf 63228563054643)) (node (node (lf 954862087519248530) (lf 16912449571) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 16443482325) (lf 3129438)) (node (node (lf 981886983952547978) (lf 117661569302606) (lf 981886983952547978) (lf 981886983952547978)) (lf 8389107771) (lf 995415378645057692) (lf 3375425)) (node (lf 56628540153895) (lf 127007486173319) (lf 136905372803241) (lf 3285391))) (node (node (node (lf 86321394720907) (lf 16644276252) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 7583965261) (lf 139104933028083)) (node (node (lf 84022336846697872777953286) (lf 138550143057966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058197) (lf 14430036119) (lf 3162383)) (node (node (lf 10738720918) (lf 133055269191766) (lf 10738720918) (lf 10738720918)) (lf 139100905906333) (lf 6241787937) (lf 3342667)) (node (lf 1384489) (lf 15638077641) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 9961593097067841011718) (lf 131951999451166) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7583703081) (lf 50033618231379) (lf 1990839)) (node (node (lf 7896026202252887867526) (lf 13087752250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1515577) (lf 1117012018962530504) (lf 3195173)) (node (node (lf 270361) (lf 16108003440) (lf 270361) (lf 270361)) (lf 1630403) (lf 827491) (lf 3391835)) (node (lf 15637749897) (lf 99740291233316286277107722) (lf 139104127639757) (lf 102264245534736)))) (node (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 6862972516324592599178) (lf 14027432139) (lf 132507057856721)) (node (node (lf 1220755) (lf 1335397) (lf 1220755) (lf 1220755)) (lf 32439284424723) (lf 7852433491) (lf 1711436585662906428)) (node (node (lf 14698127499) (lf 15435874371) (lf 14698127499) (lf 14698127499)) (lf 172627352576050) (lf 6241820701) (lf 3522871)) (node (node (lf 1417379) (lf 138554706460786) (lf 1417379) (lf 1417379)) (lf 56630687899719) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 100066027552796) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 17044108140551) (lf 11677491246) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 1761367) (lf 3227907)) (node (node (lf 12684894365) (lf 126457662455886) (lf 12684894365) (lf 12684894365)) (lf 4094074909) (lf 778331) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 9150666052578913616040) (lf 3391859))) (node (node (node (lf 918828892453707914) (lf 95668115193886) (lf 918828892453707914) (lf 918828892453707914)) (lf 11812593834) (lf 7583965201) (lf 139104933028053)) (node (node (lf 118207768879251) (lf 113261912113206) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 5973401673) (lf 3277077)) (node (node (lf 2214846493) (lf 15369715802) (lf 2214846493) (lf 2214846493)) (lf 4094107681) (lf 1585318752055590944) (lf 3178833)) (node (lf 3825606697) (lf 15638012041) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 82209907429036952849055752) (lf 11677319203) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030849709) (lf 63228026216531) (lf 1117025763931635894)) (node (node (lf 119307817394327) (lf 12483076154) (lf 119307817394327) (lf 119307817394327)) (lf 3825639449) (lf 51133398278219) (lf 3326245)) (node (node (lf 88521357598865) (lf 2031845) (lf 88521357598865) (lf 88521357598865)) (lf 630857) (lf 1876195) (lf 3539291)) (node (lf 58827026571307) (lf 129207314800843) (lf 132507057627309) (lf 117657408552976))))) (node (node (node (node (node (lf 1335431) (lf 128652524994576) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 8634004080183119200394) (lf 9298226494919463764140)) (node (node (lf 936836693155217544) (lf 12483584058) (lf 936836693155217544) (lf 936836693155217544)) (lf 132503030800529) (lf 102158438002440724053245970) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 133053390143546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 14832853203) (lf 3359023)) (node (node (lf 1335331) (lf 133056342933606) (lf 1335331) (lf 1335331)) (lf 1745091) (lf 57731273482311) (lf 3408225))) (node (node (node (lf 11208417415) (lf 10201374744) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 15906513101) (lf 132506990739632)) (node (node (lf 1220629) (lf 15704809578) (lf 1220629) (lf 1220629)) (lf 92487031301390908245950482) (lf 14564368595) (lf 139104127525053)) (node (node (lf 14698143883) (lf 16107724912) (lf 14698143883) (lf 14698143883)) (lf 12685107371) (lf 139103053766869) (lf 3391803)) (node (lf 1482925) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3342697))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (lf 15906218125) (lf 13893189830) (lf 134706483585203)) (node (node (lf 30238650327059) (lf 11677769774) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 12617996333166656897094) (lf 3350935)) (node (node (lf 12684861581) (lf 138552290541646) (lf 12684861581) (lf 12684861581)) (lf 95509714816837451367415836) (lf 6376087631) (lf 3293509)) (node (lf 100616656707719) (lf 7047094345) (lf 1630362445917470762) (lf 3342709))) (node (node (node (lf 3154370571) (lf 113260301500446) (lf 3154370571) (lf 3154370571)) (lf 3288719401) (lf 114912858284177) (lf 9150688575524852891828)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 11437233557518980268054) (lf 136903762043093) (lf 3522845)) (node (node (lf 270367) (lf 16644784218) (lf 270367) (lf 270367)) (lf 175925887369248) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 12416524455) (lf 58829979623499) (lf 68727060930605) (lf 83572547584016)))) (node (node (node (node (lf 1597579) (lf 138548129792016) (lf 1597579) (lf 1597579)) (lf 102816082665643) (lf 6241755211) (lf 62129722695729)) (node (node (lf 7674638256168252833928) (lf 13825064995) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026295952) (lf 120410953375891) (lf 2072701)) (node (node (lf 10671595667) (lf 14362001475) (lf 10671595667) (lf 10671595667)) (lf 1116994424628740264) (lf 1810525) (lf 3211569)) (node (node (lf 811043) (lf 133056611369066) (lf 811043) (lf 811043)) (lf 1745101) (lf 1612345298024710182) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 133051108442136) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 117108525703317) (lf 16241680498) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 14832836821) (lf 139104060407996)) (node (node (lf 837756402579685514) (lf 2031811) (lf 837756402579685514) (lf 837756402579685514)) (lf 4094124085) (lf 139103053766813) (lf 3277117)) (node (lf 1368103) (lf 118210990497927) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 1400971) (lf 128653330300956) (lf 1400971) (lf 1400971)) (lf 3288719403) (lf 7583965263) (lf 68727329415221)) (node (node (lf 47830836371463) (lf 131953073193006) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 14430134471) (lf 3514795)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 6375989279) (lf 3342663)) (node (lf 8486322024707362447522) (lf 15638012103) (lf 129758144512202) (lf 3219847))) (node (node (node (lf 5301854215) (lf 15369224222) (lf 5301854215) (lf 5301854215)) (lf 3288702993) (lf 941365585509941392) (lf 2039991)) (node (node (lf 118208171532423) (lf 16644489270) (lf 118208171532423) (lf 118208171532423)) (lf 1396146124410372118) (lf 136903762043033) (lf 3490079)) (node (node (lf 2214830097) (lf 15704342629) (lf 2214830097) (lf 2214830097)) (lf 614467) (lf 8929260084949279064226) (lf 3211609)) (node (lf 11879653513) (lf 58829979607051) (lf 139104396091627) (lf 10939924496)))) (node (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 5570224147) (lf 14630469667) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 1744981) (lf 68726792364093)) (node (node (lf 12550643859) (lf 1876035) (lf 12550643859) (lf 12550643859)) (lf 33539064487979) (lf 6241869853) (lf 3359031)) (node (node (lf 1859747) (lf 16644964464) (lf 1859747) (lf 1859747)) (lf 1630279) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 5436465223) (lf 1666395641519816786)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14832803989) (lf 3162371)) (node (node (lf 1286173) (lf 119860592590926) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1135028616763703452) (lf 3408193)) (node (lf 56628540203047) (lf 8486466157489772093634) (lf 9150666052579048063176) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510375) (lf 5436448785) (lf 139104664576213)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443220149) (lf 972895731106496662) (lf 3211535)) (node (node (lf 1318945) (lf 16644751446) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 5973352481) (lf 3359055)) (node (lf 3288670247) (lf 14027399305) (lf 129207784521898) (lf 3506557))) (node (node (node (lf 9961593105863934033926) (lf 133051511095326) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 7583703057) (lf 63227757764691) (lf 1892567)) (node (node (lf 7896026205551422750854) (lf 113262180548666) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825655861) (lf 977398781112287384) (lf 3227941)) (node (node (lf 270353) (lf 16241279077) (lf 270353) (lf 270353)) (lf 1663171) (lf 860261) (lf 3440987)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 139104127639725) (lf 9664225296)))) (node (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 14832738507) (lf 132507057856689)) (node (node (lf 1237139) (lf 1876131) (lf 1237139) (lf 1237139)) (lf 63225878470707) (lf 6241853525) (lf 1711436585126035516)) (node (node (lf 14698373277) (lf 15436636262) (lf 14698373277) (lf 14698373277)) (lf 172627352576042) (lf 8389369933) (lf 3211577)) (node (node (lf 1482915) (lf 16913465468) (lf 1482915) (lf 1482915)) (lf 56630687948871) (lf 15503777959) (lf 3178857))) (node (node (node (lf 900812294652559497) (lf 102265050841116) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686285) (lf 114363102478534) (lf 16443662563)) (node (node (lf 30238650343447) (lf 13087653934) (lf 30238650343447) (lf 30238650343447)) (lf 4094107701) (lf 48934106587207) (lf 3260675)) (node (node (lf 14832378013) (lf 128656685744206) (lf 14832378013) (lf 14832378013)) (lf 8389107765) (lf 778327) (lf 3178821)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 1925227) (lf 3424627))) (node (node (node (lf 2080514059) (lf 100066161770526) (lf 2080514059) (lf 2080514059)) (lf 11812593830) (lf 101553901283135817486237712) (lf 139104933028021)) (node (node (lf 87421443301511) (lf 117659958689846) (lf 87421443301511) (lf 87421443301511)) (lf 31339772796967) (lf 5973401625) (lf 3162391)) (node (node (lf 2214846489) (lf 126458467762266) (lf 2214846489) (lf 2214846489)) (lf 4094042145) (lf 1585318751787155488) (lf 3211601)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 97316510998665) (lf 11678277678) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 50033618214931) (lf 16712114409)) (node (node (lf 101715631349897) (lf 15369453626) (lf 101715631349897) (lf 101715631349897)) (lf 3825541145) (lf 12765570287955625001034) (lf 3162407)) (node (node (lf 88521223381137) (lf 16912449637) (lf 88521223381137) (lf 88521223381137)) (lf 696397) (lf 1908965) (lf 3244381)) (node (lf 58827831877675) (lf 120410416439435) (lf 139104127393965) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fc24d0c5790bd5 0x10ea4d1c27704da 0x269e22789a58a82 0x26a61b683730b11) (w 0x110a4d5c3d30729 0xf2c22149ad8892 0x1f6c37449af888e 0x1cd24d8c7350dd3)) (q (w 0x59c0a949b38fb6 0x26d64b388790a7a 0x1cea4dbc4630885 0xf54222473b8da2) (w 0x26ee27683949373 0x1e224dec7db0e0d 0x150c2af47898f96 0x1ba43c249bf82ce))) (q (q (w 0x1b4c3ec86b49383 0x1e143ed87d89387 0x157c4e3c6b5138b 0x272e3ed87249393) (w 0x1e0c37d49cd8f0a 0xe044e7c1990e8e 0x1e76366879c93a3 0x26cc38349d38b1e)) (q (w 0x27561fe850c8e0f 0x275e1bb837b0b9d 0x544ecc3b3088d 0x277620e89aa93b7) (w 0x1eda4efc41d0889 0xe524f0c7d90fb6 0xb24f1c46308ce 0x1b4437843d787ae)))) (q (q (q (w 0x1d0c3e487ae93cb 0x1b6a2f5c3810bd6 0x85c13046db8f1a 0x27a60db825493cf) (w 0xda24f5c4490889 0x145c42849ed84da 0x1f8c35a49ef92c6 0x1ad436887e493e3)) (q (w 0x2142378c6f113e7 0xe5c22249f58666 0x27e604f815493ef 0x27ee42e821710c1) (w 0x25224fec0df02a9 0x111a4ffc53d0a7e 0x150c4354a0187fe 0xac400a4a038a7a))) (q (q (w 0xec44af42b1832a 0x1f343884a059292 0x1c460cc82a70de6 0x1c1c503c33506c5) (w 0xf2383c26d04aa 0x9f412e4a098046 0x28364e587349417 0x213a507c5ef0c49)) (q (w 0x2846423884307fa 0x552509c5ef0b9d 0x225400a4a1581c6 0xc140814a179222) (w 0x286e3c6878a9433 0x287e2ae8a1d8e72 0x1d6a3acc7bb0eb1 0x1b2c38c475b8f1a))))) (q (q (q (q (w 0x288e4e0855c9443 0x28963e987d50e6d 0x289e08c811d0029 0x1e14514c7db0ee5) (w 0x28b6367872a9457 0x1dea517c7d50e4d 0x289c47d4a2d945a 0x52513c8f5110e)) (q (w 0x46c44cc9151132 0x289e513811f022e 0xd9a518ca290fa1 0x24cc00a4a1f943e) (w 0x221c00a4a33916e 0x43c0888a3591ea 0x1b743da86f8946f 0x1ad2054c0a90332))) (q (q (w 0x27cc38e46dd8fbe 0x13a627489ba8fbf 0x1c2a4ddca1d06cd 0x4c097470b8d9a) (w 0x227c00a412f801e 0x524f9c395113f 0x28ee0918a39824e 0x28f61bb83790a19)) (q (w 0x1c5a4aec53d12b9 0xbb439a8a3f8fb6 0x15d42bc85c49483 0xbb4367871a9487) (w 0x160c3544a458dde 0x1f2c3b44a478b02 0x1d92525c6ed1493 0x27c07b47658fb6)))) (q (q (q (w 0x236c4418014949b 0x1c36368870c949f 0x1e12528c52b0729 0x1f543e947658eca) (w 0x1b3e36786ee94a7 0x66438f87cf0de9 0xaa436087128ddf 0x22540d642a98df2)) (q (w 0x1cfc1c046c1929a 0x16042c186aa8e27 0x260445b81ac94ab 0x66436386fc916f) (w 0xe0416089ce8d8f 0x273e29f88f88dfb 0x4a409281211131 0x15ae2b585d094af))) (q (q (w 0x157252cc1230029 0x1f6c3ab4a5b8a7e 0x1f6e3ea87748eaf 0x16b44a747678ece) (w 0xdd41dd4a5d92a6 0x297e1ff850c8777 0x257a530c1cb04c1 0x29964c38a6388fa)) (q (w 0x299e19a833310ad 0x1ad41b389b30fb1 0x21324d9c3450fb3 0x241a534c9010666) (w 0x2352535c8530666 0x264a536c83b068a 0xc02537c84f068a 0x52377c97b0dde)))))) (q (q (q (q (q (w 0x52538c87f117e 0x21a2539c90d1122 0x21ca53ac53f0a86 0x29e643b8a778ac6) (w 0x74253dc54310dd 0xf542dd41d18322 0x1f8a53ec6290c4e 0xf6431547e38f1a)) (q (w 0x1b343dc4a7f87a6 0x1442e985708f73 0x9142e94a81801e 0x109c3044a83846e) (w 0xe3c2384a858b02 0x36c51c4a878716 0x1112544c15501be 0x80c18f4a8b876a))) (q (q (w 0xc42547c33b151b 0xda2188c3130346 0x98c12f431384d6 0x1efe3e587be9523) (w 0xd64089811f1405 0xcac167830f0342 0x2a562ec86269527 0x2a5e43c812912cd)) (q (w 0x18ac31384270c0d 0x18aa54cc1a503e6 0x181c1c484270b76 0x2a6418781ab14fa) (w 0x111254cc6770cf6 0x14f454b4a9b8766 0x69c1874a978a86 0x13c1104a9d8342)))) (q (q (q (w 0x64c33d8a9d152e 0x2a74178825e952f 0x4a41108223046a 0x2a5c4ff8a75009e) (w 0x14fc4ab42f18326 0x142c2238944952f 0x14015813309ae 0x19ec13081e703a6)) (q (w 0x7b41444a9f8cee 0x6dc10187069543 0x23dc4a3893f1282 0x1c1e46e893d1182) (w 0xb2551c1e7039d 0xde426b4aa58766 0x48c4b34aa786ea 0x1c1c5518aa5002a))) (q (q (w 0xbd454f8aa11532 0x19dc17885410a7a 0x5e40be80ff153a 0x38c0aa8101154e) (w 0x3fe54b867b0622 0x4060cd819f061d 0x2a4c09082c70565 0xc4633d81010ce6)) (q (w 0xc4407f812712cd 0x14f454b867b0202 0x6dc4af40ff85e2 0x3fc43c410191c2) (w 0x45429d40ff8a86 0xbc61c28387147a 0xc4607780eb0029 0xe164a986731329))))) (q (q (q (q (w 0x261a29dc5810c0d 0x2552303c6770ce6 0x181e303894f0ce2 0x55404f80ef1471) (w 0x28e6107825c8e0f 0xd94549ca0d0639 0x273c19a829f152f 0x27fc0aa812902ae)) (q (w 0x2a244114a9994ea 0x2a7644a815702ea 0xcd454fc12911f1 0xbac14f8a9e9547) (w 0xd9439a86d30e2e 0x2a6405b8a9d1546 0x14fc4aa895911be 0xbc4334866f05ea))) (q (q (w 0x3fc3368a7513fe 0x1c5e3e686b681ff 0x2a660cc80010de6 0x1ef2551c1fd040a) (w 0x19ac4ab47bd8faa 0xf6e1ed803a954b 0x2a9e4c4867712ad 0x2aa6335866d129d)) (q (w 0x19b44aa4aa7954e 0x255a556c6691557 0x2abe556899b0ce6 0x2ac646f867512a9) (w 0x2ac433d867311d9 0x2ace14982f29563 0x1ade35c86b70001 0x1e6235cc3cb0775)))) (q (q (q (w 0x162c18d8ab5945e 0x168c5578563053e 0x17642ed89530c4e 0x2aba55bc7d10d3e) (w 0x98c12a4ab9853e 0x1b4c3648ab70e12 0x6dc18f87250e4e 0xa422247098406)) (q (w 0x111c35c8442956f 0x2aee11a82208d73 0x14fc55ec66f12ad 0x1c9455c831c957f) (w 0x8c12f4ab991be 0x1a1413581091186 0x254c0be86270ffa 0x98c2ec85db1046))) (q (q (w 0x1a7c053895705f6 0x1f4409c836506ce 0x2ae436986e30e6a 0x29e46f833502aa) (w 0x1b8e1308abb04bd 0x9c55387091186 0x148c55f88df014e 0x544e78845066a)) (q (w 0x49c0948123022a 0x256444a895101fe 0x29d4178853f153a 0x64c13040a793fe) (w 0x1b8e37180ff8322 0xd92384c2fb1061 0xa7c19a8321141a 0x12f4557899f1212))))))) (q (q (q (q (q (q (w 0x283418f43218cda 0x19b43848320941b 0x19b433d88ef014e 0x2a760fc8321814e) (w 0x2a7412e80830309 0x45400a83b3088a 0x55c09381290246 0xbc405380ff0e0e)) (q (w 0x73e0c881ce953b 0x234a55cc8b30029 0x2aee4c889090406 0x55c053866d0642) (w 0x48c55c80070e0e 0x29c33681270252 0x13a2190ca9d05e2 0xfdc28584d712fa))) (q (q (w 0x48c55c83b3088e 0x19b419080e3024e 0x2512190c2f1014e 0x2b063368a9d8a82) (w 0x24da190c0a70642 0x259a561c53d0a82 0xc84562c66d0a7a 0xfdc2234321814e)) (q (w 0xc842a18878958f 0xe52053c0a70cda 0xa7c191432188ca 0x1b46368872c9593) (w 0x29d4396c66d10f1 0x176434f4acb8a86 0x15bc291833b0b9e 0xed44a68959108a)))) (q (q (q (w 0x2b3629f84470766 0x2b34567cac11269 0xbc40918115002a 0x2b2c29f8541014e) (w 0x19b44b34acd8c5e 0x14f45668ad193fe 0x2b4629e8ad0959b 0x2b3456883fd159d)) (q (w 0x14fc2a080a7009e 0x1c9436987d10326 0x2b3633689448e4b 0xbec4114acf926a) (w 0x7e43928ac895a7 0x14fc54f89fe8e4b 0xff44ec4a9f9596 0x48c47b801515ab))) (q (q (w 0x29c1788129009e 0x1c9454f8acb0a82 0x2a7c33689670326 0x2382392c53d0e4a) (w 0x276a54fc9ff0cf6 0xff402789db8246 0x2b5e0c9867b11ba 0xbc456b8abf11bd)) (q (w 0x2a7c29f85411596 0x2abc053853d0e4a 0x19cc4b247258a7e 0x15bc2eb4abf93fe) (w 0x250c4bc88af07fa 0x2b660db858e95af 0x1b4c13087971186 0x111c3e883970056))))) (q (q (q (q (w 0x211450b833b0d3e 0x454093850f139e 0x176428681290246 0x175c2e985610c92) (w 0x19cc4ac893507fa 0x161455f82f115ae 0x14f405386071562 0x1c94565853f0a82)) (q (w 0x15bc2cc84468c0f 0x225449a83fd0bae 0x14fc2a080a7129a 0xbc4303862f0e4a) (w 0x15f42b747979596 0xff44a24ad7832e 0x19b433b8ad70bae 0x150405382f10f2e))) (q (q (w 0x181c31787251596 0xbc619a831c814f 0x175a053c0a715a1 0xc7a303c04f00a2) (w 0xff4223472583f2 0x18a41ea846e8f2f 0x14fc49a446f8c4e 0x15044ff83fd15b7)) (q (w 0x2b7e2f785d095bb 0x2b862a0854310cd 0x97a571c64d0d51 0xccc54b4ae58056) (w 0x1abc25a8534952f 0x2ba610b825c95cf 0x552573cae70d55 0xcb43564aeb8622)))) (q (q (q (w 0x2a5a577c64d15db 0x17bc3544a97853e 0x259c1fe8a9c95e3 0x2a7656e866d0a7a) (w 0xeb421385ef08e1 0x111c221856f0b9e 0x253444a8911142e 0x49c091853f126a)) (q (w 0x19ac2a08a9d014e 0x49c4ed4add8cd2 0x2b3c33688b3125e 0x2b4c0be8adc93b7) (w 0x150429f89db12ae 0x237a4edcacb153a 0x23ba56ec66f0cda 0x14fc56e89570cf6))) (q (q (w 0x1c1a4edc9db15e7 0x19dc56b85d70326 0x19b449787078ce6 0x22545448ad295eb) (w 0x276c57a88df1222 0xa7c31e49db953a 0x14fc4ed8aca9513 0x276c16e8af293b7)) (q (w 0x19ac334856e93b7 0x19d433c856e95a7 0x65c1bd856e95e7 0x276e4ed8ad095eb) (w 0x2b460c9804f15d5 0x295c4238a9711f5 0xecc1d5847102f6 0x2b440ab84470886)))))) (q (q (q (q (q (w 0x14f448a8a9f157e 0x175c5618a0313b6 0x2bd42e785f50bde 0x25744ff86770ce6) (w 0x11c24edc0a7153a 0x280e22384430756 0x4a400a8ae50439 0x11c40418123024e)) (q (w 0x64c2fb85ef0bea 0xf2c1ba85d70b9e 0x294254bc4470886 0x2a7e2868a518a4e) (w 0x2bcc2cc867d0c92 0x2a5c0cb857d15a6 0x111c22183cb06ea 0x149c29589f28c93))) (q (q (w 0xecc28681270246 0xdd41e58649099e 0x2a7405384470886 0xebc51d464993b6) (w 0x2a5e3248ac09477 0x2b6a55fc5411219 0x192454b8ad18a82 0x143429383948c93)) (q (w 0x111c1ba84cf0756 0x2bd42e785f515c2 0x29d453d86770ce6 0x2a74053864914eb) (w 0x29d4053464993b6 0x285a53ac9db153a 0x135626a80290a7e 0x111c55f870715a1)))) (q (q (q (w 0x554093812309aa 0x19244ed8a9d14ea 0x1926258866689ab 0x1c1e31b85d915c5) (w 0x133c1d58a5114bd 0x276e00783ff088e 0x14341ba83ab14a1 0x1eec3d54a5f888e)) (q (w 0x172c53ac7290f77 0x1aa253dc2031592 0x97254bc6af05ae 0x97254ec23b0482) (w 0x2b8611b8adb847a 0x972571ca9d0d5e 0x9c0e94aeb83ca 0x2bd612e826103ca))) (q (q (w 0x49c091889f14bd 0x227e1d984cf06ea 0x1b8c57bc04f04c1 0x29c44f8ac495f3) (w 0x28ec1ca489f9596 0x14ac2a088911276 0x227c561850d0a4e 0x133c1ba8acb014e)) (q (w 0x1aa416b86669123 0xe3c44fc4210d5e 0x2b0c203893b0a12 0x19cc33684d5014e) (w 0x107c44f4a3b80a2 0x29c4ae8409071e 0x227e339866d09aa 0x80c2c78ab51591))))) (q (q (q (q (w 0x21fc4438563036e 0x220c45188af01fe 0xecc52b8015114e 0x135429e85411476) (w 0xe5c33986770cf6 0x2244028889f0246 0xc72443cacb06ea 0x22ec3948891853e)) (q (w 0x18843d5825d0d9a 0x91430285c50442 0x1ab4354832d0bb2 0x3bc26b89dd0962) (w 0x2b2c09484d5000e 0x11141fb80a7148e 0x142428585411476 0x221c1f08051113e))) (q (q (w 0x5407f8a7092bb 0x227c091895d156b 0x24224aecacb00a2 0x4a4336895d14f6) (w 0xf84028889f1596 0x257633684d51322 0x1eac53dc2030b91 0x1ca412e86cd1196)) (q (w 0x181418e82210c42 0x1aa419685d9048a 0x135c4ee84b10d5a 0x228c4808311053e) (w 0x4a433b84d50ac6 0xfdc0538a471596 0x142c2a08a3b088a 0xf84028889f0a12)))) (q (q (q (w 0x13544c8895d110e 0x29d418f495d8cda 0x97446882030b92 0x91430282210c42) (w 0x1ab4354832d0bb2 0xc4426b89dd0962 0x13544c788af120e 0x291c56581290ce6)) (q (w 0x28ec22283f7014e 0x227c284850b0a82 0x2b0e44383e100a2 0x1b3445c87291519) (w 0x88431087ab04ba 0x176412286050b8a 0x12c435686a9065a 0xc442b184d713ba))) (q (q (w 0x23a444188e711ae 0xfdc2228ac312ba 0x142c52385411476 0x14444f81290a12) (w 0x19ec56584d5014e 0x220e1f088870cee 0x2b023d4c7d50f51 0x220e4438883088e)) (q (w 0x220c1bb8447157d 0x2ab44ab4883910e 0x1e642c78563110f 0x1b2619187270d92) (w 0x1c9e293848d0a19 0x109c28686410d51 0x190639383950a56 0x230c0db82030d91)))))))) (q (q (q (q (q (q (q (w 0xed414f8af9129e 0x4a450b89cf0056 0xe5c5658123024e 0x19044aa84d512a2) (w 0x111c1ba83cb129a 0x29c4ff8ad10886 0x29d42e346c99106 0x158c4618203063e)) (q (w 0x253c19685d915f2 0x19e435686a90056 0x237c2558a17139e 0x1b2424881270252) (w 0x2554528850d0246 0x29c4a8894d0c82 0xdd44ff8acb09aa 0x2b4422384430796))) (q (q (w 0xc7a320c53f1106 0x1eac36687290666 0x1c9e25584908d93 0x1112364c6c90b91) (w 0x1884302479988ca 0x27fc0948aca913f 0x158c2e5495d9106 0x2aba4eecaa7155e)) (q (w 0x2a9a51dcaa70ac6 0x17643574a758b0a 0x2a5a560c32d157f 0x70c22281ad113e) (w 0x2be4571825d0056 0x25440fc82031186 0x2772561c895129a 0xc7c39486cd0f56)))) (q (q (q (w 0x48c00a8ac3065a 0xfdc1bb83ff112a 0x2b2c4ff850915a2 0x14fc4a8895d139e) (w 0x19041f084d51106 0x176436446cd814e 0x211456186cd0d5e 0x48c08a8509002a)) (q (w 0x254444a895d139e 0xf841fb83ff0a7e 0x27fc568864106ee 0x2b2c26a80a71106) (w 0x1356368831a814f 0xba22d7c5af0c49 0x1712320c6cb0e32 0x98c31546c98bb2))) (q (q (w 0x1b3625a86ae8d97 0x1cfc38cc7cd0ec1 0x1d862d185888e53 0x1cfc3a8c7cd0ea1) (w 0x29623d5c38107e2 0x1ab2441c967125e 0x9ac40448958cba 0x92c136895d919e)) (q (w 0x25764d1895c939f 0x18624eec5db0d3d 0x1f2c3cd49ff8bb6 0x1f2e1d884468f37) (w 0x110252cc4af0729 0xeac21f4ac38056 0x2b26027825c958b 0x2ba2565c1a70521))))) (q (q (q (q (w 0x7c42dd4ad184c6 0xe5257dc6250c52 0x6841464afd879a 0x144221428d851e) (w 0x2bfe10c8260851f 0x111a580c7bb0b91 0x205c00a4b0386ea 0xddc5814817903e)) (q (w 0x1b4c3e8869e903f 0x2c0e3db86188da7 0xe0400087170e7d 0xa5414e8a988e2f) (w 0x66e0cd80148e7f 0x1aa2582c32d0d5d 0x6dc4144b078962 0x15b62be856c9613))) (q (q (w 0x14e2585c9bb0ab5 0x157a29bc537071e 0xff421f453988ba 0x2c3e03087f2961b) (w 0x54a154c2a90331 0x2c4e2a68b118182 0x1baa2cec59d15ad 0x271c2ad4b158faa)) (q (w 0x2c663ed87dc962f 0x145458dc6b509fe 0x19dc2b74b1d8a7a 0xfac38b456f8ce6) (w 0x9143544b1f87c6 0x143402884069643 0x2c8e1a28364880f 0x191e16686470ccd)))) (q (q (q (w 0x1b4e27f86d30ee5 0xf23b9c5db0b89 0x18aa592c02507a2 0x1d942af4b278b5a) (w 0x2c543ba4b298996 0x2c5628181530eeb 0x11d623f84750e2d 0x140a595c5a30c55)) (q (w 0xb5c1954b2d87d2 0x27042af4b2f859a 0x11dc14b89d09383 0x2cce28a85029663) (w 0x110a575caeb04c1 0x28ac2ad4b3587c2 0x1ccc3aa4b378a02 0xfce00083f30d8a))) (q (q (w 0xfe459cc5f50b9d 0x2cf60be81549677 0x2cfe2d284590c29 0x54a3efc7df05d5) (w 0x1e242ad4b418de2 0x27040a947698ed2 0x270622786148f13 0x5ac42e81111075)) (q (w 0x58440c4b4382c2 0x1ad43f1876a968b 0x1ad25a3c4cb0fc7 0x148c58b47dd8fba) (w 0x23541a8883a9693 0x1f725a5c5150a2e 0x1f4e34c87d30faa 0xe023eac515162d)))))) (q (q (q (q (q (w 0x3445a347498e92 0x2896512869e968f 0x2d3606281751651 0x1f923b5c78d0ed5) (w 0x1ad41918b4f8da2 0x2d4e33488d296a3 0x10fa38ec73d0e39 0x2c5a5aac3970892)) (q (w 0xcec18e4b5782ea 0x2d6e22188c096b3 0x1e2c3c687d70d3d 0x1f5e38e82ee8f17) (w 0x54a5aec44f0c31 0x278435a4b5f81a2 0x217450a881893c3 0x2d860ab816702ea))) (q (q (w 0x110a3a1c7430701 0x112459a4b638802 0x2d165a2885c96cb 0x21fc00a831101ba) (w 0x1d1c1c04311917e 0x21fe2a486b48e8f 0x1ad25b3c2310bd5 0x118422147e18fc2)) (q (w 0x76c2d54b6987f2 0xe525b5c5890b1e 0x1ca41c04b6d96d2 0x1dee3c6877a8e53) (w 0xbaa5a7cb4f0d69 0x149c3544b6f81a2 0x2dce070815496e3 0x15725a7cb4f0639)))) (q (q (q (w 0x21fe28a887f138a 0x14024e2c9c70ab9 0x189a58cc6b51632 0xe7c21d4b758b46) (w 0x2de61cf89a696ef 0xda25bdc5ad0c49 0xdec56b4b7d85f6 0x7a60f48a0895af)) (q (w 0x15b22cec3750b39 0x65415a456d832e 0x199e2c18666856b 0xeda2b8c1970ae1) (w 0x65415943b786ea 0x124e1bc84928567 0x88210ec1930439 0x64c10f42218326))) (q (q (w 0x10161bb8404843f 0x1252248c3790921 0x6440e9449586f2 0xee61ba83b883a7) (w 0x88a332c5830cc9 0xddc20442238326 0x18162c086048813 0x16e22dbc57f0b6d)) (q (w 0x15fc2de45b98afe 0x18262c086088b7b 0x180a300c5810c01 0x15fc2dd46038b02) (w 0x1c9e1bc87268b77 0x2b4a324c5830c91 0x65c5794a09832e 0x191e2c1864695a7))))) (q (q (q (q (w 0x82a2b7c1970add 0xdbc1fa420b8316 0xfc61b783f087eb 0x16a2106c18b0419) (w 0x15dc2d545a98aee 0x194e2bd86528b57 0xa9a328c57b0ca1 0x63415242a7831a)) (q (w 0x17b62bc85ec854b 0x12222f4c5790bd1 0xdc4242448986e2 0x121e1b88486890b) (w 0x6fa104c18b0411 0x6240de41bf8312 0xea61b683a8837b 0x159a1d3c36d074d))) (q (q (w 0x63c2b24567831e 0x15a60c785688acb 0x54a44fc581113d 0x14f45994af38a92) (w 0xf5e1d683d69667 0x220a07fc0ff15e9 0x63438848839166 0x1bbe45886ee8e23)) (q (w 0x2a021f9c36f07e5 0x62c55148b3832e 0x2a8e29f8b289503 0x1f5257ac36f163d) (w 0xdc423a47d58a7a 0x1e262a1878888eb 0x21fa58fc53d166d 0x137c5a6487f8a86)))) (q (q (q (w 0x2cc61b88b309653 0x2361c6c30001 0x1aec00046c58d8a 0x1af635e80008d77) (w 0x662000c6bf0001 0x1bd40cc46bf8de6 0x1bd637b81988de7 0x66237bc6f90331)) (q (w 0x1d041c041998df6 0xe063a283808df3 0x1b9235ac7e50d69 0x1cf437346e58f1a) (w 0x1bee3e687908dcf 0x1b5239ec7cd0e95 0x1f3436f46d58f9a 0x1bfe3e686fe8dbf))) (q (q (w 0x1aea380c7cd0e01 0x1f3c37946bb8f9e 0x1be63e786f88de7 0x1bd235ec7c90d79) (w 0x1f243a146f58f92 0x1d0e3da87a28e83 0x1bda000c7b50001 0x1ed41c046f78f6a)) (q (w 0x1d163c187708703 0x1d1a361c7830d85 0x1ccc36247478f06 0x6460c880148d8b) (w 0x520cfc19f0029 0x61c00a4197832e 0x64e0c98014830f 0x520cac1950029))))))) (q (q (q (q (q (q (w 0x222c00a419d833a 0x1d2e44e80148e67 0x523b8c85b0029 0x22bc00a47839146) (w 0x1e4645580148f1b 0x523d1c8390029 0x1fbc00a47b5914e 0x1e00381ac802b)) (q (w 0x6b2006c00d0359 0x22340d640118022 0x159e1b98566835b 0x15a22b2c3730ac9) (w 0x15d42b3456986e6 0x15962ba85648acf 0x15b22b4c5750ad1 0x15f42b8456d86f6))) (q (q (w 0x1f261bd8a088ae3 0x191a3e6c37b15a5 0xdec2b746478956 0x65e1bd81968adf) (w 0x1cca0c3c889030d 0x24643a5473386d6 0x6b648d81ac8e97 0x1dc23e7c427113d)) (q (w 0x247c3c1477190ca 0x1e36495878c8f07 0x1e8a3c8c9270f21 0x24bc55c47a39082) (w 0x1ed649187b48fcb 0x2d7a00ac7f90029 0x152458a47ef8a9a 0x216e02788b29073)))) (q (q (q (w 0x2cc2445c54d168d 0x1f6c282488d831a 0xfa45bb489d8fba 0x228e517831c913f) (w 0x9040d085bb0c55 0x22ae57d88a78a76 0x22be00680070329 0x1f72459c33306c9)) (q (w 0xfa458d4a098fb6 0x2b4e21586289573 0x1cd258ac04f043d 0x278430c4b1b9386) (w 0x2cde1fb84429663 0x14ea451c8a30dd5 0x2d1e312862b0482 0x233c3b987bb0fc1))) (q (q (w 0x9143024b4d919a 0x3243624b5f8d5a 0x2dfe1a186c696ef 0x146434f8a310a05) (w 0xa40aa4a318676 0x27864f086149703 0x552512ca2506cd 0x2c6c1b44b8381de)) (q (w 0x2e1e39a8366970b 0x29c2158c28f0561 0x2e260068011000e 0x2cc25c5c0050265) (w 0x47c45d4b8d8bb6 0x2c8c1b2883b066a 0x2e4658d8364971f 0x98c34f85d90c51))))) (q (q (q (q (w 0x29b43ee89b314a6 0x2e4e1dd844494db 0x2e5e2048b958006 0x18cc2804b998886) (w 0x1a725cdc69d16b2 0xd443564b9d8c66 0x2e8611d8608973f 0x5525d1c5cf0bae)) (q (w 0x1d1c3d24ba5816e 0x17a43a387b0974f 0x2eae33b88ca9753 0x110a5d6c0ed02a9) (w 0x17944e84baf8a16 0x48c53845e58bce 0x2d7c35445e7824e 0x1aa25d8c65d16bf))) (q (q (w 0xf842864bb38cba 0x1d6c266843b08e6 0x2ed636e89f11492 0x1f625dbc3fd1745) (w 0x14645cd4bb9866a 0x2eee16b86ae9737 0x2ca16bc2d70ccd 0x1aba059c14d013a)) (q (w 0x173a16bc6a905ae 0x23245c44bbd883e 0x2efe0b88b0a9713 0x2d2e2878b4b0d5d) (w 0xe525e0c06f0e2d 0x1abc5e1c5310a66 0x2f1e11e86ae978b 0x2c1a5e4c6c70f65)))) (q (q (q (w 0x5d41b24b07895e 0x2f362ed86989797 0x18922f4c7af0bd1 0x189a1e5c3cf0796) (w 0x132a5e7c62907aa 0x1b121d0c3a10032 0x1134225874900d2 0x1054207843a97a3)) (q (w 0x11c00c86c497a7 0xb841524bd58876 0x1d043bf8524854b 0x18dc04c84848eff) (w 0xfec2e744858c72 0x4745384bd78be2 0xfd2247c50d091e 0x2d121fac43b008e))) (q (q (w 0xc4618880ef01ce 0x185430d841b16cd 0x106c20785c4968b 0x2f6636387a696cf) (w 0x2efa394c7290909 0x11243124bbf8666 0x288e511815297b7 0x2f761e983d9141d)) (q (w 0x131a248c0a50921 0x12442034bdf873e 0x43404d80b497c3 0x45441d409b8216) (w 0x2d625f2c52317c7 0x45445d883b053e 0x2f9e33788b90252 0x217446987dd145e)))))) (q (q (q (q (q (w 0x2f8a5f4c8d511a2 0xbd41b24beb82e2 0x14b4294839497db 0x14b65f5885c8a53) (w 0x173c2eb842b1741 0x2fbe33688c29743 0xd9a5f8c66b11a5 0xe545e78bf384c6)) (q (w 0x173c32e832d07f6 0x22fc2f78af10d5e 0x1d443894bf59192 0xe7c2078bf787ea) (w 0x127c2278b7909ba 0x113c2ae855f17de 0x286c39d8bf5119e 0x1f844f886b50eb2))) (q (q (w 0x231c5f888cb15ae 0x234c2df88c5117a 0x2fae462885d17d6 0x113c46785b3141d) (w 0x5c42ae4bf58892 0x20ec4f88a1b17ea 0x2fac2878a510a5e 0x234c46488bf17d2)) (q (w 0x2e9c2d44be9918a 0x2fd634885c497d7 0x23525fccbe51189 0x22a536c83b14da) (w 0x45453642438486 0x2354462844917f2 0x2f942ae844f119e 0x217446289f11436)))) (q (q (q (w 0x1e2c2ae4a6d91aa 0x29b23c5c5230676 0x1aa2296c8c50a5a 0x19bc45c4a6d8bf2) (w 0x18e25fdc29f17cb 0x22ec5fd831d15de 0x1f743df8a2f0252 0x2fc446585630dba)) (q (w 0x231446988cd11a2 0x14b65f4885d0a5a 0x28bc46a8be711a5 0xda245dc85d0fba) (w 0x98c3468be785ea 0x16cc312862b0d42 0x112422784d9119e 0x234c287855d162e))) (q (q (w 0x1ad439d89f11436 0x2944297883b02e2 0x232445f852d1176 0x1432296c8c511a2) (w 0x32426648bb88e6 0x17c42e74be98902 0x2ff62d9839497f7 0x131c21d847717a1)) (q (w 0xe861cf83a117d2 0x13ae27584e70729 0x2f4628d84db0ab1 0x2ffe27984f10729) (w 0x222c5da85570fdd 0xe7c33788b901a2 0x27c436788c511a6 0x232c29688d317de))))) (q (q (q (q (w 0x1a45e04bb597e2 0xe7c5f483a109b6 0xe8621a844b089a 0x2f0625784251355) (w 0x231c33683a11185 0x2344469887d117a 0x1f843ac86dd1492 0x15721d0cbf11196)) (q (w 0x286c28783a102ce 0xe862968bb513e2 0x1aba248c4910a19 0xd92296c5f71506) (w 0xcd41b34a83866a 0x10cc5fa8484976b 0x2ce25facb6b073e 0xd2c3564b3987f6))) (q (q (w 0x28c1594c018cbe 0xf842484c038656 0x1bc3628754980b 0xe7c5f483f500d2) (w 0x1afc380820887eb 0x1b743df8636980f 0x302e23e8b189813 0x3036461866d11a5)) (q (w 0x1aba607c15702a9 0x2f92608c5f706aa 0x13743a48bd50196 0xe7c26384cd0aa2) (w 0x21f445e88c708fa 0x42a609c5110a26 0x305e1858c15806e 0x1d6c4698c1317dd)))) (q (q (q (w 0x23441d089f10ed6 0xe82609cbf11196 0x2e221d0c8d11816 0xe845f74c198cbe) (w 0x17521d0c8d31826 0xd545c445d587c2 0xcd45854b8986a6 0x145c608883a97df)) (q (w 0x11f45ef4c118a1e 0x13bc5ab881897bf 0x1f8e3f18bde9827 0x18b260dc7bf0db9) (w 0x2e2441d4c1d850a 0x2e2628785170d5a 0x143260fc0bf02a5 0x212610c42b0842))) (q (q (w 0x17ec3554c2380ae 0x234c33483a0984b 0x2e6e19d8b9a8743 0x2edc5d0838f0921) (w 0x30a61fe8442984f 0x2172605cc0b1185 0x5840b58be397c6 0x13c459b83949857)) (q (w 0x2d6e1d08b5a985b 0x21745a1831102a9 0x20643ea815702c2 0xc4660584d909de) (w 0x30ac40c84f31859 0xe8446088c9117e 0x1e142ac8449162e 0x235418888c51386))))))))) (q (q (q (q (q (q (q (q (w 0x1eaa188c4d911a2 0x129c4ea47ab8092 0x302c26c8c129687 0x30ac58b4c1391a2) (w 0x136427788191857 0x30be1fb8490985b 0x13cc2788a51072a 0x206426c8c2a89e3)) (q (w 0x304c4628c2d09e2 0xe8446088c9117e 0x59c5f143118622 0x8ec10e44f182e2) (w 0x304e2b1858897c7 0x1c3a615c1d713a1 0x194a13cc2790de6 0x1c3e31b863d057a))) (q (q (w 0x30b625a84ab13a9 0x30ba5d8cbb10729 0x2ecc1ca4c2f871e 0xff46134bb394a2) (w 0x30c6326868c984f 0xeec01480250211 0x302e3368c0a9867 0x111c42e89fd0775)) (q (w 0x20644d1816708ce 0x15642ae84df02ae 0x270c3dc87850c32 0x230c1d088c10fc2) (w 0x19ac46784490cda 0xff42e785d91347 0x23243e483a11182 0x1e3c39d8b8e986b)))) (q (q (q (w 0x1a3417a81770aba 0x1fc41ca88d5185a 0x11a423285ef0c3a 0x30a42248427186a) (w 0x230445f83fd0b9e 0x231446487c90742 0xc4646883111816 0xe0425f87c30e1d)) (q (w 0x156c30684db0b12 0x2ecc1de84f10aba 0x171446a85d90bba 0x2d6c1f083f7169a) (w 0x231c46488bf119e 0x230c1d088c1117a 0x1b743df879b0ac6 0x270c3c287dd0f52))) (q (q (w 0x2d6e46888cd1196 0x66432782970c71 0x125c46a85e10e8e 0xe545d981b5073a) (w 0x168c2d9858b0b12 0x172c2ec822b0c4a 0x110c1f083f70b8a 0x231c46488bf16b6)) (q (w 0xe84460887d117a 0x1efc3cd85631186 0x232c3ee87a90dba 0x1fc22f0c8d1119a) (w 0x14bc233883b02de 0x1c3c239850d14a2 0x177446a87470f8a 0x232445f89a30bb6))))) (q (q (q (q (w 0xe8446088bd118e 0x157436e87bf0ac6 0x11242ac84db09ba 0x19ac46589c30f0a) (w 0x268e467866d1186 0x119c3f8c1770fe1 0x171446a85d91766 0x268c1f083f7169a)) (q (w 0xe8446088c9117e 0x15743ee87a90ac6 0x232c4e187850892 0x1fc24d1c8cd0cd6) (w 0x11242ae89a308d2 0xc444e187850bc2 0x19b445c8c0b118a 0xe84460866b0cde))) (q (q (w 0x841d4431191a2 0x2d0a1d4c4c9098e 0xfe45fd45e1895e 0x268e59a85c48fe3) (w 0x1b1a59ac38b0a69 0x234a5a1c27104ea 0xe5c2c443118622 0x1d1c3e2865096b7)) (q (w 0x296620f8a58971f 0x2dc0aa816710b9 0x12845c74bfb82ae 0x2d8c5384c0b858a) (w 0x1a7c605869896c7 0x11141d68b629817 0xfe44db4b6388ce 0x22fc5b18395186b)))) (q (q (q (w 0x10843124b639192 0x30e62108442986f 0x2b12190c4610641 0x2c1c1ca4ac588ca) (w 0x13d25eec5ef17ba 0x111a61dc389071e 0x3445794c3d80a2 0x229e21088a6987f)) (q (w 0x2bea61bcc37168d 0x11a422248a7914e 0xc465a983109883 0x1eaa621c2930c79) (w 0x1ea43dc85c7167e 0x158c3ee87e1169a 0x176c1d088bd118e 0x2d1a3d5c8cd119e))) (q (q (w 0xe5c1fb85890b46 0x162259fc4450886 0xe5c4f54b4d878e 0xff44ec848e93d7) (w 0x2314291883b0a1e 0xe8446083110a2a 0x123c3d58baa891f 0xc4428a851f0a36)) (q (w 0x111a247c8d511a2 0x47453889d9876a 0xff46138ad7014a 0x2fc44654bab93aa) (w 0x23042478bab0f56 0x147c28d850f0742 0x148c41d8515118a 0x123e46a88d10622)))))) (q (q (q (q (q (w 0x173c2eb85f30439 0x474469866b15ae 0x148c41d83fd023e 0x23041888515118a) (w 0xf1c38947ab8742 0x131402285890d6e 0x18dc04c8b41019e 0x172c2e286910c72)) (q (w 0x157c224844307c2 0x1e143d487bd0f36 0x158c4e187dd0dba 0x22f44638bf11196) (w 0xc4428f851b10fa 0x303446683a11182 0x234424788d50f56 0x2dac2618b409757))) (q (q (w 0x232c2b186dd0f36 0x13743a387a50cd6 0x23346068bab11a6 0x231c247860b0f56) (w 0xc4428f851b117a 0x172a247c8d511a2 0x14545fc47ab840e 0x2354247885d0622)) (q (w 0x100410e448f96a6 0x30445a585cf0ba2 0x27ac26348d58bde 0x27c43c2876b0abe) (w 0x11f41d088c11386 0x27ae46288d1181a 0x2d2e1c785f905ad 0x2e266088c191711)))) (q (q (q (w 0x41c4fe80ab14e1 0x217436281790082 0x32c06880b701a6 0x19bc2c388b9099a) (w 0x1dac3de8b450e1e 0x270c4f887dd0f6e 0x2e2446a830b119e 0xe84460887d0b7e)) (q (w 0x11f428b883b0d1e 0x1d1c3e28749091e 0x144c28888bd118e 0x1c3a41dc8cb0622) (w 0x23342b187dd0f7a 0x19ac4658ad71076 0x137c3a388190f8a 0x13642a888d309ba))) (q (q (w 0x1444606847d13d6 0x22f446388c50a26 0x2344247868f0622 0x183431288ce9077) (w 0x17641cb85890b46 0x157c2e28449088a 0x1b743c287a90f36 0x23342b189c30fba)) (q (w 0x143c28689d507c2 0x20ec1d088c10622 0x21f64688bf11196 0x1e142af8449175d) (w 0x230441d887d1386 0x2d8c501487d8742 0xc9c3568c2d0e4e 0x181c05285ef043a))))) (q (q (q (q (w 0x2ce429685d70b9e 0x230428789d507fa 0x2b5c247883b0742 0xe52296c31117e2) (w 0x22345f248cf884e 0x18dc31c88d3090a 0x1aa4389864d0e32 0x8ac2ec83c903b6)) (q (w 0x172c2e285890b1e 0x110c22283e1072e 0xe8446088bd118e 0x1f743de87a90ac6) (w 0x76e46586dd0f36 0x182c06f83d71761 0x2dac2f383f7035e 0x12fc42e850d0b1e))) (q (q (w 0x22e438787ef08e6 0x206433787a50f8a 0x137426f88d30e8e 0x1e6c5b381db181a) (w 0x1b7436787a90f7a 0x23342b189f10fba 0x231c46488bf0a5a 0x13ec347850f117a)) (q (w 0x123c41d83a11182 0x127c4688bf11196 0x76e5a9831110fa 0x13221d0c38f0c09) (w 0x230c5fd83d788fa 0x11f4263448f96c2 0xc442a9848e8a5b 0x23444f8876b03b6)))) (q (q (q (w 0x76c2788b53118a 0xc46516831e83b7 0x1ab2247c0c505d9 0x187435444f18cbe) (w 0x2066368831e8bcf 0x20ee1ca842b0c49 0x17e431286890d51 0x223633482b290fb)) (q (w 0x22fe35f87010419 0x145c47883511079 0x14545f748c18a2a 0xb0404980a8918b) (w 0x77411780fb0946 0xd9c09d81390a02 0x1cec3738a2906ca 0x24e199878f0f0a))) (q (q (w 0x8bc20c84a30df9 0x2a609d813903ba 0x64a07dc10f149d 0x2c6c5034139809e) (w 0x106619d869e8583 0xc7c251c1f904b9 0x3ee08880fa8dcf 0x1fcc28b817b1079)) (q (w 0x231e03988dc8dfb 0x1a72464c4690885 0x232e19f83650586 0x233613282670d7d) (w 0x234e19a8a0d1769 0x235619782fd06c9 0x275613282670331 0x27ae4e18333170d))))))) (q (q (q (q (q (q (w 0x2394008800d149d 0xd443574a03800e 0x2c6e03188dc94e3 0x97a5a2c28304b9) (w 0x9822cac5950c46 0x1ab25a9caeb03a6 0x11c1f942c98592 0x2d8e015826096c3)) (q (w 0x14325c3c62f0b39 0x10242214b89814a 0x2ebe141825e9757 0x1114223841d0811) (w 0x156c51584fe97cb 0x14143b384c697df 0x4940908a4e8ecf 0x1744210840497e3))) (q (q (w 0x23945014bf98bae 0x206c4fe80fa9407 0x59c0ba883d10be 0x2bf25fdc15702e2) (w 0x2bf62218445083e 0x23ba606c66b11dd 0x306626f8c1195ba 0x1aba622c59f03a5)) (q (w 0x74a623c23d0482 0x28c1954c4983d6 0x312e11e86288147 0x982626c7850ab5) (w 0x5bc41a4c4f835e 0x314e232843e98a3 0xaca62ac5d90b8d 0x1bd43a94c57859a)))) (q (q (q (w 0x68413e8a7c98b3 0x3176506836698b7 0x882520ca4106d1 0x1b8c5a981d30342) (w 0x1a6a62fcb53009e 0x8a454c4c618bc6 0x31960e486e298c7 0x319e0c9819104c1)) (q (w 0x2262520c2fb1481 0x2092634c0ef01d6 0x5b41b34c6b82ea 0x2f8c2e74c6d8666) (w 0xe5c2c74be38bae 0x31c61fe85d698df 0x2a62639c4730c79 0x14d20d9c1b90366))) (q (q (w 0x6e635686ab0856 0x1afa63ac29f0c75 0x168c2c54c778e02 0x31ee3de863a98f3) (w 0xba263ec70d04a9 0x9b45be4c7f853e 0xdcc2ba8a9896fb 0x320e14f831a9903)) (q (w 0x2ed2642c7bd0c79 0x3a450b4c8784d6 0x2c07a4c8981da 0xeb43cc40f58006) (w 0x322e23283ba8f33 0xcde14a83370635 0x2bf65e084af15f9 0xeea646c41f0811))))) (q (q (q (q (w 0xf341dd4c8f879e 0x324e2cf82609923 0x189264ac5630c71 0x10842eb4c978b66) (w 0x1cc3f54c998ba2 0x1843fd4c9b80ca 0x186a64dcc9b10ce 0x148c2ad4c9d88a6)) (q (w 0x17ce2f985d0993f 0xcd426ac4d50d69 0x82436187049943 0x34003878c9947) (w 0x64c12d4ca592f2 0x6440d6800d000e 0x28d2653c00d000e 0x32a647f800d000e))) (q (q (w 0x32ae0c9819104b5 0x23aa653c1ad194d 0xc9c12e4cad8c52 0x32a60088ca8995f) (w 0x143c28c86af11e1 0x329e0088ca69963 0x12a628384a90925 0x21bc003800d0ee1)) (q (w 0x199a283c86f0022 0x32ce35786ab096a 0x189c31584270a75 0x32de0f3825e996b) (w 0x300a65cc2cf0655 0x1b343334cbb869e 0x98410886e28d9b 0x316e2fd8c5a997b)))) (q (q (q (w 0x84465fc5f70ba1 0x32e61638cb89983 0x2502332c6cd0cc9 0x215a366c45108ba) (w 0x20fa661c5150a2e 0x17bc3134cc58a2e 0x10ee1f4843a998f 0x1fca664c04f0441)) (q (w 0x148c4b44ccb80ca 0x1aaa661ccc3108e 0x1da41eb4ccd8caa 0x333e2b188e68ed3) (w 0x214046842900b9 0xfac1f1847499a3 0x11d6215860487d7 0x97a669c34b0655))) (q (q (w 0x7341304cd58386 0x336666a850699af 0x55266dc21717f1 0x85c2eb4cdd804e) (w 0x338601389e699bf 0x1ab2671c5db10e5 0xb4c23ac6ab08ea 0x339e0e6825e99cb)) (q (w 0x83c10a8cd90325 0x96266cc25d10ca 0x97a674c27f0386 0x9f42834ceb804e) (w 0x294429a4ced8502 0x33be25a8bc3084a 0x189a108c2110be5 0xe7c5b54cf183da)))))) (q (q (q (q (q (w 0x33d6227855c99e7 0x33de14282870a0d 0xa9267cc0390209 0x326a152c2b9012a) (w 0x2eec5784c9b8642 0x33bc3574bbb8bde 0x16b43134cef8d56 0x197c1a586aa99f7)) (q (w 0x1b743df863c99fb 0x29e416d847d0526 0x19a4343886910ee 0x19ac438862b0cda) (w 0x29c27d8535096e 0x16cc5288bc310d6 0x197c43788650c56 0x17bc600842b0696))) (q (q (w 0x137c4e444b799fa 0xc24434881302ea 0x2f0434680a70cda 0x21bc43284490c3a) (w 0x5d426f8c4c8d0f 0x29c18488131386 0x2d5e0538b56989b 0x136467fcbff1026)) (q (w 0x19b44348c4d0d1a 0x143c32f886f10ca 0x1a1c25b861f189b 0x197c6008cfd0856) (w 0x1a840f6868c896f 0x1a1e2da86250c56 0x2f0431285f919fd 0x16d4437886509b2)))) (q (q (q (w 0x197464d4cff8a1e 0x33b40f6885d0d1a 0x16d4437886519ee 0x204c26f8b569937) (w 0x189c350868d0616 0x21a467f86871936 0x1a1e2da850f0cda 0x4341ca84b90d59)) (q (w 0x11b41a880370616 0x5d43f588351026 0x21940ab817702e2 0x12fc5b54c9b90de) (w 0x1f0c3d2870f19ff 0x127c26e83810e8e 0x326c2ae89c9081e 0x1eec3de87850b8a))) (q (q (w 0x1f843ee89c30f3a 0x182c347886d10c6 0x189c21385d90892 0x19a443b8a790c56) (w 0x21c42da8cc710e6 0x19b4434853f0cd6 0xf7c3ce8c6e9937 0x29e42fc83950fc2)) (q (w 0x21bc4328a0f0c4a 0xe7c594881298df 0x29c443381830136 0x31bc22486210642) (w 0x1a340db865d014e 0x33b40f681ef10ba 0x21bc4328c9b19ee 0x217c33486870b6a))))) (q (q (q (q (w 0x21c433688690cde 0xbec5c84a718cd6 0x20d440980a702e2 0x17e4196835117fe) (w 0x29c434086a90d5a 0x21bc432866f10be 0x306c31c4a718d0e 0x29c42834b2994f2)) (q (w 0x2ca443b44b7896e 0x14c676821c94e3 0x17bc2e885cf198e 0x217c438829f14e2) (w 0x21bc33787c90cd6 0x21dc32685b50346 0x29c25b88610caa 0xa7c06287de94e3))) (q (q (w 0xc2c43488771026 0x1a34336866905ea 0x19bc42f886114e2 0x29c605384b70b6a) (w 0x1ab4594c5f91899 0x197c34682cf0d56 0x31362f786aa9837 0xc7431e832d14f2)) (q (w 0x1df43bb86d10f7e 0x2944435847d0a02 0x21dc43788650a1e 0x1f742398c848eef) (w 0xb542fc83950976 0x2bc435686a914f2 0x21bc432853f0eee 0x21a443b829f10ee)))) (q (q (q (w 0x19bc336866910be 0x19ac4388c1b0b66 0x218453885070cbe 0x29c63428777896e) (w 0x1aaa60dc6a70c49 0x2f0460d865f1652 0x141a594c86510de 0x29c43bb8b290d0e)) (q (w 0x5dc0db8a408d0f 0x33b406287eb10ba 0x18ac42f826319ee 0x204c335866f10e2) (w 0x17e42758bff10d2 0x1a0443788650d52 0x5dc4dd855e90bb 0x2194677832d014e))) (q (q (w 0xf4c22484d910de 0x98c67b86210fd6 0x19bc42f4b2990ba 0x1e3c39d836505f6) (w 0x1ab419681750abe 0xe5440980a70cba 0x2ca431385f917fe 0x112426c886f10ca)) (q (w 0x29c43bb885d07a6 0x197c354485d8d0e 0xa7c17d87de94e3 0x19a442f8877018a) (w 0x21a440980a70cde 0x29c42fc84eb17fe 0x21843bb868710ba 0x12de4378865096e)))))))) (q (q (q (q (q (q (q (w 0xe52343c3e910d5 0x176c4f0477788da 0x231605388c490bb 0x21aa4f0c2030b8d) (w 0x143c3574a718a2a 0x2f0c1aa86b29653 0x5d417d8b848d67 0x158c4e987e0970b)) (q (w 0x3b40e4802c93a7 0x31be26f88309837 0x321609181270321 0x264a64dcc6f12ad) (w 0x137c49a4ced87d2 0x137c4154cf79042 0x340e26f882e9a03 0x21e2682c1f904b1))) (q (q (w 0x7ac12f4d078cde 0x10244d74d0983e2 0x16d465a4d0b8712 0x2cc613b8b309a1b) (w 0x29ca0acc159183d 0x2faa60fc191103e 0xe662bb836d0732 0x2fae0b381770fd5)) (q (w 0x1edc2878abf0c31 0x23ac22788dc9a1f 0x344e026805c9a23 0x1fca68ac0ad0219) (w 0x198c1ca4b1b9636 0xccc0b88a1e9a2f 0x36c06f8a4e943f 0x15c61bd85709a33)))) (q (q (q (w 0x1f323e4c57d0f91 0x15f42b747cd8afa 0x1f3e12087ce8adf 0x3222052c0a50951) (w 0xac62244a981e2 0x322633c8c0c988b 0x346252cc37714b1 0x195c5b84d1981c2)) (q (w 0x346e2a4850296e3 0x325a457c011115d 0x15141eb4d1d88ca 0x347e06f8b3c87af) (w 0x216a62dc1a918b5 0x151c596485b8afa 0x227e2a3889e965b 0x2f7a5e8c53f17a1))) (q (q (w 0x15345f44bdf8a8e 0x2fa62a189f08a9b 0x101a640c18f1901 0x15ec5c74407947a) (w 0x1f8e2a387e2971f 0x1aca651c18b1945 0x68468646b38352 0xe661cf83989a1b)) (q (w 0x1d9a2f2c5790bc9 0x6240d947678a8a 0x2f8651e8be08367 0xfd244ec54f1139) (w 0x14c20243f58a9e 0x22ba2a7c5cf0ba2 0x151429648af835a 0x15062a08cf48a5b))))) (q (q (q (q (w 0x18122a2c5471571 0x1b6403b4ab98476 0x142420440778d7a 0x23fc6544cf580a2) (w 0x23bc33588e69953 0x348e2b1858a9a43 0x27425c5c0031715 0x165c62449d18bba)) (q (w 0x114440745978056 0x11444214c49928e 0x8ec1104d258fd2 0x16ea693c5cd00a6) (w 0xe2429d4d298cde 0x97c0e08ca69a57 0x34be110825c9a5b 0x97a698c39f0b19))) (q (q (w 0x322c2234d33835e 0x16043134c8b8886 0xe7c4c54d358afe 0x70453e4d37928e) (w 0x16ea69cc25f0396 0x342c1dd4d2b9a56 0x14c35c4d3b97ca 0xe5c1f087669a7b)) (q (w 0x8723b3c4450886 0x8762e885cf00a6 0x319a69fcbd90b51 0x1b8a6a0c0e901da) (w 0xff44d74d4387fa 0x18226a3c4711a8b 0x319a304c5d11932 0xbca6a4c00d0022)))) (q (q (q (w 0x1f926a5c1c901da 0x25f4003800d0022 0xc20086b89a9b 0x35461f485ca9a9f) (w 0x282a6a9c6210b9d 0xf7401e4d55841e 0xf76216805c807b 0x18da6abc5fb0d5d)) (q (w 0x19946124d5988fa 0x85c2e84d5b8bf6 0x3400881969abb 0x22ba6afc57d000e) (w 0x440c84d618556 0x214c28c89649ac7 0x301e1148c069acb 0x1cba6b3c18b0092))) (q (q (w 0x168c346472f8dee 0x2b9657284469ad3 0x35ae05180510261 0x223619580a31119) (w 0x1d226b6c1cd15ad 0x72412f4d6f9686 0x33960d38ce49ae3 0x191e32380a50d59)) (q (w 0x11d465983a10ccd 0x35ce2848d6a8743 0x35d61d082411965 0x35de30482410ba1) (w 0x32d26bcc1c104bd 0x14c2214d2b9a56 0x35f61cf88669af7 0x205a6bfc29f05d5)))))) (q (q (q (q (q (w 0x1ab26c0c0e901da 0x1c3da4b219642 0x360e4b88011001a 0x64a6c2c20f0145) (w 0x29ca6c3c011000e 0x24ec008800d000e 0x24f40db88dc9b13 0x36360328a729b17)) (q (w 0x16aa6c7c0030d71 0x158c4af4ba7974e 0x202c03289429b23 0x34405f88229b27) (w 0x235c10188e89b2b 0x1e8c28b88989b2f 0x1e8c0b780149b33 0x366e0068011000e))) (q (q (w 0x36760b7816b0fcd 0x12e0a6804b00b5 0x237a02dc0031a5d 0x34be6ca881b0182) (w 0x1e0a6cac00d0029 0x25b40068011000e 0x32960088ca49b3f 0x3686403806110e5)) (q (w 0x262263ecc7d0d69 0x21da6d1c8ef036e 0x21e26d2c80b00c2 0x11a43154da780c2) (w 0x36ae06882ec9b53 0x318e12a804518c5 0x1fba6d6c21715d5 0x7244f34daf82b6)))) (q (q (q (w 0x32fe1098cbe9b63 0xd926d9c26d06cd 0xbba6dac2fb02be 0x35dc12e4db7853a) (w 0x37407381929b73 0x39e23e8c7481bb 0x2524422852f0d59 0x7bc1454c7592b2)) (q (w 0x36226ddc08b010e 0x140a6dec3090616 0x90404543118622 0x1844344dbf848e) (w 0x146c3a34dc18ffa 0x2dfe19f8b7e9b87 0x8326e2c111142d 0x27dc2c64dc7808a))) (q (q (w 0x371e6e382549b93 0x372e28f851b0e91 0x370a6e6c4030bad 0x9b44614dc38a3e) (w 0x95400d81be9b9f 0x7e00f81bc837f 0x6fa0dec117142d 0x17aa0dfc6bf0dfe)) (q (w 0x1eec2e345eb8836 0x374e1fe8b889ba3 0x255a6eac3ff0885 0x29c6504dd78cd2) (w 0x17a637a85e89bb3 0x1f826edc5cd0885 0x1ad26eec5db1ba2 0x9f436048199032))))) (q (q (q (q (w 0x59c5c84ddf8502 0x168c54a4b918a86 0x37861fc85d2952b 0x15c3604de38be2) (w 0x379e131825c9bcb 0x37a62f883fb0ba5 0xcd46f5c0a7169d 0x25546f7c29f1bdb)) (q (w 0x37c647c8dd711be 0x37ce5a782e11681 0x37d614f89cb0639 0x1cd46fbc0a71385) (w 0xcd46fdc3651bf3 0x37fe0158be49bfb 0x38061308b530006 0x380e34f85c10a05))) (q (q (w 0x1b9a0e2c1c504bd 0x326c58b46e78da2 0x381e2138c289c0b 0x331a704c0cd0d6d) (w 0x117430c45b18b62 0x1ab432a89569c17 0x35ba32acdf112b2 0x1b9c3c74e0d88aa)) (q (w 0x383e5e78a508dcf 0x1402708c0390119 0x29c3ec4e138a2e 0x194a70bc2631c2b) (w 0x1bfc35f4e19893a 0x33402286b68dff 0x386e5798b51018e 0x254c3fe845d1661)))) (q (q (q (w 0x904360828104fe 0x31d432f86af0bb2 0xda417c86bf1c36 0x1ad4367873b12ae) (w 0x252c48780a717d2 0x255414f89591126 0xcb4131813711be 0x385c434832f0662)) (q (w 0x255414f8b4e9663 0x387646f80a71c37 0x255414f84a316a1 0x29c59888f911be) (w 0x128e6eb8df111f2 0x37aa598c0a70fb9 0xccc70e4e1f853e 0x23e46eb84a3108a))) (q (q (w 0x23e414f88868947 0x103438b4e1d91be 0x3340238e218932 0x14042ad855d018e) (w 0x1dec50d8af31a36 0xef418e872b0d9e 0x29c2978bc31292 0x224c4a6894b121e)) (q (w 0x388e28788691222 0x31c06680430d6d 0x4ec11786bf02a6 0xc7439586e50d9e) (w 0xd9c1b282f905ee 0x237c449894b121e 0x388c4228a930a1e 0x10e053886911be))))))) (q (q (q (q (q (q (w 0x31c06680451c41 0x346c280855b0aba 0x28a450d81530646 0x1cd439c86e91396) (w 0xc8c5168d1a8277 0x33435b8045008e 0x1392117c153018e 0x1e14280855b08f2)) (q (w 0x8bc37586e90fb6 0x6643a2866912aa 0x243c4ab82f90d7e 0x3e446f88931296) (w 0x11b47084745877a 0x9d43fe895302fe 0x243c11786bf04e6 0x8be13188931296))) (q (q (w 0x82c13983e908bd 0x1c140cc8b430ebe 0x10343a387490df2 0x156c2ae80490932) (w 0x1e141918d1b0a02 0x1bac3748a2f0fb6 0x4ec3a28369045e 0x14bc5e18949077a)) (q (w 0xcc4199832f108a 0x25344a5890f0086 0x92c46f89111126 0x10e053850f10d2) (w 0x156c19884991855 0xda4206850105ce 0x28843c28db511aa 0x1ba409d8a230fb6)))) (q (q (q (w 0x2bcc41c86eb0dda 0x14bc5e18949077a 0x224c4a6894b121e 0x12617d850f1222) (w 0x211419988a302b1 0x10c4118d2f0092 0x23e470e84a3014e 0x21a46f8895911be)) (q (w 0x1ad2021c86902ce 0xbec6fd4049814e 0x38746f588f88277 0x8be0ba882282b3) (w 0xb9e08789fd1b89 0x128e12e81f909a9 0x10c173c17905cd 0x1d7e6fc83688e8b))) (q (q (w 0x228e17d883984c6 0x34cc63f4a939046 0xbec05386b50e3a 0x2a4c32a89551857) (w 0xcb446f87451046 0x8ba32ac8f902b2 0x12c4356422f85ce 0x10c11786548e8b)) (q (w 0x29c6eb8e1a845f 0x8bc422833311be 0x164c57d422f91f2 0x189449a84450796) (w 0x29c50f844908a2 0xa7c2514593929a 0x5d441c44a3955a 0x381232ac2e71046))))) (q (q (q (q (w 0x2a4e4118175014e 0xb9c4118c2b1559 0x208c17d86551526 0x10c46f88f905ce) (w 0x1b8a32ac22f0a1e 0x31142f7826100a6 0x23e46f889590b26 0x320a2c9c22f0a1e)) (q (w 0x164c1308aad03f2 0x24d42228443188a 0xa0c14087fd08a2 0x29c50f844911be) (w 0x1cd44e5822f0a1e 0x2114199817106ce 0x164e13188f90caa 0x27c284828f0265))) (q (q (w 0x2ab2549c44302aa 0x2a4c0be8c9b1bea 0x117422787fd126a 0xd9c39a859312a6) (w 0x287c0b88bbf0892 0x143c02188df014e 0x19544228333045e 0x237a021c26311f2)) (q (w 0x10c47c83330946 0x195442280a712ae 0x8be28b89c48087 0x128e0b38df31721) (w 0x128a2c9c26d1771 0x256419a88df014e 0x3712251c8f910d2 0x1ff468f8655821e)))) (q (q (q (w 0x5d40bb88451046 0x6406b4a9382e2 0xa5414e88cd0dbe 0x35e0db82e905da) (w 0x16cc2228d1f0775 0xbec6d484691046 0x321c1b282630ffa 0x1ad439d83351772)) (q (w 0xa541368952852b 0x328214aca931772 0x19a44aa829f049e 0xa745a74a939772) (w 0x7ec03886bf0d6e 0x95417c82f70402 0x224c4a5890f0582 0x1ad438681b7066a))) (q (q (w 0xb041b080d68583 0x53c449894b02ea 0x24d454986b50e3a 0x16aa06bc94f052a) (w 0xa562c5858f0786 0x256406b85851551 0x237c47c80a712ae 0x35e25180431186)) (q (w 0x18a453f842b0729 0x128e03386b68583 0x1352549c0c71c11 0x197419044d58406) (w 0x18e470c863c977f 0x1bec3e385651857 0x2c7a2b2c6bf0d8e 0x194c63a84a1094a)))))) (q (q (q (q (q (w 0x1b0c04b863b0c9a 0x9543e382010032 0xd741ad81990d8e 0xa7c63f82ef05f2) (w 0x1c3438e866912aa 0x6dc3ee86b50f7a 0x1a3c449894b121e 0xcbc198832d014e)) (q (w 0x5644ab8aa90666 0x10c46188df11f2 0x19c361404381ae 0x7ec12a40d780da) (w 0x1ad632b86ac82b3 0x21a247cc5ef0c51 0x12bc1604aa99a5e 0x31d603287fc8583))) (q (q (w 0x18a2641c04f0bad 0x16d43604ca18506 0x1be43b784e49b6b 0x8d412085d289cb) (w 0x18ac2fe8bfc8edf 0x11ac3bb45fd8c52 0x1b022fec5fd0eef 0x1943fe8287050a)) (q (w 0x371655e804297fb 0x37c616982cf0d55 0x16ba6f9c5630c79 0x2f242f645af88da) (w 0x37d620885ec9793 0x172a5e2c5af1789 0x38162b187dd0f52 0x382636387a70529)))) (q (q (q (w 0x3452708c0d713a9 0x14544b34d158606 0x11444a24e19933e 0x9ec51c4e1b8aba) (w 0xdb41b884cc9c3b 0x94412f81da9c43 0xda2711c263035e 0xd1a712c2f904e6)) (q (w 0x145434e472f8e5e 0x38a626c81089c4f 0x2b62715c3451085 0x8f467d4e2d873e) (w 0x386c4064e2f848a 0x2154291899e9c37 0x23aa719ce1b1c63 0x202271ac8e70b5a))) (q (q (w 0x1b3636687fb089e 0x250a71bc45d132d 0x1cc4a24e3980e6 0x270c39a83129c77) (w 0x38fe22889369c7b 0x11a42da82870c55 0x231e463885e9c83 0x204a721c70911dd)) (q (w 0x391625e8d2f018a 0x1f626bcc27f1af1 0x346c347d984da 0x1844054d87835a) (w 0x37862fa8de09c8f 0x39263bd84c10a01 0x2f0c1ca85f90d5d 0xa1414388ae9c97))))) (q (q (q (q (w 0x27c47248b409c9b 0xe7c4e94e49962e 0x25e46524e4f836e 0x394622789c8994b) (w 0x2032729c34f1aad 0x395e1b38e5584d6 0x174a5aec26d16b9 0x12e405a4e598806)) (q (w 0x29c443d40b5813a 0x21441a2899894e3 0x150450e89ec9cb7 0x397635b87ac943b) (w 0x397e290851d0e91 0x140a730c33d0d8d 0x1843ff4e63886a 0x1c7e38f83009ccb))) (q (q (w 0x20626abc3551aad 0x399e19a8bb9049e 0x39a64a480d111c1 0x39ae26e84591391) (w 0x27143ed840d0a05 0x6f23eec5130fba 0x112404341bd8236 0xc00281309cdb)) (q (w 0xd944f68e5a8263 0x39c65bf8dca9cdf 0x365600380111b29 0x432739c7d511e1) (w 0x2b40814e758076 0xc161828c149cef 0x1fa206cc6e101b1 0x2b408346e18666)))) (q (q (q (w 0x39e615c86ee982b 0x1fa273dc2c30d35 0x34c273ec17102ee 0x11f458e4d31836e) (w 0x3a061cf858e9cff 0x141a741c0450d85 0x203a742c34d0692 0x1b1a743c94700ca)) (q (w 0xd4c6544e8985ee 0x5c44f54e8b86aa 0x3a360b8884293d7 0x3a3e14f847d0c79) (w 0x1c5a748c2410109 0x80c1914e9388ee 0x3a5e28b8b2c9d2b 0x361a74cc3ef0a09))) (q (q (w 0x3a760f88e9b846a 0x264274fc1b71a45 0x1fa2750c9090406 0x1faa751c15d02ca) (w 0x54a628cea318a2 0x18c43d4ea382ba 0x59c0ba88129d4b 0x3aa60608b409d4f)) (q (w 0x1ff2755c39f1309 0x3652756c82302e6 0x5cc3f44d959006 0x21426cecd9d1022) (w 0x267a757c9990a46 0x2562758ce1b0a2a 0x265a759c83309be 0x271c2ae8945089e)))))))))) (q (q (q (q (q (w 0x20b40b58850938f 0x3ade039893c9d6b 0x259a10ec5ef0439 0xe3c27c4eb19d62) (w 0x1164270874889f3 0x19ec55e4eb988aa 0x6b40038d62957b 0xb3415a4d63801a)) (q (w 0x331666288fa9d77 0x2f8a0e8c02b03a1 0x11744ff4ebd87fa 0x2514031880c9d7f) (w 0x3b0e2ed87d29d83 0x1242762c1930bad 0x2e861c783fb1742 0x3b1e62485231a49))) (q (q (w 0x3b2641684df12a5 0x3b2e40884df1089 0x180c30084271b7d 0x180e02886b8884f) (w 0x36fe40680651289 0xf267ac41f19e9 0x91c1ee403d83ea 0x2d616c80b4848f)) (q (w 0x39121eec0e11b01 0xd447454d8185ba 0x33961678ce49c8b 0x384a21dc5470875) (w 0x150c7514e138a7a 0x15262a48e989d17 0x34fa53ecd3514f9 0x69c6ad4d3f8aee)))) (q (q (q (w 0x301e0c58c069ab7 0x17a25d4c5791751 0x15e42f545e98af2 0x2f262bc8bc88bd7) (w 0x1cfa2a1c5431445 0x6a42fe473f831a 0x14f629e87688bfb 0x38ca2a5c54b1c9d)) (q (w 0x151c731453f8a7e 0x1da66148b3e8a8f 0x17f2160cd350581 0x2f5c5d045fd850a) (w 0x1ffc28b87e89447 0x2e862b18782967f 0x29443568b4b1a2d 0x6bc1794e338356))) (q (q (w 0x398e11a821e9c9f 0x21c26becd7d10e1 0xe7c4af4e9980c2 0x243a751c4cb07ae) (w 0x9143044e219c42 0x34ae6958a7c848b 0x255c4188b1110f1 0x3b363a783a69623)) (q (w 0x259a378c6f11621 0x59429c4b118a2e 0x3b460c986089d9f 0x36e2769c26d04a9) (w 0x5d440e4db9842e 0x110c1208a849dab 0x864200825d0ba6 0x3b5e33d8dc4950b))))) (q (q (q (w 0x1ae276cc81f18cd 0x44c3d14edb87fa 0x3844084edd8242 0x145c2a04edf8222) (w 0x373610c8dcc9dc3 0x3b8e0b881671069 0x21c2772c16710cd 0xf6c0814ee782ce)) (q (w 0x59c3b843db820e 0x3bae77181171dd3 0x1ada373c2630dcd 0xcb45f64eed812a) (w 0x66400c8e829ddf 0x126415c8d6e9d07 0x2c5c3ee8b4f08b2 0x27ac1178e1306ca))) (w 0x270c39a83330a2e 0x4e1c9f10ef6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(30,128103306305670),(33,117660227911766),(36,432),(37,544755279439118145865691332752),(45,8633913992795529773191),(59,193138595101796551330933850118),(73,58654213787730314096133783631901753373),(77,534854176828936409132123234440),(81,103366643761299),(82,16242155731),(83,95),(84,25942769225122153660684405521167855167062856171549),(89,544757697290793403921059741836),(90,16442949781),(107,14942159963120948469778),(108,118477903405421912725274630),(110,7932973744041330139274),(115,111829918476942290041921591),(122,963870386017198219),(125,819742553893027894),(127,1035927981598785687),(128,8486484158686758821927),(151,107214867251356),(152,119857371906183),(156,106664104706182),(157,32989040082969),(172,11142099159290017587238),(195,80273610948643),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(217,2089335797133173826439968242941962),(220,9335151499467107565724),(222,963873135131672662),(223,411078048925814595148352666896638757109794),(226,127005405601961),(231,1035927981531660455),(232,1035937327380496551),(233,1035927981128999046),(237,11677712430),(244,109962371203209),(260,10994520702001000833034),(261,10994736874783114616842),(262,10994736881380184383498),(264,1085496717980590253),(270,76473450479738993033724076),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(279,423388398120861725),(289,7674696811761380884625),(290,76171182140359338062487722),(291,130302598029450),(316,2271877479334687806636249575604240),(326,131953275027600),(327,13960339595),(330,108816532138533191453835302),(338,1378133375638200343),(339,11289920813158069854226),(340,2312442300355490579888528234397714),(344,73449918319475173581283462),(345,1089971177462849682),(346,1089973376486105234),(352,8892326058356624605360),(356,1139544860908757171),(363,9335169527061367455956),(371,963857741969039446),(376,172631714652210),(386,65288746528717261354746001),(392,28413151371721600211050538),(393,1441182670238515217),(400,8892357580805304344770),(411,11585118260682304167978),(448,14794739153262386675778),(450,131949046661206),(460,31737512876698645807292456),(464,626472622208523650349258932396),(467,12027664488512367419398),(468,6937391252185562137352696987500616),(475,1035945575865450695),(476,1035941177416278150),(477,1035945575462789254),(485,132506990485703),(491,12618090910408166268950),(493,455612715245090992391564951686),(494,824246153117777944),(501,2028466291749516073564784185065478),(504,12175256455500821782538),(505,262466865186225991416331452422),(506,31243321878943707634555287773012210295862385197087),(514,981897982156300426),(515,8634067138824709456076),(516,1053962173263995018),(524,14020088505352482938909),(531,9298240007368015610001),(541,12322906976431257542726),(567,8892393606303452627088),(570,9335151511563211866284),(578,916177787583101432530488442964),(579,12470512451469814947858),(580,12470512453668838203410),(583,11437373169657520111641),(584,8929215044004330766538),(585,1089990970819895442),(586,1089990970954113170),(593,117570471139428293165596678),(596,824246153117778006),(603,9335174030106943537182),(618,3948026603128125538351),(626,247614909629780805311978291224),(628,8412692696941886718105),(629,9187505488733838868674),(632,1139547609687883957),(636,1117012018358452376),(643,810742502202261534),(660,8412710713539151020189),(662,12618090910408166268998),(667,138553297944732),(668,12987016786332369551377),(669,1135037413930401964),(670,34760011924706101771370518),(671,871585959134056323021737222176),(672,1585329197416046624),(673,414375148330934294),(674,481935743771099215),(675,1558296054712639567),(676,12765628834200420605963),(677,34760565381070958293868591),(678,12618090908207934595091),(679,8707921672962785788108),(690,503638508409663170661393010583121042931746),(691,194621209362531),(692,194621209395299),(693,1094504467595583658),(694,15705358563),(695,1859799),(696,16242262243),(713,4612194976866287083552),(714,1085495618804785327),(715,128106460790951),(718,133056142303399),(724,1621353597059530792),(725,1621357445551554600),(727,1085497268072161425),(728,9335137998015349260457),(731,1117024664621465800),(732,1080992019110232232),(733,1117020816129196200),(734,1117024664621220008),(746,1062978719843696715),(752,1058466323519676623),(754,2535581007851665260734022372622370),(755,9335151512112900833489),(756,277331515939561726010775109666),(757,307042076882487431396084695084),(758,13429788193594314162220),(761,1085496717980573866),(766,9187564032778806075537),(768,1135039063399416012),(769,1035945575932059782),(770,1080994218401956012),(771,15772434571),(772,9298240006267967209642),(800,1896046233139953702),(803,9335169527059689472179),(804,1117027414004408500),(808,1675403390463148084),(809,1675407238955171892),(810,963857741968883798),(818,9150688575525389566132),(819,1117027414004367540),(835,8043492043707663343646),(857,76473561164692741804105885),(858,1139544311153205436),(859,14351864145614343323654),(860,1035945575932575878),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,963869287847886934),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,1630433364417462346),(869,132506722107441),(870,131955220938833),(871,3514655),(872,3547451),(873,309517654286876930768894509116),(874,3186959),(877,3514641),(878,3440734),(879,3186967),(880,702640710801121296),(881,1053944579131490442),(882,3514653),(883,1589866879756230705),(884,3383583),(887,74955503988154381854113816),(888,9150548917751814799392),(889,14499591230488700059682),(890,14647165183078376472610),(891,14794739135668052885538),(892,14499591248083033849922),(893,3187043),(894,55012065360180836074700816),(895,10884029392041627942946),(896,3186987),(899,111834973357709642949214290),(900,136349642858551),(901,3481903),(902,3547439),(903,112443752373284640605765714),(904,282280554095039643588122443794),(905,14315123807345938333762),(907,2028448957264014187361744988487686),(908,3187027),(910,3547447),(911,14462504088657352523800),(914,172634801668155),(915,1103514963975757970),(916,503637179181652529255754080857739783372866),(918,14429700126),(919,2515266397298923014271456770277404),(921,80273610948675),(925,3547457),(926,3187015),(927,2028404386284037923462673126735878),(928,14647165200672710262850),(929,3285353),(930,1139531666568159420),(931,14942313105852063088706),(932,15052993570294320398402),(933,80273610948709),(936,3187019),(939,3383631),(940,3481935),(941,3514703),(943,3758489632),(944,1612416766616289350),(946,2892119),(947,7674777829819724521554),(948,886441239347285044675279118434),(949,3514711),(951,129206173704365),(952,711649014735487006),(953,13356005721448725102666),(954,2842911),(955,8892357580805304238225),(957,3514715),(959,2515266406971510306941989988876316),(961,1035908187906162790),(964,396360749821452310),(965,37782916783059432370339869),(966,1089951383434608754),(968,1080944184179867760),(971,129207314800838),(972,132505044328583),(973,3449191),(974,3481959),(977,702641815480746012),(980,3416427),(981,13355924648406880313355),(986,1053922586415644778),(988,3481969),(989,3481963),(990,3416435),(991,3449203),(996,2040035),(997,127008023109834),(998,1859767),(999,130307833077937),(1001,563013732344250460),(1002,68725584363552),(1003,1950088878576943126),(1004,508958438966288416),(1005,3416411),(1006,51683154042912),(1007,423369154989801494),(1008,3473502),(1009,4243215057748501389391),(1010,136349240868998),(1015,1288077325875019807),(1016,1085496717980852429),(1035,684627416971264024),(1036,51681073520682),(1039,1695939),(1052,11878727712),(1053,596757225045801650684908077250),(1069,133056746512523),(1070,4612194984016132948048),(1086,76473745654662473696542925),(1087,562999986569347103),(1089,1116980128024412250),(1091,14362230870),(1093,396364600662482975),(1094,9187325328253854843050),(1096,1414193508939948087),(1098,1139547609688088764),(1100,981864992377716826),(1102,409872651369660447),(1103,100949254004974105169363023),(1105,97310470307865),(1107,5111781311226121239412233716981960),(1109,5111781311226121239412233716990152),(1111,1026919683100868776),(1113,1441184320109936669),(1115,1135006073687965820),(1117,120960977551443),(1119,2150183023526277184971203076702218),(1120,6973711533054328791094),(1122,4612095894375950057504),(1123,927841589400092719),(1124,132505044336785),(1125,14020966716625668972576),(1126,14315123789751940145186),(1127,8744783628215627874498),(1129,562982392235900960),(1130,1441184319908610073),(1148,1139543212648169648),(1198,131953073455153),(1232,13429788191944845393964),(1233,13356379571894910541922),(1234,1504246261309063238),(1235,1504264403250921542),(1236,196819561537603),(1237,8412692695292954902722),(1238,13893189713),(1239,13893189833),(1240,2629919),(1241,563001633689305117),(1242,1288165847500832790),(1243,113813212446865),(1244,128106997817542),(1245,194067829227552),(1246,3383599),(1247,193519952723999),(1248,1657386792527921231),(1249,2292159901633610199596233245589533),(1250,51683221176352),(1251,9150666037726513168416),(1252,51682952740896),(1253,3383611),(1254,2892091),(1255,131951059410991),(1256,153825742750172195952898288667683769876514),(1257,4243233078744483151910),(1258,14905419600110645796898),(1259,15839617219),(1260,127007486197895),(1261,9335079442423026933899),(1262,14020088508102268911676),(1263,113813212455110),(1264,13355929156955920621615),(1265,8412670175645416308881),(1266,3547423),(1267,129205167055014),(1268,11142297321521979711530),(1269,51681006321693),(1270,1441214006924009504),(1271,1080983767806247005),(1272,3506270),(1273,64080595611984007657504902),(1274,1080949679992578107),(1275,13960339527),(1276,10738720915),(1277,8670739917045080899614),(1278,87971601784967),(1279,13577366650333239574576),(1280,120410416398475),(1281,819754099772031030),(1282,8043712770668483002454),(1283,1441220604195176496),(1284,2842718),(1285,132502896615594),(1286,176475643273258),(1287,1139543212648366288),(1288,7490080713748104462364),(1289,1139543212648317130),(1290,118208238706841),(1291,963850593868234838),(1292,55314591967526261657600136),(1293,3514721),(1294,4169378535258544529440),(1295,3468402261007538716701),(1296,3449143),(1297,76171255918323485374070989),(1298,4612172457768705720352),(1299,86320656105530),(1300,3383643),(1301,2892123),(1302,2842939),(1303,3416379),(1304,37782916783065480691146781),(1305,1134987379708313724),(1306,837749804301860922),(1307,837756952402509882),(1308,102816149790893),(1309,7181459542),(1310,14765744323),(1311,3383607),(1312,2029358041783033077782),(1313,199018786103370),(1314,1292563883072208918),(1315,16980418780),(1316,3449175),(1317,2810143),(1318,963870386419851398),(1319,819735405792378934),(1320,9335079443522806939842),(1321,3416445),(1322,16980418748),(1323,102815008604250),(1324,1026942225639629000),(1325,1585317652208418848),(1326,9187528005075795230806),(1327,76472970792329436844384458),(1328,127005875364010),(1329,8486484121853924925523),(1330,8929260079443331440723),(1331,138548934582331),(1332,1035930179346415677),(1333,1089973374874959933),(1334,1139544862318362829),(1335,1135035759427665981),(1336,1135026963468754974),(1337,927821796849270862),(1338,1892438),(1339,8633787858466026315806),(1340,8929278060856559296542),(1341,13355929156954310008879),(1342,9150670557827942449320),(1343,132505715417264),(1344,2170465435547780508135207559380998),(1345,1441220604195176480),(1346,9298240006266692165771),(1347,131955691233424),(1348,13651108582383788974135),(1349,127007553347719),(1350,1414189110893436975),(1351,11585118287070851620893),(1352,11745411121),(1353,117570471175457090184601610),(1354,132502963200105),(1355,139104060407989),(1356,2028404384168011861222355525255174),(1357,118211460325511),(1358,15906234541),(1359,76472970792326687528386754),(1360,833263249520951440),(1361,3247018814125625311254),(1362,15503900758),(1363,835670),(1364,7896026205551489368087),(1365,136905438937174),(1366,16711041110),(1367,933974),(1368,7651115062),(1369,828762947891413043),(1370,873778601320824878),(1371,114363102060679),(1372,1080994218401956011),(1373,1117021362932006955),(1374,1499222),(1375,139102986403949),(1376,139102985756733),(1377,936862535503896711),(1378,1085485721589465289),(1379,120410416455878),(1380,11812593803),(1381,1080963428250878096),(1382,14430093390),(1383,13825130574),(1384,129205167054897),(1385,1085489020191482032),(1386,1058466323385409671),(1387,16242229475),(1388,13208332681418425950255),(1389,103915594293418),(1390,16710811702),(1391,1139543212648317098),(1392,12685009069),(1393,139102986297517),(1394,932356185352691847),(1395,9335115470669551730844),(1396,129205167063215),(1397,11745444009),(1398,139104597278781),(1399,139102985822269),(1400,1139544862318485724),(1401,1288079523354763286),(1402,2028466290842674116885172300431366),(1403,11745411211),(1404,128655344132262),(1405,74962293209726508034818248),(1406,1026942225639661762),(1407,129204361674891),(1408,1914089222441615402),(1409,1855545176132026416),(1410,139104060407869),(1411,139104060383445),(1412,8486186851289478258712),(1413,3468402265405652336672),(1414,1058466322915647686),(1415,819734300642893855),(1416,136354072338461),(1417,1288077324331507737),(1418,128654538801323),(1419,51683221241888),(1420,51683221266514),(1421,927841588460568607),(1422,68725584314442),(1423,414381199403401248),(1424,139104597278893),(1425,1441220603993653277),(1426,109412682498185),(1427,1121528813870252208),(1428,139104060145757),(1429,132505111232617),(1430,1558304301117038671),(1431,134702725243050),(1432,416),(1433,190223900958794),(1434,995415378108162204),(1435,120410483581133),(1436,1139539913509396685),(1437,1139539913509298381),(1438,87421443293329),(1439,981870490338172944),(1440,51679194243094),(1441,15089945614031377539106),(1442,132502896590993),(1443,9298244509318241714380),(1444,563001636373659677),(1445,9335169527061703000269),(1446,13208332681419164295238),(1447,51681073520690),(1448,51681006338090),(1449,1035927981598785670),(1450,113813010128967),(1451,6174736409),(1452,1414199006430904349),(1453,1612398074985767010),(1454,1657386792527716399),(1455,9335151511563212128460),(1456,32039412254177977467813894),(1457,109413152407687),(1458,13892198475),(1459,1630361895557636173),(1460,132506923425997),(1461,891425031278863905493223014470),(1462,72846451628433328431497410),(1463,11437373169657520209951),(1464,1139544312226996437),(1465,100616052662425),(1466,132506990280809),(1467,1012661248707141040212998701062),(1468,12322934004626561294410),(1469,1121528814205984976),(1470,11806425144171730042905),(1471,15089999657227509891106),(1472,109412145684615),(1473,118208238706823),(1474,51680737886233),(1475,124807925784691),(1476,120960977551507),(1477,119859250954375),(1478,4612194984015461744688),(1479,35365286459720864111280180),(1480,4026990623),(1481,8486466158589753491590),(1482,8486466158589753491595),(1483,4746653365566915466453483746058440),(1484,579425459663930110651060027592),(1485,7708172398800109287982643586490397),(1486,114852565067372739238002739),(1487,1139544860908806301),(1488,69518621698681124309262435),(1489,9298240006267967471818),(1490,10738720791),(1491,277330306792417224490123542568),(1492,277331515939597768003812868140),(1493,8634058125577939419274),(1494,100616052662407),(1495,132502896558225),(1496,5132066196407620016681475903127746),(1497,626472924218563573681246240962),(1498,1441220604195110944),(1499,76171182131347190535807180),(1500,563001634427633696),(1501,1139543212648267957),(1502,1062978719844114637),(1503,626472924550663518751311913154),(1504,1026942225639678146),(1505,9335079443521531822237),(1506,5132046388157954950503711359869073),(1507,1139540462862213293),(1508,307042983687456028022492430370),(1509,175925887434777),(1510,14020088509751939129436),(1511,132506990485680),(1512,1585335794150318160),(1513,12322848430735546228806),(1514,67963555842068352477073370509482319890),(1515,1085496717980950733),(1516,13318999609771288756258),(1517,132506990739537),(1518,76473450479740094625972418),(1519,103367400792108542938767439),(1520,599233709292125307270466224332),(1521,8670987639222433071242),(1522,1053962173465280650),(1523,175934275977248),(1524,3506207),(1525,10604380193),(1526,175934276075552),(1527,28413151371729298268962848),(1528,842273196547817526),(1529,175933739204640),(1530,1247046469598402444111371639101618338767916586560023041253658323443784),(1531,3724368744495445259213762556098501381221564482),(1532,8670987648019868237962),(1533,12214255649),(1534,72845676648990200941895727),(1535,9187505488733100589209),(1536,1139547609687875765),(1537,8929070911221921120426),(1538,8929215044004330766411),(1539,247606446115881703097323814922),(1540,522480785271013458),(1541,63140865383266934065693321275441217602),(1542,15503638582),(1543,10671538209),(1544,12214517814),(1545,13208386729564038815814),(1546,65288783476248604570755222),(1547,75263602025646816876478609),(1548,100061531258905),(1549,7305734908138730094727),(1550,8892393620597372199057),(1551,752181411381821518),(1552,130306826453197),(1553,6494033124652764766344),(1554,1139544862318100653),(1555,623994928667413969166757707983),(1556,129207314809039),(1557,112443752373284640605503538),(1558,1103511116020621519),(1559,8929215044004330725581),(1560,1121523865061097589),(1561,569517707961641409315949715604),(1562,129206509478033),(1563,9298244509318241714379),(1564,130306088231117),(1565,136354006221005),(1566,13893157003),(1567,10551947485560401297439),(1568,132505044304017),(1569,1666430276136091730),(1570,109413622153383),(1571,139102986313901),(1572,1135020365459718225),(1573,1085497266528559277),(1574,1139544862318485692),(1575,11745443879),(1576,86871888756769),(1577,1085481323207401670),(1578,1630433364417462314),(1579,1103514961828012178),(1580,12212194965348715659298),(1581,9335169526511208620205),(1582,270248416456818720),(1583,8634112156677162000518),(1584,14020088509751536091181),(1585,3367548648892260790728930442054176270729756678),(1586,8633913996643820191879),(1587,873794544776331398),(1588,8043748777478558138458),(1589,119856968712225),(1590,1441184319573041169),(1591,136349643120727),(1592,1058470171944542378),(1593,1666447868322136114),(1594,963849490866495535),(1595,11031603344631304355874),(1596,1612416766616289318),(1597,1878064824006098994),(1598,423364756406353958),(1599,11437499272096421175334),(1600,29922832695026112912244742),(1601,129207784521867),(1602,986394982230515846),(1603,11806479189566281744401),(1604,1892406),(1605,8892366589103936454790),(1606,1053963823470960778),(1607,1049465171377447046),(1608,1035947225669755014),(1609,127006949105834),(1610,13651113095330943262770),(1611,1121528814205796553),(1612,129207784546474),(1613,136353804386393),(1614,13577312602188029493265),(1615,12987070829527897997341),(1616,1085497266528444561),(1617,163425616307353245215308726278),(1618,1089970077414260850),(1619,8412526042313250930856),(1620,837768498281513018),(1621,7158129430350789689478),(1622,8707800051580771631158),(1623,103916399624367),(1624,71333560152741101678542877),(1625,9335169527061367193780),(1626,9298244509318241452204),(1627,101716638163113),(1628,102816753819818),(1629,76473487157030168680571050),(1630,837765749569536138),(1631,1139539913509134509),(1632,1139539913509036205),(1633,138553096110173),(1634,981886983817895994),(1635,1139543212648366256),(1636,128655344107691),(1637,819734302320672815),(1638,1139547611231781052),(1639,8486321992267675230262),(1640,53199082463666751790989448),(1641,1139513522210095274),(1642,96768768680071),(1643,127005338452103),(1644,56523923687580201645129758),(1645,71032730812578761746538634),(1646,91819959640199),(1647,1058470170803527855),(1648,1058448728514551943),(1649,8633787863964255625246),(1650,1139542662825058485),(1651,127005405601927),(1652,788223404620783751),(1653,96768768532615),(1654,9298212923638247186507),(1655,76473265980763713637466300),(1656,1085497268139139241),(1657,7302553856236453113800483941245000),(1658,15705284811),(1659,963883580156223566),(1660,65289410570967669760229521),(1661,1121528814205984944),(1662,1139547610761617589),(1663,59822521190289023908253565546727628872),(1664,1053925882802675799),(1665,1089954680358510679),(1666,96768768655403),(1667,12282216478),(1668,15637799081),(1669,1053962173465305226),(1670,9298280541963685331113),(1671,124528694319546960622256176),(1672,1080977172481056822),(1673,918845935957803149),(1674,65288746582760457151651976),(1675,76473598022154291630325941),(1676,716156463526002742),(1677,1558296054712582175),(1678,1121528814205788361),(1679,87421443252359),(1680,12214648886),(1681,13208386729564038815782),(1682,927827294809628700),(1683,130305752514731),(1684,1049465170437791912),(1685,623996742093032377854448730280),(1686,8412539555311223431340),(1687,963870386016215063),(1688,108202698242195238399959087),(1689,11812593703),(1690,16175112368),(1691,9298194954321929101383),(1692,74962293209725405503029423),(1693,70730646931632093517660294),(1694,8486466158037581258886),(1695,31738066224962816010682402),(1696,7158160955549053804682),(1697,66196326490280453752537226),(1698,129207314800841),(1699,72544220132995625224077456),(1700,68915929865478614002499718),(1701,6789226075725204021383),(1702,136351522848936),(1703,1058472370632253579),(1704,13355924648408021327914),(1705,8892389113699277291697),(1706,132503701938349),(1707,1139543211641249949),(1708,13651113095330339184727),(1709,9335169527061702738093),(1710,1062978719843836079),(1711,124806650757288),(1712,8412557571359201657000),(1713,1026919682631073959),(1714,8929206002164486258781),(1715,247610677466957843638193053736),(1716,1121530462130864233),(1717,65893947393870761792094364),(1718,1089995916138832007),(1720,100617126535303),(1721,66800641758581733673123996),(1722,626472622208523650349258932401),(1723,9298240006267967250602),(1724,100617059377297),(1725,114363102224523),(1726,8486430102296889712670),(1727,11437499272096421175318),(1728,711652309847171095),(1729,1053941280395296874),(1730,846779546028318867),(1731,1026919682631098536),(1732,927840490828922958),(1733,8486430115490425069607),(1734,7600716159789226647569),(1735,1035945575932575883),(1736,8486484121854260568154),(1737,1089984369185931311),(1738,810742502202146832),(1739,8633913996085943459883),(1740,8043483057952845250653),(1741,68915413320611903751454753),(1742,85772108693537),(1743,1035926881885814886),(1744,1053929183887835183),(1745,1117019163639275559),(1746,1089957980906864687),(1747,136350045429777),(1748,1085495067438088337),(1749,11437373169657520111647),(1750,129205167055017),(1751,1288077325875011613),(1752,1058448729051619463),(1753,1441214007192444960),(1754,75264524651110567131840598),(1755,11437247068317056942099),(1756,9298240006267967332527),(1757,72543223806133317556904076),(1758,9187406391946964574286),(1759,136353267449903),(1760,963857191340261423),(1761,14942425704639981224002),(1762,14362820694),(1763,747805852612901954708832616486),(1764,13208805619304965660710),(1765,15053106169082238533698),(1766,1058470171944280203),(1767,963865985352908849),(1768,1914089222441812010),(1769,1058466873409659027),(1770,120410483581067),(1771,16309207126),(1772,68723436568618),(1773,1067482318263410859),(1774,4612194984015730294826),(1775,8892294512816187367510),(1776,1139539912234213546),(1777,1085496716705767594),(1778,64684172933940255078326358),(1779,11745443889),(1780,1085496717511073962),(1781,4027015218),(1782,8389091378),(1783,68727194738743),(1784,139104060121269),(1785,13651108587333000773682),(1786,13429788193594314154028),(1787,413),(1788,321),(1789,4026990624),(1790,68723436617760),(1791,8634058125025498710151),(1792,70730646931628243549544618),(1793,7708172341677700133828069851365419),(1794,4243233078744483184682),(1795,1067482319001608397),(1796,59485224696296469153607600217912557602),(1797,1657386792527462417),(1798,2292159898610926742703633380810786),(1799,626470506366924345523415040176),(1800,247607957051781782249547227154),(1802,4026925088),(1803,11878760480),(1804,138555109883997),(1805,106394622638968621696253984),(1806,102816082665617),(1807,63225945612343),(1808,1540348726613663766),(1809,6308634663),(1810,1441182120080048145),(1811,1711436585662898236),(1812,6789090952341407989849),(1813,927827293534535741),(1814,108202661326189092844003375),(1815,1121528813870096557),(1816,138555109376093),(1817,5132063721132262569601880192155829),(1818,9187527987483609186358),(1819,136355548635153),(1820,1089984367172116511),(1821,136353266655263),(1822,423369154452783121),(1823,981897974504890385),(1824,1121528812259319953),(1825,136351656902713),(1826,1139514620849135674),(1827,1089950282311655455),(1828,3468402267056731586591),(1829,626470506071704371203474423965),(1830,8892357563211104788625),(1831,828762948696719399),(1832,508958440845598752),(1833,1139543211641364653),(1834,136349105922095),(1835,11807033179050565034016),(1836,1062978719373934731),(1837,1135039057962598461),(1838,13466420430076284846086),(1839,15052993575241854238749),(1840,123616354679154344234074141),(1841,1053939631262097546),(1842,981863889644150815),(1843,563001634427625504),(1844,8043744286519219970071),(1845,508958440778440736),(1846,720655664368648273),(1847,96723363809133159824875552),(1848,309515236398254127625273671714),(1849,9297978718315480530976),(1850,4381495706021261492624337325392006),(1851,55617266144289887205113992),(1852,74955503988153832098299928),(1853,14020088505350335438901),(1854,10470162465),(1855,563013181447528522),(1856,13208332681419566997542),(1857,2028404384168011874736454016098322),(1858,6973711525362110013470),(1859,1135020365459718191),(1860,123616354661145993307029538),(1861,157232243384342),(1862,113260167282721),(1863,111829881506892948957519927),(1864,8744535901644524716168),(1865,156546505898354161178027518096747805097990),(1866,1414189110826254383),(1867,1558304301049831453),(1868,1035914782559297553),(1869,1026919682966642856),(1870,1049464069583937707),(1871,108203104088588605979025455),(1872,1117021362930966571),(1873,6937153602757642903437406078885910),(1874,1134993975838105617),(1875,10604445729),(1876,423386195876372505),(1877,8855473044873370263623),(1878,963853892805378081),(1879,1135039057962598493),(1880,871585959134110393705056419872),(1881,1135024764043100249),(1882,1080949682677350433),(1883,1035941170838364191),(1884,123314603015261730619539481),(1885,1103514962096447634),(1886,71032730817082911062605962),(1887,13577366650333239312401),(1888,136353267449887),(1889,4612208498113751269468),(1890,71032730740514567887077510),(1891,9298086840444423741521),(1892,1080981568514555993),(1893,963856092365529116),(1894,15052930516600733884422),(1895,12987016786332369543185),(1896,5111761502371808633840335143911558),(1897,1360149213027319846),(1898,102264782405665),(1899,12483747926),(1900,932341339932147846),(1901,8671005662968670707846),(1902,842260550754811932),(1903,6752224486340904058904),(1904,12987016784682498129949),(1905,10604478497),(1906,113260301500449),(1907,126454441230369),(1908,711649014735487009),(1909,842260000998998049),(1910,117570471157442691138142214),(1911,175934545535008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd926b7c5a70ddd 0x39244ab4e139cf6 0x259c28b867b1cf7 0x4b4778c87910aa) (w 0x1c5a779c1250236 0x392406780c90a22 0x21540888879136a 0x22c44b389c30fba)) (q (w 0x1b3c020897b125a 0x1c5e4848e6b13e2 0x39e613882751cf1 0xccc4f58b4f1722) (w 0x47443c88551626 0x27c43678717024e 0x3bcc33d890912ae 0x3bc238bc2dd132e))) (q (q (w 0x1f9409081170256 0xcbc1534ef18e2e 0x141440c8b5108fa 0x1c543628047008a) (w 0x33c28887470e92 0x43c43c89b51cf6 0x39ac367877b10aa 0x255c4f889c30fba)) (q (w 0x2444bd892d1162 0xb7433d89671212 0x3bc438b87e5132e 0x2d3c07c8e78854f) (w 0x21e437889eb1722 0x19ec48488550666 0x3bc415381230232 0x265c16e87170fca)))) (q (q (q (w 0x48409287e4854f 0x43c08887e48de3 0x59c42a88790e2f 0x14b2153c2a702e2) (w 0xe7c4a14b4f93ee 0x6340c7863c9cd7 0x39ee2ec85c89cf3 0x261a6f9c47d1be5)) (q (w 0x39ae1eb84cb1cd6 0x87456f82371ab5 0xa040e0825a9de3 0x2b7c11b821c8383) (w 0x383e3538e0e9de7 0x250a164c2cd0591 0xc8422242cd888a 0xf341e881089deb))) (q (q (w 0x3bde17a8b9087a3 0x1ffa762ca3d1d89 0x5d43f34e3f9c7e 0x2cb44334ef982ee) (w 0x5c476e4efb90e6 0x46c7754efd824a 0x5c43d14eeb9dc6 0x3c062b18d509dff)) (q (w 0x21ba4fbc46913ed 0xbd47274f0382ce 0x3a4e2408e929c9f 0x31b2782c4691ba9) (w 0x7b41484a0d941a 0x3c261da87969e0f 0x10fa785c72716bd 0x124221fc37506ee))))) (q (q (q (q (w 0x30da786c38f0842 0x22aa453c8a70afe 0x110a455cb470afe 0x85c1444f0f914e) (w 0x15fc2c086249e23 0x2aa66c08aa89e27 0x175a6c0c34513b9 0x363400a4f159ad6)) (q (w 0x3c5e0718b3c9b1b 0x1022768c19d1da1 0x102278cc4430006 0x65c7684f1b851e) (w 0x23411f805c9da3 0x2a3c46b4f1d810e 0x3c42547c8e9107a 0x174431281f1046a))) (q (q (w 0x6846224f118c52 0x256278fc6e30442 0x21144a889531b02 0x3c8e6c088ea9e43) (w 0x3c9609081250f21 0x2d4a793c1250f19 0x10242234f29842a 0x3cb6093878c9e57)) (q (w 0x160c2bf830d0d19 0x3b42186c1ab034a 0x17bc2a74f2f93fa 0x251c59689689e63) (w 0x15144394f339326 0x140279ac86b10ce 0x2bcc3ba8501814e 0x3ce60bb87fa9e6f)))) (q (q (q (w 0x201a79dc1770ffd 0x2543884f3d82ee 0x3cfe0b3886a8e23 0x2ee27a0c16710e5) (w 0x29c5044bb9814e 0x29c19d83109413 0x3d160ba882a9e87 0x107c3b7842515a5)) (q (w 0x338e671887495a7 0x164a4e2c0a71389 0x113c4b14593814e 0x29140a94f47926e) (w 0x17bc5e74a45814e 0x2cd61c48b349e93 0x3d2e433844f10e9 0xd8a7a6c171108d))) (q (q (w 0x390c1b44f4f84da 0x38ae71589469ea3 0x3d4e40281b70fe5 0x32ae08d81171955) (w 0x35227aac28119a9 0x45c0cb4d49800e 0x8540c94f578236 0x26140db88ea9eb3)) (q (w 0x1b7605386dc9eb7 0xda27aec1f91aa1 0x59c43c4de79bce 0x271e05389c69ebf) (w 0x2c627b0cdf70f09 0x1a1c4394b19814e 0x17bc6778afa8d0f 0x16d43124f6394aa)))))) (q (q (q (q (q (w 0x54e05381529ecb 0x157a263c0a7098d 0x29c2ad455f814e 0x140e05385028ab7) (w 0x157227fc0a709fd 0x29c2ac455d814e 0x132e05384ca8ab3 0x1322266c0a70999)) (q (w 0x29c28244c9814e 0x26ce05389b28a0b 0x2c5a369c0a70da5 0x29c5854b17814e) (w 0x14e605385389617 0x27c23efc0a70fbd 0x29c3f049f1814e 0x2f560538bd48fc3))) (q (q (w 0x2d025a8c0a716a1 0x29c5cd4b41814e 0x28c60538a309737 0x1e2a5e9c0a717a5) (w 0x29c5fb478b814e 0x24e053809297ef 0xea20edc0a703b5 0x29c4e443a9814e)) (q (w 0x2176053885c9393 0x30224e9c0a713a5 0x29c5c24c09814e 0x287e0538a1e970b) (w 0xc423e9c0a70fa5 0x29c6ee4311814e 0x380e0538e029bbb 0x2e3226ac0a709a9)))) (q (q (q (w 0x29c1174b8d814e 0x38160538e04845f 0x392263ec0a718f9 0x29c7114e49814e) (w 0x1f7605387dc9c47 0x386a40cc0a71031 0x29c4f54e1b814e 0x399e0538e6693d7)) (q (w 0x1f62754c0a71d51 0x29c76147d9814e 0x3a8e0538ea29d87 0x3ac264fc0a7193d) (w 0x29c5a44eb1814e 0x38860538e209693 0x39aa71ec0a71c79 0x29c1534e6b814e))) (q (q (w 0x39460538e50854f 0x270a767c0a71d9d 0x29c5f749c3814e 0x2fbe12e81da814f) (w 0x217a7b3c76b0995 0x3d0a554cd2f1552 0x30dc2214d2f8a32 0x3da612f81da9e87)) (q (w 0x13327b5c07303b5 0xe7c2664a4b9496 0x243403988649edb 0x3c5610b8f149edf) (w 0x15727b8c20f0491 0x138c3a449bb9376 0x15c0c044e189c2 0xffc3c64f738112))))) (q (q (q (q (w 0x18627bac4431516 0x1e143db855d0836 0x144c2ae4f7788aa 0x8645304f798896) (w 0x3df65e1814c9ef7 0x5327bfc0b90d89 0xe5407e842d0856 0x11044a140fd89ee)) (q (w 0x3e0e0ec82549f03 0x372c3638b7f1c25 0x312e2fd8c4a9c27 0x26827b9cf730119) (w 0x34fa7c2c203176a 0x3e0c0df4d3f83c6 0x3e1e087878c837f 0x202c7c4c1111a3e))) (q (q (w 0x20bc0b8885302ee 0x3e2e0b3887702ea 0x3e3606f80db0f19 0x1f42040c0810299) (w 0x2c0a7c7c69f1bee 0x80c5a84b039bee 0x135c33b83b89f23 0x3e4e1a28db28773)) (q (w 0x2c361e983cd1619 0x1b1a515ca2b0a05 0x75c5bf4f95845a 0x2c627cbc36906ca) (w 0x11ac5d94f9988fa 0x11244d24f9b88da 0x3e7e23e85049f3b 0x21e27d0c2cf0d59)))) (q (q (q (w 0x158c4c84fa3896e 0x371460086c09f4b 0x1dd63ba85049f4f 0x101272ece5d0bd9) (w 0x1341234405883e 0x2eaa7d4c4430112 0x37c46c34bab9af6 0xc8432e868d03da)) (q (w 0x188e11a86230c42 0x88469ec0031a79 0x34f669e821e9be3 0x3eae18583091b0d) (w 0x300a5b6cd1d16d9 0x18746774fad9972 0x7b4315461d8d1a 0x16cc5cc4faf8b6a))) (q (q (w 0x18a4593862b0bf2 0x1f242e84b9991f2 0x3ece14f89049f63 0x3ebe2da8faf0d19) (w 0x1a327dacaa90999 0x9840ed4fb78612 0x13ac78c8c909f73 0x3972648c43f088a)) (q (w 0x23ba72ec20703fe 0x101a78cc831018a 0x76a7ddc5f90bde 0x275c49140ff81fe) (w 0x3efe2fd8c969f7b 0x3f0600780130029 0x1a32653ccb7194d 0x158c47645e78bce))))))) (q (q (q (q (q (q (w 0x32de2c68589036e 0x1ab27e1c47d0a01 0x2e2c6474fc594a2 0x2b7c6c38cfd088a) (w 0x107c5e18c4b0812 0x110c35486ab172a 0x16cc2da867f0c3e 0x19b45cc87c91e26)) (q (w 0x2e6678d8442972b 0x2e62625c47d0999 0x2e5450786250bf2 0x6dc4e94b958cd6) (w 0x1e343c187b5149e 0xe5432e8fae9733 0x3c6e7898799000e 0x3c6c6338b9903b5))) (q (q (w 0x110c1cb83ff0246 0x2cdc3378669088a 0x2e665ca866b0bde 0x2e645ca8123033d) (w 0xb5428584ba9e37 0x110c1ca8a511f8a 0x2e6432f8f1b0f32 0x2e546ea8b371e26)) (q (w 0x3c6e68e8bb29733 0x11141cb8c331f69 0x12ec23986dd1492 0x3c4c00382cf05aa) (w 0x19747d78fa70d5a 0xe545288b930bf6 0x19b459b8f1b0cde 0x3bdc3464b939e26)))) (q (q (q (w 0x2d02351c32d0d46 0x285c52780d11dd2 0x26c5548b409def 0x7bc5f581190306) (w 0x1a0c77b80111c82 0x3c4c14786a30d5a 0x17ec25b866f0cda 0xbd43af409b8c56)) (q (w 0x14bc3508ee30d1a 0x26e31582630136 0xb3c3568cf50885 0x1e6404d865f0d1a) (w 0x2e645c9838b0b66 0x2cdc78d85fb0bde 0x10fc789866b172a 0x7be22489c48137))) (q (q (w 0x1a8e04d846917d6 0x11941908bc31129 0x2e4e2c18bbe912b 0xcb42348beb1bf5) (w 0x2e4c35685e705ea 0x26c351850f103e 0x5dc13189ba8d47 0x200c69a850f065a)) (q (w 0x1a32401ca4714aa 0x27124ddc5b519e2 0x2e560d68bc31b36 0x55c6ce89fd1ce9) (w 0xb54232846903de 0x11945ca82cf06a6 0x26ec22484691006 0x271216ac6a70d4a))))) (q (q (q (q (w 0x11a416a83551cfa 0xc30142d58892 0x4cc00286b88d4b 0x19b47d686a50812) (w 0x2e4c5288bc30c3a 0x200c2308465103e 0x2b7c337844908d2 0x1a9e16a866915ae)) (q (w 0x26ee2f789d719dd 0x1a940f38c4517c9 0x2944311861d04be 0x19bc40f866d1726) (w 0x34f230ec4651376 0x207c5c98c250cda 0xb5435389bb0c3a 0x1124234880308ca))) (q (q (w 0x187640f8b9285ab 0x2e0422346238d5a 0x10246fd81570d72 0x5dc0f746a785ea) (w 0x37ea5cac469002a 0x1c5ccc30b1df2 0x11843538123172a 0xbd419684491006)) (q (w 0x19b431185e7059e 0x207c5c986a90bf6 0x19b435282d508d2 0x2e5633686a48d4f) (w 0x1aa42fd8621194d 0x2e4c2f382cf0d06 0x2e4c5784683903e 0xb5435385ef13ae)))) (q (q (q (w 0xbd41968b9885ab 0x540bb8e3c8d4f 0x17ec3538011000e 0x179c35482f5059e) (w 0x2e5434181db0c3a 0x200c16a850f0c46 0x26c35184690892 0x10742a740118cd6)) (q (w 0x8dc35742cf8b9e 0xb562fd8adf15a6 0x2fb220ecfbb0d51 0x210c746868d0666) (w 0x1074528852f0b66 0x11cc567847d126e 0xa7c31c863d0c9a 0x1b743df893b121a))) (q (q (w 0x19bc46e8df70e6a 0x1b2c3af441d8022 0x1a344e282f50892 0x143c52885b31d1a) (w 0x153e008893b121a 0x210c0948daf10cd 0x23744f886cf023e 0x250c20e88f70cde)) (q (w 0x208230ec011159e 0xbd46de836502d2 0x362442185b50d1a 0x3004196834f06a2) (w 0x143c7cc41698d5a 0x193430e893702d2 0x107447b8df70e6a 0x5a60088acf1286)))))) (q (q (q (q (q (w 0x302423e861d126d 0x444a18acf02d2 0x325c74681ee82d3 0x158c0b4441d8a5e) (w 0x4449e86691286 0x14bc2a741698cd6 0x173c0298af1080a 0x5a449f8adf0bde)) (q (w 0x10741ca454f8022 0x2434287841f080a 0x3ce470a441d9276 0x3d94663877704c6) (w 0xcb411b8d890b6a 0x197c32e841d0d5e 0x2b7c2e780530a9e 0x24fc2f7893b121a))) (q (q (w 0x463e4801102d2 0x5a605f815f1481 0x56c0338a9302a5 0x186c6fb87b6883b) (w 0xe761ce85888a9f 0x186230ece230b15 0x3445a0462384ee 0x1a9e0af8b128d07)) (q (w 0x1d7a365c76b0999 0x31ec598480384da 0x2cc43ed85049277 0xfa423e889c95a7) (w 0x141421c84cc9627 0x279c1578d6c9727 0x2e662348628972b 0x140a5dfc26b1c29)))) (q (q (q (w 0xbc0464bed87c2 0x4440908a1698f7 0x59c41188691a3e 0x2c043f04ca782ea) (w 0x5c465388449603 0x19544344ca79b8a 0x1ff40b7884502ca 0x59443489fd194e)) (q (w 0x329c3fe81571d5a 0x329e0ab89fc8cab 0x2862678c125142d 0x37ea50cc03301ca) (w 0x35b632a810305ea 0x21412c85b512b9 0xbd44ab826303ee 0x1ba439a836506ce))) (q (q (w 0x35b405b802702a6 0xc9c0a386c10066 0xcb41a683490286 0x50e0de88690caa) (w 0x2d020a3c5150ab5 0x21a432a81f7816e 0x13640a3425985ce 0x255a1a6c7850caa)) (q (w 0xd340858d6d8616 0xcc08f89490dd2 0x362612c8dc5037a 0xd0c1b382310d3d) (w 0x294c36188cb0332 0x1e3c3c380470e76 0x28a40a385151666 0x35b408584d9069a))))) (q (q (q (q (w 0x252c6c48153018e 0x21a432a890f1126 0x75446f801705ce 0x252412c81bd0066) (w 0x13d26b6cdc5023e 0x1d161e68bc30e8a 0x37046c4ccd503b5 0x1d140a081049b37)) (q (w 0x24440168d9b010a 0xcc1738143129a 0x79c0f68dc5037a 0x35b44ac82590616) (w 0xb4340874483cf 0x25344888d9b03ca 0x40c0a286ad0216 0x6f4019825903ce))) (q (q (w 0x35b44ac82e70286 0xf4c46747459b8a 0x5143578745010e 0x40c08580af0282) (w 0x9646b6895903ce 0x6f44a689110066 0x79e1738dc50286 0x2b40a08e910d81)) (q (w 0x1a2c169830e84b3 0x17fc4d5808e87a7 0x2b40a086c10482 0x255a2ffc94d1222) (w 0x17fc08180fd09e6 0x253448884b107a6 0x17fe5ff895681fb 0x244407e86ad0a66)))) (q (q (q (w 0x3f60de802f129a 0x121c0eb863305d1 0xbd43b186bf06d2 0x4549849d0686) (w 0x232c34f82590206 0x2dc06380470d32 0x54c281873b14a6 0x28fc514878f0f0e)) (q (w 0xd340a38b1f0dd2 0x136407e89590a2a 0x195448788931296 0x5c08f894910d2) (w 0x79c46f82e70286 0x17646e281bd005e 0x2dc12c810481fb 0x31ea243c65502a6))) (q (q (w 0x2dfc17c836904c6 0x11241e2840d0e92 0x1a7c0a3855d0932 0x1a2e28a85030a02) (w 0x96234ccdcf12a5 0xb4c6f24745805e 0x1ab43a2810d029a 0x31ec224855d0a1e)) (q (w 0x536017865504c6 0xda417a82590219 0x1e143458959029a 0x1ba43ed8a530e6a) (w 0x176407e84870dd6 0x195448788931296 0x50c08f894910d2 0xbc0f388df05ce)))))))) (q (q (q (q (q (q (q (w 0x150a07ecdc5037a 0x15720a6c0b71cda 0xda439c8a1b1cda 0x14540a6810b05ea) (w 0x5040a286af12b2 0xbc08f89490caa 0x26c40a9414d837a 0x41417a80b706d2)) (q (w 0xbc32a814d021a 0x286c0a3414d837a 0xda4355873912b2 0x136432a82f507a6) (w 0x25640a486ae84b3 0x1ba4224834d010e 0x195405b81530f12 0x50c08f894910d2))) (q (q (w 0x37140de802f05ce 0x1afa1e9c4d901fa 0xda4243ca9305f2 0x54c599873b008e) (w 0x1ba4514878f067e 0x14541a681471616 0x1b04357822512b2 0xf4c08180ad028a)) (q (w 0x252c0a684d904b2 0x21a432a890f1126 0xb9c0a1811f1292 0x6f401781e711be) (w 0x1a620a2c0fd1b8a 0x1b040478f710eee 0x244405780ad0282 0x98c0de802f129a)))) (q (q (q (w 0x21402c85fe811f 0x253448881bd005e 0x5066e2814504c6 0x52428a86af12b1) (w 0x2dc22480850a86 0x23c0a0810518f6 0x195407e814504c6 0x50c08f894910d2)) (q (w 0x6f401781e705ce 0x2c5a047c17f1b8a 0x50628780fd89b2 0x208a0a1c6551389) (w 0x1eec3f04145811e 0x53613681688293 0x145c36c8a1d00e9 0x21144a480790d7a))) (q (q (w 0x44c0948185008a 0x2ec4de815504aa 0x290439a80b70186 0x224c4118b7d05f6) (w 0x9b40a78655121e 0x48468f8cf08177 0x50e28b81428187 0x11740a181291291)) (q (w 0xb9c42280c30ffa 0x230c46f81b70176 0xcf424340bb8086 0x1f645a0875f0682) (w 0x208c047884504da 0x243c449894b029a 0x370446f81b70caa 0x230c05d886900ce))))) (q (q (q (q (w 0x50e75c855c8177 0x1d7c42282fb0289 0x51646f86551366 0x208a05dc0bb154d) (w 0x11742ae414d970a 0x6f628789c482d3 0x379a0f3c0950551 0x113c2af4259842e)) (q (w 0x3e9c1a58d72869b 0x9740f281290d82 0x1f242eb811f13ce 0x18221e9c043042e) (w 0x2b6c60144878f92 0x182c10b8487034e 0x121e4ab80430176 0x1a345538a3b18f1))) (q (q (w 0x6641e38dc28a87 0xd6c1a186190c2e 0x150c3268ec30d36 0x25442ed86dd0f36) (w 0x243c449894b090e 0xbdc17c895705ea 0x37dc3e887b711be 0x121e443862f12b2)) (q (w 0x327c4a4811f1089 0x256424384d9028e 0x37dc3c286550086 0x2ec459083d2890f) (w 0x2444248838b0cba 0x30bc05d860b129a 0x19343df872887a7 0x2d7c51d86dd077a)))) (q (q (q (w 0xf4c1fe89511762 0x243c488894b185e 0x2524317860b129a 0x274c335894e87a7) (w 0x8c45a187b31342 0xf241e089c10c36 0x24d4227855f09ca 0x147428b852107a6)) (q (w 0x243c449894b0a1e 0x1a3c3db82f70caa 0x221c6fb8785090e 0xf4e4ab88df05f6) (w 0x2a9c2a1c39713a5 0x17fe614844512a2 0x3e9a304ca3b1811 0x85c6f08aeb0a6a))) (q (q (w 0x38742ff860912a2 0x139424b84a10932 0x112422c84550ffa 0x15740b4855b126a) (w 0x243c4a583d30a82 0xbec4ab80bb0caa 0x221c6fb878511be 0xf4e4228043090e)) (q (w 0xd9c39782331c15 0x4dc04787fd04ee 0x1edc243868f07a6 0xbdc4118df70e6a) (w 0x224c4a582fb05f2 0x10c18a88df0caa 0x1b7415d864087a7 0xda411682750e5e)))))) (q (q (q (q (q (w 0x4dc6fb873506ca 0xc5432a88931296 0x11e43a344878d1e 0x1f742ae850108b2) (w 0x17fe59887db0a2e 0x11c7028ce7129d 0x4a450b88691526 0x182648788930256)) (q (w 0x7e430485ff1291 0xbb4149832b009e 0x1afc36e8a2105d2 0x98c13a89510332) (w 0x964196822d067a 0x1cd43c2836506d2 0x195448788931296 0x221c1e98487108a))) (q (q (w 0x37dc02188df0176 0x23c0898aa8890f 0x1c7442287fd05da 0x1d7c0248b2304ee) (w 0x121c4ac8df70e6a 0x10c46f865507a6 0x25642918f2087a7 0x158c6154487908a)) (q (w 0x19a43358955129e 0x1f1c04784870d1e 0x9dc5a188230ffa 0x255c17d82f705be) (w 0x252c196836506ce 0x182c46f86551126 0x1f4439a85bf07a6 0x32522ffc6dd0f7e)))) (q (q (q (w 0x19ac23a894f0c9a 0x1572304c5bf0342 0xb7c287875f0c22 0x1b042ec86090d5e) (w 0x300c0fc820f0b8e 0x2ec30588df0caa 0x1efc3f087bb07a6 0x18264aa80430dba)) (q (w 0x19060d3865f08e9 0x16fc3208a3b0c11 0x2d5a304c6690c16 0x138c2af41438286) (w 0x18244ab44e388b2 0x3afa2ffc5ff0f0a 0x138c709460984ee 0x3e5c13a82710286))) (q (q (w 0x23c41182fb170a 0x121c2ed86090ffa 0x224c4a585ff12b2 0x182c46f8655121e) (w 0x1e1439a85bf07a6 0x50e6fb87d10f6e 0x6bc0a189e712a1 0x2ee02180bb07a6)) (q (w 0x50e1a58b2f0d55 0x189a1e9c21715bd 0x171c2ec8cfd1b6a 0x1a32271c1f9041e) (w 0x182641185ff97fe 0x1eec02184e304b9 0x138e05d89530fc2 0xbec2fc861f0c11))))) (q (q (q (q (w 0xda432f8cfd05ea 0x1cd427182631bbe 0x10c4a785631bee 0x253446f86551222) (w 0x19ac05d895312a2 0x10c4aa83d312ae 0x972271c0bb12a6 0x188457446098c3e)) (q (w 0x532345c2170ba2 0x2cbc30f868d17fe 0x244464c85d11972 0x5366ef8263129a) (w 0x1e9c34cc2df0529 0x1efc17c8b7f0c72 0x1b743af8e150f3a 0x252c4a885630fc2))) (q (q (w 0x1b664a786551126 0x98c36c82170299 0x27c2394c95712a6 0x1e7430e47458eb6) (w 0x1b642b187e10b46 0x85c1078951196a 0x255446f872904ba 0x256405d89530086)) (q (w 0x187653a894f09c6 0x176434881ef0c51 0x158c3f087bb0b8e 0x9740fc821712a2) (w 0x2ec4a986550086 0x171a0f7c959129e 0x1f8470a87bb0d26 0x7e410b89510ac6)))) (q (q (q (w 0x171a348c94f0caa 0xbe434985c51ace 0x1f843af8e150f76 0x1a440a689510ac6) (w 0x193c4ab81ef04c6 0x256453a894f0c3a 0x237c32a894b09c6 0x2ec4a98043062a)) (q (w 0x2b5a0a6c24b12aa 0x255a0a6c14d154a 0x17bc35586c10cbe 0x1b041a580bb12a6) (w 0xb9c6e041ef8086 0x138e22489c885cf 0x2f2a30eca7515ad 0x208c17d84e116fe))) (q (q (w 0x147c2918845011e 0x237c48788931296 0x1ab477785e68d23 0x179e4ac89570cba) (w 0x230c32a82670d22 0x254c4a689110eee 0x1a4626c850f0176 0x1cd434881450bcd)) (q (w 0x253448887771bee 0x272426c89c50a1e 0x112432a80bb12a6 0x230c49a8c75029a) (w 0x4a46e045e7829a 0xd4444a89568d23 0x145428b8959108a 0x252236cc94d1222))))))) (q (q (q (q (q (q (w 0x10c4e286d90d22 0x11240a688c30caa 0x2ec4a985e708d2 0x84c0f881ee8bcf) (w 0x10c56f88f9141e 0x7be30e80bb12a6 0x2dc411802f0059 0x285c17482ef05f6)) (q (w 0x1ff464080910542 0x1c4032826704ca 0xadc12a858b00d6 0x1b040db83b7039e) (w 0x16d452e85ad0b66 0x254c46f85a312ae 0x1c7438689550176 0x24d43f0879d0092))) (q (q (w 0x31d20e7c14d1186 0x18ac13183b7828a 0x7e410d8213039e 0x256405d89530086) (w 0x24d40a688c303de 0xedc46146918bce 0x14dc25d46d9829a 0x23c5ff80b10cc2)) (q (w 0x16cc01e86c1072a 0x255c24a80890b6a 0xc0058403009a 0x9ac31587fd039e) (w 0x253448886d904c6 0x53446181ef12b2 0x254c2f985e7126a 0x1a4464c85d70176)))) (q (q (q (w 0x93c1db403d8c3a 0xf44ac814d1186 0xf62f3893503de 0x33f4215861f0bfd) (w 0x2ff4026cc010cbe 0x255c17a82fb1046 0x195448882630ebe 0x255a047c953129a)) (q (w 0x73e2d18e9f14ba 0x237c021808f0c56 0x179c4aa80bb12a6 0xf43f0879d12a2) (w 0x10e0a688c3126a 0x255405d81cf11bd 0x5343f0879d1186 0x18ac13186d8811f))) (q (q (w 0x25440218959011e 0x2ec4a98935007a 0x179c221803d8bce 0x179c05d8953186e) (w 0x2ffc41140438b7e 0x1d7c4ab82fb0136 0x195448880430bf2 0x189401e894d11be)) (q (w 0x2ec4a9862b04c6 0xb9c41140438bce 0x5144d982fb108a 0x230c46f86550ebe) (w 0x283c4ac862b04c6 0x10c4a880bb12a6 0x255a021c14d0bce 0x10c05d89530b5a))))) (q (q (q (q (w 0x1f843ce8dc8811f 0x6dc02185a3007a 0x179c047894f11be 0x2c0201ec14d1186) (w 0x375c01e404387d2 0x23e58a832a807b 0x141204dc5151389 0x23a405dc47d07d2)) (q (w 0x21da0a2c8e111ba 0x219c43588730176 0x10fc158832a829b 0x110c20f8b96839f) (w 0xac620683f083df 0x11400c81ff1531 0x2cc45178b41063e 0x136c26e874885cf))) (q (q (w 0xc9c40c88d6876f 0x227a201c32d03f2 0x137c2af443f8e8a 0x14de33488ee8977) (w 0x1dec4788b290a05 0x206420189f1066a 0x85c2e688d703f2 0x98400188e117ca)) (q (w 0xa422383e1004e 0x100c0948d428807 0xc0138029088e 0x26bc23884428807) (w 0x1abc2fa85cd0bde 0x206c60c88c511e2 0x4fc0bd813d02f2 0x1400188e10266)))) (q (q (q (w 0x984201815502ae 0x279c46b825f04c6 0x1fcc1998a0c8bcf 0x454614883d0106) (w 0x7e413188d70bce 0x554130825f13ce 0x2a1c0dc45e78806 0x145c515855c8373)) (q (w 0x17fe22483e102ae 0x20f43cb844711c2 0x179c01584450226 0x272230ec40302aa) (w 0x4cc0bc881b1832 0x11143cb84490c3a 0x1400185e70056 0x4ce201815502ae))) (q (q (w 0x2a5a2f3c5231389 0x2b8c501805b0f9e 0x187600186e30386 0x187430fc5e711e1) (w 0x14242248115107a 0xac223844517ca 0x5540ab80030dc6 0x187a30ec1330806)) (q (w 0x239422487cf19de 0x100c0aa815711b6 0x97c089883d1a16 0x2f940158261064e) (w 0x187409980030252 0x23ac33488a68807 0x17242b185db11da 0x23c43bc87bb0b96)))))) (q (q (q (q (q (w 0xf843578cb10a06 0x2eac22181ef0842 0x9840fc83270806 0xecc1da802b11ce) (w 0x23845f28d0b107a 0x23a430e81290226 0x2d4a099c0030266 0x13c78f44039926)) (q (w 0x18760998bf10806 0x1b8c0d08c8903a5 0x187422380530442 0x2d4a30ec13317e2) (w 0x1876099861d1912 0x27c0aa80830521 0x100454e8621149e 0x166c22384450ba2))) (q (q (w 0x2d4c1308aeb0806 0x100e30e813304ba 0x55c514878514b5 0x1ae230fc8e10a2e) (w 0x11f41f088ed0ce2 0x12f430f85010a06 0x48c60888e10a2e 0x27c0aa80fb107a)) (q (w 0x18742018219149e 0x2b9a30fc4490266 0x34bc18888f1065a 0x43c470883d0a2e) (w 0x293c0fc8bf111ae 0xf8461481330432 0x187c22185cd07f2 0x3852099c61d0806)))) (q (q (q (w 0x5b60b683f98666 0xe7c201cf6713e1 0x13341cf8d208c3b 0x292436e461f88fa) (w 0x4cc46e861f0cc3 0x156c22886fc8c3f 0x1a460ab8f610abe 0x20f43f98451045d)) (q (w 0x306440d817902fa 0x55c09988dd0d22 0x2dac2b18bf68d23 0x27c413b879b0eb6) (w 0x4a446b8c6d0dba 0x296c29086f90f42 0x11446fb87350f0a 0x5e40be883d0fe6))) (q (q (w 0x1374473881b073e 0x238c6448c1909b6 0x55c09988dd11b2 0x2724360c69111c2) (w 0x4cc46e845102ae 0x23e409382208db3 0x98c2248ae3168a 0x2724478850f11d6)) (q (w 0x2d2458b8e5113d6 0x5ec41e812911ae 0x238436086d90fe6 0x4cc46e81570d22) (w 0x1b0672888ea8d23 0x5ac6758c190506 0x346441e8a4f1036 0x49c0aa8115013e))))) (q (q (q (q (w 0x272236cc13311ba 0x1a4436c87f308a2 0x20f2099c13311ba 0x293a37ec16f022a) (w 0x48c4fe8729824e 0x1bf40998c191036 0x4ce34886d90fe6 0x4cc4708ba50c3d)) (q (w 0x23b2099cc110d22 0x3df2099c1330a6e 0x3e3a03fc03900fe 0x116c3894537866a) (w 0xf3452c461f88ae 0x22ca1e6c443088a 0x19bc4cb469182b6 0x1bf667283a08db3))) (q (q (w 0x213a188c3350621 0x172a3bcc9930a32 0x39a443541498292 0xa2a3c3c52d0996) (w 0x21523c4c19d0336 0x1f5c024478f82b6 0x221e54e81da8faf 0x2cc2449c27d03b5)) (q (w 0x11c35b48958f7a 0x6842fd8a7c913f 0x230e14f8b50914f 0x1222462cbdd0021) (w 0x237e26584cd0932 0x19424a6c5f116d9 0xcd429b869b094a 0x31f24d5cdf70fa2)))) (q (q (q (w 0x26f6483898f0406 0x1afa506c67712a9 0x2d04549831d065e 0x287602486d10e7e) (w 0x100620082190bad 0xbe4034806f1439 0x1cd41b383690662 0x30b45784a2b9bee)) (q (w 0x28fe232832114a2 0x33e252cc3fd1905 0x1d942644a5b82fe 0x23e40f88a0e8ecb) (w 0x297626c868c83e3 0x20253ac2811329 0x2f0416040818106 0x22be13e88ae8583))) (q (q (w 0x24fc49e8df31269 0x1f9a543c9371286 0x9b44ff47e789be 0x2a961cf8c4a9533) (w 0x87a211c4231a25 0x258256dc0890472 0x213a573c965192a 0x9ac4d94b01992a)) (q (w 0x2c7e1c78bb0962b 0x2b9e31d847d15cd 0xd9a594cea3126d 0x145479b4b579cb6) (w 0x54c43a4b6d88fa 0x2e5e39d89e513da 0x132a5d5c3c71a7d 0x353a5fec4df018a))))))))) (q (q (q (q (q (q (q (q (w 0x207c0788d411ef6 0x306633d8d3a9823 0x180a148c6210521 0xa9a301c04f14c2) (w 0x19dc5a94a618cde 0x277e4ef84469897 0x20320e8c1d10889 0x18cc7134c6d80c2)) (q (w 0x31d62958c2e8c67 0x32ea0e2c2810389 0x4b43c64c79834e 0x2ae463c86049903) (w 0x2b1e1d98ac69907 0x3f12640c12b1901 0x18aa649c38b0cba 0xbc0c045b58b6a))) (q (q (w 0x76a64ac08b0112 0x49476e4c9f93da 0x84e10985f29963 0xf722f9c52b1695) (w 0xe4c6494cb59dbe 0x32ee2158f0c9927 0x2232061cf170185 0x34d4160488d8cde)) (q (w 0x2bee7898afa8583 0x288a52aca5519dd 0x6b46a44a239672 0x18066418600835b) (w 0xee2641c1611d51 0x12f43c343b981c6 0x33961b88e928f0f 0x3e12677c18b1cb9)))) (q (q (q (w 0x5c44e14cf18456 0x324e1c38c929387 0x132301c0030c05 0xeb41ca404d8612) (w 0x344e05b84c899f3 0x34661a7834b1abd 0x162a697c0d11ed9 0x233c2214d438aee)) (q (w 0xce463048cf935e 0x3acc2f38eca8673 0x3b1c58b4c619392 0x2b9c5324d499392) (w 0x1892573c93b0f7a 0x17c416786291d3a 0x15d427242cf9932 0x26a42c6858b0782))) (q (q (w 0x326653889c49353 0x3bea676cced12d1 0x359e4358a711412 0x5960b284511389) (w 0x265a167c2cf1e61 0x9dc3f54d6d9ca2 0x14544a34d9b90ea 0x20fc1a2890a9b3b)) (q (w 0x367449b4a6794ce 0x22be14088ae9b3b 0x2f926d7c39f098d 0x5ec5d64db58766) (w 0x2d0c17f83689b7b 0x13943a387490332 0x141451683229b9f 0x2722516c47d053e))))) (q (q (q (q (w 0xac60f417382e6 0x354a60fc9e70242 0x35944ce4d53887a 0x375e75589409acb) (w 0x377e47380d110e1 0x37860d781b71f71 0x20ee2578bc11075 0x132447380c51051)) (q (w 0x113c4824de59b5e 0x16d614085b49c17 0x384e207836f17ed 0x257470a4e5b934a) (w 0x157c2268dca9cbb 0x8c435f4e6d8ab6 0xd940ee869f1196 0xf140544e7586ce))) (q (q (w 0x9ec13f85068153 0x3a4e12386ae9d23 0x21e2185c30b10f1 0x234042842917fe) (w 0x21bc66c80ab021a 0xc2c771803710ca 0x3a9c0d18e9102ae 0x1dc45ca8d76806f)) (q (w 0x28c1418e910656 0x92c4fd8ae90236 0x15544ee4085862a 0xbac1b0835d171a) (w 0x294c5108103016e 0x1dc459886dd005e 0xaac15682c710be 0xab605681570526)))) (q (q (q (w 0x29e41f089d910e1 0x1ea443385c70b92 0xc2e4398b310086 0x1dc4185866910f1) (w 0x7e408f811710d6 0x21d467182ad0656 0x46c042887310f6 0x3a9c77180371d0a)) (q (w 0x31ec2348d66855b 0xa0c432811f1956 0x2147538157055a 0xab601b8ee31d0a) (w 0x15c1248d55084d 0xab47488507041e 0xdc742808502ae 0x190443c40859dc6))) (q (q (w 0x40a185ce85055b 0x28c65c877119c2 0xc2c18a824b13f6 0x2194437828300fe) (w 0x1fe0568e850236 0x3da156cae90559 0x345463d811701ba 0xb043bb803914b6)) (q (w 0x219443785311786 0x1ddc63d42c1815a 0x2e7c08b86630ee2 0x1fc156825d0582) (w 0x3a1408d886510de 0x1dc40178c2280ff 0x1fc74885071b0a 0x3b8c74280850236)))))) (q (q (q (q (q (w 0xde0ab8ea7006e 0x111203fcd9b1c29 0x19dc01e40858b2e 0xb062ec8afa855b) (w 0x2642185c0630dc1 0x1694458892d13a2 0x186c30c85770b4e 0x19b4337803c884f)) (q (w 0x42c16881048853 0x165e199884285a3 0x1b865a080d11635 0x39a4e8c2031031) (w 0x1ef4517889115de 0x277617d882481cf 0x265a2d8c2810b61 0x56c42849fb9b66))) (q (q (w 0x114c3114a5b90ea 0x26346f9898488a7 0x29e64a9899512c6 0xa32577c26d0c31) (w 0x399a11fc23f010e 0xb4c7d0428d82ce 0x2e366b6894485a7 0x15744df84dd1cbd)) (q (w 0x32ae0bb880c972b 0x272469285171c7d 0x5ec4064cd9962e 0xf043a44d1590aa) (w 0x23340ac86be9acf 0x36da0acc2f705f2 0x105c2e24d6d8196 0x7642c5440d881a)))) (q (q (q (w 0xe3c4a64d7783c6 0x20c43848bca929b 0x14c629886b49797 0x31f439a82df140d) (w 0xcd41018df709aa 0x36160b888108d6b 0x158c4804d9b82ea 0x333c4744db79206)) (q (w 0x38fe10189e8999f 0x17862f08b0d0729 0x4e2586c56f0bad 0x2cf45a289fd01b6) (w 0x23e40f882888273 0x17bc5de8f309d0b 0x3a463378988977b 0x2026404816310e9))) (q (q (w 0x3a9a0b9c45102e5 0x2d6a74ec157175a 0x31443af4b5b8b46 0x97c13182f5023e) (w 0x262470289909d47 0xca401482f29d53 0x72413084471d57 0x9840fc8ea89d5b)) (q (w 0x7243378db10cf2 0x19bc75683e11336 0x19d40e481291d46 0x8cc62c83f09d47) (w 0x213262cc5790822 0x15d42b181bf0682 0x6240ec8c590b8e 0x1243868c7d008e))))) (q (q (q (q (w 0x3aa615f87e10f76 0xfc4402841300f9 0x1d546bb81e10562 0x15ec24086c51502) (w 0xcac14986390c7a 0x62c0fc85c3040a 0x1ef43f0879d1d52 0xcb43af82bf1662)) (q (w 0x31446d2836f1c2a 0xcac2408c4280fb 0x38146bb81f91502 0x1ef43f0879d0ac6) (w 0xafc74c81e19662 0xac670a832d0ebe 0xac6158806110c5 0xac43fb81e11009))) (q (q (w 0x1d7c15f8dc11b4a 0x1f45218e15065a 0x47c0948dc118a2 0xb743f087bb09f6) (w 0x19e44f886db002e 0x10c433a8ea303b6 0x2d040338b7680fb 0x31443f487eb172a)) (q (w 0x110c08f81290892 0x1fb43fb8801002e 0x2dd42c542b18ffa 0x38142e2824d0bb2) (w 0x20142b182b107c2 0x98c4e7826b1016 0x1e744f88a1b00fa 0x76c33c87e10f76)))) (q (q (q (w 0x4a46d086751d46 0xac203ecea303b6 0x76c4f88a1b00c2 0x28fc6a342b187fa) (w 0x20d413589b310f6 0x173c2c082b10fd6 0x31447848ad71446 0x1f41fe8443023e)) (q (w 0x2433a8ea303b6 0x30b4356407d8252 0x1604467832714a2 0x11a42e785d7184e) (w 0x3c246148d4515ae 0xac6004867507fa 0x294433a8f0b153d 0x118c5af44138012))) (q (q (w 0x72464f448188d2 0xbc084802d05ea 0x265c4e48c9b01ca 0x12c425c811f1dc6) (w 0x1cec22481290902 0x29445d889e30092 0x119c158846908c6 0x10f420944818012)) (q (w 0x119c23482b10902 0x143c523441388c6 0x104c4378167138a 0x3012209c4490252) (w 0x59c4e287730a1e 0x21bc4ba89810ac6 0xe4c4bc896d12e2 0x38c2231c7e10f76))))))) (q (q (q (q (q (q (w 0x3940178109060e 0x143408f84ad18c2 0x286c2af84d9138a 0x8ac213430793e2) (w 0x9b43ec8aef057e 0x7240ed89ed1da6 0x394017802d035e 0x1cec33789971936)) (q (w 0x37dc3db80490e1a 0x27c450d855f092e 0x278c183843d1d22 0x19e4224846908c6) (w 0xc1e00486750252 0xc1c213c11f1dc5 0x3b8c4e243078252 0x118c183850f0a52))) (q (q (w 0x112423484670826 0xac433c81290012 0x4a421343078cea 0x2554353882e8827) (w 0x398c56d442790ee 0x1e643378f0e88c7 0xd1442644818cf2 0x25fc0f044b19316)) (q (w 0x26442b187731262 0x1eec6fb87d1090e 0x148c6c041e18fc2 0x121e4c78853133a) (w 0x121c15f81e10961 0x1f440ed89970fb2 0xca41928df704c2 0x5c209811f1156)))) (q (q (q (w 0xfdc54586750562 0x1f41838443075a 0xac179866f000a 0x3ea20f0c02905ea) (w 0xc961928cb31aea 0x3c4c57d8e4d1f51 0xaac0f0811f064a 0x94014866f05e6)) (q (w 0xac433a83ad0056 0x1f418382f51516 0x110c1f08445000a 0x786002807d060e) (w 0x39bc192cd7103b5 0x1243af873b04c6 0x784209811f0902 0x104e00282b1060e))) (q (q (w 0x2144064833d1c21 0x25cc454887512a6 0x76c4f68b97124a 0x325402e823904c2) (w 0x3b8c3af8dfb04c6 0xc18381e10252 0x12439d841318ea 0x8e608f8675000a)) (q (w 0x91c77188391929 0x1e643378afb023e 0xc1c0f081290472 0x8e600280030cf2) (w 0xcb40448d731d25 0x55c1b4836504c6 0x47c0248f1d0e76 0x7240118ac308c6))))) (q (q (q (q (w 0xc1c2098c750472 0xc00282b103c2 0x1f603e86750252 0x16e40f0c3ad1371) (w 0x1c2e68cb88473 0x314c20482131e22 0xc1c483ad08ca 0x19d456b807d1a52)) (q (w 0x8e433c81f30afe 0x16da0f9c67903e6 0x252a0f0c66f03c2 0x15d44ad89771ab2) (w 0x31b443c42398af6 0x261c532863c8563 0x3e944c443078b12 0xc1e183899b0827))) (q (q (w 0x253c4aa8c1312a1 0xbcc1cb8293060e 0x1ef415880ed005a 0x76c3f08b310f3a) (w 0x16ec0f581f51a12 0x19bc2d186751a16 0x1f40f980030cf2 0x76c33782b0860f)) (q (w 0xb2240c3071b62 0x1e642dd81eb03ea 0x784337848101da 0x2c544ac41eb8cf2) (w 0x211a0fac7fd108a 0x12067cf89691366 0x12044b28d650a05 0x27c43bd880d04d6)))) (q (q (q (w 0x2b7c2eb83e103ea 0x2eb40ab81130652 0x19d433c8ad700fa 0xbcc1588db103b6) (w 0x7ac0158029090f 0x19bc1838db103b6 0x7860f9867903c2 0x7ae0ab8bad17d5)) (q (w 0x7ce17a89cf0ebe 0x98412f820f1e0d 0x7ce0f981db0392 0x2f92183cae71661) (w 0x7241308db11d56 0x12c60f9807d0006 0x7d45408c550d55 0x18f4089864d0906))) (q (q (w 0xcb415f88690c72 0x1f6403085631aee 0x243c4a489511c7a 0x5c3fe894f0caa) (w 0x1f843dd879d03b6 0x2cc43de8a790472 0x19d403e86790962 0x33d40dc844283eb)) (q (w 0x55c3ec832d0d5a 0x2bba0dccbad0226 0x10ac2ec8409135a 0x10ae00186ad0d56) (w 0xcb41a88c511b65 0x12439d81b90856 0x201a0dccdf70f6e 0x21ca215c8051be6)))))) (q (q (q (q (q (w 0x16de438886b1be6 0x16dc73280610855 0x16e6337899e8857 0x110c22486190d26) (w 0x55c3ec848107c2 0x6e42158bad0226 0x76c0fa83070c9a 0x1edc4f8877b12ba)) (q (w 0x2cc43de8a791bee 0x19d403e86790962 0x7d6337899a8373 0x31f20dcc6750372) (w 0xbcc0d7832b03f2 0xc0148be4860f 0x10ac6ff82f28857 0x1f400181b90526))) (q (q (w 0x2bbc40441b983e6 0x55c2e88bad0bb2 0x31f42248e1503f2 0x6bc0e381d1065a) (w 0x19d456b82f3060e 0x37dc3db895d03b6 0xc1e1f08f9e83a3 0x259c4cd89570bae)) (q (w 0x27c43bd8ad70652 0x19bc03e86750cf2 0x3b4158442b8372 0x6e4337842b03a2) (w 0x19e40f984b103b6 0x19bc64d89c88373 0xa4222844903d6 0x44c42a41d181ca)))) (q (q (q (w 0x259c030851710f2 0x7ac22489c5101a 0x121a0f9c66f00fa 0xa24204866f03ca) (w 0x189412084211542 0x7440f984430c56 0x78403e800303b6 0xaac6a641d18372)) (q (w 0x83c3af82f505e6 0x97c140826304c2 0xc5f280290392 0x7446d881eb00fa) (w 0x1d7a0dcc66f0372 0x36f442a41d192ba 0x320c28b887903c3 0x2c5c0dc895712ce))) (q (q (w 0x326c74e883100fa 0x20c40af887883e7 0x2fa43bd8f9e82bf 0x255c4cd896710f2) (w 0x1f42218d1f07c2 0x6e423481f30cea 0x30ec2598cf88557 0x79450c8305005a)) (q (w 0x23411f828b034a 0x796004802f01ca 0x1f40f2817f0261 0x7cc0dc82ab1a3e) (w 0x153c15f8d6e8263 0x265c13687d913da 0x12439d82dd1312 0x8fe0b3887483cb))))) (q (q (q (q (w 0x7943ec823315dd 0x4c42248f5f132e 0xaac6fb87b71a3e 0x76c0dc81f301f2) (w 0xc0c17941318cf2 0x35320f2ce9b1ac2 0x7cc07281e50356 0x9846bc825f1c3a)) (q (w 0x19bc0dc81310392 0x6e61278dd88263 0x2020f9c3031ced 0x278c0578105095e) (w 0x308c02b823d010e 0x41633a82b4810f 0xb405783ad09e9 0x1c0e38a19060a))) (q (q (w 0x3b8c78181f3010e 0x7ac017867b175a 0x394337800902ae 0x21e08282f2805b) (w 0xf7a082c00318c9 0x3a720e3c3ad006a 0xc794402d805a 0x83c13e825a83d7)) (q (w 0x184429b41f38392 0x32d212dcbb9138a 0x68c565428b82ea 0x186415f8f948557) (w 0x9142e842b18d36 0x238c46c82e6848b 0xae40c5809505c2 0x20646f58b4104e6)))) (q (q (q (w 0xad619a8bb91bf6 0x3ae07780eb0fc9 0xf2181c66f0fc9 0x354445243058cda) (w 0x26aa1d6c18b031e 0x37121efcb430f8e 0x4447c3442b8cee 0x23b2243cb830903)) (q (w 0x12ce4cd84b18cde 0x289227ac21719ad 0xd1443b85d902b6 0x214c6b2812510b6) (w 0x13d47ab81971902 0x85c0518ad7133a 0x13d66818aae82b7 0x19ac4c345bb962e))) (q (q (w 0x48468f8f268b87 0x1a9e52c8ebc8b9b 0x27f436dc1231e59 0xbec0db848e8fd3) (w 0x19ac55788ed130e 0x2344024871d0cde 0x1d22247c99b105e 0x2c5c4e48511089a)) (q (w 0x27c450d8f7909c2 0x99c17f875e8ffb 0x20062878b2c85ff 0x107617c841d0d7d) (w 0x1f65308a9b00f9 0x20264f18c931335 0x267420e88ed00fa 0x47c4298341068a)))))))) (q (q (q (q (q (q (w 0x1b3c305892b12f2 0x1f6415f832d13e2 0x24a403989431006 0x23444bb88ad1f16) (w 0x24ac4bc880880fb 0x23447c587d9065a 0x2d047768f90883b 0x263c4de81d90d7e)) (q (w 0xcd44ce841d1852 0xafc03e89070662 0x1b403388030fb2 0x9b449480731286) (w 0x23444bb88ad1f16 0x764171871080fb 0x25dc4c789bd1d2a 0x3e2c4838b4111a2))) (q (q (w 0x268422c8aee883b 0x35c35b87b10e26 0x346c2828511012e 0x10742df844307c2) (w 0x1dec48383311682 0x28bc3f087b913e2 0xafc6fb8f771662 0x1b403388030fb2)) (q (w 0x9b449480731286 0x23444bb88ad1f16 0x6640ec8dc6883b 0x25c28247118e0a) (w 0x1c4436187b19682 0x1dec2df844307c2 0x1c463f0870b13e2 0x2d0406380c91561)))) (q (q (q (w 0x170428148099f16 0x78c28b82550c2e 0x263c0cc834703b2 0x1ee44f8877b0e22) (w 0x1f6415f87e10e16 0x250c03680671006 0x3e2c136892900e6 0x1cc44688977115a)) (q (w 0x1e2212ac41d062a 0x43404681c70156 0xe5458b803909b2 0x16402a84970a22) (w 0x11642d18dbb0e92 0x214c577861702fe 0x24a411283410466 0x123c495897912ee))) (q (q (w 0x1f843dc87d90c16 0xbd41368df71eee 0xd1e7c588d11006 0xedc6e784a11799) (w 0x145443f8dc7078a 0x9540ec8147051a 0x27c450d83470332 0x2cc452987e10e16)) (q (w 0xafc6fb8f770e6a 0x1b144b288030fb2 0x35c382806d00ce 0x1cc4a1807d1012) (w 0x25dc7c5826d1252 0x1c4a03ec8ad11a2 0x153c4e484970792 0x1adc03e844913c6))))) (q (q (q (q (w 0x19c03689431012 0x9b46fb8f7700e6 0x25e44bb8929115a 0x1f67c588d11256) (w 0x9564f8877b0f61 0x2c44cd888d14d5 0x118c1ca8c33015e 0x1e3401787991536)) (q (w 0x3c1461483f71eea 0x25e4048825512ca 0x110c1f084451256 0x123c03e899508d2) (w 0x3854196875f05ea 0x263a057c4d91f16 0x47c614890714f6 0x144c20d885312ca))) (q (q (w 0x25dc49487131cbe 0x2c63f087bb11a2 0x261c1a181b31351 0x266c351866b133a) (w 0x2c41be83c909ba 0x127c05786b70d8a 0x3e42ae89c909b2 0x1e6c4f88a1b029e)) (q (w 0x11a422183e10dba 0xafc247807d132a 0x1b4033875f1c2a 0x25dc4568f8b1252) (w 0x1f4c4ce40b191a2 0x105c4cd86510d46 0xf142a8845f06fe 0xa36218899509b2)))) (q (q (q (w 0x17221a3c88b0965 0x94c0d985690466 0xec44c3858d0b12 0x117c1e3834712aa) (w 0x1d74146855b082a 0x35c35b87930f8a 0x27c450d8079029e 0x1f843dd86dd0f36)) (q (w 0xe5c22183e10862 0x1f44ca8469088a 0x19c3af8e15057e 0x22b47c5892900da) (w 0x2c605888d112ee 0x2a6c4aa80c90995 0x2bc4b28f050f1a 0x3e2c058809104aa))) (q (q (w 0x110c1f089f10ed6 0x26542348445072e 0x19c00040af80fa 0x24a445684890ec6) (w 0x39ec4c7400191a2 0x267447c8629049e 0x33c24d80010a2a 0x234426584c70192)) (q (w 0xf843f087bb0ed6 0x98c22283970886 0x3e2c4f88a1b0ab6 0x22c02a84088003) (w 0x23e4314817f0bf2 0x145428b899d10a6 0x123c234844309f6 0x19ec5958cb680ab)))))) (q (q (q (q (q (w 0x1544b28c29131e 0x44aa83b1130e 0x286c7c588d10ab6 0xe5c36e879b13e2) (w 0x1f44ca8469088a 0x32da000c0af04c6 0x30dc4c385a30cde 0x263c4cd86a3164e)) (q (w 0xe5c22188d11852 0x22e26c8469088a 0x22c4b280550a05 0xf8405782630002) (w 0x27c43bd814f0886 0x265423486dd0f36 0x64688e3900fa 0x17bc47c8bc71d09))) (q (q (w 0x1f61f08b3280ab 0x646880011c8d 0x1aba045cf8b1c29 0x11247c585ef037a) (w 0x143c55f8aee815f 0x26543f089c50f72 0x11247c588d1015e 0x2c6560899c815f)) (q (w 0x23440ec81131379 0xc020ecc00110ee 0x1c844de8567036e 0x1bdc18a89e10f2a) (w 0x25dc456872f0d8e 0x23444c7848f01f2 0x76642981d9057e 0x7641988113120d)))) (q (q (q (w 0x143c28b88530162 0x1f8471e89c50f76 0x9ac045832d015e 0x443b8f8b11a2) (w 0x123a057c99d0892 0x2c600088771f12 0x202c058822f10a5 0x2be2248f8b015e)) (q (w 0x21dc2478d1f0db5 0x1fa424741d98002 0x2bc4b2800110ee 0xd1e0948a6a851b) (w 0x764405826b0116 0x5e446880af12ca 0x123c0008877051a 0x241c08988528117))) (q (q (w 0x443b8335068a 0x2c45df880a815f 0x214a0eccf8b11a2 0x11247c581d90bce) (w 0x22e04580af0116 0x7667c580af1c29 0x2344058880b04d6 0x37ec37280a8851b)) (q (w 0x148c4f88b490bce 0xa3442981d906ff 0x25dc49488ad015e 0x2a3448340af9f16) (w 0x263c02486d10b9a 0x98c13588f91016 0x22c0008877091e 0x1f644ca80af133a))))) (q (q (q (w 0x3e2c70a88d11f16 0x78c1e48ba6815f 0x1fa40bc834683b3 0x2bc0008877091e) (w 0x110c28b8bec851b 0x443b811310a6 0x27c43bd89650116 0x27f4240408b851a)) (q (w 0x22c535828d82f2 0x2bc0008877091e 0x2c42e68a6a8117 0x2bc0008877091e) (w 0x604588d11b26 0x11744e28df71a1d 0x2be196808b84ee 0x2654058c80b1f16))) (w 0x68f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241770610),(3,1026919682631073927),(6,1026919682631073931),(8,1139547611097399374),(10,657604719695413264),(15,10847144907794660253719),(22,113811735502881),(27,6899870500373311791134),(30,14362787926),(33,486447589735653418),(36,432),(37,544755279439118145865691332752),(38,5132066196709629957515717866037401),(42,76473450479735695975235728),(45,8633913992795529773191),(59,193138595101796551330933850118),(62,190229135728731),(63,8855148803290573307934),(64,66498631664601462463430801),(66,1049453076279640231),(67,56221839838157080735432850),(69,1139514067401310225),(71,8633923006042299809964),(73,7159938205905548295119050396401693),(77,68725584298016),(81,103366643761299),(82,16242155731),(83,3394610785512663367712),(84,3166841946426044148030950735741819418986151965),(87,1139472832225607697),(88,9335142451579345313853),(89,544757697290793403921059741836),(90,16442949781),(93,12765664871794137030735),(97,842260551761535062),(107,14942159963120948469778),(108,118477903405421912725274630),(110,7932973744041330139274),(115,1032518465439183130984138104887),(117,1117010915759415434),(122,963870386017198219),(125,819742553893027894),(126,14563377184),(127,1035927981263085614),(128,8486484158686758821927),(130,1053944579668435079),(151,107214867251356),(152,963884132261617799),(153,100067303481398),(156,72844938756699913473695889),(157,32989040082969),(160,14832836640),(161,1139540460647653546),(162,856725237389638863760793460790),(163,1585335794418778144),(164,58830449360938),(166,856727655831627959770402185246),(169,157232310509590),(172,7870322672225898957079418149060642),(173,5111766454132002641836232678457392),(175,136350046289953),(178,50582836731921),(180,1585329197415661585),(182,32438814482449),(185,48383813427217),(195,80273610948643),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,1026919682832433320),(217,2089335797133173826439968242941962),(220,562982392370176047),(222,14831714336),(223,411078048925822023393198867443441444667426),(224,1085468127255675049),(226,132506654728361),(227,70125667467950870095929479),(231,73449918319471875046326406),(232,1080959577744670752),(233,1035927981128999046),(236,277330306792439746886575341625),(237,1425454),(240,9150409306712652701724),(242,37886791143605540932545076570524688534),(243,2312442300355490579888528234397719),(244,109962371203209),(245,1035930730847658123),(247,579425459774628592790428836040),(248,1139543212648169641),(249,8892172917275381571719),(250,16241844338),(251,10133700639),(260,10994520702001000833034),(261,10994736874783114616842),(262,10994736881380184383498),(264,1085496717980590253),(265,1085496717980688557),(270,76473450479738993033724076),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(279,50033148035101),(284,1666464917665529957),(287,131951999451169),(289,7674696811761380884625),(290,9298240006267967348906),(291,130302598029450),(298,409868250168680467),(300,11806974655902626807840),(301,563012082002780192),(316,2271877479334687806636249575604240),(325,824246153116917788),(326,1089958531535413362),(327,13960339595),(328,8744698040578771058832),(330,108816532138533191453835302),(338,1378133375638200343),(339,136355549470854),(340,2312442300355490579888528234397714),(341,131953543487632),(342,15503638614),(344,4561019683444255653451350582097465314034122786),(345,1089971177462849682),(346,55010736960401652706435089),(352,9150670554527931367533),(356,139102986346675),(358,1089985472321437774),(359,626470506330030860124707995828),(360,7969808679346279465096),(361,139102986379445),(362,9335137998015013953709),(363,9335169527061367455956),(371,145657469730896578290034604044681839108114),(376,172631714652210),(383,25841274978329),(385,100615112966278),(386,16711598166),(387,1558357079218675799),(389,5756032712778524876831),(390,1121522215793639576),(392,4612100399625851592746),(393,1441182670238515217),(400,8892357580805304344770),(402,100617126207534),(411,11585118260682304167978),(412,14020088509751536082989),(419,9335142504357916721213),(422,1585329197147611168),(447,309515235402075895101768597533),(448,14794739153262386675778),(450,131949046661206),(460,31737512876698645807292456),(462,13208337187768711700553),(464,626472622208523650349258932396),(467,12027664488512367419398),(468,846849518089030855946956030024),(470,1630431714076123171),(475,15052993573043837698114),(476,534855084482648927517646463110),(477,1035945575462789254),(485,132506990485703),(486,1026942225639669967),(488,7416487435122425118868),(489,9335137998015013806255),(491,12618090910408166268950),(493,455612715245090992391564951686),(494,824246153117777944),(495,2535583484941555220921680679804962),(501,2028466291749516073564784185065478),(504,12175256455500821782538),(505,262466865186225991416331452422),(506,31243321878943707634555287773012210295862385197087),(508,32438814507037),(512,1058470171138973835),(513,48384350666774),(514,995415378242396298),(515,8634067138824709456076),(516,1053962173263995018),(518,1630361895557537869),(521,1117021365884313699),(524,14020088505352482938909),(529,111611974221965),(531,10552627598930035802226),(532,2039894),(533,15503671382),(541,12322906976431257542726),(543,3948067152569081397327),(553,1657386792527716369),(567,8892393606303452627088),(570,9335151511563211866284),(578,916177787583101432530488442964),(579,8929192493566909456498),(584,8929215044004330766538),(585,1089990970819895442),(586,1089990970954113170),(593,117570471139428293165596678),(596,824246153117778006),(600,136905438937142),(601,16241279030),(603,9335174030106943537182),(605,1585314902959194137),(612,1540279456911474710),(613,1540279456911376406),(614,1540278906820018198),(618,481918149437308975),(624,15052993573043099418649),(625,14026473504),(626,247614909629780805311978291224),(628,8412692696941886718105),(629,9187505488733838868674),(632,1139547609687883957),(634,133051108442201),(636,1117012018358452376),(639,1558296054712647754),(640,190221686366290),(641,190221686366282),(642,190221619183690),(643,810742502202261534),(660,8412710713539151020189),(662,12618090910408166268998),(664,1139544310683238557),(667,68726725247035),(668,1585329197147226129),(669,1135037413930401964),(670,34760011924706101771370518),(671,871585959134056323021737222176),(672,1585329197416046624),(673,896279554946818086),(674,481935743771099215),(675,1558296054712639567),(676,12765628834200420605963),(677,34760565381070958293868591),(678,12618090908207934595091),(679,62129386946608),(684,193520221225040),(685,193520221224992),(686,193520221159456),(687,193519952724000),(690,503638508409663170661393010583121042931746),(691,194621209362531),(692,194621209395299),(693,1094504467595583658),(694,15705358563),(695,1859799),(696,16242262243),(713,563012079788089376),(714,1085495618804785327),(715,927827290380279867),(718,133056142303399),(724,1621353597059530792),(725,1621357445551554600),(727,1085497268072161425),(728,9335137998015349252265),(730,1121528812326477993),(731,7505070978810781734718419558088734),(732,16912932988),(733,1089954680358535200),(734,1117024664621220008),(737,136905438937190),(742,8929066392227184517234),(746,1062978719843696715),(752,71032804604064704868483266),(754,2535581007851665260734022372622370),(755,68724845707293),(756,277331515939561726010775109666),(757,307042076882487431396084695084),(758,13429788193594314162220),(761,9335169527061702992077),(766,9187564032778806075537),(767,941363933355925533),(768,73148867591322213893497014),(769,963884131993116811),(770,1080994218401956012),(771,15772434571),(772,1085497817961980074),(782,463919145969901590),(783,14315123807346273828881),(785,1657386792527724561),(793,114852565067372189482188851),(800,9335174029561348718773),(803,9335169527059689472179),(804,1117027414004408500),(808,1675403390463148084),(809,1675407238955171892),(810,14362001441),(816,343),(818,9150688575525389566132),(819,1117027414004367540),(833,47832447057951),(835,8634058098081557733406),(837,8892389113699277168815),(840,1441184320109928477),(844,7302553856236453104770742550421544),(849,9335174030109896728734),(850,126458200187019),(851,8670987648569691291822),(857,76473561164692741804105885),(858,4612167936026800947247),(859,14351864145614343323654),(860,1035945575932575878),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,8855256858896579870752),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,1630433364417462346),(869,1932092074401251350),(870,131955220938833),(871,3514655),(872,3547451),(873,37782916774058281973399612),(874,3186959),(876,16107626608),(878,420),(879,3186967),(880,7600878292671192629279),(881,1053944579131490442),(882,3514653),(883,1589866879756230705),(884,3383583),(887,74955503988154381854113816),(888,136351992504454),(889,14499591230488700059682),(890,14647165183078376472610),(891,14794739135668052885538),(892,14499591248083033849922),(893,3187043),(894,626472622208523650349258973356),(895,10884029392041627942946),(896,3186987),(899,111834973357709642949214290),(900,136349642858551),(901,3481903),(902,3547439),(903,112443752373284640605765714),(905,14315123807345938333762),(907,136350113439878),(908,3187027),(910,3547447),(911,14462504088657352523800),(914,172634801668155),(915,1103514963975757970),(916,8080493646837938438198),(918,14429700126),(919,2515266397298923014271456770277404),(921,80273610948675),(925,3547457),(926,3187015),(927,2028404386284037923462673126735878),(928,14647165200672710262850),(929,3285353),(930,335),(931,14942313105852063088706),(932,15052993570294320398402),(933,80273610948709),(936,3187019),(939,3383631),(940,3481935),(941,3514703),(943,3758489632),(944,1612416766616289350),(946,1589819052812550166),(947,7674777829819724521554),(948,886441239347285044675279118434),(949,3514711),(951,129206173704365),(952,711649014735487006),(953,13356005721448725102666),(954,157786026164298),(955,8892357580805304238225),(956,9298212941231439978587),(957,3514715),(959,2515266406971510306941989988876316),(961,1035908187906162790),(963,846816880043695580120248672326),(964,72542707310811151143616646),(965,4612172451171568713757),(966,1089951383434608754),(967,136349911097375),(968,1080944184179867760),(971,129207314800838),(972,132505044328583),(973,3449191),(974,3481959),(977,702641815480746012),(980,3416427),(981,13355924648406880313355),(986,1053922586415644778),(988,3481969),(989,3481963),(990,3416435),(991,3449203),(996,2040035),(997,127008023109834),(998,1859767),(999,130307833077937),(1001,68727262249052),(1002,68725584363552),(1003,30239925518358),(1004,62126433886240),(1005,3416411),(1006,6107537440),(1007,30790016974870),(1008,424),(1009,4243215057748501389391),(1010,136349240868998),(1011,684626314170916880),(1015,1288077325875019807),(1016,1085496717980852429),(1022,123314123359377918959812633),(1024,1558366974286454863),(1025,62126165450784),(1035,684627416971264024),(1036,4027015210),(1039,1695939),(1052,11878727712),(1053,72846340947973834647601346),(1070,563012083009781840),(1086,76473745654662473696542925),(1089,1116980128024412250),(1091,15906218030),(1093,396364600662482975),(1094,1121499673859096746),(1096,1414193508939948087),(1097,132503030833198),(1098,371),(1100,981864992377716826),(1102,409872651369660447),(1103,14351904695604249509894),(1105,97310470307865),(1107,9335169526511208628397),(1111,8892357563211104788655),(1113,1441184320109936669),(1115,1135006073687965820),(1117,120960977551443),(1119,2150183023526277184971203076702218),(1120,6973711533054328791094),(1121,63225878470698),(1122,626472924403062544563535626318),(1123,927841589400092719),(1124,132505044336785),(1125,14020966716625668972576),(1126,14315123789751940145186),(1127,8744783628215493673154),(1129,562982392235900960),(1130,1441184319908610073),(1135,846853145309220564801958363154),(1148,1139543212648169648),(1181,63779392602162),(1190,75264524660125464780185794),(1232,13429788191944845393964),(1233,13356379571894910541922),(1234,1504246261309063238),(1235,1504264403250921542),(1239,13893189833),(1240,2629919),(1241,68722698223645),(1242,1288165847500832790),(1243,113813212446865),(1245,76473450479740094089068732),(1247,193519952723999),(1248,1657386792527921231),(1249,34155844162791870029905949),(1250,6174670880),(1251,1117024662808395808),(1252,5906235424),(1253,3383611),(1254,2892091),(1255,131951059410991),(1256,58827899101231),(1257,517972787932479526),(1258,14905419600110645796898),(1259,15839617219),(1260,127007486197895),(1261,9335079442423026933899),(1262,981868287690743863),(1263,13893214406),(1264,13355929156955920621615),(1265,8412670175645416308881),(1266,3547423),(1267,129205167055014),(1268,11142297321521979711530),(1269,3959816221),(1270,1441214006924009504),(1271,1080983767806247005),(1272,428),(1273,64080595611984007657504902),(1274,1080949679992578107),(1275,132505043869767),(1276,10738720915),(1277,11807033231827123167264),(1278,87971601784967),(1279,13577366650333239574576),(1280,120410416398475),(1281,819754099772031030),(1282,8043712770668483002454),(1283,1441220604195176496),(1284,347),(1285,132502896615594),(1286,133056410042454),(1287,1139543212648366288),(1288,7490080713748104462364),(1289,1139543212648317130),(1290,118208238706841),(1291,963850593868234838),(1293,3514721),(1294,136123914096138964260731154650880609959942),(1295,414375150143012893),(1296,3449143),(1299,86320656105530),(1300,3383643),(1301,2028436574840827119644608366379039),(1302,34759975013195857382531114),(1303,3416379),(1304,4612172457219889520669),(1305,1134987379708313724),(1306,837749804301860922),(1307,837756952402509882),(1308,102816149790893),(1309,7181459542),(1310,14765744323),(1311,626470506330030856275813327042),(1312,2029358041783033077782),(1314,2066283055127843823638),(1315,16980418780),(1316,3449175),(1317,1292580927314640918),(1318,963870386419851398),(1319,819735405792378934),(1320,9335079443522806939842),(1321,3416445),(1322,9335115465721481019580),(1323,102815008604250),(1324,1058470171944542347),(1325,1080950782457413665),(1326,1121530463204606041),(1327,76472970792329436844384458),(1328,16107626630),(1329,8486484121853924925523),(1331,138550948626493),(1332,1035930179346415677),(1333,1089973374874959933),(1334,1139544862318362829),(1335,1135035759427665981),(1336,1135026963468754974),(1337,927821796849270862),(1338,8929021365028077322352),(1339,8633787858466026315806),(1340,7505090788874315469965556129333298),(1342,9150670557827942449320),(1343,132505715417264),(1344,2170465435547780508135207559380998),(1345,1441220604195176480),(1346,9298240006266692165771),(1347,7505090787060779112545627602010162),(1348,13651108582383788974135),(1349,127007553347719),(1351,777497073694674804765800972335),(1352,11745411121),(1353,117570471175457090184601610),(1354,132502963200105),(1355,139104060407989),(1356,13577366650333239574575),(1357,118211460325511),(1358,15906234541),(1359,76472970792326687528386754),(1361,3247018814125625311254),(1362,103367400792108542871592982),(1363,835670),(1364,963870386419859479),(1365,136905438937174),(1366,16711041110),(1367,933974),(1369,828762947891413043),(1370,873778601320824878),(1371,114363102060679),(1372,1080994218401956011),(1373,1117021362932006955),(1374,1499222),(1378,1085485721589465289),(1379,986406529787338887),(1380,11812593803),(1382,14430093390),(1383,13825130574),(1384,129205167054897),(1385,6107578442),(1386,1058466323385409671),(1387,16242229475),(1388,13208332681418425950255),(1390,16710811702),(1391,1139543212648317098),(1392,12685009069),(1393,139102986297517),(1394,932356185352691847),(1396,129205167063215),(1397,11745444009),(1398,139104597278781),(1399,1657386792527724591),(1400,1139544862318485724),(1401,1288079523354763286),(1402,2028466290842674116885172300431366),(1403,11745411211),(1404,128655344132262),(1405,9150670557827942711496),(1406,1026942225639661762),(1407,129204361674891),(1408,916146356987535491015058538524),(1409,62129655382064),(1410,139104060407869),(1411,139104060383445),(1412,8486186851289478258712),(1413,414379548256632864),(1414,129207046324394),(1415,819734300642893855),(1416,136354072338461),(1417,4243233072146943696927),(1419,6174736416),(1420,6174761042),(1421,927841588460568607),(1422,68725584314442),(1423,5132066196407620016681476507107522),(1424,139104597278893),(1425,1441220603993653277),(1426,109412682498185),(1427,1121528813870252208),(1428,6937153602761000305435512970862614),(1430,1558304301117038671),(1431,134702725243050),(1432,416),(1433,190223900958794),(1434,121510666248348),(1435,120410483581133),(1436,1139539913509396685),(1437,1139539913509298381),(1438,87421443293329),(1439,981870490338172944),(1440,2147737622),(1441,15089945614031377539106),(1442,132502896590993),(1443,9298244509318241714380),(1444,68725382578205),(1445,9335169527061703000269),(1446,13208332681419164295238),(1447,103370832354893808502767703),(1448,3959832618),(1449,1035927981598785670),(1450,113813010128967),(1451,96723363809133163582980128),(1452,1414199006430904349),(1453,1612416773058781282),(1454,1657386792527716399),(1455,9335151511563212128460),(1456,32039412254177977467813894),(1457,109413152407687),(1458,13892198475),(1459,1630361895557636173),(1460,132506923425997),(1461,891425031278863905493223014470),(1462,37783175023969511900700694),(1463,11437373169657520209951),(1464,1139544312226996437),(1465,100616052662425),(1468,12322934004626561294410),(1469,1121528814205984976),(1470,11806425144171730042905),(1471,15089999657227509891106),(1472,109412145684615),(1473,118208238706823),(1474,3691380761),(1475,124807925784691),(1476,120960977551507),(1477,119859250954375),(1478,1117024662808363040),(1479,35365286459720864111280180),(1480,4026990623),(1481,104584701379487241295486998),(1482,8276094658303894024842818558877725),(1484,1085497266461343889),(1485,940939013525403965817992208413),(1486,114852565067372739238002739),(1487,1139544860908806301),(1488,69518621698681124309262435),(1489,9298240006267967471818),(1490,10738720791),(1492,277331515939597768003812868140),(1493,31738066265497961972989986),(1494,100616052662407),(1495,132502896558225),(1496,5132066196407620016681475903127746),(1497,626472924218563573681246240962),(1498,1441220604195110944),(1499,76171182131347190535807180),(1500,68723436552224),(1501,1139543212648267957),(1502,76473450479738995382894798),(1504,1026942225639678146),(1505,9335079443521531822237),(1506,5132046388157954950503711359869073),(1508,307042983687456028022492430370),(1509,1441288230401441847),(1511,132506990485680),(1512,1585335794150318160),(1513,1504253408134668358),(1514,8296332496021207130562548075782162),(1515,1085496717980950733),(1516,13318999609771288756258),(1517,132506990739537),(1518,76473450479740094625972418),(1519,103367400792108542938767439),(1520,599233709292125307270466224332),(1521,8670987639222433071242),(1522,1053962173465280650),(1523,175934275977248),(1524,3506207),(1525,10604380193),(1527,11812552750),(1528,842273196547817526),(1529,175933739204640),(1530,1247046469598402444111371639101618338767916586560023041253658323443784),(1531,454634856505781752285016908601761049657410),(1532,8670987648019868237962),(1533,12214255649),(1534,1540278906014588953),(1535,9187505488733100589209),(1536,1139547609687875765),(1537,8929070911221921120426),(1539,247606446115881703097323814922),(1540,63779392733266),(1541,63140865383266934065693321275441217602),(1542,15503638582),(1543,10671538209),(1544,8670902060383414247575),(1546,65288783476248604570755222),(1547,75263602025646816876478609),(1548,70730646931628243616350342),(1549,7305734908138730094727),(1550,8892393620597372199057),(1551,71031734548770148672684110),(1552,130306826453197),(1554,1139544862318100653),(1556,129207314809039),(1557,112443752373284640605503538),(1559,8929215044004330725581),(1560,1121523865061097589),(1562,129206509478033),(1564,130306088231117),(1565,136354006221005),(1566,13893157003),(1567,10551947485560401297439),(1568,132505044304017),(1570,109413622153383),(1571,139102986313901),(1572,1135020365459718225),(1573,968373987188228230),(1574,1139544862318485692),(1575,11745443879),(1576,86871888756769),(1579,1103514961828012178),(1580,2211005499581924213504224828604426),(1581,9335169526511208620205),(1582,270248416456818720),(1583,8634112156677162000518),(1584,9298122869241979469856),(1585,3367548648892260790728930442054176270729756678),(1587,873794544776331398),(1588,8043748777478558138458),(1589,119856968712225),(1590,136349105905695),(1591,136349643120727),(1592,1058470171944542378),(1593,1666447868322136114),(1594,9335142492817743012045),(1595,11031603344631304355874),(1596,9335142475223409205418),(1597,7674638256168789745799),(1598,26391433527334),(1599,11437499272096421175334),(1601,5838725145),(1602,986394982230515846),(1603,11806479189566281744401),(1604,1892406),(1605,8892366589103936454790),(1606,1053963823470960778),(1607,1049465171377447046),(1608,5050899416769298818574337200218316),(1609,1139547609620979900),(1610,62870636585529175610327175),(1611,1121528814205796553),(1612,9298140884735168348190),(1613,136353804386393),(1614,13577312602188029493265),(1616,1085497266528444561),(1617,163425616307353245215308726278),(1618,1089970077414260850),(1619,87421443170337),(1620,837768498281513018),(1621,16644177953),(1622,8707800051580771631158),(1623,103916399624367),(1624,102815008604188),(1625,9335169527061367193780),(1628,102816753819818),(1629,1090001416650145997),(1630,837765749569536138),(1631,1139539913509134509),(1632,1139539913509036205),(1633,138553096110173),(1634,981886983817895994),(1635,1139543212648366256),(1636,128655344107691),(1637,819734302320672815),(1638,1139547611231781052),(1639,8634112154473641828406),(1640,53199082463666751790989448),(1641,1139513522210095274),(1642,96768768680071),(1643,127005338452103),(1644,8043708243432174190624),(1645,71032730812578761746538634),(1646,91819959640199),(1647,1058470170803527855),(1648,1058448728514551943),(1649,8855491084563197567006),(1650,2332724718724998253256490438705158),(1651,127005405601927),(1652,788223404620783751),(1653,96768768532615),(1654,9298212975317508284491),(1655,20605305834445075151186452002658992134),(1656,7383589410300383433029353218596896),(1657,7302553856236453113800483941245000),(1658,15705284811),(1659,963883580156223566),(1661,1121528814205984944),(1662,1139547610761617589),(1663,59822521190289023908253565546727628872),(1664,1053925882802675799),(1665,1089954680358510679),(1666,96768768655403),(1667,12282216478),(1668,15637799081),(1669,1053962173465305226),(1670,9298280541963685331113),(1672,1080977172481056822),(1673,1540314091594899538),(1674,1116981228944457744),(1675,76473598022154291630325941),(1676,1139535512979595432),(1677,1558296054712582175),(1678,1121528814205788361),(1679,87421443252359),(1680,12214648886),(1681,13208386729564038815782),(1682,927827294809628700),(1683,130305752514731),(1685,623996742093032377854448730280),(1686,8412539555311223431340),(1687,103366957998188231465033759),(1688,108202698242195238399959087),(1689,11812593703),(1690,16175112368),(1691,9298194954321929101383),(1692,74962293209725405503029423),(1693,70730646931632093517660294),(1694,70730646913613844503167147),(1695,31738066224965565326655522),(1696,7158160955549053804682),(1697,1612345298226266150),(1698,129207314800841),(1699,72544220132995625224077456),(1700,9298086840444423700512),(1701,6789226075725204021383),(1702,136351522848936),(1703,1058472370632253579),(1704,13355924648408021327914),(1705,72846451619424479909306545),(1706,132503701938349),(1707,1139543211641249949),(1709,9335169527061702738093),(1710,1062978719843836079),(1711,124806650757288),(1712,8412557571359201657000),(1713,1026919682631073959),(1715,123314123350373469155549250),(1716,1121530462130864233),(1717,65893947393870761792094364),(1718,11437373171306787553299),(1720,100617126535303),(1723,1612345298024603689),(1725,114363102224523),(1726,8486430102296889712670),(1727,11437499272096421175318),(1729,1053941280395296874),(1730,85772107784216),(1731,1026919682631098536),(1732,96768365748270),(1733,8486430115490425069607),(1734,7600716163088030679087),(1735,1035945575932575883),(1736,8486484121854260568154),(1738,810742502202146832),(1739,8633913996085943459883),(1740,8043483057952845250653),(1741,10470228001),(1742,1135026966689980494),(1743,1035926881885814886),(1745,1117019163639275559),(1747,136350045429777),(1748,1085495067438088337),(1749,11437373169657520111647),(1750,129205167055017),(1751,12618036865563303231567),(1753,1441214007192444960),(1754,8634058129426229575815),(1755,8634112156672665083962),(1756,9298240006267967332527),(1757,72543223806133317556904076),(1758,824246153520488583),(1759,136353267449903),(1761,14942425704639981224002),(1762,14362820694),(1763,747805852612901954708832616486),(1764,13208805619304965660710),(1765,15053106169082238533698),(1766,1058470171944280203),(1768,1914089222441812010),(1769,1058466873409659027),(1770,120410483581067),(1771,8855473096552094556231),(1772,68723436568618),(1773,1067482318263410859),(1774,563012083009732650),(1775,8486322015906839584791),(1776,93465401024551),(1777,1085496716705767594),(1778,846820506821127387566534443087),(1779,1441248099434954784),(1780,1085496717511073962),(1781,4027015218),(1782,8389091378),(1783,68727194738743),(1784,70730646913613845308473515),(1785,111829881547431942942285874),(1786,13429788193594314154028),(1787,413),(1788,321),(1789,4026990624),(1790,68723436617760),(1791,8634058125025498710151),(1792,70730646931628243549544618),(1793,940939006552453628518105317419),(1794,517972787932512298),(1795,1067482319001608397),(1796,59485224696296469153607600217912557602),(1797,1080966170586767418),(1798,2292159898610926742703633380810786),(1799,626470506071744914045481230512),(1801,454634856505789181738788928763192979030086),(1802,4026925088),(1803,11878760480),(1804,138555109883997),(1805,12987624833858474311712),(1807,63225945612343),(1808,188030850195478),(1809,401447),(1810,1441182120080048145),(1811,1711436585662898236),(1812,6789090952341407989849),(1813,1135020366264647741),(1814,108202661326189092844003375),(1815,1121528813870096557),(1816,138555109376093),(1817,5132063721132262569601880192155829),(1818,9187527987483609186358),(1819,136355548635153),(1821,136353266655263),(1823,91277847448039477437923375),(1824,1121528812259319953),(1825,136351656902713),(1826,1139514620849135674),(1828,414381199335882783),(1829,626470506071704371203474423965),(1831,824256598410469415),(1832,62128313196576),(1833,1139543211641364653),(1834,136349105922095),(1835,11807033179050565034016),(1836,1062978719373934731),(1837,55497419007054343473973257905663180870),(1838,1080959577744703520),(1839,15052993575241854238749),(1840,123616354679154344234074141),(1841,1053939631262097546),(1843,68723436544032),(1844,8043744286519219970071),(1845,846824135369716858559388114966),(1846,1010265462141132818458998226976),(1848,309515236398254127625273671714),(1849,9297978718315480530976),(1850,7870515857365382719099762496520224),(1852,203417369329699),(1854,10470162465),(1855,563013181447528522),(1856,13208332681419566997542),(1857,2028404384168011874736454016098322),(1859,1135020365459718191),(1860,123616354661145993307029538),(1861,157232243384342),(1862,113260167282721),(1863,111829881506892948957519927),(1867,1558304301049831453),(1869,1026919682966642856),(1871,108203104088588605979025455),(1872,1117021362930966571),(1874,1134993975838105617),(1875,10604445729),(1879,1135039057962598493),(1880,106394770402113085169074208),(1881,1135024764043100249),(1882,1080949682677350433),(1883,1035941170838364191),(1885,1103514962096447634),(1888,136353267449887),(1890,581900130890490747562029564038),(1892,1080981568514555993),(1894,15052930516600733884422),(1895,1585329197147217937),(1896,76171182131329593450250374),(1897,1360149213027319846),(1898,102264782405665),(1899,12483747926),(1900,932341339932147846),(1901,8671005662968670707846),(1904,12987016784682498129949),(1905,10604478497),(1906,113260301500449),(1907,126454441230369),(1908,711649014735487009),(1909,102814941495329),(1912,626472622208528154501192302766),(1913,76473450479738993235148974),(1914,8892357580805170053314),(1916,10201727009),(1918,102815008604193),(1919,702641815480746017),(1920,109412029908202684592807978),(1921,15369224225),(1922,1085487920612253835),(1930,581900130816564151434351984796),(1932,1116992773347270679),(1937,940906972121243738287561424925),(1938,1080966725577523312),(1941,8634058125027982229642),(1943,5111761502370627889090084046258314),(1944,76473450479738995181469900),(1945,104581381609640746623664220),(1946,70730204155700334916419614),(1949,119856431841313),(1950,128652524994593),(1951,119857371365409),(1952,128653464518689),(1953,9298244509318241714383),(1954,128653061865505),(1955,1080983771161509969),(1956,1139543212648112304),(1957,1080977170870444062),(1958,119857237147681),(1959,1441214007192518703),(1960,11807033199947459985440),(1961,8486322008206566809616),(1962,132502896582791),(1964,7158178969948368552070),(1965,8855473083357954695207),(1966,13356212883732445225039),(1967,16644292641),(1968,353),(1969,626472622171607642005485142204),(1972,11812519982),(1973,11677589535),(1975,113262785183791),(1977,62870636653084270002315400),(1979,1855545174051389472),(1980,1585317101915709472),(1983,1012654900665982928595003195398),(1984,8929160991461878939726),(1985,11142090152090762821673),(1989,16241279009),(1990,8928940288138948984946),(1992,58827831918639),(1993,11806479219253095694365),(1996,63228093358167),(1997,5132066196709925258560878614691985),(1998,1504317179809054790),(1999,1558308699096408138),(2001,1139543208419901470),(2005,9187505471138766872729),(2006,8929070911222122463402),(2008,136905037275306),(2009,8855274888140710928435),(2011,9187577554574280925337),(2012,11409866798),(2013,76473450488742895968469198),(2014,15839289450),(2015,9335174030109359808685),(2016,107212048482320),(2017,1558308699163549783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e342e6811114d5 0x29aa1a3c347167a 0x1d7a20ec111024a 0x228c476445f85f6) (w 0x10743c68d4119d6 0x44958155013e 0x117c47644639f16 0xd1c231882e88bf)) (q (w 0x29ac0bd80b088c7 0x120623189950163 0x4843c681c908bd 0x97413082630902) (w 0xd1c4178f8b0002 0x40588217083a 0x266a058c463132a 0x1fbc47643478cd6))) (q (q (w 0x10764cd866f155e 0x21dc7c5804913ca 0x2fc5a040b18162 0x117e6818aaa817f) (w 0x340c0148be51cd5 0x2dc7c689650f1a 0x55408a810f12aa 0x118e088817b090e)) (q (w 0x202a240c1210f19 0x39440b98995175e 0x2ada0b9c0011286 0x2554681817309c6) (w 0x20bc7c580ef004e 0x5ce09284811f1a 0x5cc43b8f8b1681 0x1a5c70a4173816e)))) (q (q (q (w 0x12262ec8ca08903 0xb6a247c44f0bcd 0x85c59742db8612 0x131e5688e148937) (w 0x20622e0c509152d 0x3d244dd45cd866a 0x197c05682da8db7 0x12cc17d899b105e)) (q (w 0x3294535875f05b7 0xc54131827d0502 0x12ce149832d0002 0x1c465e78a550c51) (w 0x2b2411047219256 0x17ec2f7800104ba 0xcb425983150e42 0x17344ce8b511032))) (q (q (w 0x1d7c14982da8967 0x31741968a6b16a2 0x17344ce8315194a 0x22c4ce42db84c6) (w 0x8f425989950b9a 0xb6c000827b1016 0x202c0578c5c85b7 0x267400082db04fe)) (q (w 0x98c25989950b9a 0x8840f48f72815f 0x11146bd84270756 0x2724405844908c6) (w 0x1e1436e8a490a72 0x1b3c12e825f1bee 0x2c422f800113e2 0x266c07c899514d6))))) (q (q (q (q (w 0x1fbc55641e9933a 0xa3420e887685b7 0x29ac36781e9105e 0x173418a881913e2) (w 0x25920f4c4b3015e 0x21dc5a181150ffa 0x22b417d80bf0ebe 0xc5453589771252)) (q (w 0x3340348a1c8757 0x21dc5158b4104ea 0x29ac1d5882f051a 0x25dc49488ad0662) (w 0x7a44a184b3132a 0x206415d84b1062a 0x26921d5c99b16a2 0x3245c9441d89fa))) (q (q (w 0x72c1d5442788fe 0x43f788ed04be 0x97400040af815e 0x117e0b8822e8757) (w 0x5ec681848712a9 0x9543624463851a 0x359c1f4806900de 0x11fe3f087590876)) (q (w 0x121e223805317c9 0xeec35c80531a15 0x2abc25e899b0cd6 0x13ec12f84870056) (w 0x21dc4c7847f1286 0x144c28b885308c6 0x3e2c4e489c5093e 0x4456892912ee)))) (q (q (q (w 0x7a2029c00104ba 0x2c440c43bb868e 0x40fc8217120e 0x182c000805304ba) (w 0x3e2c4e28515133a 0x18c1dd894280a7 0x7e427a828d10ee 0x457489070756)) (q (w 0x271428b88531392 0x28340f443bb9f16 0x1b3c1d581f9015e 0x22a057cf8b13e2) (w 0x250c057890706a2 0x25dc49488ad08fe 0x267428989c9093e 0x271428b88530a2a))) (q (q (w 0x202c1dd898f1f16 0xa3427a405380a6 0x145c429805310ee 0x14e7c589c9138a) (w 0x972045cf7f09c1 0x32bc6f840af9572 0x2bc35783ab046e 0x44cd866d185e)) (q (w 0x182c7c589c50a1e 0x2c7a057c05312ca 0x2de41f084910716 0x2bc556866d1286) (w 0x25e41a389871336 0x143c3f087591256 0x25943058f8b138a 0x30c415840af80a6)))))) (q (q (q (q (q (w 0x34471182ed05ea 0x340c476828d10ee 0x25dc4568aad0cde 0x1f443db86dd1442) (w 0x214c4e484d91bee 0x176c0f4cf8b0bce 0x27241e48dcb0b46 0x21740ef8929138a)) (q (w 0x26746fb87b713fe 0x25dc7c5898f015e 0x120430c40af9336 0x26746fb87b71f16) (w 0x183c0f4899a8563 0x372c2d182b103be 0x25dc7c589c51252 0x2ba448341e9933a))) (q (q (w 0x3e2c6fd82b9063a 0xac60008b31145e 0x75c4cd858b0b85 0x1a5c11882b10d8e) (w 0x15a40f486150c36 0x22b46e18dcb0f26 0x1b743cd89771252 0x3e2c4e28df70f6e)) (q (w 0x7a64ce80af0b7e 0x1374158caab1335 0x7a67c589c903d2 0x30a215cc4dd155d) (w 0x2de432e894313c6 0xedc2d1840f0d1a 0x17ac40586c70c2a 0x9d413b82f505ee)))) (q (q (q (w 0x22b470a8dfb04e2 0x24ac4bc89771252 0x1f843ac8df70f6e 0x261c34785bf09b2) (w 0x266c33788ed0cd6 0x271424f82b90562 0x7a40588f8b1392 0x182c0298965015e)) (q (w 0x331c33f8af080a7 0xe7c3cb8942815f 0x15a44c38b6b072e 0x25943c987a50cd6) (w 0x2bc4ce85151b86 0x25dc49484dd1336 0x143c4e486dd0f36 0x14c4ca8f8b138a))) (q (q (w 0x2a0c48340af8b7e 0x7a67c5800104b2 0x35a2057c0af0561 0x6bc248858d0cba) (w 0x97c57183e11f56 0xe7c4b289a504ba 0x19b44c38d03087e 0x266c0088347155a)) (q (w 0x1d6436e879b12f2 0x143c4e484d90fc2 0x14c4ca8f8b138a 0x14e057898f0002) (w 0x23b414687ef10ed 0x3e2c556866f1a06 0x1b3c4e485e710a6 0x3e2c029899d13e2))))) (q (q (q (q (w 0x29d465240539336 0x1ab42ec865f0c32 0x39c44ce86af188e 0x19bc26e88ed05f2) (w 0x25dc49488ad155a 0xcb4131850f0002 0x98c4cd8e150ebe 0x3e2c4e489c500a6)) (q (w 0x36e2029cdf70f6e 0x302c2ed898f02b6 0x25dc49489951eee 0x385419687d10002) (w 0x1cd44ce8bb5120e 0x15441e28f8b1bee 0x115c40540af80a6 0x2dfc08383b702fe))) (q (q (w 0x23b465282f9015a 0x16ec556866f1aaa 0x24a445680af0b6a 0xbd4224800112ee) (w 0x38541a288530ebe 0x26745da890702e6 0x13647c58df70e6a 0x2b64cd80530aa2)) (q (w 0x2b43ea811f12c9 0xd145da8853120e 0x38546fb8735133a 0x26dc40540ad9f16) (w 0x113c22e84211286 0x16d44ca80b10c0a 0x460086af194a 0x2232057c32d0892)))) (q (q (q (w 0x300405786af0476 0x2b470a832d1336 0x14c7c58b170a1e 0xe5c4458aaa815f) (w 0x21dc5158943088a 0x23b45c2882f051a 0x25dc49488ad0cde 0x29ac48380530892)) (q (w 0x266c7c58e15015e 0x2c61db8aac815f 0x1b3c14682db10ed 0x20bc7c5899b13e2) (w 0x26520adc8ed170a 0x2c422584550022 0x56c42983410d8e 0x22b447682f91336))) (q (q (w 0xafc02989771252 0x13647c5875f1c2a 0x2b60fa80ad015e 0x3e02057c62b1329) (w 0xf8422483970866 0x112422782cc8163 0x5ce711858c82b7 0x9740fc85c90162)) (q (w 0x2c9c2ec898f130e 0x1e6c000862911f2 0x11243f087bb0dba 0x170a058c26300a6) (w 0xe5c12f81af0b1a 0x4058899502b6 0x98c02986dd0f36 0x168c30980ae8163))))))) (q (q (q (q (q (q (w 0x14c224899b0162 0x2057c0ad04c6 0x372405682631a66 0x2c9c4c386dd0f36) (w 0x14c224862b0b46 0x250a058c0ad04c6 0x5cc02980b1086e 0x2c9c31589870b46)) (q (w 0x14c22486dd0f36 0x2c64cd80ad04c6 0x23b417b83df120d 0x263c0e581e91b72) (w 0x7e42c685c9130e 0x9741f081af0b3a 0x250c1cb844304be 0x113c308861302b6))) (q (q (w 0x2bc4ce80b1132a 0x25dc45680ad04c6 0x1cd436e879b0002 0x11243f087bb1bee) (w 0x21412f400180a6 0x1b6c47c40538c56 0x111c2ce85d6810b 0x2be1f089ae815b)) (q (w 0x1d0414d847b0c79 0x2f243d687af0d6e 0x8c40ef860f0bda 0x31f41e18047003a) (w 0x1ef43f0879d1a46 0x158c0a484111662 0x18a439d8bf28163 0x28c428185d90efa)))) (q (q (q (w 0x20adc3350a32 0x1d1421d41738ce6 0x7a63e2870e8397 0x20fac33b1bd5) (w 0x43c0c9428d8ce2 0xfac4d2429b8222 0x187426684dd0aae 0x27c43b5875b073e)) (q (w 0x154c26085008563 0xb3628a83108573 0xb6e28885130e25 0xe7c6d782b90999) (w 0x130403882b08573 0x27c43b5877b0572 0xc4620e85588573 0x286c18885550a8d))) (q (q (w 0xd1e1cf89f10ef6 0x205c05b80170561 0x2054088810f02aa 0x55c7538d85104e) (w 0xeee0ab8b828757 0x4441efc10f102d 0xeac41183eb8776 0xf7a1d5cea71b0a)) (q (w 0x36121efc1111706 0x20a21f5cea707d6 0x11f400083ab0ce2 0x208a1d5c3eb1046) (w 0x154c1ef81551a26 0x3a9c4f88b190ed6 0xeae6c283ab02ae 0x20c21f5c6690001))))) (q (q (q (q (w 0xf847cf80010cd2 0x208c40b8029088e 0x4441ef8155021e 0xeac41089f10ef6) (w 0xeae0ab8ea71b0a 0xa7c63f824d0635 0x361408a8ea687bf 0x337a208c3ab104a)) (q (w 0x23aa20ec37b06ee 0x2a8a219c82d018a 0x156a21bc39f08a2 0xea21dc539167e) (w 0x135c08483d1004a 0x19b4262803c8077 0x11562b1800087a3 0xc6a231c62f0cf9))) (q (q (w 0x18d41f5447b8e7e 0x12061258be288ff 0x39a258c7bf0ac9 0x18fc00040e78a1e) (w 0x13d605b84d68967 0x522289c7ef0609 0x85c4c8867308aa 0x111c1f0898903f2)) (q (w 0x13a47a844558766 0x21e43c784d70e6a 0x4a408f850b1bee 0x277c001892f17ca) (w 0x15664be83b3088e 0x17643108b03132d 0x98c2b785591aba 0x1154130825d004e)))) (q (q (q (w 0x11561d984450892 0x20c2e882410521 0x3ac0aa8aeb0ade 0xc3cb813504ba) (w 0x9061d98445000a 0x1a4c32686b1133d 0x1eec2e286390bb2 0xcb436e87e10f7e)) (q (w 0x414f85631c3e 0x33d4082867311de 0x111c1f089891322 0x267a2acc9090766) (w 0x4f409f86af059a 0x7e469380eb02aa 0x9044b38b8b026a 0xc48485590f2e))) (q (q (w 0xecc22383e1000a 0x3ac33d845481d7 0x28c19684c681d7 0x28c60c8b528147) (w 0x1614095800b000a 0x45c09088790f1e 0x4d634188ee8147 0x19dc33c824192ae)) (q (w 0x21e43c780a31312 0xaa2051c121022e 0xbdc23e80990682 0xbbc266836705f2) (w 0x1ba45108a490e6a 0x3443f78a450dda 0x111c47781af072e 0x1e3c4b3885504c2)))))) (q (q (q (q (q (w 0x46c028860312ae 0x1f9433b8879025a 0x22c44bd8cd70de2 0xaa612e8263062a) (w 0x1a943f281310269 0x264209ac2a9097a 0x456b89d319be 0x111c33a81af072e)) (q (w 0x262402881eb04c2 0x3ac09a8956859b 0x4d615482cd0fca 0x4d2154c71d0091) (w 0x8f46a683490f1e 0xb36051825d15d6 0x57a1a4c0a30269 0x1f9401380230206))) (q (q (w 0xd240ab878f0236 0x2bac6a682c70596 0xb341958261029e 0x58c09a41038146) (w 0x974081827b101a 0x17fc0aa40a38146 0x2154223844512ce 0x4a413080270056)) (q (w 0x28c43c86f10226 0x28e0688aae804f 0xe8c3a08b4d0395 0x5241048ca30e06) (w 0x40e36e879b07d2 0x24144fa8a5b1c29 0x2c643e88b9c826b 0x10420afcdf71bd6)))) (q (q (q (w 0x5c44204163818a 0x97611885e88413 0x230c14f82530fad 0x3d4c0328d8a84c3) (w 0xb1e2b5800084f7 0x2166c0d10609 0xabc00043498cea 0xe8e32d8000855f)) (q (w 0x222ac6590001 0x18bc33344c78c96 0x15ae31785708ab3 0xaca2b8c6450001) (w 0x18bc24942b38c5e 0x167632b80008927 0x1252246c48d0001 0x190c00044958c5e))) (q (q (w 0x170e31787268b77 0x19222f4c62f15ad 0x18bc16b45ed8c5e 0x17fe5b8800085af) (w 0x1242302c62f17c1 0x18bc5a544918c5e 0x18fe31786648c2b 0x356a052c62f0149)) (q (w 0x333400046438c5e 0x19263178cb28c8b 0x191a1d0c62f0741 0x18bc71946478c5e) (w 0x195e3178ef08c97 0x17ca32cc62f1975 0x18bc7d645f38c5e 0x19963178c028cb7))))) (q (q (q (q (w 0x2333c62f18ad 0x18bc0a641cf839e 0x19a63178c2e829b 0x2a1a300c62f0c01) (w 0x18bc63a46718c5e 0x19d63178c788ce7 0x233ec62f14f1 0x18bc11c40018a62)) (q (w 0x14c63178eba8473 0x1bf2056c62f0159 0x8ac4f4462f8c5e 0x1d1c3d281990b52) (w 0x2bbc30d841b0792 0x24b445887b90e16 0xd9a20dc26d12f6 0x1afc1988319044e))) (q (q (w 0x1cec17c82f705c2 0x27d448243198da2 0x264459689448b53 0x27c43bd896701d6) (w 0x19fe0018db481d7 0x3ac349cb1110a9 0x19dc336811313ce 0x28ec6a840eb8252)) (q (w 0x124a36dc967159e 0x136426b8109095a 0xbd47218b3d19b2 0x379c0fc86da8927) (w 0x1eec6fb8735097a 0x8c33f84930fc2 0x5540ab866d0056 0x4a400280ef0226)))) (q (q (q (w 0x26440b9867b01d6 0x20c14840058cda 0x336c6ae8445153a 0xac0e1800515d2) (w 0x4a4001856f01d6 0x312c002c0ef02aa 0x2e840a440eb8cf6 0x3ac0fc867702e6)) (q (w 0x1ed452b8a7307d2 0x65c0948ed919b6 0x160028121024a 0xc7a075c67b149d) (w 0x70e28c833b1c06 0x124e001821916a5 0x156a28cc4490ab9 0xbb233fcb0b0dce))) (q (q (w 0x390c3af42a98552 0x1b9e14f87de8db7 0x1abc35685f91a2d 0x158c6e846fd8356) (w 0x24f449f87038fc2 0x10c6c885c68e43 0x1572021c7e10f76 0xccc28b831f139a)) (q (w 0x240c4e98900863f 0x18645d586168e4f 0x240474f88d68e63 0x116470647419206) (w 0xeae0ba83aa8ebb 0x23da3c6c7c31855 0x23723c7c9051ca2 0xa7c7c847939ca2)))))))) (q (q (q (q (q (q (q (w 0x135c05281728f5b 0x1ec612c81da814b 0x2d223dcc66d11dd 0xe2427c47e982e2) (w 0x101c253860489f3 0x325c66786c89013 0x12441ca83e10cd6 0x23a433488db11ca)) (q (w 0x17143358cce8d93 0x2c1c54f85d907c2 0x1eec364838b094e 0x19a42f088e90fc2) (w 0x129e3dc88db11ca 0x2dec4738ccf19e5 0x202436e86590f36 0x23ac3dc803d11c6))) (q (q (w 0x21f45ee46c991ba 0x1d1c3d286c89013 0x238c25388dd089a 0x202428e852111b2) (w 0x157c22488eb11de 0x20f428b88e109b2 0x129e47288db0a1e 0x1abc364c32d1c29)) (q (w 0xf842e285d90c22 0xe2c3358491199e 0x182c46d88e51762 0x1f843dd88e90cd2) (w 0x237433485e111de 0x23942af84a7069a 0x143c3dc84d911b6 0x3d8441e851711c2)))) (q (q (q (w 0x347c0918728894f 0x5bc42f881b0fe6 0x2384253815d02d6 0x12420b5c83d0a2e) (w 0x5be1c783fb0a56 0x13640b58171162d 0x13643f4416b907a 0x5ae0b588f1107a)) (q (w 0xf5a253c06919c9 0x13bc477452b8cc2 0x1ca608f816a8cd3 0x1abc2a485f511d1) (w 0x143c16d88c10d6e 0x1f5458b83bf11e2 0x238c5ff8167137e 0x236c47288d91102))) (q (q (w 0x1dec6fb878509b2 0x11c7cf45f593e2 0x1e1c2fa88ee8fd3 0x27c406780c90ed6) (w 0x136401e847d0a56 0x19a42fac8e110be 0x16460080b29013 0x13ac1a8838f09f2)) (q (w 0x236c472850f11de 0x206c641803d02d6 0x206c0b084d9162e 0x300421680b29017) (w 0x13ac27385330d5e 0x69c02540b386a2 0x50435685ed05b2 0xd4440580b309f2))))) (q (q (q (q (w 0x5840b588db11ca 0x39cc40d8c83007a 0x2384404881b02c2 0x12e42f84d90e52) (w 0x27242248e511959 0x37e41b140b389b2 0x58646388b88283 0x235c5fd8dfd11e1)) (q (w 0x22e4099885e86c7 0xd9c7128e60885b 0x22c442a880d076e 0x2c5c39a892d12f6) (w 0x369a273ce7d1bee 0x20341fc89090252 0x9f473e81db10aa 0x1ca62978263050a))) (q (q (w 0x2f3a404c79d0fc1 0x6a452885fb0e52 0xa344534729925e 0x1ca4357823d1017) (w 0x383a394c3eb0bf6 0x208e612823d0352 0x208c417ce1f11e9 0x1ca4612832d069e)) (q (w 0x1e8467f84849047 0x12641c086f90ec6 0x1efc3dd8c09081a 0x158c58b83c50f36) (w 0x5c44e286dd0fc2 0x19ac7de8841123e 0xdae305836b1232 0x12164e28449192d)))) (q (q (q (w 0x1be613e806503b5 0x19341b5848514a1 0x13ec287852f1046 0x121639485fb0352) (w 0x1212429c46d1839 0x29442d988531cfa 0x143c411864d06d6 0x14bc2fd81a909f6)) (q (w 0xb7c31c436b8e52 0x240c6db8d231bf6 0x1b743df879b1202 0x355c2fe8e1f1cfa) (w 0x2b7c41785a30c9a 0xcb471782370bd2 0x1ca472985fb0d5e 0x189c1b58b210cba))) (q (q (w 0x17ec1b586af047a 0x190c1968e1e86d7 0x1572242c72906d6 0x143c528884102e2) (w 0xd3c24289089047 0xdae394836b0c86 0x2dc3ef829f1211 0xb740d3830f020e)) (q (w 0xf5c4b344858342 0x35fc38d876b0e53 0x121476a8c9b02c6 0x121616e803d02ae) (w 0x121238dc3551669 0x1c6c16b448586d6 0xdac1c585fb0c86 0x11ac14286288e37)))))) (q (q (q (q (q (w 0x15641ca86b31cfa 0x15662fd81a9034e 0x1acc417c17110a9 0x121438d85590972) (w 0xd5432144858bf6 0x18b411e86428973 0x12bc61d839507b2 0x2c842fd81a91782)) (q (w 0xf660d384850bda 0x12160d3834f0c91 0x76a1ecc5fb07b2 0x3ef419684d515c2) (w 0x23d414f86430bf6 0xf662fd848507b2 0xf6465582851015 0x90e11e824287b3))) (q (q (w 0x41c2568ca70771 0x38c0ab838709d2 0x3ef44e888f4820f 0x11b46cd81070eee) (w 0x2d1412181db08d6 0x6a473e8ee31732 0xd3c19681570bf6 0xc3c11b823d06aa)) (q (w 0x41e16e81a1034e 0xf64083864302e5 0x674088882e820f 0x15c417423d925e) (w 0x4e404282230492 0x24bc2fd81a9050a 0x41c38481210016 0x43c73e424382ae)))) (q (q (q (w 0x27f438442438486 0x90c11e810702ae 0xd5441741079ebe 0x5c441f4107820e) (w 0x2c6415c8346847b 0x5c441b8849109a 0x387c1f542439e9a 0xd3c1aa832d047a)) (q (w 0x200435742b9820e 0x2cc43ed8c6b1e8a 0x143c1218304861f 0x76c3578e8d05ba) (w 0x1d6477181570272 0x3a3467d830f0fc2 0x39f414280851732 0xdac08382b90352))) (q (q (w 0x922104c2090bf6 0x2e6402b890d1eba 0x1f847e087bb050a 0x3ef448f81770ac6) (w 0x191400489150cd6 0x16cc42940578bf6 0x90c5e18d568487 0xc12121c5fb0352)) (q (w 0x1aac326893b08fa 0xb740bb87f5053e 0x2fac08985fb0c8a 0xae402b82431e76) (w 0x15e083836b0412 0x2f0c48a8b2d1f79 0x6a459887db1f7e 0x355c287836b0bf6))))) (q (q (q (q (w 0x11240de41078022 0x3f46ab8057020e 0x3f602b8d570a1e 0x41e4848e3f1311) (w 0xf2104c0fd0971 0x34c401e424982e6 0x214c4a281730b46 0xae616e82851732)) (q (w 0x389417b8e3f0e5d 0x395c406831304d6 0x1cec386879b0572 0x262472580490dba) (w 0x25ec458892f1322 0x6a43478c5b03b6 0x3f409b8057044a 0xd542fd82090002))) (q (q (w 0xae4104828c8573 0xc3e17b872e8573 0x18942d188090b15 0x368c03289450642) (w 0xb1c2b08989101a 0x9f474d81db15be 0x16fc0428fbd050a 0x6840d382dd0572)) (q (w 0x82400080fd0352 0x2182000c5fb06aa 0x271207ecdab18fe 0xccc70f41a18d26) (w 0x1e9c34c8c2a834f 0xbe437b86c70f86 0xcb4388420985ee 0x221410488391bf6)))) (q (q (q (w 0x1a3c30588f511fa 0x1e6c02b85fb044a 0x382213ec6dd0f7e 0x350c0db82b984ce) (w 0x20e451c81db036e 0x1e6c112860b0ebe 0xb7c6a142c78dba 0x63414b82c70412)) (q (w 0xd3c355864d0c72 0x894347860b04fa 0x1efc3cd80570bf6 0x10c4462427d8dba) (w 0x16fc16a8f311f7a 0x20ea163c5fb0352 0x24fc16ac6891a3a 0x248c2fd81a90022))) (q (q (w 0x17f437c88068627 0xc4c49185fb0e22 0xd3c35786ab0cba 0x17ec13e85631b6e) (w 0x9f61b585e9058e 0xc4e2fd84851211 0x257c2a28a63154d 0x4416a893c868f)) (q (w 0x1abc355850f068e 0x24044c1891f069e 0x6a418982c704fa 0x9f62f4836b0bf6) (w 0x224216ac1a71099 0x69c13e43138666 0xd1e2b1884e834f 0x190c32682c71601))))))) (q (q (q (q (q (q (w 0x822163c5fb0d56 0x8dc6fd8adf068e 0x20dc42482c7065a 0x1e6c3df82d5034e) (w 0x17a413e829f0dba 0x15c112868f0c16 0x190a0d3c36b0002 0xcb444842378cd6)) (q (w 0x12436881a7046e 0x69c33584851212 0xfac40581a78bf6 0x139c01e4237834e) (w 0x15c70a427d82e6 0x9f202bc23704c6 0x98c205850f044a 0x1094314828505ba))) (q (q (w 0xdac35584b50a6a 0xcb432280010d5e 0x60d385fb00ae 0x7e175801f05d1) (w 0x15e004800f1dd1 0x2cda0d3c15d0f45 0x47c6cb423788c2 0x239c22183e11c0a)) (q (w 0x8dc2f088e902d6 0x303427188e511b6 0x8de26c8bfb11d6 0x9f626c8bfb09c5) (w 0x9f45458119149d 0xfc2142c16b023a 0x333c38185c5040e 0x47c46b828511ce)))) (q (q (q (w 0x23a42ed84fb02d6 0x1ea447288db0bc2 0x116438987511662 0x272458b84150a36) (w 0x238c21884d917f6 0x333c3b4428591b2 0x23ac5a385ad1c6a 0x9f446e85e1050a)) (q (w 0x236c47286dd0f36 0x13643ea88e10d1e 0x454554428597f6 0xf40b588e70c3a) (w 0x2ffc275866b09b2 0x1f5447088db11ca 0xa1626c8bfb050a 0x37945ef84770efd))) (q (q (w 0x19ac46c88e311ce 0x5ac09b84d9089a 0x13ac01e8bff082a 0x2382163c8e511b6) (w 0xf413e85e1169e 0x237446d88e509d6 0x1b745248285058e 0x2fec26c8b171392)) (q (w 0x239427d8c9085ab 0x11dc2528c0885d7 0x1d1c23e81e8868f 0xb5466783470efe) (w 0x4dc46c88e308b2 0x272458b841502d6 0x1b743df84d917f6 0x239446d84eb007a))))) (q (q (q (q (w 0xe720f4c66b050a 0x333c1a3877f078e 0x7a44758bdd05d6 0xb1c46e866b11ce) (w 0x13ac01e828511e2 0x239446d88d911c6 0x105413e816b026e 0x13645fd89c9162e)) (q (w 0x7a636e879b1492 0x23ba13ec47d0751 0x44c2fa41e983d2 0x14cc1a886af0cb2) (w 0xe3c1c484f702d6 0xb14329428583d2 0xb16151863b1bd6 0x1b7c16284a301a9))) (q (q (w 0xefc3a387130f8a 0x11f429685110042 0x29244e48b170a56 0x348206ac6dd0f7e) (w 0x23a46cb83e11c0a 0x354470816f0922 0x13dc07c828511ae 0x220447184d9007a)) (q (w 0xe3c1c48bfb11b2 0x23c429988b90816 0x2ca06ac1e902d6 0x1abc1a98a03050e) (w 0x113c4758d570bf2 0x7a40b5853317f6 0x3563dc80d48167 0x23840f48b370f25)))) (q (q (q (w 0x272422480d50faa 0x333a142c4d917f6 0x7a42b08bd7181a 0x136406a87d511c2) (w 0xb1e14288eb17f6 0x23a46068bf511cd 0x1ea436e87bf0f36 0x370c3d282c71662)) (q (w 0x237422683810ec6 0x238445c8285046e 0x146c47189c90faa 0x3545fd84d9162e) (w 0xb1e46c81e90816 0xb1c1fd85f1085d 0x237422887f300b2 0x112414288eb046e))) (q (q (w 0x2c5c4e488e10a1e 0x5ac5fd84d90faa 0x16606a88b903d2 0xe2427c866d09ed) (w 0x17d206ac1e9071e 0x272422481e9166e 0x237433484d917f6 0x2fec26c89c908a2)) (q (w 0x5ac06a817f0fe6 0x474527404b8096 0x5fc63d80d58232 0x114447587f30506) (w 0x2fec4e484491ca2 0x2cdc46e417f89b2 0x13dc02c816b02fe 0x11240f4838f0712)))))) (q (q (q (q (q (w 0x5fe26c8bfb1392 0x324389889f1f3d 0x14ac28883bf0042 0x1f6c0bf88e10f0e) (w 0x1b7459889c91492 0x238c26c803d162e 0x102c5fd88d91102 0x23a2010c85f03d2)) (q (w 0x141461a86350292 0x11c3f988dd0646 0x28bc02f8069008a 0x1da0bfcb310fb6) (w 0x1b1435b87fd0c3e 0x144405e80b902fe 0x238c58b89c91682 0x206c5fd88d91102))) (q (q (w 0x12c46b802109de 0x13640f4824b10be 0x39b4478404b80b2 0x2c6c03480b30d8a) (w 0x5c56380b911ba 0x220447180d502a6 0x217c0f4816b11b2 0x238401084ef1036)) (q (w 0x13645fd89c90096 0x27c43678df70f0a 0x164099802191de 0x7e462782e88097) (w 0x288444888c306ba 0xa7c5988a2f0dba 0x2fec36088dc80b3 0x2e626e8af48167)))) (q (q (q (w 0x42a05ec3310ac9 0x24bc0c8402f805e 0x19ac0e681250242 0x2ec4b340d593ce) (w 0x264459887db0252 0xf433580d5128a 0xed45f2410b8cf2 0x19ac09281290de2)) (q (w 0x3560ed80d50216 0x14fa085c6cb13e1 0x24ea0b5cdf70f0a 0x11f470f8f990d2a) (w 0x52c1ab417f853e 0x160c35581a90356 0x29720a5ca470b02 0x37ec58b81e985ea))) (q (q (w 0x291c287832d0afe 0x1aac1a8884b02e2 0x52e0a585810b06 0x6a40d581a51a99) (w 0x146c3ae414b8296 0x13644ba855b1392 0xbdc131868d1a6a 0x37ec70a878505ea)) (q (w 0x15fc2b985831bee 0x52c45b89171136 0x23940d481a50356 0x7a43af42378cde) (w 0x34d422482631392 0x16042bf85830c4a 0xa162ed870283d3 0x35740ed826d13d1))))) (q (q (q (q (w 0x7a44ba828512e2 0xcd447f866503f2 0x12411b870d065a 0xfac45b85810afa) (w 0x6a43358d9f0296 0x19bc47281ab034a 0x43c4f9414b92fa 0x212c6ca8d1f0222)) (q (w 0x6ac781817102ee 0xe440d481a5071a 0x52e0a5891b0726 0x19bc0a584f70619) (w 0xe4c1c6897d0cda 0x696115820c8297 0x12520d4c45d0c45 0x13220d5c349025a))) (q (q (w 0x1dd457941e98cc2 0xb1e4018904846f 0x1b745248c9b0991 0x3cc33781311b8a) (w 0x134c0508473016e 0x66c3378d4c81e7 0x3941bc819f033a 0xd22072c0a101e6)) (q (w 0x28426980f3892a 0x42a072c0e51402 0x6ac6e2839708e6 0x39426880a1016e) (w 0xbae1cb810a85ab 0xe5c239810b142d 0x394268802905aa 0x111a072c0b70142)))) (q (q (q (w 0x28407b80290a16 0xf8456942d581ca 0x39407b8029088e 0xfac4b380a108e6) (w 0x134c05082d5092a 0x3de2688c3c81cb 0x2846e281ab0951 0x319a0d5c0e501e2)) (q (w 0x3b405083790c06 0x125216ac0e501e2 0x2840788349024e 0x5d44e4430d81ca) (w 0x6ac07283dd09be 0xd3e224830d068f 0x108a079cdd501e5 0x2c94044808d02f6))) (q (q (w 0x117400a84450886 0x66c3c88789068e 0xb541a7830d033a 0x3b407080a106f2) (w 0x3b418142d581ca 0x326a181c0a101ca 0x5dc224855f0cde 0x157a186c28f1ec2)) (q (w 0x11a477c87e70eca 0x2dc07984730892 0x6ac07880e10142 0x3ce072830305aa) (w 0x3c418180e10619 0x5a2078c0f301ca 0x1fcc470883d0a2e 0x133401e40f391d6))))))))) (q (q (q (q (q (q (q (q (w 0x11cc05b839709a2 0x142c28288988357 0x284239844707c2 0x27c43b5877b0356) (w 0xfac64d41ab81e2 0x7a407280df01de 0x3c401e8473016e 0x28407280ef092a)) (q (w 0x6ac01484470a16 0x3c407b80f48053 0xbac61e40a18052 0xf40148473016e) (w 0x3c407280a101c6 0x28613d8c7c8053 0x2942072c14b0729 0x52c52f40f18296))) (q (q (w 0x3de0a589da81eb 0x1a006c14b0019 0x52c5d940078296 0x7a60a58bb08357) (w 0x14a213dc14b17b9 0x52c5ff42d58296 0xc0e0a58bc285d7 0x2a7a186c14b15f9)) (q (w 0x52c19043478296 0xd3e0a58d608643 0x361a1aac14b1789 0x52c7cd43578296) (w 0xe1e0a58faa8703 0x6b21c6c14b0eed 0x52c1e641ad8296 0xe4e0a58e9a8723)))) (q (q (q (w 0x28fa1cac14b13c5 0x52c026439d8296 0xea60a588c4809b 0x358a1dcc14b1a59) (w 0x52c46743c78296 0xf660a5883a879b 0x25321eec14b115d 0x52c16743fb8296)) (q (w 0x10560a58ef4859f 0x792211c14b1a71 0x52c04241e58296 0x52e0a58822810b) (w 0x2faa212c6771311 0xb8c3af442f806e 0x243c0688e2088d7 0x11de335892c88db))) (q (q (w 0x2a22242c3351121 0x30a224ac37106e6 0x225424a439d873a 0x128e1f5892c892b) (w 0x5dc3af44a5892a 0x18ac13182830fee 0x23cc10b8d5d0c12 0x11dc25185e9094a)) (q (w 0x125434588f2894b 0x129423b84a30bd2 0x6dc404858e894b 0xdb425284a9917a) (w 0x129623b891d06e6 0xb8c257c66d1c41 0x24b436e879b0b1e 0x11dc48e837306da))))) (q (q (q (q (w 0x163a252c4a50cc2 0x5243cd81f9189e 0xdcc1b7836d0dba 0x11dc48e84a51242) (w 0xdb423b891d0952 0xdb456c447786e6 0x19ac48e44a586e6 0x24b436e879b094a)) (q (w 0x8a445f44a5917a 0x2edc70385ce8953 0x125447944b987fa 0x13266a28346892b) (w 0x18f449682e5095d 0x29243cd87bf0b1e 0xdc41b9836d0dba 0x244a172c91d0946))) (q (q (w 0x335c3998505025a 0xdb61b8836f042e 0x2bac33a8cd30019 0x335c3b987331262) (w 0x5243f081f90f76 0xdcc1b7836d1242 0xb9423b892505ba 0x3625289f10ef6)) (q (w 0x3414988950c79 0x3624a837106e6 0x218c09185051225 0x1dac1b8836f08da) (w 0x3433b89f10ef6 0x36172828d05ca 0x7a2172c66f1259 0xb9446c436d8a4e)))) (q (q (q (w 0xccc18e400d801a 0x1074095819085cb 0x18a21b7c1c91b9a 0x112c2ae4371871a) (w 0x11b64f38f6a86e7 0xff422384cf01e9 0x1dc46338f6a81eb 0x122c1a3447794e6)) (q (w 0x11b4539449581ca 0xaca0c8c7710322 0x142435742c98592 0x128e2348a9a88db) (w 0x2f22252c1770ff1 0x12be118826d04ce 0x2c5c4e485171e8d 0x37dc39a89fa899f))) (q (q (w 0x150424f841a89a3 0x23bc17c8b8d089e 0x286c3f08803057e 0x106e4a284d113e2) (w 0x34038806b0d6d 0x106e20d899689a7 0x343fe82ff0d8d 0x139e33788d689c7)) (q (w 0x2b7a274cbbd1775 0x15444d2421b8436 0x3a0445044eb89fe 0x1f9a27bc189031e) (w 0x13e66308d4908a2 0x11340348a9305b5 0x13fe00689c9162e 0x154416d83c10395)))))) (q (q (q (q (q (w 0x13a4167450b801a 0x1c1a78cd2859f 0x146e2d48dfa89d3 0xa6411381dd1d05) (w 0x37ac40c851b026a 0x21d44b988a91682 0x3452d85a9120a 0x1b8c0d787d6826b)) (q (w 0x146e2b1898c844f 0x3a2c3758a2f05c9 0x27bc75a855a85cb 0x14a654881da8a4f) (w 0x2a02293cec90a4d 0x3435e4533801a 0x151600686c28a6b 0x1dfa2acc00d0d89))) (q (q (w 0x343a34573801a 0x15fe00687128afb 0x1ada2c0c00d0e91 0x3435d4583801a) (w 0x16b60068bd48b53 0x2e3a2d9c00d1815 0x341fa45e1801a 0x17b60068bf687eb)) (q (w 0x328a2f2c00d0bc9 0x340d945f1801a 0x17d60068ba88367 0x372a2fcc00d18c5) (w 0x3406b45fb801a 0x17f60068a9281af 0x17aa301c00d0e7d 0x3472f45eb801a)))) (q (q (q (w 0x188e00689c28c3f 0x33ba270c00d09c1 0x341734625801a 0x18ee0068a1c85cf) (w 0x1392322c00d1455 0x341db44e5801a 0x1de0068076876f 0x39b2054c00d0151)) (q (w 0x345ca4649801a 0x196600687fc8ca7 0xdfa0ecc00d03b1 0x34058437f801a) (w 0x40e00681028163 0xb6a23dc00d08f5 0x3404542db801a 0x76c7ad82a8801b))) (q (q (w 0x15dc0ec408b91d6 0xaa677e8eea83b3 0x3e4206ac00501a9 0x3242ac46618546) (w 0x12f435c46698032 0x19e476b83ff0006 0xffc6c74689825a 0x385413b880c8d17)) (q (w 0x15bc52c8c5e8d27 0xffc00187cb03d6 0x167c57b456f8d12 0xc2b786b9088e) (w 0x292c3f7456f87fe 0x2c346a7459f81a2 0x21ea34ac04f07fe 0x201234cc8350bce))))) (q (q (q (q (w 0x1844038f5313a6 0x5cc24583470d32 0x1ae41cb84490642 0x111c62889af0886) (w 0xffc00780031e0a 0x1a54093811d0d12 0x1a92359c56f03b6 0x17741f846b782e6)) (q (w 0x15644f081490eaa 0x23a44758d9711ae 0x3440648881199e 0x23c235dcb310f52) (w 0x1b4408e8a8f01ee 0x1a54344812d0092 0x274a35ec56f03b6 0x6dc2ac85a51d9a))) (q (q (w 0x241448088850e82 0x3dc4c946c18f5a 0x240c427829f16b2 0xf435e80c70d82) (w 0x1b443cd80190d76 0x1adc02486dd1682 0x47402084fb0862 0x1a54359856f03b6)) (q (w 0x237a07bc689025a 0x180c38c83a50032 0x1dac134803d0d7e 0x5cc15d829d045a) (w 0x2d444e889f118fa 0x21d410181b70f5a 0x2164439887110c2 0x9a627d885f10da)))) (q (q (q (w 0x6dc36082a105dd 0x984480890300da 0x1b743cd80490e3a 0x1adc34584bd02a2) (w 0x1acc13480f717f6 0x1a2402084310d2a 0x49c096856f03b6 0x9840ae883e8083)) (q (w 0x15bc0ed811d025a 0x1f2c01e8bfb01a2 0x3de34483ff0082 0xd1a0a8c28d0081) (w 0x296443d856118e6 0x1b7443981f50f7e 0x20d443087ad053e 0x3c5fd815101ee))) (q (q (w 0x4b408e856f03b6 0x1a241ff89af024e 0xd1c3c5887a81ef 0x176444a863d08e6) (w 0x21cc52c85d30ac2 0x76c00787ad053e 0x11244d7804f0ade 0x1a2442f80f70886)) (q (w 0x218408e883507fe 0x104146812d024e 0x235c576881882bb 0x11cc2e1859f1b2e) (w 0x2c007834701e2 0xe5c4d7856f03b6 0xf40ae80f7088e 0x1a241ff80410f96))))))) (q (q (q (q (q (q (w 0x2062005c12d02a2 0x20f446b88f10676 0x2c34181db1b2e 0x3dc096811d0ade) (w 0x1043e5803d02ba 0x2962005c68907fe 0x104223800b0b32 0x374c762400b87fe)) (q (w 0x2e2400581970016 0x137426d85728083 0x1d644e289bf17a6 0x3de6fb87850fc2) (w 0x21ea0a8c0690ab1 0x8ac2f8415d82ce 0x7d61f48d510b8a 0x348a130c6e303b5))) (q (q (w 0x3acc21b42699012 0x256441980c512b2 0x124c0938cec8577 0x27f40aa80db1466) (w 0xb742c2806503b6 0xe7c2288745134a 0x25a219dc2bb12b2 0x11440bc885708be)) (q (w 0x9cc74483b687ff 0xf946fd89c904de 0x22d44bf899307f2 0x2712139c90b08a2) (w 0x137426d85ed081e 0x25641cf89a512fe 0x299c13985bf1392 0x26941ff84fb0252)))) (q (q (q (w 0xcec0bc8857073e 0x1d144ac84510576 0x16e447842739d4a 0x2f4c1db427384e6) (w 0x32c26185ad0577 0xc7417a8ab28677 0x7b40d643ff86ca 0x1eaa043c25f010e)) (q (w 0xb845a041ed87da 0x1efc104425f9bd6 0x1d7c2b183310f3a 0x2ee470a87e10dba) (w 0xb864548973131a 0x3b6221bc5830d7d 0x27e476c456f99ba 0x303a2b9c11113fa))) (q (q (w 0x4444fe801501b6 0x5673e8beb02ae 0x28ca2ccc16710c1 0xd7418d459f8b9a) (w 0x12451086d11afe 0x88a2dcc29f0dba 0x19ac497422397c6 0x1c0a2e6c1930b87)) (q (w 0x189c49340b18162 0x8ec63e85a30c1e 0x87c731870304d2 0x6dc0c981f90f6a) (w 0x76c2e68783149e 0x8b41d584e28ba7 0x14543e9869f0c9e 0x37dc3e8874b030e))))) (q (q (q (q (w 0x2e9455244e3902e 0x226427180c302fa 0x29cc7b78d8d0252 0x27c463e876b103e) (w 0x76c0db8a131466 0xddc0cb85cf0bb2 0x76c1368c7c8187 0x30c3c881db036e)) (q (w 0x1e0c0fc8a4f0ba6 0x64c1bb82230b9a 0x36647cc40c3832e 0x3ac44c8a170226) (w 0xb7440f8f6f0252 0xddc0cb82230186 0x249a061c1db0326 0x2de42d184490c5a))) (q (q (w 0x3ae1f48d31087e 0x22640758173142d 0x1f843ad879d0252 0x398c11d8f6f13e2) (w 0x293c0ed87b5043e 0x64c1bb82230692 0x17343c180c3032e 0x3dbc0ed40eb8862)) (q (w 0x1c2c3f0423b8862 0x284c769879089c7 0x131a2e9c377032e 0x14543e9864d0652) (w 0x226427185d31466 0x173c2ec823b0252 0x6dc1bc81f901d6 0xddc1118349149e)))) (q (q (q (w 0x1e0c06181970326 0x2432061c1db0b9a 0x64c06180eb903e 0x3ae07581928187) (w 0x2bd2111c5531f31 0x227426e823b89b6 0x1dac3f1847d084e 0x24ba1bcc9f10ef6)) (q (w 0x138e0c9842787d6 0x2bd43e2809b0589 0x136c275857d086a 0x2a9400c8f7909ba) (w 0x285c1cf87e308fa 0x1d6c3a581870cf6 0x1efc4f8877b0ed6 0x230c52742c58dba))) (q (q (w 0x248c10b8a35058a 0x1f843c287bb1e02 0x3ac0fc84e31bee 0x30c44c85cd0f06) (w 0x230c21342c58326 0x7e45278113146e 0x11f41a444278326 0x19ec50b839f0216)) (q (w 0x17343c180eb084e 0x2e941628eff1132 0x64a213c2c502ae 0xb16162842700ae) (w 0xdfe1a2837f1c29 0x10d449384890b91 0x143c0a585410892 0x1eec1bf8933147a)))))) (q (q (q (q (q (w 0x7e44f887e11436 0x1d2c0c387a30706 0x1fe402b841d0f6a 0xb143b880c300c6) (w 0x13ec513819301d6 0x167a02bc2c5062a 0xb1451e812f0a5e 0x15c51a81f90326)) (q (w 0x30e0d789d280af 0x1e8c0a5c3331031 0x4a451a81f9022a 0x4ba02bc2c500ae) (w 0x3962097ca3d0a5e 0x3ecc47541938432 0xe0e0098056858b 0xd3415f83c91a7d))) (q (q (w 0x1cd43c2836706d2 0x10d61968c5c884f 0x2a2244cae903b5 0x27145c88e150dca) (w 0xfca271cbe9162e 0x2ccc58c80470906 0x1dec44789471b3a 0xc0c37e43f393e2)) (q (w 0x388c23544eb86a6 0x17362c182da8b3f 0x180a06cc5a901b1 0xc7440c81fb0402) (w 0x1d322e9c0490da2 0x19b47af45ed8b52 0x3ba21ddc3bb0c07 0x3b8c1dd8119023a)))) (q (q (q (w 0x49c08a8efe823b 0x4761dd811d0246 0x110a1ddca671c3d 0x28546cd4395872a) (w 0xeac634462782ae 0x44408e8c0f01c6 0x18a44e740e38c4e 0x2d140ed411d84c6)) (q (w 0x387c1ae86e68c4f 0x1a265d781da8c5b 0x1602071c0e30c05 0xa0c0ed46038d8e) (w 0x1a560ba84108d17 0x2e0c087866d0fc9 0x1782359c11102f6 0x57c465844d0942))) (q (q (w 0x145404d87d51c4e 0x2cc452987dd066a 0x1ed235bcdf70e6a 0x347c08886bb821e) (w 0x7ec16f831a8d7b 0xd7426986bf02b2 0xb7e38682f905ee 0x3cf40b886bd109d)) (q (w 0x55235ecf411e8a 0x168c61840298052 0xefc2af46c19276 0x147c2fd83b70996) (w 0x6c00e89d28bf7 0x761be83f08037 0x3e0a1bec29f05dd 0x130c2d643f183ba))))) (q (q (q (q (w 0x36b40ed46c38192 0x83e10781da8d8b 0x1d820f9c1f303b5 0x11fc17746cb8ac2) (w 0x239a23fc1b71c5a 0x1b7e46e88e10fc6 0xd9a0dfc331037d 0x26c43f746e38662)) (q (w 0x9660ed82590dcf 0x264443c8b131289 0x202471646f992ce 0x1c4e0d782ec8dfb) (w 0xefc13e873d05b5 0x2c5c4e4876b0a5a 0x1f8c435427d93e2 0x1c66434887110ce))) (q (q (w 0x100e5a08d7d0805 0x314524852b1651 0x76a295c6df0dba 0x16d40ed46df9416) (w 0x1c6e2a485828b6b 0x2f4c22684a71b5d 0x27240678a490eb2 0x187436e87e1162e)) (q (w 0x337c0ed44a7873e 0x1f745b08f9e8e67 0x224239ec9f10ef6 0xc2460a473f86b6) (w 0x1ca652487288613 0x175a05ec0bd06cd 0x1d16009837700ae 0xfd21bec0d106f9)))) (q (q (q (w 0x1504227839f17a6 0x136c26e8e1287eb 0xe7c2a0844f0e8f 0x23dc47e878f16f2) (w 0x21ea3a4c9051202 0xeda3a6ca7104b6 0x9f45a087dd0cd2 0x19a609687e484fb)) (q (w 0x34444084a711b9 0x2d023a8c0d111c6 0x1d7643887559bbe 0x1d8649e8e511309) (w 0x130c36182bb0a81 0x2514458897b089e 0x37dc3c289971682 0x274a15dc9f10eb6))) (q (q (w 0xfa45bc46c39c46 0x265c4b389451322 0x324067871a8ec7 0x22c423e8e4905b6) (w 0x259c4da88791322 0x100a16dcdc509ba 0x15dc2bf471b8ea2 0x158c03785890b06)) (q (w 0xfd45e9854d07da 0x13dc2a0839f16f2 0x1ef4162867c8ecb 0x1d443b0467d9662) (w 0xd7c18d47518806 0x30fc478435f853e 0x1fa413e476992d2 0x1ef473c89f10ef6)))))))) (q (q (q (q (q (q (w 0x1ef411c847d1662 0x51213ec03d1662 0x339408547758fde 0x1dfe2ce83208eef) (w 0xd4e22a83531899 0x26443c5c44f087d 0x25144b389971312 0x36bc1cf83108f27)) (q (w 0x259c4cb8989089e 0xa0c1b84311928a 0xf6e0c183da86e3 0x25123d1cf4b0d31) (w 0x1bfc00f47a78a82 0x15a42ac8794803f 0x1e561318bee8dff 0x21522a3c5471389))) (q (q (w 0x1f6c4b385470a2e 0x1eae0a78ee31662 0xd5431f81a30511 0x17bc3218085189a) (w 0x355c54b8d5e8513 0x143c7cc842a86ab 0x17bc16785b106aa 0x13fc2fe850a86ab)) (q (w 0x1a44bd88ef1322 0xd543ba842a89ff 0x1b3c59887db0862 0xd563d5867913e2) (w 0x1f6c1aa8e190a8d 0x53c7af89671662 0x13fc2a343559ed6 0xa321d6cb41075a)))) (q (q (q (w 0x12144cf435586aa 0x19dc13e442b91de 0x19e41aa827d8b0a 0x12161278e1486ab) (w 0x59c4b383550519 0x9d42fe86be86ab 0x2d04198832f008a 0xa7c6f58b510c8a)) (q (w 0x25ec45888ef132e 0x24244a2835509ff 0x10c413e43558cf2 0x59c4b3867906aa) (w 0x113c213861a84fb 0x9f613e828c86ab 0x109e2bb85790c2d 0x186e225851f0ab9))) (q (q (w 0x1b1c31fc4e10c91 0x1bbc17ec61b05fa 0x151438247ab8532 0x251a3ebc20b0f97) (w 0x16c46a647e39bde 0x23bc039836b03b6 0x16bc0788bbb128a 0xdae0a7812f0bde)) (q (w 0x23bc2d7cdef133d 0x3b04484836b0b63 0xd521b5c27d0cf2 0xcbc6fd43558f6e) (w 0x1b443de873f0aca 0x124598827104ea 0x23bc4cb829f0c8a 0x161433c897b1162))))) (q (q (q (q (w 0x1a3c484836b0b7e 0x19e42d8436b928a 0xdae146836b1212 0x18ea3f3c61b076d) (w 0x9c413a806900de 0x1b8c1aa46458c8a 0x351416a43558e6a 0x371406882e510aa)) (q (w 0xa7c4ec80410cee 0xff4497890911de 0xa3413e836b0cf2 0xb562f782d684fb) (w 0x265a13ec16704f9 0xc4c42a42e58f4e 0x2702189c90911de 0xc6a1b5c5770af2))) (q (q (w 0x1fbc6e246e383fe 0x23bc4f886cf0cee 0x1a423f4c1670cf2 0x37dc39a833304be) (w 0x1a7420b85e084bf 0x1f4419a89c50a6e 0xce436344179bee 0x3b4c45445e18bc2)) (q (w 0x31c2ac46918312 0x76a3fbcb41019a 0x10c39047f98846 0x259c05d89448087) (w 0xefc73c85cc8177 0x1dac296847d00ce 0x2c5c36e87bf13e2 0x2ec4c843bf9392)))) (q (q (q (w 0x37144f8877b0177 0x19ec3f485e9059e 0x23841d688dc8a5b 0x2cc43bd87a90a5a) (w 0x1fa42f482cf13e2 0x385418585968a5b 0x17bc21182630506 0xc2e3f485e90cae)) (q (w 0xa0408c8cd500ad 0xc2c2978bbb06ae 0x17bc0c9821115be 0x64e3f485e90cae) (w 0x1abc185c32d1031 0x64c0a5883d0a5e 0x17bc56f81f91212 0x64e29687e90bd2))) (q (q (w 0x194c2b1840d076d 0x25ec4c48855094e 0x1e6c27b8df70f0a 0x1a42ac89910dba) (w 0x13dc5a080cf0192 0x19ec6e286dd0f36 0x1fa459887a9128a 0x1c1c38145cd8326)) (q (w 0x24fc49e82030ac6 0x11cc36e87bf00e6 0xcb470b4707880e 0x13ac35683b90ffb) (w 0x19ec302838b0956 0xee629784071aae 0x14bc1dc870703b5 0x24240a7812f0b9a)))))) (q (q (q (q (w 0x1fa429685f30326 0x230c484419391de 0x17a41dccadf03f2 0xc4a255c1930fd2) (w 0x13ae02486d105ba 0x259c4f8877b0759 0x2cc43d4894505ba 0x15f430f8372875b)) (q (w 0xdce19e81990d8e 0x101c23984130c79 0x13aa203c6dd0f7e 0x242414f84070a5e) (w 0x64c25583ad0be6 0x2f9c17941938fd2 0x108c149826304ae 0x1cec36880b70646))) (q (q (w 0x3e7c23e877d046e 0x19ec6e2896703f2 0xf842f7865715be 0x23bc2f48a1307fa) (w 0xe2c21e8afa846f 0x143c23982d509ae 0x54c68d8505016e 0x371439586cf0ef6)) (q (w 0x2b7c0fc8a2d0646 0x17bc4eb827b07c2 0xa7c2f48a130fe2 0xff4484823712ce) (w 0x64c3f485e91426 0x9ee5628494846f 0x5242e282550c49 0x139216acb410032)))) (q (q (q (w 0xb6c00683c9097a 0xe5c4e484970b12 0x110c22384490642 0x1ea416a83e107de) (w 0x64367877b0f36 0x158c36e8b310fba 0x26244c88b4113e2 0x25ec4588967125e)) (q (w 0x1a3c30587e9029e 0xb5648482370326 0x21521d6cd0503b5 0x2a5c131852f07f2) (w 0x70462d8d4d14fa 0x17140fc8abb0bb2 0x2daa1e4c9910292 0x1e7c3a98397003a))) (q (q (w 0x11c2c18535088e 0x37145a080cf0192 0x10c430583e104f6 0x25ec0a7812f09f6) (w 0x7636e879b1162 0x8242978b051bf5 0x7fc2ec88ef0626 0x740a485c50792)) (q (w 0x1e6c3df86d10f52 0x158c36e80491662 0x25ec45889891322 0x17cc305868f0fd2) (w 0x64c11b890905aa 0x3b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139104395567159),(2,118210050777247),(3,98967590600839),(5,14698537099),(6,2028461336663004930983957629059078),(8,1139547611097399374),(10,84122303471632),(13,63229100089351),(14,76473708761155627733221407),(15,421967084667289578646179748031015021772834),(16,977381185301667894),(19,1117006519592149162),(20,116012369576095),(22,113811735502881),(23,65288783381669163635449991),(27,6899870500373311791134),(29,4381532852081048213366829793575056),(30,14362787926),(32,8670960626971927199878),(33,579425459663894030720105799722),(36,432),(37,119309226369078),(38,626472924402877874437281423513),(41,8892267506062165672111),(42,76473450479735695975235728),(43,94018043199622),(44,788193160668307489),(45,8633913992795529773191),(59,23575750736072334194589702),(62,190229135728731),(63,8855148803290573307934),(64,66498631664601462463430801),(66,1139543212648005808),(67,460569009612024922586586726546),(69,72544035498902454085812246),(71,8633923006042299809964),(73,7159938205905548295119050396401693),(77,68725584298016),(80,69520835506133846121111594),(81,62675854024727),(82,995414279334707350),(83,3394610785512663367712),(84,386577386038335467288713041540026365902877),(86,8670902070828439232627),(87,13893181515),(88,20605366676720917908702815054700265506),(89,1080977172481114166),(90,16442949781),(92,16617195866965004942089304557700136966),(93,104581234035688156947177559),(94,276896101591515616694892392410383884088276972963381280),(95,30238717501465),(97,752164366870962246),(106,8523238031402069811246),(107,1823983689890258962),(108,212942008510136900825406062598),(110,7932973744041330139274),(113,1761313),(114,116561924391106),(115,1032518461565267796313330114615),(117,770195809891303502),(120,1139532216458084546),(121,871582331249684748320582844448),(122,1139539913039601871),(123,20605062398482065356831346475011399708),(125,819742553893027894),(126,767579045237236939775961128998),(127,1035927981263085614),(128,8486484158686758821927),(129,9774940824157369249809953751065154881345405730826),(130,1053944579668435079),(131,747790745615525795312550936623),(133,47834259308566),(142,1062963870932803631),(151,1139531115335729310),(152,963884132261617799),(153,100067303481398),(154,72542412077327681185513490),(156,72844938756699913473695889),(157,32989040082969),(160,4026990640),(161,1139540460647653546),(162,856725237389638863760793460790),(163,1585335794418778144),(164,58830449360938),(165,3959767069),(166,856725237389638850566653927454),(168,15089792455358753685510),(169,157232310509590),(172,7870322672225898957079418149060642),(173,596749967690269139897831129117),(174,138549069316129),(175,4612203982968177786939),(176,927841590474686518),(177,684594975807381527),(178,50582836731921),(180,1585329197415661585),(181,76171477148609492753768480),(182,32438814482449),(183,9335110967620351402099),(185,1761394),(191,4612203982418153529399),(195,80273610948643),(200,581894085302017843205927682182),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(208,1117012564824948768),(210,10994750418568285085706),(211,5756041752418271371295),(212,202317723697169),(213,76473745632143924931395778),(214,98967791960232),(217,255045873156951779398740230154),(220,562982392370176047),(222,14831714336),(223,3367551376800415157656411500290138221190660130),(224,1085468127255675049),(225,940939013525403961419945697309),(226,132506654728361),(227,70125667467950870095929479),(229,481935193277063238),(231,62871780418786778531545202),(232,1080959577744670752),(233,1035927981128999046),(236,4132543599405718667321),(237,1425454),(240,9150409306712652701724),(242,3793263735438554786575352534868118),(243,2312442300355490579888528234397719),(244,626472924366164548418442690754),(245,1035930730847658123),(246,13355924648407215857675),(247,579425459774628592790428836040),(248,1139543212648169641),(249,8892172917275247042606),(250,60149737269758787654810196241998233606),(251,10133700639),(260,4126125166682962754164105734556009662746296354),(261,10994736874783114616842),(262,10994736881380184383498),(263,102815948431406),(264,1085496717980590253),(265,1085496717980688557),(269,9335137998015013806219),(270,76473450479738993033724076),(271,1053937981860438154),(272,1053944578930204810),(273,517963990900072481),(275,70729023424457031457062934),(279,50033148035101),(284,1666451723256750181),(285,16617195866965004757603847772827697158),(286,102265050841121),(287,131951999451169),(288,1117010367546130463),(289,76473745654648177092173969),(290,9298240006267967348906),(291,130302598029450),(292,12214747222),(298,409868250168680467),(300,581888338956181413760757661727),(301,563012082002780192),(302,277331515939561726011110653986),(303,265742616732360733),(304,1053944578527281198),(308,517972787999858726),(313,76170222400688169639215121),(316,2271877479334687806636249575604240),(318,1117021915707818015),(322,4612203994514123972650),(324,42041866001037801945573252912370655347),(325,824246153116917788),(326,1892466),(327,13960339595),(328,8744698040578771058832),(330,108816532138533191453835302),(333,873792346625646726),(338,1378133375638200343),(339,136355549470854),(340,12550455329),(341,131953543487632),(342,15503638614),(343,102816485367922),(344,2089335804690251615226250368565254),(345,819754100241612915),(346,55010736960401652706435089),(348,487302960712060675306353483506986502111266),(349,74962256181052846761050143),(352,9150670554527931367533),(354,8855274924974552252467),(355,8855274856800871374880),(356,9335043393282626437235),(358,1121496366464622615),(359,9335137998015014060238),(360,7969808679346279465096),(361,139102986379445),(363,9335169523761758765171),(365,3858418243584369850074069435291900915433021472),(367,589421233734336549391709442841101262397458),(368,4868357695575536308212293714706464),(370,12987624852554332733472),(371,17780452833154253255857309269333630994),(373,1121515617918664857),(376,172631714652210),(382,58488567363348641111710952743778910233),(383,25841274978329),(385,1139532215182966941),(386,16711598166),(387,1558357079218675799),(388,75263602079690012673384598),(389,12684058666),(390,121510599188674),(391,20605062326672777517428756394535043100),(392,58492969225639655777975734409194307671),(393,11585672273263982772339),(396,8783244030076981211564326233833495),(399,3357667741823739887645),(400,1085484072456282306),(402,100617126207534),(411,11585118260682304167978),(412,14020088509751536082989),(413,55497297295264351977437296352259489815),(419,9335038905077705801922),(420,1499250),(422,1585329197147611168),(423,842273747646120104),(425,9335137998011993661554),(426,1020096748289049067637189132320),(427,98967590625448),(431,94904919856627961284608033),(433,1135009372893020214),(437,202317723639887),(438,5132066196407619976145230966096066),(439,71032730817071915745009831),(440,8892393609601316413585),(441,479134189678546691000705604567880144519197),(444,2332732150294538076734308196016134),(446,93695994163116321102151711),(447,563004931284664349),(448,626472924403067043215696216209),(449,107213860454534),(450,131949046661206),(451,1121498023584948377),(454,1085484072456175761),(456,121510599196879),(457,98967926169768),(458,954876934013599889),(460,31737512876698645807292456),(462,9335137998014544208066),(464,626472622134709627167352127603),(465,134704470073458),(467,12027664488512367419398),(468,76473745654670719161221198),(469,10201292833),(470,96768163692587),(475,1837523629521952844),(476,626472622171607639805521715255),(477,9297996768449929895991),(479,19109680905700217567950508692357660678),(483,98967590600871),(485,132506990485703),(486,1067469673812541634),(488,1121496368343998487),(489,9335137998015013806255),(491,12618090910408166268950),(492,8892375600152152965314),(493,3732379362683433193840726416425094),(494,1085466478256726191),(495,6369444173129812637842476311650351),(501,2039922),(504,1360118426701742121),(505,5111707024241272311356512551927814),(506,32156849903345165088026223914452236448469449179167),(508,32438814507037),(509,9187564045424062472386),(511,792376532571739135308892430368),(512,1058470171138973835),(513,69520835398016671355764758),(514,995415378242396298),(516,1053962173263995018),(518,1630361895557537869),(520,10200817688),(521,1117021365884313699),(522,1085484072321990850),(523,309519467601783337173895249952),(524,14020088505352482938909),(525,9150666037732418379808),(526,129205704024239),(530,16644759654),(531,202317723639856),(532,2039894),(533,11585690321747352379451),(534,100059182383134),(535,842269348189184030),(537,8855256894083166822423),(538,851212768387612704),(539,247603725516224686323537100806),(541,106393515609144219029667872),(543,3948067152569081397327),(553,1657386792527716369),(554,139104664068210),(559,6107562013),(561,1117019165787865203),(565,247724370401951767),(566,1139540462795317436),(567,8892393606303452627088),(570,9335151511563211866284),(571,7600932343567262761094),(573,52174227224088951577941800193437548550),(575,59489240974877389944358554225391034390),(576,8670987639222432776239),(578,32988503302176),(579,1053962173465280683),(580,129205167063086),(582,120410819158130),(583,563012081130143773),(584,8117553798412569755763),(585,1058472368484507787),(589,1103511113872875695),(593,1085485721588998279),(594,13087408161),(595,2332732150294427396269865938714655),(596,2150183024433192946639856491315210),(599,37480722140563735369343010),(600,573056111261534617207921430499201758068770),(601,16443531378),(603,9335174030106943537182),(604,9298240006267967594703),(605,1585314902959194137),(611,1099002567986659442),(612,76473229046743719797670082),(613,1540279456911376406),(614,1540278906820018198),(615,8855419053354955046941),(616,1117024653010133024),(617,1751943688910815250),(618,481918149437308975),(624,1837523629521862681),(625,30226539961509963412791325),(626,30226429398166602210934808),(627,136901680382006),(628,76471457997162163891142791),(632,1139547609687883957),(634,972895731106496535),(635,1612415116274950179),(636,5111697120722470868523078063349792),(639,614090801749858294322541363231),(640,190221686366290),(641,190221686366282),(642,190221619183690),(643,810742502202261534),(645,117269752556261899925921871),(649,10552659106528328155167),(652,193528072994848),(653,8855491060922825105507),(659,106394327545145124940087408),(660,11140472878),(661,569518312129322200471960215577),(664,1103484175300837491),(665,264949393471234821048244518918),(667,68726725247035),(668,1585329197147226129),(669,1135037413930401964),(670,34760011924706101771370518),(671,871585959134056323021737222176),(672,1585329197416046624),(673,896279554946818086),(674,1823976541990764550),(675,1558296054712623136),(676,12765628834200420605963),(677,34760565381070958293868591),(678,12618090908207934595091),(679,62129386946608),(684,1841990940500246534),(685,193520221224992),(686,193520221159456),(687,193519952724000),(690,503638508409663170661393010583121042931746),(691,194621209362531),(692,194621209395299),(693,15705333875),(694,15705358563),(695,62568368277671967506710666),(696,134705409581170),(697,7637740264422146023577),(702,1824012830304206920),(703,1747451636638908488),(704,1837523629186318408),(705,1751918947952836614),(713,563012079788089376),(714,1085495618804785327),(715,927827290380279867),(716,102265185058849),(718,139104664330354),(719,30239187271703),(724,1769933346462318598),(725,1621357445551554600),(726,1012735900393213761052850970642),(727,1135043453257211959),(728,1135043457753964603),(729,7707625168855826912316079257256008),(730,1121528812326428718),(731,7505070978810781734718419558088734),(732,4243016879570600337430),(733,16443138162),(734,1117024664621220008),(736,1139540462795317429),(737,1892547),(745,30225359365397192252915718),(746,1062978719843696715),(752,37363872916019053794853193094490223560498499354658),(754,309519165997517732022256468002),(755,68724845707293),(756,15436898419),(757,37480722275694266527842348),(758,1472695771055865862),(760,17531121683048928624328710),(761,9335169526510470668403),(762,33853944816845430664527916),(764,411077715827796721407849408258558233034758),(765,8276094731445308154164325199904790),(766,14351814606019314769930),(767,1139540462795399282),(768,72544293987523164351414387),(769,247613398103517349159771635746),(771,15772434571),(772,1085497817961980074),(778,9335169526510537777267),(781,1585335793613381664),(782,463919145969901590),(785,4169414570652834480157),(787,132502560841774),(790,517946396431884310),(791,626472622134709627167687671923),(793,114852565067372189482188851),(797,16616546745664767841152858179516841990),(799,1010265462141132813510994296857),(800,9335174029561348718773),(801,9335169526508390031475),(802,279804674938837614119545471007),(803,9335169510015715663987),(804,123323420671525002253295648),(805,5132063720829219372387287820574835),(808,1675403390463148084),(809,1010265461218737063577163915293),(810,14362001441),(811,626472622171607639805522198643),(812,15052993574142812094489),(813,6936818046562150465651),(816,517972784979501075),(818,6936818044912748806259),(819,1103481976277581939),(820,1117013116661678214),(824,7505070978810781986970028349177906),(825,9335038907277064642675),(826,9334894774494520754291),(830,4868357730336064831845895062315120),(831,6456774805346599788576),(833,47832447057951),(835,8634058098081557733406),(836,132502292406318),(837,132503030603822),(840,1360219032015683619),(841,1116971880008876064),(842,1245217),(844,9297870667658014490654),(849,9335174030109896728734),(850,126458200187019),(851,8670987648569691291822),(857,118208171581585),(858,4612167936026800947247),(859,562999986502459424),(860,1035945575932575878),(861,8633792385157746966634),(862,15704342561),(863,14315123789751604543522),(864,75263602093176069053628466),(865,517972787932479537),(866,129205167005742),(867,15089887040847405711394),(868,12683968544),(869,1612416774937829446),(870,131955220938833),(871,3514655),(872,3547451),(873,37782916774058281973399612),(874,3186959),(876,16107626608),(877,1116992773346951200),(878,420),(879,132502762373166),(880,7600878292671192629279),(881,11585037196439035723821),(882,3514653),(883,1445703312832987167),(884,3383583),(887,74955503988154381854113816),(888,136351992504454),(889,14499591230488700059682),(890,14647165183078376472610),(891,14794739135668052885538),(892,74962034874231483970510935),(893,3187043),(894,3800470679781707800623),(895,34458297014635613919461382),(896,3186987),(897,517973337956999210),(900,136349642858551),(901,3481903),(902,3547439),(903,112443752373284640605765714),(904,9335137998562622144688),(905,1396207697464320022),(907,136350113439878),(908,569518312424578215683681878046),(909,38219483505852614703060040131673325599),(910,3547447),(911,14462504088657352523800),(912,70730646877534465519370282),(914,172634801668155),(915,70730646787462470421659686),(916,127248593081348227167084566),(918,14429700126),(919,2515266397298923014271456770277404),(920,7464206541237453734074509424951330),(921,1058470170803527726),(925,3547457),(926,2332739575214543080373316478976006),(927,11585073224686164697137),(928,7261682063565781206096727329161263),(929,3285353),(930,1058470170333364358),(931,454634856505789181738973427729677490413638),(932,479173072761853196355139734262357065941024),(933,80273610948709),(934,76170370127768642862186526),(936,39881505337842624211369948195810705439),(938,69519949954308829878681631),(939,3383631),(940,3481935),(941,3514703),(942,8486322015906839584800),(943,3758489632),(944,8855473096551423475744),(945,827018908498941248195428933719),(946,2194797043434361205291775286313056591345281165443633250335),(947,7674777829819724521554),(948,708177872841473378325411135519),(949,3514711),(951,129206173704365),(952,711649014735487006),(953,13356005721448725102666),(954,57494912166266088324436146942078353439),(955,19109680895793069922909884284691103750),(956,9298212941231439978587),(957,3514715),(959,76473598080703836034973810),(961,1035908187906162790),(963,846816880043695580120248672326),(964,72542707310811151143616646),(965,4169446102449443758159),(966,120906233110587044828446770),(967,8855364999164310536224),(968,1080944184179867760),(969,74962256307231160689868887),(970,11408908334),(971,129207314800838),(972,132505044328583),(973,3449191),(974,3481959),(977,76171182000705413717426206),(979,12987624833856393936928),(980,3416427),(981,263420325755656397939473034209832752024745384840806432),(982,517972784979566639),(984,11806974655894640771104),(986,1053922586415644778),(988,14429896758),(989,3481963),(990,3416435),(991,3449203),(996,2040035),(997,1346594981489491974),(998,1859767),(999,130307833077937),(1001,68727262249052),(1002,68725584363552),(1003,262457192598933338477446643718),(1004,62126433886240),(1005,3416411),(1006,6107537440),(1007,30790016974870),(1008,424),(1009,9298086817900005908535),(1010,136349240868998),(1011,1010265462141132819009291018272),(1012,136354945515551),(1015,1288077325875019807),(1019,15089684368967764008970),(1020,9150670557824788332590),(1022,12685025312),(1025,62126165450784),(1036,4027015210),(1039,1695939),(1047,16644276257),(1089,1116980128024412250),(1091,15906218030),(1093,396364600662482975),(1094,1121499673859096746),(1096,1414193508939948087),(1097,132503030833198),(1113,1441184320109936669),(1115,1135006073687965820),(1117,120960977551443),(1121,63225878470698),(1123,927841589400092719),(1124,132505044336785),(1125,14020966716625668972576),(1126,14315123789751940145186),(1129,562982392235900960),(1130,1441184319908610073),(1148,1139543212648169648),(1232,13429788191944845393964),(1233,13356379571894910541922),(1234,1504246261309063238),(1235,1504264403250921542),(1239,13893189833),(1241,68722698223645),(1242,1288165847500832790),(1248,1657386792527921231),(1250,6174670880),(1251,1117024662808395808),(1252,5906235424),(1253,3383611),(1255,131951059410991),(1256,58827899101231),(1257,517972787932479526),(1258,14905419600110645796898),(1262,981868287690743863),(1263,13893214406),(1266,3547423),(1267,129205167055014),(1268,11142297321521979711530),(1269,3959816221),(1270,1441214006924009504),(1271,1080983767806247005),(1272,428),(1275,132505043869767),(1276,10738720915),(1278,87971601784967),(1281,819754099772031030),(1282,8043712770668483002454),(1283,1441220604195176496),(1284,347),(1287,1139543212648366288),(1288,7490080713748104462364),(1289,1139543212648317130),(1291,963850593868234838),(1293,3514721),(1295,414375150143012893),(1296,3449143),(1300,3383643),(1303,3416379),(1305,1134987379708313724),(1306,837749804301860922),(1307,837756952402509882),(1310,14765744323),(1312,2029358041783033077782),(1318,963870386419851398),(1319,819735405792378934),(1321,3416445),(1322,9335115465721481019580),(1323,102815008604250),(1328,16107626630),(1331,138550948626493),(1332,1035930179346415677),(1334,1139544862318362829),(1335,1135035759427665981),(1336,1135026963468754974),(1337,927821796849270862),(1339,8633787858466026315806),(1343,132505715417264),(1345,1441220604195176480),(1346,9298240006266692165771),(1349,127007553347719),(1354,132502963200105),(1356,13577366650333239574575),(1362,103367400792108542871592982),(1363,835670),(1364,963870386419859479),(1367,933974),(1370,873778601320824878),(1373,1117021362932006955),(1374,1499222),(1379,986406529787338887),(1382,14430093390),(1386,1058466323385409671),(1388,13208332681418425950255),(1390,16710811702),(1391,1139543212648317098),(1394,932356185352691847),(1397,11745444009),(1399,1657386792527724591),(1400,1139544862318485724),(1404,128655344132262),(1405,9150670557827942711496),(1407,129204361674891),(1412,8486186851289478258712),(1415,819734300642893855),(1416,136354072338461),(1419,6174736416),(1420,6174761042),(1422,68725584314442),(1425,1441220603993653277),(1430,1558304301117038671),(1431,134702725243050),(1432,416),(1433,190223900958794),(1434,121510666248348),(1435,120410483581133),(1436,1139539913509396685),(1437,1139539913509298381),(1438,87421443293329),(1439,981870490338172944),(1440,2147737622),(1441,15089945614031377539106),(1444,68725382578205),(1449,1035927981598785670),(1450,113813010128967),(1451,96723363809133163582980128),(1453,1612416773058781282),(1454,1657386792527716399),(1455,9335151511563212128460),(1456,32039412254177977467813894),(1457,109413152407687),(1458,13892198475),(1459,1630361895557636173),(1460,132506923425997),(1461,891425031278863905493223014470),(1462,37783175023969511900700694),(1463,11437373169657520209951),(1465,100616052662425),(1468,12322934004626561294410),(1470,11806425144171730042905),(1471,15089999657227509891106),(1472,109412145684615),(1474,3691380761),(1475,124807925784691),(1477,119859250954375),(1478,1117024662808363040),(1480,4026990623),(1484,1085497266461343889),(1485,940939013525403965817992208413),(1487,1139544860908806301),(1489,9298240006267967471818),(1494,100616052662407),(1500,68723436552224),(1508,307042983687456028022492430370),(1509,1441288230401441847),(1512,1585335794150318160),(1513,1504253408134668358),(1515,1085496717980950733),(1516,13318999609771288756258),(1517,132506990739537),(1522,1053962173465280650),(1524,3506207),(1525,10604380193),(1527,11812552750),(1528,842273196547817526),(1532,8670987648019868237962),(1533,12214255649),(1534,1540278906014588953),(1536,1139547609687875765),(1539,247606446115881703097323814922),(1540,63779392733266),(1542,15503638582),(1544,8670902060383414247575),(1547,75263602025646816876478609),(1548,70730646931628243616350342),(1549,7305734908138730094727),(1551,71031734548770148672684110),(1552,130306826453197),(1556,129207314809039),(1557,112443752373284640605503538),(1562,129206509478033),(1564,130306088231117),(1568,132505044304017),(1570,109413622153383),(1572,1135020365459718225),(1574,1139544862318485692),(1580,2211005499581924213504224828604426),(1581,9335169526511208620205),(1590,136349105905695),(1591,136349643120727),(1592,1058470171944542378),(1595,11031603344631304355874),(1598,26391433527334),(1599,11437499272096421175334),(1602,986394982230515846),(1603,11806479189566281744401),(1604,1892406),(1605,8892366589103936454790),(1606,1053963823470960778),(1607,1049465171377447046),(1609,1139547609620979900),(1610,62870636585529175610327175),(1611,1121528814205796553),(1612,9298140884735168348190),(1613,136353804386393),(1614,13577312602188029493265),(1620,837768498281513018),(1621,16644177953),(1623,103916399624367),(1624,102815008604188),(1628,102816753819818),(1630,837765749569536138),(1631,1139539913509134509),(1632,1139539913509036205),(1633,138553096110173),(1634,981886983817895994),(1635,1139543212648366256),(1636,128655344107691),(1637,819734302320672815),(1639,8634112154473641828406),(1640,53199082463666751790989448),(1641,1139513522210095274),(1643,127005338452103),(1644,8043708243432174190624),(1645,71032730812578761746538634),(1648,1058448728514551943),(1649,8855491084563197567006),(1650,2332724718724998253256490438705158),(1651,127005405601927),(1652,788223404620783751),(1653,96768768532615),(1656,7383589410300383433029353218596896),(1659,963883580156223566),(1662,1139547610761617589),(1664,1053925882802675799),(1667,12282216478),(1668,15637799081),(1669,1053962173465305226),(1670,9298280541963685331113),(1672,1080977172481056822),(1674,1116981228944457744),(1676,1139535512979595432),(1679,87421443252359),(1681,13208386729564038815782),(1682,927827294809628700),(1685,623996742093032377854448730280),(1687,103366957998188231465033759),(1688,108202698242195238399959087),(1689,11812593703),(1691,9298194954321929101383),(1693,70730646931632093517660294),(1694,70730646913613844503167147),(1698,129207314800841),(1699,72544220132995625224077456),(1700,9298086840444423700512),(1701,6789226075725204021383),(1702,136351522848936),(1703,1058472370632253579),(1705,72846451619424479909306545),(1706,132503701938349),(1710,1062978719843836079),(1711,124806650757288),(1717,65893947393870761792094364),(1718,11437373171306787553299),(1720,100617126535303),(1723,1612345298024603689),(1726,8486430102296889712670),(1727,11437499272096421175318),(1729,1053941280395296874),(1732,96768365748270),(1733,8486430115490425069607),(1739,8633913996085943459883),(1740,8043483057952845250653),(1741,10470228001),(1743,1035926881885814886),(1745,1117019163639275559),(1748,1085495067438088337),(1749,11437373169657520111647),(1751,12618036865563303231567),(1753,1441214007192444960),(1755,8634112156672665083962),(1756,9298240006267967332527),(1757,72543223806133317556904076),(1758,824246153520488583),(1759,136353267449903),(1762,14362820694),(1763,747805852612901954708832616486),(1766,1058470171944280203),(1771,8855473096552094556231),(1772,68723436568618),(1773,1067482318263410859),(1774,563012083009732650),(1775,8486322015906839584791),(1776,93465401024551),(1777,1085496716705767594),(1780,1085496717511073962),(1781,4027015218),(1782,8389091378),(1783,68727194738743),(1784,70730646913613845308473515),(1785,111829881547431942942285874),(1786,13429788193594314154028),(1787,413),(1789,4026990624),(1790,68723436617760),(1791,8634058125025498710151),(1792,70730646931628243549544618),(1794,517972787932512298),(1796,59485224696296469153607600217912557602),(1797,1080966170586767418),(1802,4026925088),(1803,11878760480),(1804,138555109883997),(1805,12987624833858474311712),(1807,63225945612343),(1810,1441182120080048145),(1812,6789090952341407989849),(1813,1135020366264647741),(1814,108202661326189092844003375),(1816,138555109376093),(1819,136355548635153),(1821,136353266655263),(1823,91277847448039477437923375),(1824,1121528812259319953),(1825,136351656902713),(1826,1139514620849135674),(1828,414381199335882783),(1831,824256598410469415),(1832,62128313196576),(1833,1139543211641364653),(1834,136349105922095),(1835,11807033179050565034016),(1837,55497419007054343473973257905663180870),(1838,1080959577744703520),(1843,68723436544032),(1844,8043744286519219970071),(1850,7870515857365382719099762496520224),(1852,203417369329699),(1854,10470162465),(1855,563013181447528522),(1856,13208332681419566997542),(1859,1135020365459718191),(1863,111829881506892948957519927),(1867,1558304301049831453),(1871,108203104088588605979025455),(1872,1117021362930966571),(1875,10604445729),(1879,1135039057962598493),(1880,106394770402113085169074208),(1883,1035941170838364191),(1888,136353267449887),(1895,1585329197147217937),(1896,76171182131329593450250374),(1897,1360149213027319846),(1898,102264782405665),(1899,12483747926),(1900,932341339932147846),(1901,8671005662968670707846),(1904,12987016784682498129949),(1905,10604478497),(1906,113260301500449),(1907,126454441230369),(1909,102814941495329),(1913,76473450479738993235148974),(1916,10201727009),(1920,109412029908202684592807978),(1930,581900130816564151434351984796),(1932,1116992773347270679),(1937,940906972121243738287561424925),(1938,1080966725577523312),(1941,8634058125027982229642),(1943,5111761502370627889090084046258314),(1945,104581381609640746623664220),(1946,70730204155700334916419614),(1951,119857371365409),(1952,128653464518689),(1953,9298244509318241714383),(1955,1080983771161509969),(1956,1139543212648112304),(1957,1080977170870444062),(1959,1441214007192518703),(1960,11807033199947459985440),(1961,8486322008206566809616),(1962,132502896582791),(1964,7158178969948368552070),(1965,8855473083357954695207),(1967,16644292641),(1969,626472622171607642005485142204),(1972,11812519982),(1973,11677589535),(1975,113262785183791),(1979,1855545174051389472),(1980,1585317101915709472),(1992,58827831918639),(1993,11806479219253095694365),(1996,63228093358167),(1998,1504317179809054790),(1999,1558308699096408138),(2001,1139543208419901470),(2008,136905037275306),(2011,9187577554574280925337),(2012,11409866798),(2013,76473450488742895968469198),(2016,107212048482320),(2017,1558308699163549783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23bc00c83791579 0x259c4c48945136a 0x1b3c0a7897b1162 0x8de3f4819393e2) (w 0xb7413dc4ff1289 0x1cf211bc01d046e 0x27b410542d58192 0x15142c187050632)) (q (w 0x387c06380450662 0xb5455e88ef1186 0x259c4cb89b50032 0x1240a7897b1162) (w 0x27c43678df70e6a 0x103c5b0420b8862 0x647cc8f9f0192 0x74105823685ab))) (q (q (w 0x23ba105c9090b7e 0xfd46e2867b0c8a 0x2624458897b128a 0x37dc3c289971212) (w 0x8de4f8876b0eb6 0xd1c25680811ae1 0x30a41e6852f054e 0x2154477832d1a8a)) (q (w 0x52c4618819101a 0x175c2ec81f90352 0x8dc35383fd0b9e 0x24244cb8df70f6e) (w 0x4bc27d85bf0bd2 0x82c00e87e9029e 0x1fa416e81928103 0x52c13d89088297)))) (q (q (q (w 0xefc4b3414b803a 0x8e416d8b410192 0x41433d81db1b8a 0x1dec36782a7002e) (w 0x53c36e87bf13e2 0x18ea0c9c01d0102 0x7fc10380771c4a 0x33406387ad1186)) (q (w 0x22c44c889b511de 0x37dc39a814f12f6 0x64c48489f10d9e 0x52e040814b0862) (w 0x2e3433d82bb1b89 0x1fdc3c04193803a 0x97c0f68b670a4a 0x23bc2b18541093e))) (q (q (w 0x26444cb8945171a 0x37dc3c288b11312 0x1ea434781931212 0x1fa400e80811662) (w 0x31620c9c14b09f6 0x171c033832f1aee 0x158c3ec88030292 0x26244c889971576)) (q (w 0x76c36e879b1162 0x1ea415381051212 0x10c427d87e91662 0x14341fb8b5e840f) (w 0x18e431e864d08e6 0xc4c2b1829f0a5e 0x1efc4c4899111de 0x242402486d10dba))))) (q (q (q (q (w 0x740408193040e 0x371200ec14b0fd2 0xbcc33d81af1d02 0x204149831c8103) (w 0x12436886dd0f36 0x18c412e869a8103 0x7e40e0414b863a 0xadc14c8d4d1bb2)) (q (w 0x8440fb80810296 0x1f4430585bf0bd2 0x262445880490da2 0xcd43c289450c36) (w 0x1cd454181dd05ea 0x25147b58bb91bee 0x9cc4074081933e 0x242404085b08297))) (q (q (w 0x57a040c7e9003a 0x57e4cf89671c32 0x14dc6b8850f0081 0x173c6f785d911de) (w 0x98c0af86a707fa 0x24244cf83351772 0x20400e87e90bd2 0xbc431985008083)) (q (w 0x1cdc4e58a2914a6 0xa9a040c3350e6a 0x76c47782631ae2 0x265c2c98def1772) (w 0x10400e8909133e 0x64e00e899e8083 0x25ec19c87ab0c71 0x178c2e341f79162)))) (q (q (q (w 0x193c377420783fe 0x22c44bd81f705fa 0x371406085fa83ef 0xa6433d86ef0d8e) (w 0x22c44bd86390d3a 0x193c173420b85ba 0x35c43f280910416 0x1b743df88b112f6)) (q (w 0x76a048c1dd04c6 0x242105c99113a2 0xb740fb89450016 0x37ec0ee86dd0f7e) (w 0x82c2158bb9066a 0x1f4436887a9040e 0x2cc40af876b1436 0x27c46fb85630092))) (q (q (w 0x64c19a89891322 0x1fa400e80411212 0x171c6fa8148803b 0x1ecc3e38c2b062e) (w 0x1efc19783310d8e 0x8c42e340418dba 0x75c134409183fe 0x37ec3af804103be)) (q (w 0x11c2a2415f8ac6 0xc5c5a081490032 0x6643e38c2b0546 0x1efc19783310d8e) (w 0xf042c041938dba 0x25414c82e683bb 0xeb20fbcb411bd6 0x741a441ff84c6)))))) (q (q (q (q (q (w 0x1dec28b8546840f 0xf3c57d420b93e2 0x283a108c5ef141e 0x76a118c2cf0d96) (w 0x28c4774105820a 0x761038b41003a 0x1a6a051c37103b5 0x2bc2103c57b0af2)) (q (w 0x3d2419083030b3a 0xd4c6a6828103e2 0x2a944b341f1925e 0x59c00e42379312) (w 0xda212ec66b003b 0x26c485425f84ea 0x382c47b427591f6 0x2384322896284f7))) (q (q (w 0xa8e44b895b126e 0x7212fc2f904bd 0xde46e242bb8cde 0x23ec47b806f0cda) (w 0xb6e47e88851202 0xb9e4708def12d1 0x1da4181c66d1b89 0x643ee83f30d6e)) (q (w 0xb3c16d82e71682 0x27c436785e90b7e 0x235c3f7830285b7 0x72173c9f10d9e) (w 0x2e446e43138cda 0x1d4426d80c91cf2 0x8e423e80d11f3e 0x2d0418980191b8a)))) (q (q (q (w 0x1efc16d82e70546 0x53c4f886dd0ef6 0x2e615d825d003a 0x2e605c83eb0039) (w 0x1dec36787750605 0x2e415d801d13e2 0x21205cc01d07d6 0x3bcc56f821d046a)) (q (w 0x8761db84a6810b 0x87409b844b01ed 0x15340a78973026a 0x4d64f8876b073e) (w 0x113c1b5865301ed 0x37dc3db8785026a 0x81c10e40f7873e 0x156407b83350c36))) (q (q (w 0xe7c2a6806f00d2 0x1dac6fb87d10f0a 0xe0447c40f793e2 0x2ce423741358bde) (w 0x244104421d8bde 0x235a048c56302be 0x8d64f886cf0fde 0x23a41cf8d3313a5)) (q (w 0xa0c09a868311ce 0x4be0a7812f0dc2 0x24f400884d90e35 0x1a0c0b04283829e) (w 0x19b46e28283025e 0x53c05c82bb04ba 0x37bc4c9412f803a 0xa0e6ec898a82c3))))) (q (q (q (q (w 0xedc2a680cf02a1 0x1c6c1cf861b1682 0x1a0c47388e311e2 0x37dc3c2814f09ee) (w 0x1b743cd89f10ed6 0x6bc6c581fe829f 0xa7c1be8bb91bb2 0x8d40a788dd128e)) (q (w 0x2884097866d1b8a 0xaec00e825d0dba 0x1bcc270871e825f 0x5460ac8c7e829f) (w 0x1aa2048c09105c1 0x19342398b5f1842 0x158c0ffc6390c7a 0x237444080f68547))) (q (q (w 0x371411a87ef11ce 0x9744f886cf0626 0x4bc15d80b909f6 0x22946ee88b481ef) (w 0x23c211ac18b031e 0x3b8a12ec8e116da 0x176452a42bb8a5e 0x111c5b18b5285b7)) (q (w 0xb9e1f08e0485c3 0x62c02282290fad 0x6470f88c3018e 0x35142388c288607) (w 0x1cc6c582ee8633 0xd1e0c786fe8673 0x3621a9c46900a5 0x1a9c080400d801a)))) (q (q (q (w 0x3660ed833905de 0x238419cc07d0885 0x1fcc353846906d3 0x1dec039806111ba) (w 0x17a404289f111e2 0x17b41d3437183b6 0xde606880cd018e 0x14ca1bec2850161)) (q (w 0xbbc03682a1052e 0x14ca1c0c6dd1442 0xa8414b837d074a 0x1d0417787270b4e) (w 0x240444288fd036e 0x1e6c510890311ae 0x3c3a2437d8dba 0x23da1bdc37b0012))) (q (q (w 0xe9648088fb154a 0x1b5a1d6c6110d3d 0x641dfc0750b52 0x9d45b28b328783) (w 0x19ac43c43c99216 0xff401484c8879b 0x27e42b78af88053 0xf261e488fa879f)) (q (w 0x44408789fd1465 0x380402783ce87e7 0xfde09187e4809f 0x101e4fc84931db1) (w 0x12436882990645 0xa6433081b28533 0x1c0c2e585df07de 0x2cc43d488e3199e))))))) (q (q (q (q (q (q (w 0xdac72d41b391ce 0x136c2278541073e 0x9ec13a429989ba 0x34c065823a8647) (w 0xe9422687d5163a 0x1dac47b82751216 0x1efc23e8e7913e2 0x27f43f2423b8dba)) (q (w 0xe967a58c9884eb 0x371426e801b19c9 0x7b45b3863d0cda 0xa7c728854114ee) (w 0x2184433887110ea 0x27c450d886d10b2 0x2cc43d486dd0f7e 0xfb400d877687df))) (q (q (w 0x150426e833b17a6 0x1e3c13d839f16f2 0x1d6c47e8901120a 0x1e6c27b89f11436) (w 0xa646e243ed8dba 0x1d6c2df822f02e6 0x286c2278df70f6e 0x124c13a422f93e2)) (q (w 0x20b414c8e50881f 0x1dac3ad839f17fa 0x37dc3db89f11436 0x26640e188508847) (w 0x27142a0827b1e8e 0x27c450d877b1986 0x37dc3e880490da2 0x3d607a84628387)))) (q (q (q (w 0x19b40b78d470885 0x148c20c416f87fa 0x33140b487f48833 0x11742f34169920a) (w 0x241448587f5107e 0x2b5409180ea8857 0x3ae218800b18e2 0x10f66a484f919ed)) (q (w 0x20fc47b84510bcd 0x386a225c90b0fea 0x11be42a899f0a46 0x101a212c4251935) (w 0x39c7cc44719716 0x125614f81fe81cf 0x125e09181271e5d 0x24244cf8b9b12cd))) (q (q (w 0x12ae2ec85d4894f 0x76a256c2110889 0x85c0ed42198432 0x7260e481da842f) (w 0x76a0e6c1cd03b5 0x92c10f42818502 0x85610a81da843f 0x76a13fc27f03b5)) (q (w 0x2be40ed425784ae 0x138657f81da8993 0x76a275caeb03b5 0x2d4c0ed44f98b2a) (w 0x149662d81da89ff 0x76a296ccbd03b5 0x336c0ed453599d2 0x153660d81da8a8f))))) (q (q (q (q (w 0x76a2b7c9e703b5 0x33ac0ed45959a96 0x16a657281da8b3b 0x76a2d8cd0903b5) (w 0x92c6dd405b80b6 0x175612586568b9b 0x76a2f6c24b0d4d 0x2a140ed41c18382)) (q (w 0x21612580848bf7 0x76a302cdcd03b5 0x92c69e461f99ce 0x6b60d681da8c4b) (w 0x23a318cf1503b5 0x4cc0ed408f8496 0x18ce6ae81da8267 0x76a31dccc103b5))) (q (q (w 0x7140ed43d387a6 0x100620081da838b 0x76a322c24b0f11 0x335c0ed464f9eaa) (w 0x195e65781da8ca7 0x76a330cc1103b5 0x92c72e4037806e 0xf761ee81da8d4f)) (q (w 0x152354cc1f03b5 0x126c0ed40558496 0x74612581d08937 0x76a35bce0103b5) (w 0x7ac0ed41398272 0x1b2e6dc81da83d7 0x76a36bcce103b5 0x10740ed46098c12)))) (q (q (q (w 0x9e01381da883b 0x76a029c05303b5 0x1640ed46ff9eb2 0x19fe33f81da80b3) (w 0x76a383cd5503b5 0x3b640ed44938926 0x1600281da8e37 0x76a06ac0d503b5)) (q (w 0xdbc0ed442f885e 0x22e125808a86df 0x76a043c08703b5 0x15cc0ed4227844e) (w 0xdc612583708ae7 0x3621a9c35303b5 0x92c14440d98496 0xa2620781da8497))) (q (q (w 0x76a1e7c3cf03b5 0xb840ed4407880e 0x13e02781da85c3 0x76a0f8c1f103b5) (w 0x3c1c141db88e2 0x38c32a43838012 0x2340128c8e881f 0x187406f8c6e804b)) (q (w 0x55405b809f156a 0x1e0a04fc40f02ae 0x11c609381231a3e 0xf3a30ec1f917f1) (w 0x28da027c04f0016 0x347c768465593fa 0x21e238fc123024e 0x6bc294472b803a)))))) (q (q (q (q (q (w 0x12438e8c7f0ebe 0x15ce0bc85728a53 0x6a239bc5290e12 0x1b542e880750bb2) (w 0x56400c804503f2 0x27b40db89e905de 0xa7c218873704da 0x1c346fb87b70e6a)) (q (w 0xf0239ec0490e3a 0x27a41778d6d008a 0xeac2b9826d036e 0x1c7439e840f02ee) (w 0x188c02488550e1a 0x259c4cb8989053e 0x3d448488b112f6 0x1cac00e82dd0862))) (q (q (w 0x16942f540f58bd2 0x38542a786190662 0xeae24f85290e7e 0xb7420d8b8d138a) (w 0x251422789890b7e 0x1b446fb87b7132e 0x32c2d643c18092 0xc4411b83e3076e)) (q (w 0x2de41cf811512ce 0x1dac1e0840f105e 0x113c4f887850eb6 0x25144cb89891bee) (w 0x3d448488b112f6 0x17a41dc868f0e56 0x101c2ce815481eb 0x22cc13182771a2a)))) (q (q (q (w 0x8de6fb87350ebe 0x1a4c4b3817d0051 0x15cc42a83330c46 0x22c416e82370e12) (w 0x347c208423792f6 0x55c6558175080e 0x1cac40f82dd046e 0x1d211bc9971212)) (q (w 0x1ebc00c8cf10352 0x56437a82ef0daa 0x1c7419883170402 0x1cd43db8f770e1a) (w 0x134463e82f905ee 0x9b44018df70092 0x25ec4588431003a 0x43c13a4075932e))) (q (q (w 0x20bc0ba8d4f0822 0x368c03a815701c6 0x1cac16e8909046e 0x326c06f871680eb) (w 0x203468a86b302aa 0x8cc2f5423790aa 0x114c34985a504eb 0x8dc03c8277193a)) (q (w 0x27143db822f093e 0x113c2df8df7171a 0x3d43478997128a 0x27c03a89890e56) (w 0x124c1bd89451312 0x1e603a872b05ba 0x38b204fc2dd0835 0x1c743cd8d6d068e))))) (q (q (q (q (w 0x1c403580490dba 0x26246d1809f081e 0x1d403c8909128a 0x1d607a85bf05ba) (w 0x1e620389fd1df1 0x27f473e810f1569 0x55c0ba84110272 0x8be0fc8794813f)) (q (w 0x112418f8b11143e 0x7c4256896710aa 0x7c6484837b073a 0x27244e287471349) (w 0x17fc051880d08a2 0x1d6c1cf897b09f6 0x6f457840a393e2 0xb3c11884b30892))) (q (q (w 0x16fc36e879b0146 0x25141cf837b0bde 0xf44c4809f03e2 0x1cac16e849302e6) (w 0x1d41bd800101ea 0x38541968f628147 0x331c507826308ca 0x1b743cd858b0b46)) (q (w 0x9220dec98906f6 0xb7436e879b1c5a 0x26246d181bd128a 0x2142b080f505ba) (w 0x12b207ac0750146 0x1bf44a241bd88d2 0x103c4c48cab037a 0x28c042856101ea)))) (q (q (q (w 0x34c2a2407580ea 0x1a4c38f8e188147 0xcd44cb892f04b6 0x5c2c140f5933e) (w 0x3b4c0ac87e50402 0x6dc7a7810f1ada 0x25ec4588d4f0ae6 0x35b416f41f19312)) (q (w 0xa240db8f4f0463 0x21540f88945021e 0x55c071840f02e2 0x1c743688bcb01ea) (w 0x12419a87350e1a 0x265c4cf89891bee 0xb7448488b112f6 0xb8207ac0750e56))) (q (q (w 0x12920f8c3fd0e4a 0x27e04f83830c4e 0x34c2e942378926 0x12438e81b705da) (w 0x267a188c14104ce 0x37bc557431f9bfa 0xd1e03a8909133e 0x38c408c81790511)) (q (w 0xb746f784171c32 0x46626d84dd133e 0x1f5442a811512cd 0xbdc08c82899692) (w 0x8dc1a3831f0e12 0x242407a872b05ba 0x6e208cc075133e 0x1e8414a8569053e)))))))) (q (q (q (q (q (q (q (w 0x56413286fb0de6 0x37ec5dc82f905ee 0x1c3419a897b1162 0x6e636e879b0092) (w 0x50406982670ba5 0x506024871d05da 0x43c1df80170fc9 0x31f44a282011a9e)) (q (w 0x21540a0836105be 0x103c0b881771ada 0x1c7436881b901c6 0xcd408c8da30092) (w 0x22c44bd899f1312 0x1d407a860b1212 0x742df82dd0e56 0x3d60d78fb880eb))) (q (q (w 0x3da2014c02903b5 0x1d7c13180fd035e 0x218207ec0490e3a 0xf402489e50fde) (w 0xf20a0c2dd0233 0x8de16e81b98fde 0x11242c38c290f0d 0x30ac4d0855f0c2e)) (q (w 0x1b1c3e187b3076e 0x3ddc70a83310dee 0x21b443888750e7e 0x50414f823710b2) (w 0xf407e82f905ee 0x1a3c2df82dd0cda 0x1e1459887bd145e 0x1244f28df70f6e)))) (q (q (q (w 0xfac03a89f10ed6 0x3dc43040fd80ea 0xc7e336807485bf 0xa641a3c33b1549) (w 0x219c7a58e510a82 0x2164436887110ea 0xb7418f803d01ee 0x37dc3db87850b7e)) (q (w 0x3f44f8876b0eb6 0x141a07ec07507d6 0x3d2184c309182e 0x2dc2dc82ef03f2) (w 0xdec61a82eb0612 0xa7c024871d02ae 0xd7c30c40f58c76 0x175c2e781f90bb2))) (q (q (w 0x219c7a58b7907c2 0x103c2f4816701ea 0x3b8c2cc8ea717d6 0x37dc3db8b31145e) (w 0x3b9c11f89f10eb6 0x1d41f5807501fa 0x31459e881c81eb 0x1fd40d782ed016e)) (q (w 0x1d7c13182771ed2 0x5a207ec0490e3a 0x15cc014817d0632 0xdec07e82fb103a) (w 0x19b401e8df70f0a 0x3d43e48b3b05ba 0xcc4301416980ea 0x27ac70a8f77106e))))) (q (q (q (q (w 0x8e426d84dd0e7e 0xa40be83190876 0x1b443c2837b0ae6 0x2cec36e87bf0092) (w 0x37dc39a825f0f92 0xf40b4852905ee 0x3d41f582dd0cda 0x39c4ee402980ea)) (q (w 0x1cfc4f58811022a 0x5a429482fb0052 0xf402486d11662 0x1d41f582dd0cda) (w 0x15cc428402981ea 0xbec39f882d13d6 0x1b4401489050a52 0x3d403a83eb0092))) (q (q (w 0x9ec1a385408053 0x241447b878f0e92 0x1e1444288fd1202 0x27c43b5875b1bee) (w 0x45414d8bf882d3 0x163214dc17913fa 0x136426184c10d82 0xb8c59e86cd1392)) (q (w 0xbd436e879b016e 0xc7e0fc88c28613 0x1cfc70a43479bc2 0xd7e02486d10b2e) (w 0x1e141848aa50531 0x1dac3ad8df70f6e 0xd521c1ce5113e2 0xe0c27b83b98e7e)))) (q (q (q (w 0x124c2df829b06be 0x1243688df70f92 0x14a414f86dd0f36 0xfac16e866d007a) (w 0xcec27e810a86bf 0x15041cf8b790846 0x2054410844f1ca2 0xbec1af8829104e)) (q (w 0xf41f585bf0a52 0x37dc3c282dd0cda 0xbba1afc9f10eb6 0x20b42948309068e) (w 0xd7c4c28dd717fa 0xfac2df8169053e 0x1c7416e866d007a 0x1d44f8876b0092))) (q (q (w 0xa607a837b0052 0x15cc68f816f1715 0x18b476a416987d6 0x101c0aa8169016e) (w 0x1d407a83eb05ba 0x39f20b4c02902ae 0x2ad406d829b167a 0x35fa0b7c15713fa)) (q (w 0x10440b18ed505f6 0x12438e816902de 0xfac3e4849306f6 0x1d407a866d007a) (w 0x17e2014c02905ba 0xbbc6b6818b01a6 0xc5c07ac1b713d2 0x27a402284a882c7)))))) (q (q (q (q (q (w 0x15920b4c8851202 0xa7c19880f51142 0x97c40182bf02d2 0x37dc39a826d0fb2) (w 0x1efc024871d0e1a 0x39c4b140f58dba 0x8e407a80e7920a 0x17a42f6866d007a)) (q (w 0x2cc434785bf05ba 0xfac03a86dd0f7e 0x18e20b7c0750052 0x24e214dc57b0aea) (w 0x3d42bb896b1a62 0x1a3c16e866d007a 0x160a184c6dd0f36 0xf46b6831781a6))) (q (q (w 0xbbc0ac806b0cda 0x3d6c4a082c518fe 0xc244548973120a 0x12438e870d05ba) (w 0xa42df816f07d6 0x2543e5416f80ea 0x640c58229041a 0x31fc17482ed008a)) (q (w 0x1592162c1b713d2 0xcc463f832f0362 0xb1448088a1053e 0x19120d8c26d1e9e) (w 0x91c046810d0156 0x3942e68039038e 0x168c346865d002a 0x2bbc30b844900f6)))) (q (q (q (w 0x7e42e885d90bee 0xbac136815713d2 0x159200acb3b06f6 0xa7c01cc31b03f6) (w 0x104400a89011142 0xbec1ae82f905ee 0x1a3c2df81b105ea 0x1c346fb87b70e6a)) (q (w 0x8e402486d10e3a 0x38c6a786dd0f7e 0xa42f485ed02de 0x17a42f680e700ea) (w 0x5bc20780291662 0x3d3a00ac07507d6 0x2de203dc26d058a 0x23647b8b5d0956))) (q (q (w 0xa6c17783170d7d 0x23414f8d6d03f6 0x7e403d82f905ee 0x6dc4f480450316) (w 0x23613685e90b7e 0xd7417c82f70071 0x22844b5829f0362 0x1a3c2df808d1202)) (q (w 0x8c463f4039881e 0x25cc4828f5b1282 0x1cd416e80391152 0x1c743868df70f6e) (w 0x27c43ad80490da2 0x103c01486dd0f7e 0x1d200ac01502de 0x541f5402987d6))))) (q (q (q (q (w 0x3d4182401580ea 0x97c17b81688073 0x2414163826d0fb2 0x1c346fb873511fa) (w 0x642c1408d8092 0xc72055cd6d05de 0xa7c14d81b106ba 0x3d6336814081cf)) (q (w 0x1acc3fa410d80ea 0x1d7c41f803d04ee 0x1cd416e8b2301fa 0x5f40ed41419bee) (w 0x5a62b984b90856 0x123c24b8179107d 0x20740b488f70646 0x2414086814105f6))) (q (q (w 0x5416e88f51216 0xc0c5a041418bd2 0x5be336823682d3 0x6c66f7816910f5) (w 0x50400a81c78b7e 0x38542b98a6683b7 0x37bc39f82fb1066 0x76c00a81fb8a52)) (q (w 0x76e0a080490da2 0x1502118c2990609 0x251c2278e510756 0x76c6f7898b1332) (w 0x1243c287b70da2 0x50400a85bf1bee 0xb742c980388283 0xa7c36e87bf0536)))) (q (q (q (w 0x76c6f7899883b7 0x1d42df808d002a 0x5fc79f408d8282 0x5720a0c15d081e) (w 0x23400a85991bde 0x3b5432a823c82ff 0x43c51941db82ae 0x8de0ab89fd10ae)) (q (w 0x8dc6ec81f909fd 0x5c40ba841113fa 0x76c14f815705ba 0x5416e817f0926) (w 0x37c0174175811a 0x353c61a8a3505d6 0x16942f2402f91ea 0x9ec6988b5d17a2))) (q (q (w 0xbdc087802f11ee 0x1ec3fa82f505f2 0x3b5411e890502ee 0x16fc44289011216) (w 0x103c0718157002a 0x1edc3c28735011a 0x12438e870d1bee 0x1d40ba86dd0f36)) (q (w 0x39c4cc402f82fe 0x1c743868df70e6a 0x1b743df80490da2 0x2340ba802f1bde) (w 0x3da200ac0150b7e 0x7c451a82630056 0x1e5c53381231c2a 0x1243688493022a))))))) (q (q (q (q (q (q (w 0x5600a8028805f 0xdec2188b3b0751 0x542f481c700f7 0x17f40a8408d80ea) (w 0x262c5a081b700ce 0x234733887b116a 0x1c34086829f0536 0x1b743df80490e3a)) (q (w 0x1d400a85e900f6 0x1dec01783c8811b 0xbe2f4807b13e2 0x14543368f990079) (w 0x242c01785ed11f6 0x542f4807b05ba 0x7ea017c08d00ea 0x230a086c0490da2))) (q (q (w 0x35b406985830402 0xbbc0ac866d007a 0x22d44c581b718fe 0x12438e870d05ba) (w 0x1b743df829f0536 0xbc08681519bde 0x542f4807b011a 0x58a014c02900ea)) (q (w 0x1d7c4f482bf05f2 0x12438e870d1c2a 0xf842ec86d2805f 0x14f2046c5d70ba2) (w 0xf426c82eb1552 0x173c31085a8821b 0x3ac0b1cc291916 0x1e45f540eb87fa)))) (q (q (q (w 0x1a2c1a9407982ae 0x166203cc07902eb 0x39fc47d41418282 0x23243fa417f9216) (w 0x103c0bf817707c2 0x17a403d85ed02a2 0xb7400a802900f2 0xa603a83eb00ea)) (q (w 0x313203cc12f10c1 0xa041c9832d0cbe 0x6ac0fc8f490636 0xdec5eb85ef15be) (w 0x37bc341887a80f7 0x1b4403d866d007a 0xa7c2f482dd0092 0x54014807500f2))) (q (q (w 0x14dc2aa89a4825f 0x17442eb85d907c2 0x5743ad8dd903f2 0xa7c345813513e2) (w 0x16645f58ee5073e 0xdec097840f1dce 0x17a4014801500ea 0x16fc0d88078825f)) (q (w 0x542f4812f059e 0x4bc16781410052 0x4be2f48029002a 0x6ac1f08f9d192d) (w 0xdec5eb85ef1426 0x45459e844a826b 0x37c06d8a348283 0x2ff440e81350282))))) (q (q (q (q (w 0xe7c4f8875b0ed6 0x17a4014890111ee 0x4bc336803d0926 0x36e16e801500ea) (w 0x20cc09ac17d0271 0x9cc69b880f17fa 0x1ec3f18def1316 0x1244f886d10ed6)) (q (w 0x19b401e837b0bd2 0x1d406d829f05ba 0x1ee0978029002a 0x23f447d823b0609) (w 0xb3c03a80db85ba 0xa400a85e900f6 0xcc40da86c68273 0xbec09d88d518fe))) (q (q (w 0x1c746fb87350cb2 0x1b743df829b0092 0x19b40a54141853e 0x25a40a08833026a) (w 0x37bc45a89331316 0x43c3c1414b8fc6 0x4e20bfc17913fa 0x1d403d82cf0296)) (q (w 0x4bc00a85e90052 0xb740978493013e 0x1ee03a83eb002a 0x2a0c03580ab02b1) (w 0x21c443d8867036e 0x1c346fb873510b2 0x362055c0490e3a 0x19b401e80ab01a2)))) (q (q (q (w 0xa4024871d09f6 0xb7400a808500ea 0x2e4055830481b3 0x1e414f829b01b2) (w 0xa436e87bf05ba 0x542f4808500ea 0x136c0ec407980f6 0x33941318daf0ebe)) (q (w 0x168c224844d0c56 0x186c4d2807100d6 0x23dc485839f1a62 0x182c44288fd1202) (w 0x1dac3ad8df70f0a 0x2ae36e879b13e2 0x31fc6b684d302b1 0x251c45a898b036e))) (q (q (w 0x35b405182ee8173 0x62c100824d13aa 0x2a0c6ec8bb905ee 0x1cd414f829b0172) (w 0x12438e870d1bee 0xf8405586dd0f7e 0x19b401e81270902 0x214014807505ba)) (q (w 0x1e403d80150bd2 0x1e40a880da80f3 0x17a404280750052 0x8f203cc07b002a) (w 0x2e2051c599022a 0x28c14f829b1bde 0x1efc024871d0e1a 0x17a4042840f0dba)))))) (q (q (q (q (q (w 0x1e400a802900f6 0x242c28a8f988053 0x103c014815111f6 0x1ec2f4808500f2) (w 0x1d41f58075002a 0x1cfc4f58854802b 0x12436887370a52 0x5413e890910f2)) (q (w 0x265c1dc85288053 0x37dc2c289451162 0xa448480490da2 0x62400f4029802a) (w 0x31fc198832f03ae 0x12438e8dfb0ebe 0xa7c36e87bf0536 0x1cfc45880bc803f))) (q (q (w 0x37bc00f82f905ee 0x1cd436887bf0536 0xa7c6fb80490dba 0x1e6062883080eb) (w 0x1ee00a827d10f1 0x14410c80ad09c1 0x1ec02c81da8147 0x5e41f940298052)) (q (w 0x5e44fe871680b3 0x16fc03a89088157 0x27a03ac0150b0a 0x4d46cd409f8222) (w 0xa403a809f1cfa 0x12c2014c37b00f6 0x1b7417c82f70662 0x265c40185930fb2)))) (q (q (q (w 0x16142df88b112f6 0x242414f8029002a 0x31fc12988c280eb 0x281a03dc0490e3a) (w 0x1cec38e86d107be 0xd746f5409f866a 0x1d4484829f00f6 0xcb46f540758052)) (q (w 0x1efc31c864d189a 0x2142b0829f0dba 0x16bc03a89090052 0xa600a828d1212) (w 0xa203ac1db0b31 0x89a00ac0150cd6 0x19b408c402981a2 0xdb2056c2dd0e56))) (q (q (w 0x5401440b98716 0xfe430985888053 0x271458b8835097e 0x1e6c0ff850f0a5e) (w 0x1efc53b863d10ea 0x37bc43d40bd8dba 0xa7c0148871017a 0xf400a800b015a)) (q (w 0xa616e872b0cda 0x1cac00a83ef10e5 0x19b401e80290fde 0x1cac02489e505ba) (w 0x2f6341803c8053 0x36602489e502dd 0xb7406c85b70609 0x2b414f80290e56))))) (q (q (q (q (w 0xa600a86dd0f7e 0x37bc0ae82bb03fd 0x158c14f8e8f1e7e 0x103c7a08ee700ea) (w 0x5436e87bf0052 0x272425f8c088053 0x111434684490c9a 0x168c1cb881d09e6)) (q (w 0x274c17a82fb01ca 0x6bc07e80b91a46 0x19b4130803d0ce6 0x1b743cd82dd0016) (w 0x240c6db890111ea 0xa400a8909120a 0x23dc1f68304815b 0x36e00a890305ba))) (q (q (w 0x38543af845f061d 0x177c2c4860f0c1a 0x7e42438703072e 0x36c05688fb0d6e) (w 0x1b743cd82dd0d1e 0x36dc48088fd110a 0x241412f89091206 0x2b600a8df70e6a)) (q (w 0x7e41f082e101b5 0x2b448582850ee6 0x36dc4818909120a 0x2cc43d482dd1202) (w 0xa8c50840ad802a 0x111c53483330a12 0x1c6c08a802b1c3e 0x13ec00582610246)))) (q (q (q (w 0xa7c00a86dd0f7e 0xc7c35b40db8862 0x5416e80db01fb 0x1b743df849481b7) (w 0x46428782e48233 0x1e144c889890ac6 0xa405680db1bee 0x8c41a6412f802a)) (q (w 0x1e144c6893f1306 0x27c43ad8df70f6e 0xb0c6bf413989f6 0x1f1401e8c2b0982) (w 0x10341e2857d0cda 0x127428789c5162e 0xb7431e86390232 0x2cc43d480490e3a))) (q (q (w 0x1b743df829f0536 0x11c440241198d1e 0xd5417d82771052 0x158c4c2801f127a) (w 0x4e46fb8119031e 0x36c00a82dd025e 0x10da08cc029015a 0x6ec04b8271065e)) (q (w 0x35fc3af8dfb0312 0xa6c024871d18fe 0x97c36e87bf053e 0x72a097cdf70e6a) (w 0xbec4b384e50736 0xd3422781ed025e 0xa6c6fb8785128a 0x1efc31c863d093a))))))))) (q (q (q (q (q (q (q (q (w 0x1ea45b3829f0dba 0x1e4c4c485631662 0x37dc3c282e5132e 0x27f435d41399322) (w 0x20ac427811102f2 0x260c4b081410c46 0xa6c452898d127e 0x52e36e87bf053e)) (q (w 0x19c20a8c6b30d99 0x5be36e87bf0cda 0x30ac26e857d0f89 0x4bc33682f7007a) (w 0xd342a081ed16ce 0x18f431c849d02de 0x37dc3c282dd0ac6 0xa7c14d8b310f52))) (q (q (w 0x772097c6dd0f7e 0x2d0c7bc81cb0a22 0x257c17b844f0a82 0x7c3b0893d06aa) (w 0x37dc3c2812f1142 0x1b743df829f0536 0x2444c2412f8296 0x2cc43d4879b1152)) (q (w 0x1b743df829f0536 0x46409c814b025e 0xa400a868f01b6 0x4541dd4091815a) (w 0x36e05680910052 0x2b400a82dd01f9 0x16441940fd81b6 0x251c4b481c30282)))) (q (q (q (w 0x37bc00a81611316 0x36c07e8029046a 0x16605680150122 0x258c0e181510135) (w 0x16433e89991282 0x3f40b0802905ba 0x2b400a809101b6 0x55405b862c80b3)) (q (w 0x2b603a809182ae 0x2612014c02900b2 0x11408140598a36 0x18f431c849d0906) (w 0x177c78086dd0f7e 0x1ea41f485c50bba 0xa843c640db9662 0x6c07ec5330dee))) (q (q (w 0x36cc17b8ed30452 0x241416381b70b4e 0x24046db87411206 0x1cd416e888511fa) (w 0x1e6c024870d1bee 0xa400a86dd0f7e 0xb7401c898c8207 0x40c3df829f0536)) (q (w 0x264400a86dd0052 0xd6c63f4039802a 0xa7c26a81b71c7e 0x40c3d680388233) (w 0x302201cc68f0052 0x1314299863d057a 0x169c06980cb1da6 0x24141be81b715b2))))) (q (q (q (q (w 0x24046db87411206 0x12438682dd11fa 0x5436e87bf0f36 0x39c4c640d38052) (w 0x1c743868df70e6a 0x1b743df80490da2 0x34c3478029002a 0x34c3d68039081e)) (q (w 0xe60148039081e 0x10e4224844111ed 0x1dcc54c839707c2 0x240c482890b15b2) (w 0x37dc3db89011b6e 0x2cc43d486dd0f36 0x34e01c8029002a 0xa7c10181190505))) (q (q (w 0x39c178899281cf 0xa401c80d3053e 0x124386871d0da2 0x24243358029802a) (w 0x19cc07881e88073 0xccc055885481a7 0x1fa470f870910f2 0x19ac078c585003e)) (q (w 0x3d7c081c0290072 0x1d404880290cd6 0x8bc6ec41038206 0x1fa443c412f9772) (w 0x5060c586908273 0xa433587ad1321 0xa601c80150206 0x194201cc90907d6)))) (q (q (q (w 0x1edc39841038942 0x1f646fb82f70686 0x13220a5c26d1006 0x9220a8c0b70e26) (w 0x3d420b7c02905ba 0x4dc2b98d1504ee 0x1a4c0be8bca831f 0x13c0c788550666)) (q (w 0x21e46fb873505ba 0xe601c801d002a 0xcec1f088bb0215 0x113c1cf8b790a1e) (w 0x2e344a2876305ca 0xe44bd89891162 0x1d6c6fb878502de 0xe64cb801513e2))) (q (q (w 0x26440b7c26d020d 0xe400a80490e1a 0x4543c94039932e 0xb747af804f105e) (w 0xe42078157002a 0x124386816e809f 0x5401c86bd009e 0xfac014828d132e)) (q (w 0x5440aa40298052 0x178201cc157002a 0x13e1db84dd09b6 0x36a423480250889) (w 0x158c104815e804b 0xcc44c888b11312 0x1e6c347860b1c3e 0x1efc14d8b310f52)))))) (q (q (q (q (q (w 0x54484829f0dba 0x242404880f10052 0x1f3c2ff41518e56 0x1adc6228445082a) (w 0x37c45f784eb1f72 0x400a82dd103e 0x5be0148173051a 0xe7c5fe80ab1061)) (q (w 0x27c43b58989128a 0xb740b9803d051a 0x63e0a8872b02de 0x272428e852103b1) (w 0x6bc228858d138a 0x37ec7b48135101a 0x1cd43cd82631796 0x1b741cf89eb0666))) (q (q (w 0x26244a288551bee 0x182c484818f125e 0xa40b9803d051a 0x544395816f05ba) (w 0x55466480fe82df 0x5bc0ab8879051a 0x74000801505ba 0x11ea07fc1510052)) (q (w 0x1ac03888cd065e 0x946b6894509a6 0x25ec359817b007a 0x98c16e8da31162) (w 0x9ac406826704ca 0x134c012894482a3 0x5640be829d02e6 0xccc4598bcb09aa)))) (q (q (q (w 0x464406815110aa 0x368c4c4826304d6 0x242439582dd020e 0x3a84458899112f6) (w 0x1c346fb873501fe 0x5402486d10e3a 0x1eb448441198052 0x56600a80ff1322)) (q (w 0x1354466829d09a5 0xa320b7c2f71c2a 0x41a08cc11902b2 0x1b4438e870d02a2) (w 0x3a8448480290092 0xd7426a4107802a 0x41c146807b053e 0x46435e8909105e))) (q (q (w 0x1ee39580ff002a 0x16d46548e4509e1 0x272458b84490a1e 0x1ec00086a309b2) (w 0xb7c1f540ff8052 0x1cba07fc07b01fe 0xba40ea8107852e 0x3da402d81af03a6)) (q (w 0x37ec3af8263045a 0x4347801505ba 0x1c7401488fd110a 0x5e432a41198092) (w 0xbec08c83ea82a3 0x1ec07f8151103a 0x3fe03d866b026e 0x14742bf85fd1681))))) (q (q (q (q (w 0x2c5c02f840d08b6 0x5d426c87f51392 0xb746db82df0d46 0x5448188fd110a) (w 0x1ea407f883f0052 0x466430807b1662 0x7541e18bd90b55 0x6bc0e987271a46)) (q (w 0xcf41318f6900b6 0x182c6fd875f0682 0x240c47e88850002 0xfac36e879b1202) (w 0xb74014807b002a 0x385413787f480b7 0x82440e8341026a 0x36dc08c805b05f6))) (q (q (w 0x1b743cd87bf07d6 0x1a3c30580151202 0x23d447e888500f6 0x19ac07f883f0052) (w 0x99c083405b80f6 0x37ec3af82e9045a 0x27a207fc0490e3a 0xae2083c1fd04ca)) (q (w 0x37ec3af80ff067a 0xa43058db70412 0x6dc47e88850d1e 0x41c36e87bf0f36) (w 0x240c48080490e1a 0x19ac03d83eb002a 0x5a202dc07b00b6 0x31fc00f818902be)))) (q (q (q (w 0x2cc43d480490e3a 0x1b743df829f0536 0x1a8c27781b881ff 0xb74415811981ee) (w 0x3fc17d804913ca 0x1ec02d80011f46 0x54014860b0d1e 0x5a6371820882b3)) (q (w 0x12436885630326 0x1efc14f829b0f36 0x20a20c7c2f90dba 0x1244f282dd0232) (w 0x47d180ff05f6 0x182c347807b00b6 0x1d0c14a41198052 0x63c61581890f86))) (q (q (w 0xbe40ac81190ac6 0x182c7d180ff05ee 0x1efc3cd80010d1e 0x16c14f80290dba) (w 0x27f411084fe81ff 0x27ac42781790222 0x5416e873f1056 0xa402486d10002)) (q (w 0x1040b4411985f6 0x1e6c02486d10ac6 0xa7c14d8b310f52 0x56617c86dd0f7e) (w 0x2242088c11102fd 0x564414811114d2 0x124368868f0c16 0x44629482fb0052))))))) (q (q (q (q (q (q (w 0x22844e983d105dd 0x46408881891cf2 0xb7414f80ff0a52 0x1b743df80490e3a) (w 0x1ec1f5807b00b6 0x1d7a07fc07b0cd6 0x12438e8c7f04a2 0x260a088c05b01fe)) (q (w 0xd6c18e41199f22 0xb74336803d005e 0xa7c14d80490da2 0x464017c6dd0f7e) (w 0x16c00a829f0222 0x1ec1f580ff00f6 0x14a02dc07b0cd6 0x16a029c44904c6))) (q (q (w 0x24425b40ff80ea 0x1c74014800116de 0x16c207807b0092 0x3b9a088c0ff053e) (w 0xc6c048818b02b2 0x3fc14f811106ba 0xa430580490da2 0x16c00a86bd0d1e)) (q (w 0x1ec335807b07d6 0xe241ec8a6c80b7 0x24619a899e80f7 0x3fe02d85af1211) (w 0x146431440f581ea 0x7e438185d90d2e 0xd943af826317de 0x4466fb87850e6a)))) (q (q (q (w 0x20fc70a80530bcd 0x4d40a88a670896 0x3d408882fb103a 0x23d448189011216) (w 0xa400a805b05ba 0x22d40ac898a80a7 0x22d40af40f5825e 0x37dc39a8a83003e)) (q (w 0xa7c14d8b310f52 0x58407a86dd0f7e 0xa43058053053e 0xae200fc01500b6) (w 0x1cd41b2875f067e 0x14e36e879b1bee 0x14c17b82f91c11 0x240448581b7020e))) (q (q (w 0x221447e89031b6e 0x12438680290c16 0x5402d86dd0f36 0x260c017809e80a7) (w 0x7c02980e71326 0x124386871d01fe 0x1d400fc01500b6 0x2b46f6815c805f)) (q (w 0xbc14f805b003e 0x7c1f58908803f 0xcfc13381e6805f 0xd943af82e905da) (w 0x12438e8df70e6a 0x1d61f5872a80a7 0x7c1f5409f803e 0x39e02d899e815b))))) (q (q (q (q (w 0x147c0b9804f0079 0x1bdc3e181030d3a 0x4d4144880d04de 0x22c45e582f705f2) (w 0x81c5dc8a83125e 0xb744c880e7066a 0x1f4439a801f0052 0x27c01780151bee)) (q (w 0x2742027c01f07d6 0x2644073809f866a 0xfac027802f002a 0x4d4655401f803e) (w 0x3d7c01c8709125e 0xe6024871d0052 0xc44207404f803e 0x81c35a83611312))) (q (q (w 0xbc02780e7066a 0x5435e8df70fa2 0xa3200fc0ad003e 0xbe00f890901e2) (w 0x159c22183e10291 0x23344a286fb08d2 0x2a0c19b8e5702de 0x267c45883351772)) (q (w 0x242410180ff12f6 0x124368801f0b0a 0xa46fb87351322 0xa6017801500b6) (w 0x27c4cf402f8072 0x5402d86bd1212 0x7c335802f0052 0x16541698086802b)))) (q (q (q (w 0x1ab438d85310392 0x55409e813f021e 0x1ae40418324803f 0x5541fe83191852) (w 0x28247cf40298cc2 0xe65c582a6805f 0x18ec33d801f0052 0x19842f484011676)) (q (w 0x7e39580150266 0xa643a874d10c1 0x23c4470851504b5 0x13e00a88d711d6) (w 0xc9429682ab010d 0x5ec087871b0392 0x13c330803902aa 0x7c25c80290bf6))) (q (q (w 0x23ba00fc5e9003a 0x4141534029802a 0x7e00f80290073 0x7400a834910bd) (w 0xd24099404f803e 0x7e00f8015009e 0x7a027c0150265 0x19e4027405b8272)) (q (w 0x324a00fc01f00b6 0x6a43f983950616 0x173c2eb85d903f2 0x23ac46d84b907fa) (w 0x19b416a803c80b7 0x1edc02d88e11682 0x217c5f48df70ef6 0x10c400a88d71102)))))) (q (q (q (q (q (w 0x19bc2df85e9003e 0x7c337804f003e 0x183c0c98e1480b7 0xf8413485c50b4e) (w 0x1ea413089af035e 0x19cc05c80e51662 0x238c44088d70cda 0x5447488eb11b6)) (q (w 0x333c005801f0d1e 0x21e02d801511ce 0x152438785590f8d 0x392423e80c90a22) (w 0x2b745a086dd0f7e 0x1a3c04388e10036 0x1dec66788e91102 0x16c00f88e713e2))) (q (q (w 0x7da043c01510be 0x23c41b183351aee 0x238c440885f010e 0x235c4738ccf11d2) (w 0x16c36e879b002a 0x7a02dc0150266 0x2ad202dc05b0cde 0x21e40f800b0246)) (q (w 0x16e00f805b07d5 0x16a04fc38f0171 0xa9a00fc01f0cd6 0x7c00a8bfb005a) (w 0x2b6330815480b7 0x38c0ab86a5079d 0x2fec337805a8173 0x217a00fc015003e)))) (q (q (q (w 0x58a02dc0150626 0x39d2073c5e907fa 0x2042c18a290fa2 0x324067805f0a02) (w 0x238412e847d0a2a 0x220402d8dc501ce 0xcd40ba87f311c6 0x10c45b483a911e2)) (q (w 0x236c00f885f003a 0x741f5801511ae 0x54099801510be 0x74216405b8cd6) (w 0x23c202dc01500b6 0x235c0258011056a 0xfac00e801511d2 0x10c400e81750fe6))) (q (q (w 0x10b402d8015003e 0x19bc395405b802a 0x10d47b1408180b6 0x242423281f904c6) (w 0x17bc2568adf0ff2 0x7c40f85e900b6 0x4143528d3a81cf 0x21e08280870cf6)) (q (w 0x39e040805b01ce 0x2152075c0eb003d 0x25ec45889670126 0x56a049c67f0aba) (w 0x267c4b388550892 0xf845338cc30126 0x7c38d86b9021e 0x20407589090146))))) (q (q (q (q (w 0x1d9a049c0e70bd2 0x15344b48d5308fa 0x7e464d803f11a6 0x2e2c7dc82630ae6) (w 0xc943cc86890c9e 0x371448480930392 0x17a407380eb003e 0x16c33d805b0102)) (q (w 0x19bc040805b010e 0x19e402d834900b6 0x2b443c401f80b6 0x2e4395403f82ae) (w 0x5400f8bfb007e 0x7c5fd8679003a 0x7c5fd866f002a 0x326c29c401f802a))) (q (q (w 0x36f40aa880d02f2 0xa9c42a80ed0cf6 0x25ec4cb89670c46 0x17b439581411212) (w 0x1c344f88a1b0bd2 0xd24014801f0092 0x3a43f2403f8052 0xa40ab815501da)) (q (w 0xfc071872b1a9e 0x16e1538028807f 0xa4c4018e4f1da5 0x265c75089911f22) (w 0x1c3402d80ed1212 0x1cac01f801f0092 0x2eb402d403f8052 0xa401f815710f2)))) (q (q (q (w 0xb042e4401d803a 0x156a01fc44307c2 0x22cc28b845f0152 0x286c372833313d6) (w 0x21546fb873513e2 0x25ec45889670e2e 0x13ec005888280b7 0x206395890900b6)) (q (w 0x9ac0b6817910a9 0x11a425d880d1062 0x21e4f88a1b0892 0x844015809107fd) (w 0x2040768909088a 0x37dc39a801d0e56 0x21c01480490da2 0x19ec6e28155003e))) (q (q (w 0x20401480ed1212 0x2642015c01d0e56 0x1e640438ea1007e 0x19ec6e280ed02aa) (w 0x1ea4040801d0e56 0xa400f802b1662 0x43c42a401d9212 0x2eb435281710fca)) (q (w 0x55c0718bfb0e56 0x6fa00ec015003a 0x1f64401870d065e 0x72015c26d0092) (w 0x366a00ec0290cf2 0x371201fc15716e6 0x23840a9866d05aa 0x27c42f687db0d9e)))))))) (q (q (q (q (q (w 0x7421885e91662 0x5442f8bfb1102 0x741f585bf003e 0xfc2040c01d0cd6) (w 0x1f6440181930e1a 0x238c4408ccf0092 0x741f588e917f6 0x7c6cb88eb11ae)) (q (w 0x16140154087802a 0x2046cb8593010e 0x2fec471888111ae 0x7c00a88eb10be) (w 0xfac33583708057 0x20600e8015003e 0x1fcc5dc82631731 0x442ec806111e2))) (q (q (w 0x2fec218804b0e06 0x7446b83eb11ce 0x204474801f1b2e 0xac00e866b002a) (w 0x74337801510be 0x206335801c8057 0x21e21883fb0751 0x24600e801509cd)) (q (w 0x37146a783070901 0x23844f8877b0cda 0x7c2f6801d002a 0x24e00e866f0bd2) (w 0x20f40d9811511c1 0x23a413683f918fa 0xac00a88eb1b2e 0x244049866f003e)))) (q (q (q (w 0x20400e83eb003a 0x5ec20c883c8103 0x1fcc5cc80250bb2 0x2ee43e8826304d6) (w 0x23c4335866d1bee 0x4402583ea804b 0x9400a801d0862 0xac00f801511ae)) (q (w 0x74337801d0102 0x4dc1458154803f 0x2fea012c157007e 0x7400a802b8cde) (w 0x3dc42f401d803e 0x1cac337801d002a 0x744a2401f80ea 0x2ee413a8e14807f))) (q (q (w 0x2cf440682770352 0x242426d84dd01c2 0x1e9c01f8e511936 0x746fb87850f6e) (w 0x7c014867b1b8a 0xa401c89970b7e 0x1d61f084908073 0xe4337804f003d)) (q (w 0x20600a87b88073 0x78c1988f770c05 0x37dc26d84dd057e 0x2cc40187d90a9e) (w 0x344413680811b8a 0x235c44088e311d6 0x20600e8039002a 0xcc437740918cf6))))) (q (w 0x78c15f890909be 0x200c3ec8e510a9e 0x371400a803f089e 0x19bc01c826d0122) (w 0x20433789970102 0x73 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139104395567159),(2,118210050646062),(3,98967590600839),(5,14698537099),(6,136127736174303901696204015106241329184774),(8,1139547611097399374),(10,1523767),(13,63229100089351),(14,1695930),(15,12483543072),(16,977381185301667894),(18,12282224673),(19,1117006519592108078),(20,16644522166),(21,16710549537),(22,113811735502881),(23,63228026216522),(27,6899793932026177134622),(28,16107651104),(29,4381532852081048213366829793575056),(30,14362787926),(32,492749472668207996622193929398520897667106),(33,579425459663894030720105799722),(36,432),(37,119309226369078),(38,626472924402877874437281423513),(39,102266796498990),(41,170160126987793745119591157619397316853792),(42,76473450479735695974989871),(43,94018043199622),(44,8855491124144945102947),(45,9150566932698871848992),(58,8117553798412569043019),(59,23575750736072334194589702),(60,1116976276310515735),(61,76473561187228333670768834),(62,190229135728731),(63,8855148803290573307934),(66,9335137998015013797935),(67,9335174030111171797186),(69,72544035498868365467181078),(70,581900129045392941349270601788),(71,8633923006042299793455),(77,68725584298016),(79,76473745650166570784825538),(80,69520835506133846121111594),(82,995414279334707350),(83,3394610785512663367712),(85,136350113439897),(87,13893181515),(88,20605366676720917908702815054700265506),(90,16442949781),(93,104581234035688156947177559),(94,963870379506663455),(95,30238717501465),(97,752164366870962246),(105,42041886280971222844586237323153784947),(106,1040434328931033134),(107,1823983689890258962),(108,136892888907807),(109,156548666299545028595440071467502076837934),(110,7932973744041330139274),(113,1761313),(114,116561924391106),(121,871582331249684748320582844448),(125,819742553893027894),(126,276878198096094069708012885209620697684364234598924294),(128,8486484158686758821927),(131,11142315362309238022189),(133,47834259308566),(134,338957297103581168809677108429736328781856),(136,596724882110649328405020262432),(142,1062963870932803631),(152,963884132261617799),(157,32989040082969),(160,166042362306595),(161,1139540460647653546),(162,856725237389638863760793460790),(163,1585335794418778144),(164,58830449360938),(165,309519165960705299321945604128),(166,856725237389638850566653927454),(167,67792656246367373371678969058812035106),(169,157232310509590),(174,138549069316129),(178,50582836731921),(181,76171477148609492753768480),(185,1761394),(186,1085481321864765486),(195,80273610948643),(200,581894085302017843205927682182),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(208,1117012564824948768),(210,10994750418568285085706),(211,5756041752418271371295),(214,98967590600750),(222,76473708761182573487054993),(224,1085468126920122414),(226,132506654679086),(228,100616522227758),(230,127004801294382),(231,62871780418786778531545202),(232,1080943079164600352),(240,9150409306712652701724),(242,3793263735438554786575352534868118),(245,1035930730847363118),(247,579425459774628592790428836040),(249,8892172917275247042606),(250,60149737269758787654810196241998233606),(260,4126125166682962754164105734556009662746296354),(261,50033080926237),(262,10994736881380184383498),(263,102815948431406),(265,1085496717980688557),(266,102815813951534),(267,129205167022126),(269,9335137998015013806219),(270,626470506330021849076357005456),(271,1053936882281431087),(272,1053944578930204810),(273,517963990900072481),(284,1666451723256750181),(287,131951999451169),(288,1117010367546130463),(289,76473745654648177092173969),(290,9298240006267967348906),(293,42041866001037801945573252911229460527),(298,409868250168680467),(299,97318256042030),(300,581888338956181413760757661727),(303,1441214006856851488),(308,517972787999858726),(316,2271877479334687806636249575604240),(319,97318121644078),(320,132503030800430),(322,4612203994514123972650),(326,1892466),(327,13960339595),(328,8744698040578771058832),(330,108816532138533191453835302),(332,500954136914040568625366261630482141274144),(338,1378133375638200343),(339,136355549470854),(340,12550455329),(342,15503638614),(343,102816485367922),(344,2089335804690251615226250368565254),(345,819754100241612915),(356,9335043393282626437235),(358,1121496366464622615),(359,9335137998015014060238),(360,7969808679346279465096),(361,139102986379445),(363,9335169523761758765171),(365,9334993863583336988781),(368,8486434630092149047342),(371,914293953456300074),(373,1121515617918664857),(382,58488567363348641111710952743778910233),(383,25841274978329),(386,16711598166),(390,121510599188674),(400,1085484072456282306),(402,100617126207534),(412,1558359834172039259),(420,1499250),(423,842273747646120104),(427,98967590625448),(436,104580127113944095137964086),(437,202317723639887),(439,71032730817071915744944174),(441,479134189678546691000705604567880144519197),(444,193140409412957761349448032266),(445,1925315),(447,563004931284664349),(448,19109822904840388723010964683852341270),(450,131949046661206),(451,1121498023584948377),(454,1085484072456175761),(456,121510599196879),(460,31737512876698645807292456),(462,9335137998014544208066),(464,626472622134709627167352127603),(465,134704470073458),(466,76171182054774997659156510),(467,12027664488512367419398),(470,114852565058365539849044017),(475,1837523629521952844),(479,23575307996200166655868934),(483,98967590600871),(485,132506990485703),(486,15503441950),(489,9335137998015013806126),(491,12618090910408166268950),(493,3732379362683433193840726416425094),(494,1085466478256726062),(501,2039922),(506,32156849903345165088026223914452236448469449179167),(507,1117013114782564486),(513,69520835398016671355764758),(514,995415378242396298),(515,581901339336528359999671418926),(516,1053962173263995018),(519,704545),(521,1117021365884313699),(522,1085484072321990850),(524,1711436585125765149),(525,9150666037732418379808),(526,129205704024110),(530,136349643227225),(531,202317723639856),(532,2039894),(535,842259994824155166),(537,8855256894083166822423),(541,106393515609144219029667872),(542,623986464931942244692758552608),(543,3948067152569081397327),(554,139104664068210),(559,6107562013),(561,1117019165787865203),(565,247724370401951767),(566,1139540462795317436),(567,106394770402106484743864352),(570,9335151511563211866284),(571,7600932343567262761094),(575,59489240974877389944358554225391034390),(578,32988503302176),(579,1053962173465280683),(580,129205167063086),(582,120410819158130),(583,563012081130143773),(584,8117553798412569755763),(585,1058472368484212782),(589,1103511113872875566),(593,1085485721588998279),(595,7708172398804795360024292349599773),(599,37480722140563735369343010),(601,16443531378),(603,9335174030106943537182),(604,9298240006267967594703),(611,1099002567986659442),(613,1540279456911376406),(614,1540278906820018198),(615,8855419053354955046941),(616,1117024653010133024),(625,30226539961509963412791325),(626,30226429398166602210934808),(628,76471457997162163891142791),(629,11409891374),(634,972895731106496535),(635,1612415116274950179),(636,1085495618804785198),(640,190221686366290),(641,190221686366282),(642,190221619183690),(645,117269752556261899925921871),(649,10552659106528328155167),(658,9335169526511208603694),(659,106394327545145124940087408),(661,569518312129322200471960215577),(666,765704855117422638),(669,1135037413930401964),(671,871585959134056323021737222176),(672,1585329197416046624),(673,896279554946818086),(674,1823976541990764550),(675,71032730812578761746235438),(677,34760565381070958293868591),(684,1841990940500246534),(685,193520221224992),(686,193520221159456),(693,15705333875),(694,15705358563),(695,129205166981166),(696,134705409581170),(702,1824012830304206920),(704,1837523629186318408),(718,96767157788718),(719,30239187271703),(728,15637749806),(729,7707625168855826912316079257256008),(733,16443138162),(734,1117024664621220008),(736,1139540462795317429),(737,1892547),(746,626472622171607639805521715247),(755,68724845707293),(756,15436898419),(760,17531121683048928624328710),(761,9335169526510470668403),(762,33853944816845430664527916),(764,411077715827796721407849408258558233034758),(766,14351814606019314769930),(768,72544293987523164351414387),(770,1058470171943985198),(771,15772434571),(772,1085497817961938990),(778,9335169526510537777267),(781,1585335793613381664),(782,8670987648019867975723),(783,127005405274158),(786,70730646913613844368941103),(787,132502560841774),(791,626472622134709627167687671923),(792,581900130816564151433211117614),(793,1062978719843835950),(797,1139539913509019694),(799,1010265462141132813510994296857),(800,9335174029561348718773),(801,9335169526508390031475),(803,9335169510015715663987),(804,123323420671525002253295648),(805,5132063720829219372387287820574835),(807,132502493650990),(809,127005002620974),(811,103916399624238),(813,6936818046562150465651),(818,6936818044912748806259),(819,1103481976277581939),(820,1117013116661678214),(825,9335038907277064642675),(826,9334894774494520754291),(833,47832447057951),(835,8634058098081557733406),(836,132502292406318),(837,132503030603822),(842,1245217),(844,9297870667658014490654),(849,9335174030109896728734),(851,1080943079433035808),(852,71031734548761351169884206),(857,118208171581585),(859,70730646931628243549503534),(862,15704342561),(863,14315123789751604543522),(865,517972787932479537),(866,129205167005742),(867,15089887040847405711394),(868,12683968544),(869,9298240006267967332398),(870,131955220938833),(871,3514655),(872,3547451),(875,1058448726903808046),(876,16107626608),(877,1116992773346951200),(878,420),(879,132502762373166),(880,7600878292671192629279),(883,1445703312832987167),(884,3383583),(888,136351992504454),(892,74962034874231483970510935),(895,7158178967747667476526),(896,3186987),(897,517973337956999210),(899,132503701921838),(901,3481903),(902,3547439),(903,112443752373284640605765714),(904,9335137998562622144688),(908,569518312424578215683681878046),(910,3547447),(912,70730646877534465519370282),(916,127248593081348227167084566),(917,16644522142),(918,14429700126),(921,1058470170803527726),(925,3547457),(933,80273610948709),(936,39881505337842624211369948195810705439),(938,69519949954308829878681631),(939,3383631),(940,3481935),(942,8486322015906839584800),(943,3758489632),(946,2194797043434361205291775286313056591345281165443633250335),(949,3514711),(951,129206173704365),(952,711649014735487006),(953,13356005721448725102666),(954,57494912166266088324436146942078353439),(956,9298212941231439978587),(957,3514715),(959,76473598080703836034973810),(961,1035908187906162790),(965,4169446102449443758159),(968,1080944184179867760),(972,132505044328583),(973,3449191),(974,3481959),(977,76171182000705413717426206),(980,3416427),(984,11806974655894640771104),(986,1053922586415644778),(989,3481963),(991,3449203),(996,2040035),(998,1859767),(999,130307833077937),(1001,68727262249052),(1002,68725584363552),(1004,62126433886240),(1005,3416411),(1006,6107537440),(1007,30790016974870),(1008,424),(1010,136349240868998),(1011,1010265462141132819009291018272),(1015,1288077325875019807),(1022,12685025312),(1025,62126165450784),(1091,15906218030),(1093,396364600662482975),(1094,1121499673859096746),(1097,132503030833198),(1115,1135006073687965820),(1123,927841589400092719),(1125,14020966716625668972576),(1130,1441184319908610073),(1233,13356379571894910541922),(1234,1504246261309063238),(1235,1504264403250921542),(1241,68722698223645),(1248,1657386792527921231),(1250,6174670880),(1251,1117024662808395808),(1252,5906235424),(1255,131951059410991),(1257,517972787932479526),(1262,981868287690743863),(1263,13893214406),(1266,3547423),(1268,11142297321521979711530),(1269,3959816221),(1270,1441214006924009504),(1271,1080983767806247005),(1272,428),(1275,132505043869767),(1278,87971601784967),(1281,819754099772031030),(1282,8043712770668483002454),(1289,1139543212648317130),(1291,963850593868234838),(1293,3514721),(1296,3449143),(1305,1134987379708313724),(1310,14765744323),(1312,2029358041783033077782),(1318,963870386419851398),(1319,819735405792378934),(1321,3416445),(1322,9335115465721481019580),(1323,102815008604250),(1328,16107626630),(1335,1135035759427665981),(1336,1135026963468754974),(1337,927821796849270862),(1339,8633787858466026315806),(1343,132505715417264),(1345,1441220604195176480),(1349,127007553347719),(1354,132502963200105),(1362,103367400792108542871592982),(1363,835670),(1364,963870386419859479),(1379,986406529787338887),(1382,14430093390),(1388,13208332681418425950255),(1390,16710811702),(1391,1139543212648317098),(1399,1657386792527724591),(1400,1139544862318485724),(1412,8486186851289478258712),(1415,819734300642893855),(1419,6174736416),(1420,6174761042),(1422,68725584314442),(1425,1441220603993653277),(1430,1558304301117038671),(1431,134702725243050),(1432,416),(1433,190223900958794),(1434,121510666248348),(1435,120410483581133),(1439,981870490338172944),(1440,2147737622),(1444,68725382578205),(1450,113813010128967),(1451,96723363809133163582980128),(1453,1612416773058781282),(1458,13892198475),(1461,891425031278863905493223014470),(1470,11806425144171730042905),(1471,15089999657227509891106),(1472,109412145684615),(1474,3691380761),(1475,124807925784691),(1480,4026990623),(1484,1085497266461343889),(1487,1139544860908806301),(1489,9298240006267967471818),(1494,100616052662407),(1500,68723436552224),(1508,307042983687456028022492430370),(1517,132506990739537),(1522,1053962173465280650),(1525,10604380193),(1527,11812552750),(1528,842273196547817526),(1533,12214255649),(1536,1139547609687875765),(1539,247606446115881703097323814922),(1540,63779392733266),(1542,15503638582),(1548,70730646931628243616350342),(1556,129207314809039),(1557,112443752373284640605503538),(1562,129206509478033),(1564,130306088231117),(1568,132505044304017),(1572,1135020365459718225),(1574,1139544862318485692),(1590,136349105905695),(1592,1058470171944542378),(1595,11031603344631304355874),(1598,26391433527334),(1602,986394982230515846),(1603,11806479189566281744401),(1604,1892406),(1606,1053963823470960778),(1610,62870636585529175610327175),(1612,9298140884735168348190),(1613,136353804386393),(1624,102815008604188),(1628,102816753819818),(1631,1139539913509134509),(1633,138553096110173),(1637,819734302320672815),(1639,8634112154473641828406),(1640,53199082463666751790989448),(1641,1139513522210095274),(1644,8043708243432174190624),(1649,8855491084563197567006),(1659,963883580156223566),(1662,1139547610761617589),(1664,1053925882802675799),(1667,12282216478),(1669,1053962173465305226),(1670,9298280541963685331113),(1676,1139535512979595432),(1679,87421443252359),(1682,927827294809628700),(1685,623996742093032377854448730280),(1687,103366957998188231465033759),(1688,108202698242195238399959087),(1693,70730646931632093517660294),(1702,136351522848936),(1711,124806650757288),(1717,65893947393870761792094364),(1723,1612345298024603689),(1726,8486430102296889712670),(1729,1053941280395296874),(1732,96768365748270),(1733,8486430115490425069607),(1739,8633913996085943459883),(1740,8043483057952845250653),(1741,10470228001),(1743,1035926881885814886),(1745,1117019163639275559),(1749,11437373169657520111647),(1753,1441214007192444960),(1759,136353267449903),(1762,14362820694),(1763,747805852612901954708832616486),(1773,1067482318263410859),(1775,8486322015906839584791),(1777,1085496716705767594),(1780,1085496717511073962),(1785,111829881547431942942285874),(1787,413),(1789,4026990624),(1791,8634058125025498710151),(1794,517972787932512298),(1802,4026925088),(1803,11878760480),(1804,138555109883997),(1805,12987624833858474311712),(1810,1441182120080048145),(1812,6789090952341407989849),(1813,1135020366264647741),(1819,136355548635153),(1821,136353266655263),(1824,1121528812259319953),(1825,136351656902713),(1832,62128313196576),(1833,1139543211641364653),(1834,136349105922095),(1835,11807033179050565034016),(1844,8043744286519219970071),(1852,203417369329699),(1854,10470162465),(1859,1135020365459718191),(1867,1558304301049831453),(1871,108203104088588605979025455),(1872,1117021362930966571),(1875,10604445729),(1879,1135039057962598493),(1880,106394770402113085169074208),(1883,1035941170838364191),(1888,136353267449887),(1895,1585329197147217937),(1896,76171182131329593450250374),(1897,1360149213027319846),(1899,12483747926),(1901,8671005662968670707846),(1904,12987016784682498129949),(1905,10604478497),(1906,113260301500449),(1907,126454441230369),(1909,102814941495329),(1920,109412029908202684592807978),(1932,1116992773347270679),(1937,940906972121243738287561424925),(1938,1080966725577523312),(1941,8634058125027982229642),(1945,104581381609640746623664220),(1946,70730204155700334916419614),(1951,119857371365409),(1953,9298244509318241714383),(1960,11807033199947459985440),(1961,8486322008206566809616),(1967,16644292641),(1969,626472622171607642005485142204),(1972,11812519982),(1975,113262785183791),(1979,1855545174051389472),(1980,1585317101915709472),(1993,11806479219253095694365),(1996,63228093358167),(1999,1558308699096408138),(2001,1139543208419901470),(2008,136905037275306),(2011,9187577554574280925337),(2012,11409866798),(2013,76473450488742895968469198),(2016,107212048482320),(2017,1558308699163549783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a01fc66f009d 0x2fec3958157175a 0x2fec33780150072 0xbf201cc0150072) (w 0x2065dc8a8304ca 0x12da048c61b0c7d 0xac00f40938486 0x321200fc0150e56)) (q (w 0xe43458f690392 0x16c484402b803e 0xa40e4802b0147 0xe400f868b1ed2) (w 0xa042e081ac8057 0x17bc1678a13043a 0x2a601c801d0a4a 0x2ac76b801d02d5))) (q (q (w 0x45421e40ad809e 0x13c00e867b1b8a 0x1e1475840ad815a 0x2b60568df7003a) (w 0x7c01585e90152 0xe7c36189ea8153 0x24244a2898910aa 0x19ec6e2801d1322)) (q (w 0xfda055c04f0156 0x6145d680b3824e 0x2a4055804f022a 0x3ee2055c01f0056) (w 0x28c00181c90442 0x13c01c85250156 0xac05680a9003e 0x347c059402b803e)))) (q (q (q (w 0x267c17f8080809f 0x25ec45889451062 0x286c02780819212 0x2146fb873513e2) (w 0x28e00e85e90072 0x24247438c871019 0x2146fb87350146 0xac00e85e90072)) (q (w 0x12bc1b340a3803e 0x23542e5804107ca 0x3a842b1870305fe 0x25144c488311322) (w 0x1a3c484897b1162 0x37dc39a80390c16 0x13c00e87e10f76 0x27c450d804f0102))) (q (q (w 0x10600e8df70e6a 0x104027c01d1b7d 0x10600f802b0146 0x242425381e100b5) (w 0x1243688df70fa2 0x16c2ea80ba80b7 0x19ec6e285e90072 0xa400e89f10ef6)) (q (w 0x7c0158041009e 0xac33c80288057 0x1063598cca8057 0xac5fd8025003d) (w 0x7c01f802b802a 0x20945528828807f 0x1046e2404f9042 0x10600a801d11ba))))) (q (q (q (q (w 0x16e00a80fb003d 0x23746658d1f003d 0x16c01f8015003a 0x19ac08a852a80b7) (w 0x16c40d804109be 0xac00f801d002a 0x7e015866f007e 0x106426e84db0be9)) (q (w 0x2144788b490c36 0x237401c860b0b7e 0x37dc3e88785003a 0x235c1998e1504ca) (w 0x1622020c01517f6 0x23a46cb85c7152a 0x2b741cf8041199e 0x239c46e85e90072))) (q (q (w 0x98c3f087bb0f3a 0x7446b83331c2a 0x7c41e801517f6 0x7600a803f0056) (w 0x7600e866f0055 0x7600e866b0055 0xfac00e83490051 0x19bc497401d803a)) (q (w 0x5600e801511b6 0x1424164401d862a 0x77c1cc84e4803f 0x148428e86190786) (w 0x39442a080f906d6 0x215422789c1134e 0x1ec44cb89451c86 0x1cd43c287b70eb2)))) (q (q (q (w 0x3b8c00a8df70fc2 0x176408f83e107fa 0x85c2f486330bae 0x85c0134029802a) (w 0xa644ab402b802a 0xac4a28e5102e6 0x13ec08f8ee3132e 0x37dc3db87850b7e)) (q (w 0x262400a87e10eb2 0xff417040298052 0x15ba01cc015042e 0x5401485e906de) (w 0xe2014c0290692 0xff439985e90692 0x1fbc4334039802a 0x4ac00f403f91ba))) (q (q (w 0x14d40d6401f802a 0x85c4d286cd0322 0x377c0a94041802a 0xfc020839f1afa) (w 0xd9c39a86e90eae 0xd2c32b812b04c6 0xf400f832b065a 0x47c1f08ee30cda)) (q (w 0x1b2c30285d70c76 0xe401482170bd2 0xfac014401f802a 0x7e014866f003e) (w 0x111c300850905ad 0x15c33183b3158e 0xc9c09584750742 0x118c00a8215041e)))))) (q (q (q (q (q (w 0x47c00a4029803e 0xb5c28789c6807f 0x26240fc87030bb2 0xc9c23a83a10cc6) (w 0x7c0148991002a 0x3b8a014c015041e 0xa60148041807e 0x353202dc0270029)) (q (w 0x143c29a82c919a6 0x18c2a08669101a 0x19d44a288790256 0x265c6fb8785002a) (w 0x16c00a811f1dc6 0xa144cf40298052 0x265c0fc80819312 0xa400f80271322))) (q (q (w 0x123c42a4027802a 0x3d7c4a2899f023e 0xa40138997002a 0xa143f788f0804f) (w 0x123c4264029807a 0x1f02042c285127a 0x11cc5a0870f0bfa 0x127c0a483e10a1a)) (q (w 0x150403485630a1e 0x22d44a3898b1ca2 0x1efc6fb878511e2 0x21ca042c0850dba) (w 0x1244f288e90fde 0x28e771866d007a 0x279470287ef11cd 0x2bc054c03d0092)))) (q (q (q (w 0x2bc70240ab9dc6 0x7e405180ab10e2 0x7c336811f01a6 0xeb2051c015004e) (w 0x213c70a85e70a46 0x26344c9803f14de 0x21ea055cdf70fa2 0x1d52056c871050a)) (q (w 0x2794336803d0052 0x2142014c1f90092 0x22a44b9899906fe 0xa601f8029015f) (w 0xa4056c0ad10e9 0x7e4013801f0156 0xa140ae40298146 0xa411f86bd1dce))) (q (q (w 0xa60fc801f0146 0x52051c2af0029 0x85c00a40ab8696 0x2e609680148167) (w 0x5205dc12b0029 0x49400a40d38252 0x39e194801481c3 0x52074c11b0029)) (q (w 0x48400a40eb8226 0x3d608b801481e3 0x5207bc32b0029 0x7410640f986a2) (w 0x3fe107801481f7 0x52081c2150029 0x295c00a4105864e 0x44e5978014821f))))) (q (q (q (q (w 0x5208acc010029 0x742f8411797e2 0x46e2a380148233 0x5208fc01d0549) (w 0x33f400a41218ade 0x49665c80148247 0x52093c34f0029 0x7460341299ad6)) (q (w 0x4b600e8dc68257 0x52097ceeb0029 0x32c400a41338de2 0x4de7928014826b) (w 0x5209cc65b0029 0x18c400a413d8cca 0x50e0a18014827f 0x52047c08f0029))) (q (q (w 0x122400a415187a6 0x56e0e7801482b3 0x520aec6c50029 0x13400a415f911a) (w 0x5863008014809b 0x520b1cd190029 0x195c00a4169997e 0x5b6399801482d7)) (q (w 0x520b7c2130029 0xdc00a41718cea 0x5e63548014806f 0x520bdcb9f0029) (w 0x7ac00a417f8936 0x63e36580148313 0x520c8c1e50029 0x4c400a41939ca6)))) (q (q (q (w 0x6a60f980148263 0x520d5c6d70029 0xaa400a41b1883a 0x6d637f80148367) (w 0x520d2c01d0349 0x1400a41b98e0e 0x35606a8014800b 0x520ddc42f0029)) (q (w 0x13a400a41bf8436 0x71e00e81f48387 0x36a00ac2590029 0x7402940db803a) (w 0xfd43368950803b 0x2294439893f1306 0x37dc3c284fb131a 0x27c43b587e10eb2))) (q (q (w 0x14e0148027003e 0x18440cc82f70ebd 0x27142be88dd111e 0x143c26e84db0a82) (w 0x19b401e84910ea2 0xf84091835703aa 0x17642bc85dd0bbe 0x1e142b187030292)) (q (w 0x2a20ccc1f91bee 0x1504287866d00ea 0x37dc3c28199127a 0x27c02980ff03f2) (w 0x1d60148027003e 0x143c2ec81050d5d 0x219c43885410e06 0x7e46fb878500ea))))))) (q (q (q (q (q (q (w 0x21d203ac0530052 0x1244f288eb0a26 0x21203ac02700ea 0xbe413c4085807e) (w 0x2d5c59188cb02ca 0x178c01f88511d5e 0x25044c289990e06 0x21447588a912e6)) (q (w 0x2b46fb87d10e6a 0xa40fc805300ea 0x13ac0d640298082 0x19cc0b0812300a7) (w 0x237203ac1710cda 0x377c26e84db0eca 0x37dc3c287510fde 0x1e743ac804913ca))) (q (q (w 0x2d044f8876b0fc2 0x25c667863c810b 0xc1204ac0c7012a 0x1d4042c4fb010a) (w 0x23aa04bc03f1dc6 0x1244f280970a26 0x1fa04bc03f1dc6 0x4f4003832d0a6a)) (q (w 0x1dc42a0850f022a 0x2ec04b887510ce 0x5c477180750172 0x1d66fb8785007e) (w 0x23a441e85231e45 0x19b401e87ef11e2 0x27946fb87d1007e 0x9c01480750092)))) (q (q (q (w 0xf84170407f803e 0x21ec43985630ee6 0x1eec03f887510e2 0x9c01480750fc2) (w 0x123c49f407f803e 0x46204bc993109e 0x2143d1409f808a 0x1d403f803f015e)) (q (w 0x10400f80270052 0xf43f788ee804f 0x21e402489e502e6 0x9c1f580270053) (w 0x1fe13f8d8880eb 0x238c478837f1079 0x3d7c03a40859102 0x4c2013c02707d6))) (q (q (w 0x2a615380758cf6 0x21e2056c62f05e5 0x58605b81199682 0x3fc0738105015a) (w 0x25a056c2a70392 0x1b64056803f0102 0x7c054834903f2 0x7247dc401f804e)) (q (w 0x19bc013801f054e 0x9c3378f5f004e 0x26246978944803f 0x9e01e88ef10f2) (w 0x2d02040c64f06ad 0x272434c84d909ea 0x394222848b0892 0x1e642318ac70766))))) (q (q (q (q (w 0x1e64003864b003e 0x25e00f81b90c9e 0x18c406838d1929 0x21e470a894504c6) (w 0xdcc712880c8153 0x8b442a8e1b0a3a 0x333c0c08f5119a2 0x39e431b81090aea)) (q (w 0xb4c239864d05b2 0x135c01187210d5a 0x29fc7b485d9014a 0x1cd40fc87110b3a) (w 0x1b743df8df70f0a 0x118c05483af077a 0x17cc02e864b0716 0x2cc08280970372))) (q (q (w 0xfc08180bb00ae 0x13b41684023803e 0x1b6c0c180dd006a 0x8c08182630d16) (w 0x40c05d80570c96 0x7c2318105007e 0x15c00f81b90102 0x21e2011c1030176)) (q (w 0x34ac01ac68b1d82 0x7c0dc80230c9e 0x40c05d8057012e 0x8e0598105007e) (w 0xc843cc8b3701c9 0x12341d184c68103 0x2063278081000e 0xa0438886a11f75)))) (q (q (q (w 0x34aa052c45506ae 0x29429f868b00fe 0xf40138473098e 0x1e1401f810502e6) (w 0x2044f8876b1bee 0x8c08180bb00ae 0x2cc00f81b90ada 0x385c0b5402381ce)) (q (w 0xd9a013c0f7065a 0xf745f7407f8e76 0x1ff45f740818146 0x25c01a40a58046) (w 0x2fbc05280f7032a 0x7c01f80b90176 0x20401340358046 0x8e00f8023006a))) (q (q (w 0x2cc013c62717d5 0x1040114035803e 0x35f437383668047 0x841758aa90996) (w 0x4943b6868d09b2 0xcb41ac807f0226 0x100a03fc0b3007a 0x1a3426c82eb1552)) (q (w 0x1fc09c80f70cce 0xfc05d8bef04c6 0x3ec401a81510c12 0x6e405980391bd2) (w 0xfac3e4866d007a 0x20d201ac023003e 0x21b401cc87b06fe 0x279404287ef10b2)))))) (q (q (q (q (q (w 0x1a0c010407f8092 0x1fc0dc84b70d46 0xfac336803d007e 0x5d45f58023003e) (w 0x30c344407f803e 0x377c47488dd073e 0x27943708b410fde 0x12dc01c40818092)) (q (w 0xfc040885910da 0xfac336803d0372 0xd403f8023003e 0xc940da40238082) (w 0x1d402b805a806b 0x2ec01a8bee8073 0x58417940358046 0x3b8c12b875f05ea))) (q (q (w 0x224c0938263007e 0x7c33780350502 0x2ec3f281c30046 0xd414088930172) (w 0x1fe00f80230cde 0x1fc6fb878508dd 0xfc77180350d16 0x19bc05c80bb0072)) (q (w 0x3da200fc023003e 0xa1447840239bfe 0x145c271403591ce 0x25ec19680f910aa) (w 0x167c2a140399162 0x23bc4c88b4117ca 0x62400f88791312 0x16c7af80290166)))) (q (q (q (w 0x238478088dc80ff 0x181c08d408191ce 0x1a404a81c6810b 0x104c4b38b41019a) (w 0x264443c88ef128a 0x1b743df87e10f76 0x7c03f85e9010a 0x25e7af807f8052)) (q (w 0x2d043bd8f9f1cd1 0x21aa052c03d13e2 0x175c1f080a5005e 0xbe01e85e90166) (w 0x15643ee83b71d9d 0x33c44088eb00ee 0x1fbc0238e690192 0x279401e80a502a6))) (q (q (w 0x8e46fb87850092 0x20d2023c6dd0f7e 0x143c28b864d02f6 0x29dc23e8f991812) (w 0xbc3ae804710d6 0x10c41f5866d007a 0x1de3e48084805f 0x2962678e511085)) (q (w 0x1244f287750609 0x27a054c9f10ef6 0x36c00d80990bbe 0x29dc28285c50292) (w 0x1a1c438887310d6 0x2a443a886d10ce 0x27c43f0877b0f76 0x7c1f5802f00ee))))) (q (q (q (q (w 0x1e7c5b5402f812e 0x11a03bc5fd06f2 0x268a023c4310cda 0x21cc6718a770892) (w 0x1eec438887b1932 0x11c2f4818f0fc2 0xfac0178097003e 0x9540e34047812e)) (q (w 0xe940c780a88133 0xbc02383eb0bd2 0x6ea017c097003e 0x14a017c02f02ce) (w 0x11e05985ef0286 0x44c34d832d02bd 0x2774175868d0c9a 0x17644b4801505ea))) (q (q (w 0x1bac52980b31f62 0x1bac3ed8f9f0fde 0x1f242eb83e10fde 0x5fc7db40158166) (w 0x137c0af881b012f 0x145404680a7065a 0x238402588f108fa 0xf84336803d07d6)) (q (w 0x27e05987c90bae 0x137c0af80971025 0x43404680a7065a 0x21ac538887b08fa) (w 0x18241f0809f002a 0x19b47d885d7007a 0x378c01583eb0f92 0xbc0dc80470166)))) (q (q (q (w 0x2cc0178027003e 0x11e2f48084802b 0x23bc02381730179 0xfac00f801510f2) (w 0x9c00f8015008e 0x110a00ac02f0166 0x1c0c1f085d914aa 0x264468580390292)) (q (w 0x6240fc89890826 0x2ac029402792ce 0x9e013805a80a7 0x21e2046c26f1c29) (w 0xa400a801f004e 0x19b405e8020804f 0x10c425b801107d6 0x8601781b9004e))) (q (q (w 0x7e404d8b650291 0x16c4cf84131322 0x7c00a802112ce 0x2c7424c8580804f) (w 0x110c2f183e10d8e 0x38941e284490b66 0x1f5404d88cb08ae 0x267c70c880d1322)) (q (w 0x1f444bd88b112ce 0x5d40248df70e76 0x7c00a8021005e 0x21aa013c8ef004e) (w 0xadc45b402981b2 0x8cc1318bc91a1a 0x22d43058b910ebe 0x824119808c812f)))))))) (q (q (q (q (q (q (q (w 0x1c0c0a483e7012e 0x1efc3f0879d0c16 0x158c4bf88b50dba 0x12439d8e251326) (w 0x1d7c17b812a811b 0x7e45f782631c2a 0x203c712805f011a 0x1cec0dc897f1316)) (q (w 0x30e429d405f8092 0x1f4a046c1b90c52 0x139204bc57b0af2 0x102c04fc47d08f2) (w 0x110c1f08409163a 0x98c5c28097014f 0x26c22483c5011a 0x62402f87d50a2a))) (q (q (w 0xbec053405f82ea 0x44458b845b0892 0x29c443d87eb1932 0x17c436887110e6) (w 0x7c0ba81890052 0xbc00a8021004e 0xd0c5bf814e8053 0x112404682631c2a)) (q (w 0x26c22b8d771196 0x1fcc08887d50a2a 0x23a44708ccf11e2 0xa444088e311ce) (w 0x1f8439d87d10f3a 0x7c0ba80491bee 0x8601780150042 0xa6346811302bd)))) (q (q (q (w 0x2fac013802107d5 0x12da010c02f02ea 0x9e1f581b90152 0x27a02fc0a907d5) (w 0x2c5c30d844d05f6 0x219c64c81111e6a 0x21cc4358a7110f6 0x17c42f886d10e2)) (q (w 0x9c1f58df70f0a 0x84017801f00fe 0x155c4454027802a 0x3b9421f8037073e) (w 0x1af47738f3f17d6 0x84013840f17f6 0x21200ac01f002a 0x17a4010c0b300b6))) (q (q (w 0x9e00a8349003e 0x1d402d81031831 0x5400f8027005f 0xfa40348098806f) (w 0x1f843dd89450826 0x21e44b382a7002e 0x67a02fcf5f1322 0x35340e480e901ea)) (q (w 0x21540e08fb90dbe 0x26447808e9703f2 0x1dec4c48967128a 0x17c3f087bb13e2) (w 0xdc0138015003e 0x111200fc0150692 0x158c013cf4316b6 0x54337801e806f))))) (q (q (q (q (w 0x7e28b8f98802b 0x6245f28b811a75 0x14231405f800a 0x34c00a407f802a) (w 0x1dbc20286b0811b 0x28c2b88d5f0bee 0x262204bc16301ee 0x1f8425f879d0b1e)) (q (w 0x259c4cf87d51632 0x5740d780971986 0xac04285610242 0x2cc24980eb17de) (w 0x1fc00a8005007a 0x1084357402b811a 0x1422181ef0812 0x1f3c52a407f9a16))) (q (q (w 0x34ec0118d0b00fe 0xce44cf4023800a 0x27c4224877b12ce 0x41401180eb0342) (w 0x23401581890d6e 0x3a5c42a407f802a 0x3ac4b38991128a 0x1fc04689f10ef6)) (q (w 0x6ca015c0150056 0x55c0758d9b13fa 0x17c0d5840680ff 0x5403f802a80bf) (w 0x17e02f81548057 0xd242f48021005d 0x24d474b88448043 0x210a017c9511292)))) (q (q (q (w 0x64200fc937003e 0x3ee47b481850502 0x113c36c81a90d12 0x1dec01781a1003e) (w 0x2eb41a4812113e2 0x3c43f280ed0392 0x8400280eb01c2 0x940158015011a)) (q (w 0x14aa010c0150056 0xae027802589be 0x17a42e888870521 0xfac0ac815d0166) (w 0x5e40ac84450106 0x8a027c05f0862 0x110a011c01501c2 0x11244af896105ce))) (q (q (w 0x1401e89c51f32 0x330c1f586b703f2 0x13c35b81050046 0x384075808d0042) (w 0x11c1f54023802a 0x11e011808d0042 0x3ac0878d991f85 0x3362027c0f101c2)) (q (w 0x347c1c380331c52 0x204477088248067 0x2d401980838a4e 0x3ac3208475000e) (w 0xce0828df70f0a 0x17647cc804312c1 0x10e08a81230a1e 0xae05b80df0055)))))) (q (q (q (q (q (w 0x10c019864f000d 0x3ac00f81f901fe 0x1dec027802b004a 0x1401e89f10ed6) (w 0x9dc364813c800f 0x143c59f89ef022a 0x20a019c6cd138a 0x37dc3c2803302fa)) (q (w 0x61402683c68087 0x189c5f78fb909d6 0x8400381710086 0x55401280eb003e) (w 0x1dec027876b0056 0x234011804713e2 0x1e00a8005007a 0x11444128d1f0ffd))) (q (q (w 0x330c4e28f990087 0x7c012804f000e 0x1dec075808d007a 0x54002802313e2) (w 0x552003c02107d6 0x1dac3bd804f0056 0x17c002803d13e2 0x1c04683eb02ae)) (q (w 0x285a003c0150042 0x19bc0034015809e 0xd447540078042 0x204474402191d2) (w 0x38ac09d88208047 0x3e7c1f487788057 0x277459140359f32 0xac01a8969108e)))) (q (q (q (w 0x12439d89f10ef6 0x2ec05c84768057 0x6600c8b40808f 0x13605d80b90f05) (w 0x16841ea85b10b79 0x17e0e683b5088a 0xed42d084f90889 0xec42434081839a)) (q (w 0x1be401e40838166 0x21e433b8240811b 0x19dc0034097800e 0x6d407a8ee28133) (w 0x2cc2b5800700be 0x1040b3814c80bf 0x17c4f8877b081e 0x21e2020c0b3012e))) (q (q (w 0x1a2402fc03d0dc2 0x6d40e686770102 0x2cc2b580070176 0x143c16940978082) (w 0x259c1ed847d0a02 0x1bb439487db084a 0x32243f780d10dd6 0x5d443c803d0b0a)) (q (w 0x293407f81c506ae 0x27407a80970106 0x2cc2b58081036a 0x259a04dc0070082) (w 0x1fbc37587db1f86 0x21e401e8cc311de 0x20c0da80f50136 0x2cc2b580070102))))) (q (q (q (q (w 0x232040c0970082 0x2cc04b80810132 0x1a2c30f81b48103 0x2047718beb01ea) (w 0x1c14680070082 0x2e40cb816c8083 0x4f2040c3fd0176 0x3a40cf8ed101f2)) (q (w 0x2e1c223408381ea 0x23609f81291f72 0x20c046817100a5 0x10400386530102) (w 0x9142cd8fb880a7 0x204041808d00a6 0x14e02080070ca6 0x1040038653008d))) (q (q (w 0x166c090404780a6 0x1c0298047010a 0x293c05e8770808f 0x2ec05c86530cee) (w 0x16a029c041000e 0x1dd4156405b8082 0x1dec3678053000e 0x206023805b13e2)) (q (w 0x1dec040814d0559 0x11c029805b13e2 0x330c7e14047800e 0x1a2c02f405392ce) (w 0x1040238bef0cee 0x4ba023c05b000e 0x11c02080070ca6 0x1c33c8007051a)))) (q (q (q (w 0xa32020c0070cd6 0x1e020800701aa 0x31dc09640418836 0x69202dc229008f) (w 0x2d0202fc22b18ee 0x2061368c7d08d6 0xba2041c70101f5 0x1a042c29705ee)) (q (w 0x111c447408d9b46 0xe5c2bb83e10162 0x158c4e982690292 0x82204bc0731322) (w 0x3854114897b0826 0x25c0c5824f0ebe 0x1efc3f0879d0c16 0x2344c480978dba))) (q (q (w 0x23647780070d1e 0x201c6c18e41127d 0x223c5cc87ec8133 0x1c0c2bb80b10bb2) (w 0x98c04c8e9f13a6 0x6dc4f4807300c2 0x41c2bb82088137 0x2643af85631d3e)) (q (w 0x62c0398061049e 0x1e74385860b0136 0x26636e87bf0fc2 0x1844028e411d6d) (w 0x1a3c00080991b3e 0x12c03980108133 0x47d140998132 0x1cc62089448137))))))) (q (q (q (q (q (q (w 0x18456c880d072e 0x2763f0879d0826 0x28840db82cd05dd 0x36aa04fc0070dba) (w 0xa541e183a703c6 0x28e0db8ad90b16 0x201c4fb810b0609 0x1d3c05185630c6a)) (q (w 0xa8406b85590f4a 0x182c166809f031a 0x1b7451087e10f3a 0x184033807300da) (w 0x1dc5a0406d800e 0x158c74f89d30786 0x1b449f8939111e 0x182c0db807300ce))) (q (q (w 0x1b600387e10f3a 0x1de0a0897b0bf1 0x3b4a041c0830d7d 0x1f644f682f900b6) (w 0x168c30b405b84da 0x48c32f85d90d1a 0xde204fc2f511de 0xde41c040a38786)) (q (w 0x8140c585a700e6 0x1e7474f83c30aee 0x29e0db89d30fc2 0x8a405380670105) (w 0x50417c8ed3084e 0x1cd413687d913da 0x1f843858df70f6e 0x6dc63e4083836e)))) (q (q (q (w 0x2e642348dda814f 0x2b6382812c8153 0x42059c3cb0829 0x259a05ac1150722) (w 0x30a422183e11666 0xb344cf8c6d08d2 0x1c5a089f10ef6 0x2d04068803d159a)) (q (w 0x140a05cc00700e6 0x31c41f0886b14e2 0x1faa05ec5e90bae 0x29c131826b0152) (w 0x21c400380bd03f2 0x2f623f84cc8153 0x32c2ac87e70c91 0x21e2061c86d10b2))) (q (q (w 0x21c46be80c3017a 0x1cb401e40bd90ce 0x1ac03880bd0187 0x1e7451080a910ce) (w 0x1b743b5877b1436 0x2e443d89f10fc2 0x30a41b4406b800e 0x23743f9877b08d2)) (q (w 0x23c4039806113e2 0x1ae003806b10be 0x20412f833f00bd 0x262c4c287d90296) (w 0x1cd42df88a112d6 0x9b4056405f9bee 0x13444cb80d70686 0x16fc336899f0282))))) (q (q (q (q (w 0x2d0406387e10e16 0x27c436787ef007a 0x19c02f8007036e 0x11a02fc00700d6) (w 0x36cc136825f0686 0x21ec43a81b7010a 0x17c42c886d10e2 0x1c2c6fb87350b7e)) (q (w 0x1ac36e8a210fc2 0x1f45d14047800e 0x2c3c25c8c3511c2 0x11c42f88f1118e) (w 0x1c03589f10ef6 0x2cc07240478bd2 0x142420f8405096a 0x284c08286af0d56))) (q (q (w 0x17a456f85ef037e 0xbdc17185f880bf 0x27b46d9826d04be 0x1ae450896b130a) (w 0x214136825f00ed 0x6dc336899709a2 0x37dc39a801900d6 0x1b7451087e10e16)) (q (w 0x2d04068803d018e 0x1de003804700be 0x17bc509810508d9 0x3e8a03ec2cf15be) (w 0x21402d887502de 0x1b7439a870b1442 0x21642df8df70fc2 0x1dc43881b710da)))) (q (q (q (w 0x1de02385e9000e 0x3042a287230601 0x19b40ea803d0192 0xafc04f88ef1406) (w 0x19c13688030fb2 0x2d0400c87b702d2 0x217c44085e91bee 0x17c47580070096)) (q (w 0xde2023c077008e 0x1de74f89d30b4a 0x16456c80a30b15 0x6dc3f0879d1152) (w 0x3a7c05189d280b3 0x2a9a040c93f111e 0x27e4f886cf0fde 0x11c04f806d0139))) (q (q (w 0x214041406d800e 0x27c0db806d00b2 0x28840398b4100ce 0x1b600380470dba) (w 0x144204803f0d31 0x111c4ef84450892 0x1446be80c280a3 0x6dc43989d3072e)) (q (w 0x1c023806d10e2 0x145c07a884c80a3 0xf8450287830a06 0x110c222828f009a) (w 0x201403584690946 0x274a026c007127a 0x2d404c406b8162 0x1a3c4038469012e)))))) (q (q (q (q (q (w 0x11a43f6406d836e 0xe5c1e1844506f2 0x1e740368e9f13a6 0x202036c1b70fc2) (w 0x6dc03b4081836e 0x25bc042805a80ef 0x1b402c814100ee 0x19c02681b70102)) (q (w 0x1cc00c803d012a 0x1cd43f78b4100c2 0x1c744f2870d1bee 0x1e6c4f8877b0092) (w 0x6600386dd0f7e 0x93c3af81e301f9 0x1e6c74f87bf0036 0x21403581fd0dba))) (q (q (w 0x6e024871d036e 0x2164436887314ee 0x144347801910e2 0x30aa00cc047000e) (w 0x27b43ec811f057e 0x1b743df8df70e6a 0x23ac351808c809b 0x23740258ccf009a)) (q (w 0x35c3e2871500e6 0x1b743df8b41012a 0x217c4408047000e 0x163a026c68f0032) (w 0x93c30c83e116aa 0x842ed877304a6 0x1e6c6fb87b711d6 0x333c59887a90dba)))) (q (q (q (w 0x8647888e911ce 0x1340108469004d 0x18403987f311ba 0x64667885f11ce) (w 0x1c02386dd0f36 0x27943f782ac8033 0x62010c0190092 0x62010c021079a)) (q (w 0x1a00cc021181a 0x19e400c402180e6 0x11e33d8018804f 0x1a026c66f0031) (w 0x62028c04d1c76 0x1902028c0511a0e 0x2dfc1b240598156 0x244132826705fa))) (q (q (w 0xa9a030c7350f0a 0x14403a8019009a 0x51c4cf40678032 0x38647cc406b92ce) (w 0x4c476d406d92ce 0x255c7cf896680e7 0x17a433d8a1307c2 0x1b6036895680ef)) (q (w 0x19c33d807300ee 0x13401389f10ef6 0x1f92039c01900a2 0x23a005c00b0176) (w 0x37cc01c82930c86 0x26444ab898912ce 0x259a01cc6dd0f7e 0xe403640779f32))))) (q (q (q (q (w 0x1cc02381310016 0x640038067004e 0x64683804d00a2 0x3d7a00cc1670017) (w 0x92a013c00b0cd6 0x88c38c403981f2 0x103c071803f10d6 0x9c00c800b1dc6)) (q (w 0x154c06583d6808f 0x21ac00b8fc3077e 0x29c01f812f008a 0x5dc771885917f6) (w 0x27c43bd876b04da 0x2c207800710ea 0x10c400c802710e2 0xb45304017808e))) (q (q (w 0x5e0058047002e 0x2fec054803710e5 0x1dec771866f0126 0x21c436e879b13e2) (w 0x11c2348019004e 0x21e40058beb002e 0x117c09a400b8032 0x3a5c4084017821e)) (q (w 0x2df44ee8cf71a02 0x347c2938803014a 0x3ac0698145009e 0x1dec25e800b000e) (w 0x12439d89f11436 0x82c40840198852 0x3b4c6c58101004a 0x149c30e80490e1a)))) (q (q (q (w 0x1dec50d804f1a3e 0x6407080d313e2 0x12f4005800701d6 0x6633585e90852) (w 0x3ac05081f90065 0x1c00c89cf01a6 0x66337866b0016 0x286c3ec85411c55)) (q (w 0x3ac66189f1015e 0x64005800701a6 0x9e4ee88e08033 0x2c5c23c8b8509c9) (w 0x1f7413684591f32 0x5c3a58d991632 0x38408b810f026e 0x5e06980f101d6))) (q (q (w 0x112423382db15dd 0x3e7c013402d800e 0xcb4016844307c2 0x347c29387d91006) (w 0x286c3bd800b000e 0xf46fb87b713e2 0x117422f884c804f 0x16c7a98101036e)) (q (w 0xb6024870d0e76 0x1b1c7bb83b70875 0x164159808f044a 0x37dc12f802d0b7e) (w 0x8e4024873b007a 0xcb433686dd0f7e 0x19ac0e886a7057e 0xb64f88a1b01e6))))))))) (q (q (q (q (q (q (q (w 0xce4f78f9912c5 0x3c400c80270059 0x1243868141002e 0x19b401e803304da) (w 0x1c00580d301d6 0x25a47c98846802f 0xcc00b8cc31f32 0x19b4024803d0e76)) (q (w 0x2c00380d301d6 0x3e6450b40178cde 0x347c3bd804e8033 0x3ac73e8d9b13e2) (w 0x9e005840f01a6 0x11744064017802e 0x265c13686db1a3e 0x34c07581330342))) (q (q (w 0xb600b800b000e 0x326c68f86cd0341 0x3c43f2867b014a 0x34c075802d01c2) (w 0x5c4cb80170016 0x38407887e500ea 0x9c00b800b005a 0x9e1a28d24802f)) (q (w 0x26cc34f85d90239 0x27142248d25068a 0xb66fb87d11986 0x1fec402854b100d) (w 0x8e01180a104d6 0x206c414854b1055 0x267c59188548067 0x286c7218eb10d66)))) (q (q (q (w 0xde024873b13e2 0xe42c88bdb0341 0x5c00382cf0bde 0x1163e682ce8073) (w 0x1ed2023ce551c29 0x28cc3bd807d165a 0x1d2c0c3837f13e2 0x4d453981971b32)) (q (w 0x3c407580e1021e 0x9c624404d81a6 0x157401b8d1f008e 0x286c33b805f1986) (w 0x3ac003866d13e2 0x2c00b804d01a6 0x19ac0698038804f 0x3ac33580530016))) (q (q (w 0x9c01e89f10ef6 0x211a01cc00b01a6 0x225c4b4804f86fe 0x17c028ccc31f32) (w 0x1b743df82390072 0x3ac00b8027007a 0x1ca2013c00b01a6 0xf436e8c9b00f2)) (q (w 0xb2428780768073 0x347c72b832d011e 0x12439d80010072 0x27c43bd803d028a) (w 0xac68f853e8073 0x19dc01e81450072 0x19ac4f8877b1436 0x34c07880eb000e))))) (q (q (q (q (w 0x9c0058017009a 0x6e2b1801a8057 0x209c4158829102a 0x238474b88e880a7) (w 0xba202cc8dd107a 0xcb404782931b46 0x12438e8e431bf6 0x68c165803a80b7)) (q (w 0x23c09e81390c8e 0x395c66c832d09b2 0x1cec075805b1a3e 0x87c07780d30092) (w 0x134336800101c2 0x3ac4f8877b00b2 0x347c01b403b81a6 0x330c799866d005a))) (q (q (w 0x27c43bd804d0076 0x257a01bc0d301d6 0x168c2878d311f32 0x23c09c80290592) (w 0x336426c8485065a 0x940198d1f0046 0x1ea436e879b003e 0x16401c80011662)) (q (w 0xcc68f802303f2 0x1ea401e801f004a 0x8e4f8877b1662 0x330c7998035009d) (w 0x8e400f84f70046 0x1e6c3df8037007a 0xac4f886dd0ef6 0x5c003804d004e)))) (q (q (q (w 0x2c06980f101d6 0x267c68f802c8047 0x1f9458b867b1936 0x1c022866f1986) (w 0x3c407580e1002e 0x96011800b01a6 0x52013c67b0045 0x5606980f101c2)) (q (w 0x3e6400f84df0085 0x1dec2ae855b005e 0x22200fc9f11436 0x154466c8031050e) (w 0x185402e81a10892 0x64c337821f0386 0x5400f850f1986 0x9401389f10ef6))) (q (q (w 0x38400b80070046 0x7e00580d301d6 0x6c519805f0f69 0x61c33b8d9f06fe) (w 0x1d2c0cd819f033a 0x5c0038117026a 0x6e00580f101c2 0x286c02f8cc30ab9)) (q (w 0x11144f884090892 0x19dc1d989df088e 0x34c07580e10036 0x19ec00b801f0016) (w 0x11a41968e568037 0x17bc0438a8b14aa 0x8e3cc800700be 0x2a2c1da84611e55)))))) (q (q (q (q (q (w 0xcb409d8052804b 0xc3403d86ad05d6 0x44342804b0d02 0x1a3c011802508c6) (w 0x1cec21880e1000e 0x14400580d30092 0x1dec3df80150472 0x5c01e89f10dba)) (q (w 0x7c00580d301d6 0x366400c40118036 0x6c0088131021e 0x34c07580f1003e) (w 0x2c03f800b01c2 0xd22008c3eb0017 0x2c0b940158016 0x66005828c802f))) (q (q (w 0x8441080bf11b9 0x1d7c132801c8037 0x6e753801a803b 0x21ec6fb80611709) (w 0x21d200fc86d10b2 0xbec401801f0136 0x6c409886710be 0x2c1a480071d4e)) (q (w 0x7e0758d9a8037 0x8600886950081 0x156a011c0d30035 0x143c1b287391436) (w 0x31345788d9b065a 0x2c16784b301d6 0x1aa012cc9b0036 0x1a54013cdf70f0a)))) (q (q (q (w 0x5c64d8e43004a 0x9601180210022 0x23c1498f190fbd 0x1c0008dfb065a) (w 0x7c01188ef004e 0x5c01e8c9b004a 0x6c01080111c86 0x200c219808a8037)) (q (w 0xba40628b088043 0x404782930fbe 0x8e024871d000e 0x8200dc0150035) (w 0x5c01e80111c86 0x640058349000e 0xd245548118804b 0x3a9c00880170016))) (q (q (w 0x20341358a40804f 0x20c401e80c51b46 0x440038173037a 0x6c00583490032) (w 0x200c01083848037 0x4472180070036 0x23bc00583490032 0x6e00583490022)) (q (w 0xf46fd832d0045 0x44721802502e6 0x6400d800b0692 0x2c1a4801111de) (w 0x368c00e899e8037 0x2c003897b1162 0x2c1a480111c86 0x20f200ec0190036))))) (q (q (q (q (w 0x23c46fd834501d6 0x44721801b003a 0x7c013800b0692 0x5c120401b804e) (w 0x5400888790022 0x540088f5e802b 0x6c68f8132802b 0x3ac73e4017802a)) (q (w 0x68471b880c8037 0x44075801701a6 0xfac00b401d802a 0x7400d80178016) (w 0x194406401d802a 0x4400b8945000e 0x2bc43bf80548023 0x11a00fc00b000e))) (q (q (w 0x7c59a8f63065a 0x3ac00b8007073a 0x44005801907d6 0x1ab200fc015003a) (w 0x16ec0018443191a 0x1124312808f02b6 0xfac47781a10002 0xcb4003800b02e6)) (q (w 0x34c024873b1cae 0x1c07583eb003e 0x5c00c80150016 0x267a000c01d0022) (w 0x395c0758855068a 0x41f580490e76 0x5c00a800b000e 0xd2400a80170036)))) (q (q (q (w 0xe00480018016 0x2003c3750001 0x4c0004009801e 0x3e1bb80008017) (w 0x2008c8890001 0x2c02b40139232 0x200ac0090006 0x170c00040179ede)) (q (w 0x6e1bd80008033 0x764e280eb1b31 0xfc28781a71389 0x240058003147a) (w 0x17f4006401f8002 0x3de40a982550a16 0x10fc2078e51138a 0x1bc00f891507d2))) (q (q (w 0x27c43678a1b00d2 0x247c3c8890d089e 0x6c449188650032 0x40098011002e) (w 0x3600580030012 0x3422780d30039 0xc004890d0f22 0xac200bc0010016)) (q (w 0x103c0388155016e 0x247c486801702ae 0x3406989150032 0x4600080130022) (w 0x14491878b1221 0x34c48a80110362 0x1e4400c891f001a 0x2c0008003121a))))))) (q (q (w 0x189c7e040058012 0x243443280631ede 0xc0008015000a 0x3ac6cc8b2c800b) (w 0x1dec00280d3122a 0x243400d892313e2 0x400580030012 0x78007088e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h31 h32 h48 h55 h59 h60 h61 h77 h95 h96 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3910,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,Z1894,Z2800⟩,⟨⟨Z395,Z3983,Z395,Z395⟩,Z1215,Z2080,(R u123 Z3100 123)⟩,⟨⟨Z610,Z4059,Z610,Z610⟩,(R Z1418 u60 60),(R (R Z2299 u13 13) u61 61),Z3517⟩,⟨⟨(R (R Z826 u96 96) u112 112),Z4152,(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,(R u98 Z1937 98),Z2901⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,(R u34 Z2131 34),Z3220⟩,⟨⟨(R u77 Z656 77),Z4093,(R u77 Z656 77),(R u77 Z656 77)⟩,(R (R Z1472 u13 13) u61 61),(R u48 Z2344 48),Z3585⟩,⟨(R u82 Z906 82),Z1764,(R Z2643 u119 119),Z3794⟩⟩,⟨⟨⟨Z194,Z3948,Z194,Z194⟩,(R u82 Z1115 82),(R (R Z2006 u71 71) u111 111),(R u123 Z2941 123)⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,(R u18 Z1302 18),Z2174,Z3324⟩,⟨⟨(R u77 Z702 77),Z4110,(R u77 Z702 77),(R u77 Z702 77)⟩,(R u32 Z1514 32),(R u63 (R u48 Z2390 48) 63),Z3633⟩,⟨Z948,(R u34 Z1801 34),Z2710,Z3842⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3965,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2040,Z3007⟩,⟨⟨Z544,Z4040,Z544,Z544⟩,Z1344,(R u48 Z2236 48),Z3424⟩,⟨⟨(R u48 Z784 48),Z4128,(R u48 Z784 48),(R u48 Z784 48)⟩,(R u32 Z1623 32),Z2488,Z3697⟩,⟨(R u18 Z984 18),Z1852,Z2761,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1044,Z1903,Z2805⟩,⟨⟨(R Z402 u71 71),Z3990,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1229 u96 96),Z2089,Z3111⟩,⟨⟨Z615,(R Z4063 u60 60),Z615,Z615⟩,Z1436,(R u77 Z2311 77),Z3538⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4156 u60 60),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4009,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1260,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u77 Z660 77),Z4097,(R u77 Z660 77),(R u77 Z660 77)⟩,(R u77 Z1490 77),Z2362,Z3594⟩,⟨(R u82 Z912 82),Z1769,(R Z2671 u60 60),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3953,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,Z2011,(R u123 Z2952 123)⟩,⟨⟨Z525,Z4027,Z525,Z525⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3331⟩,⟨⟨(R u77 Z706 77),Z4114,(R u77 Z706 77),(R u77 Z706 77)⟩,Z1532,(R u63 Z2398 63),Z3641⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3970,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1189,Z2047,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z550,Z4045,Z550,Z550⟩,(R (R Z1363 u31 31) u59 59),Z2253,Z3460⟩,⟨⟨(R u32 Z789 32),Z4132,(R u32 Z789 32),(R u32 Z789 32)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2513,Z3719⟩,⟨(R u82 Z999 82),Z1866,Z2776,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u34 Z1911 34),Z2875⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,(R Z1234 u96 96),Z2114,Z3194⟩,⟨⟨(R u77 Z646 77),Z4082,(R u77 Z646 77),(R u77 Z646 77)⟩,(R Z1443 u96 96),(R u48 Z2330 48),Z3553⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4160 u60 60),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1740 98),(R u123 Z2622 123),Z3765⟩⟩,⟨⟨⟨Z173,(R Z3938 u60 60),Z173,Z173⟩,(R u18 Z1089 18),Z1958,Z2921⟩,⟨⟨Z501,(R Z4013 u60 60),Z501,Z501⟩,Z1280,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨⟨(R u77 Z666 77),Z4101,(R u77 Z666 77),(R u77 Z666 77)⟩,(R u32 Z1502 32),Z2374,Z3603⟩,⟨Z922,Z1789,Z2680,Z3816⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3957,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u7 Z1135 7),(R u48 Z2020 48),(R Z2989 u60 60)⟩,⟨⟨Z531,Z4031,Z531,Z531⟩,(R u82 Z1328 82),Z2211,Z3339⟩,⟨⟨(R u7 Z729 7),Z4119,(R u7 Z729 7),(R u7 Z729 7)⟩,Z1536,(R u48 Z2446 48),Z3661⟩,⟨Z966,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u7 Z319 7),Z3975,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u32 Z1197 32),(R Z2063 u112 112),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u123 Z1376 123),Z2265,Z3467⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4144,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u34 (R u1 Z1668 1) 34),Z2539,Z3730⟩,⟨(R u82 Z1009 82),Z1874,Z2782,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1065,(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z3998,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u77 Z651 77),Z4089,(R u77 Z651 77),(R u77 Z651 77)⟩,(R (R Z1468 u13 13) u31 31),Z2339,Z3575⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4164,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1751,(R u123 Z2634 123),Z3786⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R u82 Z1108 82),(R u7 Z1971 7),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z513,Z4017,Z513,Z513⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3318⟩,⟨⟨(R Z694 u13 13),Z4106,(R Z694 u13 13),(R Z694 u13 13)⟩,Z1509,(R Z2379 u112 112),Z3618⟩,⟨Z936,Z1795,Z2696,Z3829⟩⟩,⟨⟨⟨Z288,Z3961,Z288,Z288⟩,(R (R Z1176 u71 71) u95 95),(R u48 Z2028 48),Z2998⟩,⟨⟨Z536,Z4036,Z536,Z536⟩,(R u82 Z1334 82),Z2223,Z3385⟩,⟨⟨Z778,Z4123,Z778,Z778⟩,(R Z1552 u96 96),(R (R u48 Z2456 48) u64 64),Z3684⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),Z2753,Z3880⟩⟩,⟨⟨⟨Z353,(R Z3979 u60 60),Z353,Z353⟩,Z1205,Z2070,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u32 Z1399 32),(R Z2275 u112 112),Z3493⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨Z1023,Z1881,Z2793,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3911,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z1898,Z2801⟩,⟨⟨Z399,Z3984,Z399,Z399⟩,Z1218,Z2083,(R u123 Z3101 123)⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,Z1423,(R (R Z2300 u13 13) u61 61),Z3521⟩,⟨⟨(R (R Z827 u96 96) u112 112),Z4153,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1075,(R u98 Z1938 98),Z2904⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4006,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,Z1254,(R u34 Z2132 34),Z3221⟩,⟨⟨(R u77 Z657 77),Z4094,(R u77 Z657 77),(R u77 Z657 77)⟩,(R (R (R Z1473 u13 13) u31 31) u61 61),(R u48 Z2345 48),Z3586⟩,⟨(R u82 Z907 82),Z1765,Z2647,Z3797⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3949,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1119 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u123 Z2942 123)⟩,⟨⟨Z520,Z4023,Z520,Z520⟩,(R u18 Z1303 18),Z2179,Z3325⟩,⟨⟨(R u77 Z703 77),Z4111,(R u77 Z703 77),(R u77 Z703 77)⟩,(R u32 Z1515 32),(R u63 (R u48 Z2392 48) 63),Z3635⟩,⟨Z949,(R u34 Z1802 34),Z2719,Z3847⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3967,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1182,Z2041,Z3010⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,Z1349,(R u48 Z2241 48),Z3451⟩,⟨⟨(R u32 Z785 32),Z4129,(R u32 Z785 32),(R u32 Z785 32)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2499,Z3703⟩,⟨(R u18 Z985 18),Z1854,Z2762,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1046,Z1905,Z2859⟩,⟨⟨(R Z403 u71 71),Z3991,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1230 u96 96),Z2091,Z3113⟩,⟨⟨Z616,Z4064,Z616,Z616⟩,Z1440,(R u77 Z2320 77),Z3540⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4157,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,Z1262,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u77 Z663 77),Z4098,(R u77 Z663 77),(R u77 Z663 77)⟩,(R (R Z1495 u95 95) u125 125),Z2363,Z3595⟩,⟨(R u82 Z914 82),Z1777,(R Z2673 u60 60),Z3806⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3954,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1129,(R u48 Z2013 48),(R Z2963 u125 125)⟩,⟨⟨Z528,Z4028,Z528,Z528⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3333⟩,⟨⟨(R u77 Z707 77),Z4116,(R u77 Z707 77),(R u77 Z707 77)⟩,Z1533,(R u63 Z2399 63),Z3642⟩,⟨Z961,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3971,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u32 Z1190 32),Z2053,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3462⟩,⟨⟨(R u48 Z790 48),Z4141,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1659,Z2525,Z3722⟩,⟨(R u82 Z1000 82),Z1867,Z2778,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,(R u34 Z1912 34),Z2878⟩,⟨⟨(R u1 Z415 1),Z3995,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1235,Z2115,Z3195⟩,⟨⟨(R u77 Z647 77),Z4083,(R u77 Z647 77),(R u77 Z647 77)⟩,(R Z1445 u96 96),(R u48 Z2331 48),Z3559⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4161,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1742 98),(R u123 Z2628 123),Z3773⟩⟩,⟨⟨⟨Z175,Z3939,Z175,Z175⟩,(R u18 Z1094 18),Z1959,Z2922⟩,⟨⟨(R Z509 u66 66),(R Z4014 u60 60),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1285,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨⟨(R u77 Z669 77),Z4102,(R u77 Z669 77),(R u77 Z669 77)⟩,(R u32 Z1503 32),Z2375,Z3613⟩,⟨Z924,Z1790,Z2690,Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3958,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u7 Z1141 7),Z2021,(R Z2991 u60 60)⟩,⟨⟨Z532,(R Z4032 u60 60),Z532,Z532⟩,(R u82 Z1329 82),(R u123 Z2212 123),Z3341⟩,⟨⟨(R (R Z747 u13 13) u31 31),Z4120,(R (R Z747 u13 13) u31 31),(R (R Z747 u13 13) u31 31)⟩,Z1545,(R u48 Z2448 48),Z3665⟩,⟨Z967,(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3976,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u32 Z1199 32),Z2064,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z560,Z4051,Z560,Z560⟩,(R Z1388 u95 95),Z2269,Z3488⟩,⟨⟨(R u48 Z795 48),Z4145,(R u48 Z795 48),(R u48 Z795 48)⟩,(R u34 (R u1 Z1669 1) 34),Z2541,Z3733⟩,⟨(R u82 Z1011 82),Z1875,Z2783,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1069,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1245,(R u34 Z2122 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u77 Z652 77),Z4090,(R u77 Z652 77),(R u77 Z652 77)⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2341 48),Z3578⟩,⟨⟨(R u82 Z901 82),(R Z4165 u60 60),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1752,(R u123 Z2635 123),Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3943,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z515,Z4018,Z515,Z515⟩,(R u18 Z1293 18),Z2166,Z3319⟩,⟨⟨(R Z695 u13 13),Z4107,(R Z695 u13 13),(R Z695 u13 13)⟩,Z1510,(R Z2381 u112 112),Z3619⟩,⟨Z937,Z1796,Z2697,Z3830⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3962,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2029 48),Z3001⟩,⟨⟨Z539,Z4037,Z539,Z539⟩,Z1337,(R u48 Z2224 48),Z3397⟩,⟨⟨(R u32 Z780 32),Z4125,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1617 32),(R (R u48 Z2458 48) u64 64),Z3686⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),Z2755,Z3881⟩⟩,⟨⟨⟨(R u7 Z362 7),Z3980,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1211,Z2074,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z581,Z4055,Z581,Z581⟩,(R u32 Z1400 32),Z2276,Z3495⟩,⟨⟨Z805,(R Z4149 u60 60),Z805,Z805⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨Z1025,Z1886,Z2794,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1900,Z2802⟩,⟨⟨(R Z400 u71 71),Z3985,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1224,Z2086,(R u123 Z3105 123)⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,Z1428,(R (R Z2302 u13 13) u61 61),Z3524⟩,⟨⟨(R (R Z829 u96 96) u112 112),Z4154,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,(R u98 Z1731 98),Z2594,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4007,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,Z1256,(R u34 Z2134 34),Z3222⟩,⟨⟨(R u77 Z658 77),Z4095,(R u77 Z658 77),(R u77 Z658 77)⟩,(R u77 Z1479 77),Z2354,Z3589⟩,⟨(R u82 Z909 82),Z1766,Z2653,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1120 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2947⟩,⟨⟨Z522,Z4024,Z522,Z522⟩,(R u18 Z1306 18),Z2185,Z3327⟩,⟨⟨(R u77 Z704 77),(R Z4112 u60 60),(R u77 Z704 77),(R u77 Z704 77)⟩,(R u32 Z1516 32),(R u63 Z2394 63),Z3637⟩,⟨Z950,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3968,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u32 Z1184 32),Z2043,Z3013⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,Z1355,(R Z2247 u60 60),Z3456⟩,⟨⟨(R u48 Z786 48),Z4130,(R u48 Z786 48),(R u48 Z786 48)⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2511,Z3716⟩,⟨(R u82 Z997 82),Z1855,Z2767,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3916 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1048,(R u34 Z1906 34),Z2871⟩,⟨⟨(R Z404 u71 71),Z3992,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1232 u96 96),Z2096,(R Z3123 u128 128)⟩,⟨⟨Z617,Z4080,Z617,Z617⟩,(R Z1441 u96 96),(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4158,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1737 98),(R (R Z2619 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3936,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,Z1267,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u77 Z664 77),(R Z4099 u60 60),(R u77 Z664 77),(R u77 Z664 77)⟩,Z1500,Z2364,Z3596⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,Z2678,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u48 Z2016 48),Z2965⟩,⟨⟨Z529,Z4029,Z529,Z529⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3335⟩,⟨⟨Z723,Z4117,Z723,Z723⟩,Z1534,(R u63 Z2401 63),Z3644⟩,⟨Z962,(R u98 Z1827 98),Z2736,Z3866⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3973,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u32 Z1191 32),Z2056,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z555,Z4047,Z555,Z555⟩,(R (R Z1366 u31 31) u59 59),Z2258,Z3463⟩,⟨⟨(R u32 Z791 32),Z4142,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u34 (R u1 Z1663 1) 34),Z2537,Z3724⟩,⟨(R u82 Z1007 82),Z1868,Z2779,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3920,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z3996,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,Z2116,Z3196⟩,⟨⟨(R u77 Z648 77),Z4084,(R u77 Z648 77),(R u77 Z648 77)⟩,Z1447,(R u48 Z2332 48),Z3560⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4162,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 (R Z1745 u66 66) 98),(R u123 Z2629 123),Z3774⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u82 Z1103 82),(R u7 Z1962 7),Z2932⟩,⟨⟨(R Z510 u66 66),Z4015,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,(R u98 Z2160 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u77 Z670 77),Z4103,(R u77 Z670 77),(R u77 Z670 77)⟩,(R u32 Z1504 32),(R Z2377 u112 112),Z3614⟩,⟨Z926,Z1791,Z2691,Z3823⟩⟩,⟨⟨⟨Z275,(R Z3959 u60 60),Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2025 48),Z2992⟩,⟨⟨Z533,Z4033,Z533,Z533⟩,(R u82 Z1331 82),(R u123 Z2216 123),Z3382⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z4121,(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,Z1546,(R u48 Z2450 48),Z3670⟩,⟨Z970,(R u98 Z1837 98),(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 Z322 7),Z3977,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u32 Z1200 32),Z2065,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z562,Z4052,Z562,Z562⟩,Z1394,(R Z2270 u112 112),Z3489⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4146,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨(R u82 Z1012 82),Z1877,Z2787,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1070,(R u98 Z1932 98),Z2897⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4003,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1247,(R u34 Z2125 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u77 Z653 77),Z4091,(R u77 Z653 77),(R u77 Z653 77)⟩,(R (R (R Z1470 u13 13) u31 31) u61 61),(R u48 Z2342 48),Z3579⟩,⟨⟨(R u82 Z902 82),Z4166,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1754,Z2636,Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3944,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z517,Z4020,Z517,Z517⟩,(R u18 Z1297 18),Z2170,Z3321⟩,⟨⟨(R u77 Z700 77),Z4108,(R u77 Z700 77),(R u77 Z700 77)⟩,(R u32 Z1512 32),(R u63 (R u48 Z2385 48) 63),Z3620⟩,⟨Z940,Z1799,Z2699,Z3835⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3963,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2031 48),Z3003⟩,⟨⟨Z542,Z4038,Z542,Z542⟩,Z1341,(R u48 Z2228 48),Z3417⟩,⟨⟨(R u48 Z781 48),Z4126,(R u48 Z781 48),(R u48 Z781 48)⟩,(R u32 Z1618 32),(R (R u48 Z2459 48) u64 64),Z3689⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2756,Z3882⟩⟩,⟨⟨⟨Z379,Z3981,Z379,Z379⟩,Z1212,Z2076,(R u123 Z3068 123)⟩,⟨⟨Z598,Z4057,Z598,Z598⟩,(R u32 Z1406 32),Z2281,Z3496⟩,⟨⟨Z808,(R Z4150 u60 60),Z808,Z808⟩,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3741⟩,⟨Z1027,Z1892,Z2795,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z1901,Z2804⟩,⟨⟨(R Z401 u71 71),Z3986,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1227,Z2088,(R u123 Z3106 123)⟩,⟨⟨Z614,Z4062,Z614,Z614⟩,Z1430,(R u77 Z2309 77),Z3536⟩,⟨⟨Z830,Z4155,Z830,Z830⟩,(R u98 Z1732 98),Z2597,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1259,(R u98 Z2145 98),Z3223⟩,⟨⟨(R u77 Z659 77),Z4096,(R u77 Z659 77),(R u77 Z659 77)⟩,(R u77 Z1481 77),Z2361,Z3591⟩,⟨(R u82 Z910 82),Z1768,Z2654,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3951,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1121 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2948⟩,⟨⟨Z524,Z4026,Z524,Z524⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3328⟩,⟨⟨(R u77 Z705 77),Z4113,(R u77 Z705 77),(R u77 Z705 77)⟩,Z1525,(R u63 Z2396 63),Z3639⟩,⟨Z951,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3969,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u32 Z1187 32),Z2044,Z3015⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,(R Z1362 u31 31),Z2252,Z3458⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4131 u60 60),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2512,Z3718⟩,⟨(R u82 Z998 82),Z1860,Z2768,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3917,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1051,(R u34 Z1910 34),Z2872⟩,⟨⟨Z405,Z3993,Z405,Z405⟩,(R Z1233 u96 96),Z2103,Z3177⟩,⟨⟨(R u77 Z645 77),Z4081,(R u77 Z645 77),(R u77 Z645 77)⟩,(R Z1442 u96 96),Z2329,Z3546⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4159,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨Z172,Z3937,Z172,Z172⟩,(R u18 Z1088 18),Z1955,Z2912⟩,⟨⟨Z498,Z4012,Z498,Z498⟩,Z1268,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u77 Z665 77),(R Z4100 u60 60),(R u77 Z665 77),(R u77 Z665 77)⟩,(R u32 Z1501 32),Z2365,Z3602⟩,⟨Z917,Z1781,Z2679,Z3813⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3956,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u7 Z1132 7),(R u48 Z2019 48),Z2972⟩,⟨⟨Z530,Z4030,Z530,Z530⟩,(R u82 Z1325 82),(R u123 Z2210 123),Z3337⟩,⟨⟨Z724,Z4118,Z724,Z724⟩,Z1535,(R u63 Z2402 63),Z3651⟩,⟨Z965,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3974,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u32 Z1196 32),(R Z2059 u112 112),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z556,(R Z4048 u60 60),Z556,Z556⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3465⟩,⟨⟨(R u48 Z792 48),Z4143,(R u48 Z792 48),(R u48 Z792 48)⟩,(R u34 (R u1 Z1666 1) 34),Z2538,Z3726⟩,⟨(R u82 Z1008 82),Z1872,Z2781,Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,Z3921,Z88,Z88⟩,Z1064,(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z3997,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,Z2117,Z3197⟩,⟨⟨(R u77 Z650 77),Z4088,(R u77 Z650 77),(R u77 Z650 77)⟩,Z1452,(R u48 Z2333 48),Z3572⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4163 u60 60),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1746,Z2630,Z3784⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,(R u82 Z1107 82),(R u7 Z1965 7),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,Z1288,(R u98 Z2161 98),Z3317⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,Z1507,(R Z2378 u112 112),Z3615⟩,⟨Z935,Z1793,Z2694,Z3826⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,Z1156,(R u48 Z2026 48),Z2997⟩,⟨⟨Z534,Z4034,Z534,Z534⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3384⟩,⟨⟨Z777,(R Z4122 u60 60),Z777,Z777⟩,(R Z1547 u96 96),(R u48 Z2453 48),Z3680⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R u7 Z323 7),Z3978,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u32 Z1202 32),Z2067,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z564,Z4053,Z564,Z564⟩,(R u32 Z1395 32),(R Z2271 u112 112),Z3491⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4147,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨Z1021,Z1880,Z2788,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,(R u98 Z1936 98),Z2898⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4004,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,Z1248,(R u34 Z2128 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u77 Z654 77),Z4092,(R u77 Z654 77),(R u77 Z654 77)⟩,(R (R (R Z1471 u13 13) u31 31) u61 61),(R u48 Z2343 48),Z3582⟩,⟨⟨(R u82 Z903 82),(R Z4167 u60 60),(R u82 Z903 82),(R u82 Z903 82)⟩,Z1763,(R u123 Z2640 123),Z3793⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3945,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R u123 Z2940 123)⟩,⟨⟨Z518,Z4021,Z518,Z518⟩,(R u18 Z1299 18),Z2172,Z3323⟩,⟨⟨(R u77 Z701 77),Z4109,(R u77 Z701 77),(R u77 Z701 77)⟩,(R u32 Z1513 32),(R u63 (R u48 Z2388 48) 63),Z3632⟩,⟨Z941,(R u34 Z1800 34),Z2700,Z3837⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3964,(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2034,Z3004⟩,⟨⟨Z543,Z4039,Z543,Z543⟩,Z1343,(R u48 Z2230 48),Z3422⟩,⟨⟨(R u32 Z783 32),Z4127,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u32 Z1620 32),(R (R u48 Z2460 48) u64 64),Z3690⟩,⟨(R u18 Z983 18),Z1850,Z2757,Z3883⟩⟩,⟨⟨⟨Z391,Z3982,Z391,Z391⟩,Z1214,Z2077,(R u123 Z3099 123)⟩,⟨⟨Z608,Z4058,Z608,Z608⟩,(R u32 Z1411 32),(R Z2297 u61 61),Z3498⟩,⟨⟨Z814,Z4151,Z814,Z814⟩,(R u34 Z1723 34),(R u98 (R u82 Z2583 82) 98),Z3745⟩,⟨Z1032,Z1893,Z2799,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
