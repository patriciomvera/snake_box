import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2387278 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688749) (lf 14832804051) (lf 3375425)) (node (lf 783705509597364358) (lf 101167352135830) (lf 6510338135) (lf 3539315)) (node (lf 85837127663781805736280076) (lf 106115221553312) (lf 1663147) (lf 131951865233436)) (node (lf 127005338427527) (lf 14027432077) (lf 8658067553) (lf 14362001475))) (node (node (lf 11208351879) (lf 97318524493969) (lf 118211661586583) (lf 3293515)) (node (lf 3422740499) (lf 66524279021593) (lf 13060754226330580041762) (lf 3383707)) (node (lf 1318945) (lf 56630687948871) (lf 13577380161131920359472) (lf 786467)) (node (lf 12416524425) (lf 936862535504150670) (lf 3482023) (lf 13825441870))) (node (node (lf 9597722763) (lf 7717969971) (lf 53332287332377) (lf 3391835)) (node (lf 5838675991) (lf 172627352436762) (lf 128108608643271) (lf 15369109520)) (node (lf 319523) (lf 7047094345) (lf 66528306159701) (lf 11677679662)) (node (lf 7315267629) (lf 132505178595533) (lf 3522847) (lf 16643981402))) (node (node (lf 3154255887) (lf 12685090997) (lf 1810525) (lf 3408231)) (node (lf 48930482233367) (lf 103915929829532) (lf 136905372803303) (lf 786456)) (node (lf 1876141) (lf 13893214411) (lf 136905641107641) (lf 131953610063926)) (node (lf 25841409253391) (lf 50033618214931) (lf 3211569) (lf 1015909)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 16443449557) (lf 3522881)) (node (lf 44533509398543) (lf 35737953558581) (lf 6376087631) (lf 3252619)) (node (lf 8117414157133615939724) (lf 811075) (lf 68727060930605) (lf 11677319203)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 8658034753) (lf 933955))) (node (node (lf 13356032135) (lf 132503030849681) (lf 118761685827734) (lf 3457359)) (node (lf 12013707411) (lf 106115288719529) (lf 860261) (lf 3506559)) (node (lf 2214797329) (lf 127008023060679) (lf 132506990739664) (lf 16107044899)) (node (lf 3154468875) (lf 1712209) (lf 3244301) (lf 15369683030))) (node (node (lf 11476787339) (lf 819754100241744018) (lf 66526963769369) (lf 3244381)) (node (lf 47832446984211) (lf 4362575917) (lf 127558852821158) (lf 136349106503696)) (node (lf 1368227) (lf 15638012103) (lf 112434676557187076642734132) (lf 131953073193006)) (node (lf 12684992683) (lf 132505178595473) (lf 3309861) (lf 15435874400))) (node (node (lf 5301723147) (lf 16443154581) (lf 53332555816989) (lf 3211625)) (node (lf 237595) (lf 11806492703664571351088) (lf 136905372803273) (lf 16107044888)) (node (lf 30239724216359) (lf 5436448843) (lf 136905573990584) (lf 12885450816)) (node (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3424567) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 48934106587159) (lf 3227973)) (node (lf 114909770817677) (lf 66524279136297) (lf 778319) (lf 3539321)) (node (lf 2214813711) (lf 1745097) (lf 16175177901) (lf 12885426211)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 3162371) (lf 13825163342))) (node (node (lf 1006739467) (lf 106114751733905) (lf 66526426882133) (lf 3342675)) (node (lf 12013756563) (lf 136902151184553) (lf 1908965) (lf 10939924496)) (node (lf 6509830161) (lf 127008023044231) (lf 64329148424243) (lf 16643981347)) (node (lf 11611234443) (lf 53331750412305) (lf 3211543) (lf 136353804124246))) (node (node (lf 9887797121270329483274) (lf 4094074931) (lf 136903762043081) (lf 3440993)) (node (lf 47832446984199) (lf 8389107757) (lf 66528037642343) (lf 1335320)) (node (lf 434217) (lf 15638143177) (lf 66528305946681) (lf 105565330604086)) (node (lf 15906250925) (lf 941365585509941392) (lf 3244331) (lf 1015904))) (node (node (lf 81605370723237347941498886) (lf 1396146674501828630) (lf 68725987057693) (lf 3375473)) (node (lf 6107127827) (lf 106115557171377) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 56628003266567) (lf 5436448781) (lf 68726792364093) (lf 12885688384)) (node (lf 792729753094504590) (lf 5973385299) (lf 3211577) (lf 16107143280)))) (node (node (node (lf 2617434119) (lf 106114751783085) (lf 12617996332616565440534) (lf 3211591)) (node (lf 7674638247921714299016) (lf 66524279119897) (lf 106390194929471084095537184) (lf 3391869)) (node (lf 1288081172622163990) (lf 125358554317000) (lf 62129454063665) (lf 14362001443)) (node (lf 12416524455) (lf 114912858300615) (lf 3293443) (lf 126457662455886))) (node (node (lf 5033287691) (lf 8855301943827363070096) (lf 53332287348761) (lf 3490135)) (node (lf 1237015) (lf 4093992987) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 53330676293657) (lf 1646665) (lf 1666395641519685682) (lf 105564793733166)) (node (lf 3288703019) (lf 62128917192777) (lf 3408159) (lf 1876058))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 12765570287955625001034) (lf 3162467)) (node (lf 100065692762246) (lf 95509714830349899516968988) (lf 66527500754985) (lf 548888)) (node (lf 1417385) (lf 50033081294923) (lf 13872528070710125068344) (lf 12214599734)) (node (lf 1433647) (lf 1728595) (lf 3457327) (lf 933989))) (node (node (lf 113809185431687) (lf 101717107859607) (lf 14832795804) (lf 3539313)) (node (lf 10470252690) (lf 869298094524989600) (lf 1941675) (lf 117658213859356)) (node (lf 100616656707719) (lf 14027432139) (lf 14020102025498287898684) (lf 131954281152576)) (node (lf 96768768655502) (lf 7852466261) (lf 3506491) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 35737416622121) (lf 16443416787) (lf 3408193)) (node (lf 927820697673220230) (lf 101167352037526) (lf 6510338127) (lf 3228021)) (node (lf 6936696433977169445004) (lf 581699) (lf 129757540335786) (lf 10469916700)) (node (lf 127005875298439) (lf 15906611405) (lf 8658067521) (lf 737347))) (node (node (lf 13355835527) (lf 132503030849705) (lf 118761685926086) (lf 3342667)) (node (lf 5570224147) (lf 94300641405253634983526424) (lf 13060808269526108487714) (lf 3408255)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 132507057856689) (lf 1335392)) (node (lf 15637881001) (lf 114363102478478) (lf 3514795) (lf 14362034262))) (node (node (lf 10403029131) (lf 7717937171) (lf 66526426865689) (lf 3440987)) (node (lf 47832447000599) (lf 172626681348122) (lf 128108608643239) (lf 126453501706256)) (node (lf 352291) (lf 7047159881) (lf 66528306159669) (lf 11677728814)) (node (lf 7315365933) (lf 114912858316945) (lf 3178789) (lf 1015898))) (node (node (lf 5301739535) (lf 12416622741) (lf 53332555817045) (lf 3424615)) (node (lf 48932092846103) (lf 1581121) (lf 132506789404873) (lf 827416)) (node (lf 1876149) (lf 13758980235) (lf 136904835801273) (lf 12214747190)) (node (lf 1360113478899417126) (lf 63227757748243) (lf 3309875) (lf 1876092)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 16443482325) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 35737953558569) (lf 778331) (lf 3375481)) (node (lf 8117414155484147122316) (lf 630857) (lf 13429734148748914294828) (lf 11678277678)) (node (lf 1384489) (lf 44535523139599) (lf 8657969249) (lf 16643981379))) (node (node (lf 109962438189190) (lf 106114751766673) (lf 118211594469526) (lf 3490127)) (node (lf 10403111059) (lf 136902151184567) (lf 893029) (lf 3539327)) (node (lf 4362346521) (lf 127008023109831) (lf 132506990739632) (lf 16107462768)) (node (lf 10994466657705893576714) (lf 53331750412365) (lf 3162383) (lf 126458199326806))) (node (node (lf 13624270987) (lf 98968060313746) (lf 66526426767385) (lf 3318163)) (node (lf 3691175943) (lf 4362575901) (lf 127558852591782) (lf 9664692240)) (node (lf 1400995) (lf 13490512009) (lf 136905641074869) (lf 11677876270)) (node (lf 15906218155) (lf 132505178579089) (lf 3326245) (lf 16107044960))) (node (node (lf 3154239495) (lf 1499191) (lf 68725718605853) (lf 3342697)) (node (lf 6107144219) (lf 11806492703664571351072) (lf 136905372803241) (lf 933912)) (node (lf 56628003282983) (lf 6241755211) (lf 136904768684216) (lf 113262583201856)) (node (lf 97318524510375) (lf 118211795902611) (lf 3473719) (lf 15436054630)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 12617996333166656897094) (lf 3293509)) (node (lf 114910844559501) (lf 66524279136281) (lf 53332555800657) (lf 3187075)) (node (lf 2214780943) (lf 1876169) (lf 1080994217999302828) (lf 12886237248)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 3187075) (lf 13825212494))) (node (node (lf 2885787659) (lf 132504104607913) (lf 48934106603545) (lf 3359063)) (node (lf 14161240211) (lf 864792845495992488) (lf 1941733) (lf 95667175669776)) (node (lf 6510092321) (lf 963883583378350214) (lf 63228563054643) (lf 16644333688)) (node (lf 11745452171) (lf 62127843434513) (lf 3490077) (lf 14362312790))) (node (node (lf 86321394720907) (lf 4094107701) (lf 119311374647496) (lf 3490145)) (node (lf 84023517546404981246148614) (lf 8389107741) (lf 62129454243913) (lf 11677319192)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 66527500640313) (lf 113261912113206)) (node (lf 12684992653) (lf 1080978823360118928) (lf 3309867) (lf 15436914790))) (node (node (lf 96216999387275) (lf 1396146674501730326) (lf 68725718556701) (lf 3457393)) (node (lf 221195) (lf 106115557171361) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 14020102025498824900700) (lf 12885729344)) (node (lf 96768768688294) (lf 6241820755) (lf 3359035) (lf 16643981426)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 119311441748167) (lf 3342663)) (node (lf 1204243) (lf 35737953443865) (lf 106390194929471084095471648) (lf 3416479)) (node (lf 1288081172622163982) (lf 1630279) (lf 13577380161132188991568) (lf 14362632278)) (node (lf 15637749927) (lf 114912858267791) (lf 3326211) (lf 131955220676686))) (node (node (lf 2885902347) (lf 1466419) (lf 48934106505241) (lf 3539287)) (node (lf 1677910035) (lf 3422904347) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 106113677893777) (lf 5436416071) (lf 1666395090623021106) (lf 11677491246)) (node (lf 4094009387) (lf 53331750363153) (lf 3440927) (lf 15435874394))) (node (node (lf 1171471) (lf 12685058227) (lf 12765570287955625000986) (lf 3228003)) (node (lf 117657878806662) (lf 106115557138589) (lf 66528037642313) (lf 13825064984)) (node (lf 1482921) (lf 50033081278475) (lf 13872528070709319761976) (lf 12214640694)) (node (lf 26941189349415) (lf 63227757764691) (lf 3506479) (lf 1876082))) (node (node (lf 113811198713999) (lf 100617327796375) (lf 14832730268) (lf 3391859)) (node (lf 10470252682) (lf 106115490054320) (lf 1859787) (lf 10469720092)) (node (lf 127005875314855) (lf 15906480331) (lf 25636634718) (lf 12885835840)) (node (lf 96218677297294) (lf 7852499029) (lf 3522875) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 62125695688745) (lf 14295916693) (lf 3440961)) (node (lf 927837190347636870) (lf 100617260679318) (lf 794719) (lf 3309941)) (node (lf 8117288054694580748428) (lf 614467) (lf 1941613) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 8707854109071898132620) (lf 8658034801) (lf 786499))) (node (node (lf 11208417415) (lf 106114751783057) (lf 972895731106496662) (lf 3359055)) (node (lf 5570256915) (lf 106115288719541) (lf 126459139874978) (lf 3441023)) (node (lf 4362346525) (lf 98531217785703672605851654) (lf 132507057660081) (lf 15435874339)) (node (lf 1400875) (lf 114363102445710) (lf 3547567) (lf 14362083414))) (node (node (lf 13624254603) (lf 92487031301390908245950482) (lf 66526963769417) (lf 3490139)) (node (lf 3691175955) (lf 1548349) (lf 128108608413863) (lf 131951059927056)) (node (lf 417827) (lf 14027399367) (lf 68727329415221) (lf 11677769774)) (node (lf 7315234829) (lf 132505178595529) (lf 3195173) (lf 827488))) (node (node (lf 43433863553039) (lf 16443187381) (lf 53332555817037) (lf 3457383)) (node (lf 48932092846089) (lf 35738222010417) (lf 136904835915977) (lf 1875992)) (node (lf 1026919682631073954) (lf 13893197963) (lf 136905574121688) (lf 136351656640566)) (node (lf 1360113478899417102) (lf 63228026183699) (lf 3359031) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 16443416725) (lf 3178821)) (node (lf 97317584773263) (lf 35737953558553) (lf 6376054863) (lf 3424633)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 13429788191944442740780) (lf 12214255651)) (node (lf 3288670247) (lf 44535523106831) (lf 8657969217) (lf 1015875))) (node (node (lf 109962438246537) (lf 132504104607917) (lf 1777753) (lf 3244369)) (node (lf 12013723795) (lf 136901614297257) (lf 958565) (lf 9663873040)) (node (lf 6509830169) (lf 118211393151111) (lf 132506990543024) (lf 933923)) (node (lf 96218878664843) (lf 53331750412361) (lf 3244303) (lf 131955757547606))) (node (node (lf 13624500363) (lf 1482805) (lf 103972048106303450790821912) (lf 3375457)) (node (lf 5838659591) (lf 8389140541) (lf 127008761233574) (lf 10469212184)) (node (lf 1466531) (lf 14564335817) (lf 134705476960436) (lf 136351119769646)) (node (lf 12685025453) (lf 132505178546321) (lf 3211559) (lf 933984))) (node (node (lf 5301723143) (lf 31339772796951) (lf 68725987057749) (lf 3244397)) (node (lf 6107144219) (lf 11806492703664571285536) (lf 9150666052579048063144) (lf 16643981336)) (node (lf 30239724199943) (lf 6241787981) (lf 68727329366077) (lf 117660629778496)) (node (lf 97318524510351) (lf 14228807826) (lf 3506487) (lf 16107061360)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 12617996333166656897046) (lf 3342661)) (node (lf 114910844690577) (lf 35737953542169) (lf 53332287299617) (lf 3219847)) (node (lf 1812127759) (lf 1745101) (lf 1974385) (lf 13825064995)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 3195139) (lf 13825253454))) (node (node (lf 1812062219) (lf 132504104607889) (lf 53332287348809) (lf 3408215)) (node (lf 14161436819) (lf 1116998273120764072) (lf 2007269) (lf 100065222246416)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 1666395641519816786) (lf 1015843)) (node (lf 783720904639398026) (lf 62128917192781) (lf 3522845) (lf 786522))) (node (node (lf 95117487743115) (lf 7852204085) (lf 136354006204616) (lf 3514795)) (node (lf 118209782145171) (lf 68723839311925) (lf 62129454243881) (lf 12214255640)) (node (lf 1384611) (lf 8560262142083443769480) (lf 13872528070710125199448) (lf 117659958689846)) (node (lf 15906349229) (lf 1080978823360086160) (lf 3326251) (lf 16107044965))) (node (node (lf 113809185431691) (lf 1396146124410372118) (lf 105181121531399715324264476) (lf 3482023)) (node (lf 6107127819) (lf 106115557105825) (lf 1941731) (lf 105563585773596)) (node (lf 88859811120682653817520134) (lf 6241755149) (lf 14020102025498824900668) (lf 15369502784)) (node (lf 792729753094504590) (lf 7852433491) (lf 3391803) (lf 1015922)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 119311441748119) (lf 3162443)) (node (lf 1543675923) (lf 66524816023593) (lf 106390194929471083827036192) (lf 3506557)) (node (lf 1288081172622131214) (lf 56630151028807) (lf 13577380161132188991536) (lf 737315)) (node (lf 12416589993) (lf 113813078204559) (lf 3350935) (lf 13825359950))) (node (node (lf 5033385995) (lf 3691421747) (lf 66526426882073) (lf 3211609)) (node (lf 1677910023) (lf 172627352502314) (lf 1612345848116068390) (lf 9664413712)) (node (lf 10805805200) (lf 5973286983) (lf 2007157) (lf 113261375242286)) (node (lf 7315234859) (lf 62128917192721) (lf 3473695) (lf 16107044954))) (node (node (lf 1140973579) (lf 12148170901) (lf 12765570287955624935450) (lf 3309923)) (node (lf 117659959222418) (lf 106115557073053) (lf 66528037642281) (lf 14362001432)) (node (lf 1876137) (lf 12175202411205714526218) (lf 136905641238745) (lf 15369420854)) (node (lf 26941189349391) (lf 63228026200147) (lf 3522863) (lf 16643981413))) (node (node (lf 113811198697611) (lf 828762948696850582) (lf 53332690034767) (lf 3424627)) (node (lf 10403070090) (lf 106115490054304) (lf 1859755) (lf 10469769244)) (node (lf 100617059360903) (lf 14832771277) (lf 8658067577) (lf 136352327729216)) (node (lf 1450033) (lf 7852433429) (lf 3178813) (lf 1450033))))) (node (node (node (node (lf 1335431) (lf 35737416622097) (lf 14832836821) (lf 3506497)) (node (lf 1187857) (lf 1515577) (lf 6376087639) (lf 3342709)) (node (lf 8117414157133615939732) (lf 680003) (lf 68727060930637) (lf 10469998620)) (node (lf 8486285992611741450374) (lf 1695823) (lf 8658034785) (lf 16107044931))) (node (node (lf 13355901063) (lf 132504104607919) (lf 118761685926038) (lf 3440975)) (node (lf 10134659219) (lf 136901614297269) (lf 827491) (lf 3473791)) (node (lf 6509830173) (lf 118211393167559) (lf 132506789224625) (lf 15436374118)) (node (lf 3154485291) (lf 113813011087502) (lf 3383707) (lf 14362124374))) (node (node (lf 10403045515) (lf 100617462112403) (lf 53332287234073) (lf 3178845)) (node (lf 5838659603) (lf 4362575925) (lf 127558852821190) (lf 9664610320)) (node (lf 811043) (lf 14564270279) (lf 112434528969722038816768052) (lf 15369355310)) (node (lf 11879686315) (lf 114912858284177) (lf 3227941) (lf 1876064))) (node (node (lf 3154239499) (lf 16443220149) (lf 68725987057755) (lf 3539303)) (node (lf 1269787) (lf 35738222010401) (lf 136904835915945) (lf 15435874328)) (node (lf 1368103) (lf 113263389532298) (lf 136905574121656) (lf 12214829110)) (node (lf 1360113478899384334) (lf 102157552558725185994768402) (lf 3408183) (lf 15435972710)))) (node (node (node (lf 89070240874630) (lf 62126769446957) (lf 1761367) (lf 3195205)) (node (lf 114909770817679) (lf 66524816023607) (lf 778327) (lf 3449251)) (node (lf 2214813719) (lf 1679561) (lf 16175177933) (lf 12215148598)) (node (lf 3825541159) (lf 43435743043599) (lf 8657838145) (lf 117661569302606))) (node (node (lf 1138699) (lf 132503030833297) (lf 53332287348821) (lf 3162451)) (node (lf 14161207443) (lf 136902151184565) (lf 1876195) (lf 85771570872336)) (node (lf 4362346513) (lf 127007486173319) (lf 132506722107568) (lf 1335410)) (node (lf 11745468587) (lf 62128917192783) (lf 3490065) (lf 14362230870))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 136903762043093) (lf 3408225)) (node (lf 5838921751) (lf 8389107765) (lf 1908841) (lf 286744)) (node (lf 1859747) (lf 15638077641) (lf 2039929) (lf 11677958190)) (node (lf 11879686285) (lf 1080978823360118984) (lf 3309863) (lf 16643981408))) (node (node (lf 5301985295) (lf 1396146674501828646) (lf 68725987057741) (lf 3309933)) (node (lf 221203) (lf 11806492703664302850080) (lf 8855486620552901755048) (lf 1015832)) (node (lf 56628540203047) (lf 7315529805) (lf 68727329235005) (lf 12885639232)) (node (lf 97318524477583) (lf 1744981) (lf 3522871) (lf 136355548954736)))) (node (node (node (lf 4764852231) (lf 91882494582086001678942224) (lf 12617996333166656798742) (lf 3162439)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 106390194929471084095537232) (lf 3375485)) (node (lf 6375563287) (lf 1876181) (lf 62129722499121) (lf 13825761358)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 3227907) (lf 15369617486))) (node (node (lf 2885804043) (lf 8855234388183685070992) (lf 66526963769431) (lf 3424599)) (node (lf 116560313360530) (lf 4094058539) (lf 1892455) (lf 105562780467216)) (node (lf 53330676293661) (lf 1035945575462789254) (lf 1666395641519816754) (lf 1335420)) (node (lf 1417261) (lf 53331750395921) (lf 3359007) (lf 827482))) (node (node (lf 112709673787531) (lf 7852236853) (lf 51133398278171) (lf 3539297)) (node (lf 118209782145159) (lf 68723839311917) (lf 66527500755017) (lf 12885426200)) (node (lf 1482915) (lf 1663051) (lf 13872528070710125199416) (lf 12214550582)) (node (lf 8707709976289488486540) (lf 1080978823225868432) (lf 3440943) (lf 16108003440))) (node (node (lf 96216999387271) (lf 101717107957911) (lf 14832795852) (lf 3506545)) (node (lf 745499) (lf 106115288670369) (lf 1941707) (lf 113260167282716)) (node (lf 100617059377319) (lf 7315496973) (lf 14020102025498824769596) (lf 126456722931776)) (node (lf 96768768688270) (lf 6241853525) (lf 3440955) (lf 16644014200)))) (node (node (node (lf 10134610055) (lf 106114751783081) (lf 119311441649815) (lf 3195211)) (node (lf 1812127763) (lf 66524816023577) (lf 1859683) (lf 3359103)) (node (lf 1288081172219478030) (lf 56630687899719) (lf 13577380161132188794928) (lf 1335386)) (node (lf 15637815465) (lf 114363102478534) (lf 3449251) (lf 136353267253326))) (node (node (lf 5033517067) (lf 3691405331) (lf 66526963769429) (lf 3359067)) (node (lf 3691192343) (lf 172627352502298) (lf 1612345298024710182) (lf 9664462864)) (node (lf 12886220944) (lf 5973352521) (lf 68727597867123) (lf 117659421818926)) (node (lf 4094042157) (lf 101553901283135817486237712) (lf 3490079) (lf 933978))) (node (node (lf 1140973575) (lf 16443154611) (lf 12765570287405265141786) (lf 3342691)) (node (lf 117659959222406) (lf 105565801316524) (lf 108807456308923179341512744) (lf 737304)) (node (lf 1482925) (lf 12175256454401242972170) (lf 136905641238713) (lf 126456051843126)) (node (lf 26941189316623) (lf 63228026216531) (lf 3178801) (lf 16644874360))) (node (node (lf 113811198697607) (lf 101167352135846) (lf 6510338139) (lf 3473779)) (node (lf 85837127663781805736280084) (lf 106115489988768) (lf 15235375275) (lf 126454307012636)) (node (lf 127005875364007) (lf 15906513101) (lf 8658067569) (lf 12885917760)) (node (lf 35737416622125) (lf 14564368595) (lf 3350935) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe635f820b0e85 0x1ce23fdc4ab0a19 0x1ada3fec20b042a 0x1ff63fe86b30412) (w 0x1e7c23e83af0721 0x11f63f787cf0f82 0x1ffe1d784830721 0x200618183090971)) (q (w 0x200e0a081470975 0x16da402c34d0631 0x201e30085b78d42 0x1f3a2ebc68f0bad) (w 0x1b9a404c7c909a2 0x1a84300480b8892 0x1f2c22486e8901b 0x3dc08c480f8fde))) (q (q (w 0x1f0423f81331023 0x20561e183a29027 0x1694304481780f6 0x1f2240cc2ef0c13) (w 0x181a405c7e91016 0x206e2df82ef0b46 0x1814346c68f0d19 0x20761a684548c0b)) (q (w 0x1272328c68f0ca1 0x13442aa481f890a 0x208e07b87ba9043 0x474412c5b70c99) (w 0x169c34f857a904f 0x20a6350864c8b4f 0x1934415c6a10d3d 0x20be24e882d8af6)))) (q (q (q (w 0x1b0a2f9c6a10be5 0x1992361c7e5077a 0x20ac34546658b42 0x2084418c57b1057) (w 0x20d622486dc9067 0xe9241bc19b09e5 0xde44024839803e 0xc6241ec3a51077)) (q (w 0x17021e1c3c3078e 0x3dc08d85c18b4a 0x19b241fc57b0d56 0xc3428686110d12) (w 0x16be32a85ae8a1b 0x1b82420c16f03c5 0x1aa42bd4843887a 0x211e2df85a3108b))) (q (q (w 0x21262ec86750b79 0xe92425c0c10dbd 0x2e4140484d8636 0x214607b811a909f) (w 0x20f41d348538266 0x121424587b4907b 0x4cc09786be90ab 0x154e2a9852090af)) (q (w 0x13c242cc28f04dd 0xba242dc349098a 0xd3421442e9859a 0xca40c3485d868a) (w 0x2fc08e485f8052 0x9641244861825a 0x218e2f986008493 0x20ea432c4e10a55))))) (q (q (q (q (w 0x5fc264486787fe 0x1a6434d864e90d3 0x21b632a865290d7 0x19d431446078c0e) (w 0x21be11983008c53 0x17a2315c6550c55 0x209424d459f8b3e 0x1a6434d860290e3)) (q (w 0x18fe350863e90e7 0x168c2fc48758c9a 0x21e634d85f490ef 0x21dc322487b8b72) (w 0x21f62c187d090ef 0x3a38fc71f001d 0x1c4c007487f8e6e 0x1c8e391800e8e27))) (q (q (w 0xbf418081cd05c1 0xc342ce86149103 0xcac1cf48838b96 0x1a96352857a910b) (w 0x1762443c17f03e5 0x2407c48898b42 0x1a842f240f981f6 0x1796302855881f7)) (q (w 0x18da445c0fb0c01 0x223e2dd888d8d1e 0x1a2c319c6a10c65 0x224e2cf85ba9123) (w 0x225629085a50cf1 0x1a9a387c70f001d 0x19d62bd85d90cea 0x16942ee489783ce)))) (q (q (q (w 0x189a44dc1e71133 0x6b40fb4627911a 0x227e10c82fe913b 0x1a62450c17f0509) (w 0x168c2df48a38d36 0x1dc414787ce914b 0x1a542e248a78eb2 0x5922f8c1530be2)) (q (w 0x168c2ed48a98432 0x5922d1c5bf03ce 0xc322dfc7a90e36 0x1cdc0b2471b8c1a) (w 0x16742e547378fc6 0x87c454459d82a6 0x181e30382ec8b97 0x179a3d4c22705f5))) (q (q (w 0x179e13a82bf10f2 0x1902312c6a10c49 0x15f43e748a98d36 0x175c2f448ab8b02) (w 0x17a611682fe8baf 0x22b60a4814d04fd 0x17642d085bd0239 0xe7c02580808bb3)) (q (w 0x96c13f48af874a 0x172e456817f0b96 0x22b6247848b0f45 0x7ea458c17f0995) (w 0xf7c3dd48b382fe 0xb2c38348b58fce 0x203434f48b7859a 0x1dea406c57b05da)))))) (q (q (q (q (q (w 0x12f245cc76f07be 0x206c08e48bb89a2 0x1f742f882a29037 0x17c6385800e8547) (w 0x79a385c717001d 0xfac21345d98bb2 0x61e0a481868e2f 0x14b4295834f09e1)) (q (w 0x22fe12f824a917b 0x23060bb821f03f1 0x472354c6550d51 0x12d42b348c3908e) (w 0xd4429748c58962 0xde41eb48c7869a 0xe941d3834d1193 0x16862d086729197))) (q (q (w 0x1bf43e8846b0f69 0x12cc1bf85128ce7 0xc4418a83d68a27 0x233e10382ee919b) (w 0x17dc33ec68f0cf9 0x15dc43982ea8bef 0x1d5c0b787ba91a3 0x235613082e091a7)) (q (w 0xafa46bc3a90749 0x1b7246cc2eb10c6 0x175c0f448db8272 0x237e349859091bb) (w 0x23860a980010b86 0x19ea471c4490ab1 0xa7c37048e58d36 0x19ec34d866091cf)))) (q (q (q (w 0x19ee14686dc8cc3 0x213ec23b04f9 0xcda2c8c5930b22 0x9c1d24593868a) (w 0x23ae29f853891d3 0x164e1d385930745 0x23b6146828f0dd9 0x23be11982e105f5)) (q (w 0x1092478c15902b6 0xf1418c44258636 0x23d60b781e891e7 0x15da2d2c5a50bf5) (w 0xa4c47145fb8a7e 0x53c25784a491c7 0x23de2f98696894b 0x9c247cc1a50581))) (q (q (w 0x7da445c2eb1116 0x7da47dc1c9039a 0x90415f48fd832e 0x240615482fa91ff) (w 0x14a2481c5a50579 0x1414294490589c6 0x18be349862e920f 0x1a4c30e49098c1a)) (q (w 0x1d2410386c48c3b 0xa4c3be47fd8ffa 0x109c1a383349217 0x841d2490d8856) (w 0x198e3478662921f 0x1a3e0c381990501 0x1bd2488c32b074d 0xa4215491385a6))))) (q (q (q (q (w 0x219c2144915804a 0x245e196842a90cf 0x153248cc3470631 0x246e2b2856b04ca) (w 0x108a48ec43d0ab1 0x133c2b543998732 0x15a40d184ee923f 0x6cc0fd49218aca)) (q (w 0x177644a85dc9247 0x3a347c68f0509 0x98417f46d18da2 0x237c30648958602) (w 0x2382306c30d0002 0x3a46fc23d047e 0x12d448d415582aa 0x220c0a949258aca))) (q (q (w 0xc040e682fc9107 0x16042c7877e924f 0x24ae1a383329253 0x11ea303c6070931) (w 0x127223cc479062a 0x195433b447b877a 0x24b641284988cef 0x30408c492f8232)) (q (w 0x1a6c2dc4931891e 0x15ec41585589267 0x126249ac53f1057 0x22a43514937905a) (w 0xd641ad860c9273 0x24f643d82c09277 0xbaa49fc0e91262 0x14aa2f2c5890bca)))) (q (q (q (w 0xd2c01549418466 0x6860d0801d803a 0x19024a1c4e10a5d 0x117440886419266) (w 0x133c297493381ee 0xa7c177855b03fa 0xc641bf8502928b 0x12724a3c34d1076)) (q (w 0xec408d8949904a 0x3a408c494b80c6 0x253e195842a929b 0x7ea4a8c46708b9) (w 0x8445748fd91fa 0x3043704953874a 0x116c43a849892ab 0x166c2ff862292af))) (q (q (w 0x194a4acc00106ba 0x4b436946778cee 0x18dc328849892b7 0x1054447811c8c6f) (w 0x25764a481188ca3 0x12724afc3af0a35 0x211c08c4961875a 0x2596224849892c7)) (q (w 0x18e24b3c197030d 0x2042354c57b0d52 0x1a8c2bd4969908e 0x25b6238893692d7) (w 0x1b4a4b7c467126d 0x1a6c35149718892 0x15cc34cc57b0d32 0x185630a830c8d47))))))) (q (q (q (q (q (q (w 0x25ce39c81390da5 0x20a634f8829092d 0x18e24bac4390da5 0x169435546398caa) (w 0x17ba4bbc57b0586 0x9c435585ef8c16 0x9c21349798af6 0x8c1cf497b8846)) (q (w 0xb4c15f497d8746 0x1a9e353857a92ff 0x194c32a869d0af1 0x1a762f782748ca7) (w 0x25ee4bd83350845 0x25f61cf897d066d 0x260601480270505 0x61a4c1c2ad0ad5))) (q (q (w 0x261613f8281004a 0xa024c3c0cf0231 0x6642b54989815e 0x13224c5c4e70992) (w 0x1844186498d82f6 0x132401483328c23 0xcbc266498f898e 0x131c41b84cc9323)) (q (w 0x17d434d896a906f 0x159234dc2c10beb 0x256c24d499389c2 0x15ec34f86a10c9a) (w 0x25f2350c4670d3f 0x66c277497d86c2 0x265e29e8576932b 0x109a4ccc0f708b9)))) (q (q (q (w 0x184c186499b88aa 0x14360e0850c8c27 0xc32414c8290af5 0x195432249099212) (w 0x17d62fa82be8c8b 0x116a4cec82d0935 0x3b449cc57b1272 0x1ffe19087fe933f)) (q (w 0x15da4d0c32b0845 0x138429448f791ee 0x2696031811a9347 0x92a4d3c2ab0ad1) (w 0x5240c2424b829a 0x153625a854c830b 0x6220dac14b0369 0x12c442d41898292))) (q (q (w 0x13b625884ec90b7 0x13ca277c4b109dd 0x12c427844f38962 0x9260a6824889e3) (w 0x1ff245fc14d117d 0x50c0d547fd85c6 0x217e0a4885e8357 0x137a410c5851041)) (q (w 0xc141af44df8952 0xd76182835c86bf 0x151a2a4c4ad0a91 0x5141224547895a) (w 0x142e255850a848b 0xfa21f3c30707cd 0x5040ba43e9860e 0x5ce0a0817282eb))))) (q (q (q (q (w 0xc8a192c3030649 0x51c25043238606 0x128e0a384a28943 0x238a430c48510c1) (w 0x122c40848e38b0e 0x254623f89509023 0x214a23dc58b08f5 0xbc42e54853890a)) (q (w 0xa8e39882a285e3 0x24ea2e5c30512b1 0x163c303493b860a 0x252e248894a8c0f) (w 0x25724acc47f12dd 0x11fc4ab495d890a 0x25be094881092af 0x22ccc5990001))) (q (q (w 0x1654000459b8b36 0x62cb80008b2b 0x54a2cbc5c302a5 0x171c0a945c38b8a) (w 0x54e2e481528b8b 0x15ea186c60f0619 0x19542d9457b8d56 0x16d630585b48b67)) (q (w 0x185a2e3c6930cb1 0x1a4c2d545c98d26 0x182e34a861e8b57 0x170a2cac6950b29) (w 0x1a5418645c38d2a 0x183e344865a861b 0x230bc6890d05 0x1a242e240018d12)))) (q (q (q (w 0x184634486108b8b 0x166230fc64b0c41 0x192c30945998c96 0x17562ff85d48c27) (w 0x3a2cdc5ff0b35 0x55c00741498292 0x53e0a7800e82af 0x3a0a5c14b001d)) (q (w 0x1c9c007414d829a 0x1886397800e8bff 0x3a325c72b001d 0x1ccc00746558de2) (w 0x3e358800e8cb3 0x592003c00702c9 0x340b2400b8016 0x59618484a0801b))) (q (q (w 0x592250c3090945 0x129c2504165894e 0x128e0cd885a8943 0x261a174c58305d1) (w 0x122c499465b891e 0x1a26091893e8d07 0x2562349c1311295 0x4541cb46958b02)) (q (w 0x2234314845f0832 0x25ac35286a71152 0x1ac6076897e8d57 0x19e633c85c112dd) (w 0x532124c2770491 0xbaa378c00b000e 0xcfc44147278596 0x135c26c88828e57)))))) (q (q (q (q (q (w 0x14057868e89af 0x1a3e2d3860089b3 0x166a397c5ef04e1 0xb5c2ce4733818e) (w 0x216e16e82fe85af 0x197a499c68f05dd 0x1c2f8493f8b36 0x9fa2f8c00b001a)) (q (w 0xf9449d494b832e 0x25fe34c857692b3 0xbaa4c3c28705f9 0x14c422d49a98d1e) (w 0x15da358c5770d62 0x2e44b149ab8a62 0x26be05c8428935b 0x213a4d8c0c30829))) (q (q (w 0x31c49d484f8476 0x142c309866e9367 0x19a426f466f8386 0x24fc0b246698b86) (w 0x105c02d884c927f 0x14242838882909b 0xbf40e68236936b 0x30446149b78602)) (q (w 0x166c30d83249373 0x26f61ec84269377 0x15a24dfc5110a55 0x27062bb82870a7a) (w 0x1ac24e1c2cd1019 0x15aa358c46b01da 0x11ac22d49c58556 0x2d426c49c781d6)))) (q (q (q (w 0x190e33e864289b3 0x17c24e4c31b0855 0x24241f445f18e8e 0x11641c484969213) (w 0x2234454886d0826 0xe26352896b108a 0x25ca414c3af1051 0xf7c1c44973846a)) (q (w 0x8be11785f08713 0x155a4e5c13905d5 0x273626e85210322 0x14dc2ab84d102c9) (w 0x27340a9825104a6 0x142428386130cba 0x111421f85730aee 0x19f434688a30b42))) (q (q (w 0x1a944b586a71052 0x1d3c23383af0a7e 0x1d1439d87090e9a 0x108c05783ec84a3) (w 0x19b428545078852 0x1cee036859a8e13 0x241a3a2c9710e99 0x14fc2aa8573099e)) (q (w 0x228c352868d0e9e 0x21b424b83a912d6 0x1d243a68745108a 0x8d417f425184a2) (w 0x944233874e8e8b 0x14b41a7852a84a3 0x25c64b9852c920f 0xe42128c2510e95))))) (q (q (q (q (w 0x166a4b9c36d06d6 0xe541c880390026 0x273e09d82fe939b 0x274609d82350601) (w 0xe541c8803906bd 0x14841b9850c93a7 0x1d02286c4d10a36 0x21ac24c425184a2)) (q (w 0x13341a484c890d7 0x21c6438811893ab 0x24ea4ebc60105dd 0xc8420949d9819a) (w 0x27762a8857693b7 0x277e18883450a0d 0xca618883290a0d 0x26f24f0c2cd05d5))) (q (q (w 0x9443a149e38172 0x2796075845a84a3 0x116a4cfc3df133d 0x17440d549e793c6) (w 0x90c29c49e98b8a 0x27b615582fa93d7 0x132426380290309 0xa0c12c824a830b)) (q (w 0x10b42b449ef850a 0x27c61758937050e 0x14a40ce822f07a1 0x31c20c422f8a56) (w 0x113c18c49f387c6 0x3044ae49f588a2 0x264c205891a93ef 0xdf440249f989c2)))) (q (q (q (w 0x13a448d4805880e 0xb3417649fb8622 0xc441a7891a93fb 0x1b42cd862293ff) (w 0x27cc1ca89d300d2 0x19f429a49f38642 0x25d41c44a018d4a 0x1d3c233874b12eb)) (q (w 0x462501c7430e82 0x99c2a649e793ce 0x14444c585f0940b 0x152c18a822f09ea) (w 0x13844c9891b0ad6 0x18fc4f3422f8e8e 0x126c32b864d0b82 0x1d241d780f712b6))) (q (q (w 0x280c39f8329045e 0x1d3c2338251070e 0x1d02117c7430e82 0x25ea2f8c74b12ea) (w 0xebc1ec874913f6 0x1cfc07b86a108b6 0x8bc42286450be2 0xe1c3a3874f08ce)) (q (w 0x8be3a1874104a2 0x116a2f8c4e71305 0x56c2a6495b81ee 0xd5c22f497589de) (w 0x25661ee89589317 0x279e2b184c30505 0x27d4359850f12e1 0x1d2439f83a90762)))))))) (q (q (q (q (q (q (q (w 0x1a544148389092e 0x10b4128874708ce 0x169c3268743045e 0x8be3a7874b0e82) (w 0x1aa4128c3df13b5 0x1aa605f81188713 0x1ace187831508a5 0x1d1e369812d0d29)) (q (w 0x1ac23a4c11508b5 0x143c18c46b185a6 0x276e19584c692e3 0x172c30d830b0649) (w 0x6c01e809f0b36 0x1054209845908b6 0x186e07b89508617 0x1cf41d1805b10a1))) (q (q (w 0xd5c30d422f845e 0x8bc24a86a08c37 0x211432288a50c36 0x152c2b4422f8e8e) (w 0x85c2e185e0892b 0xcb441c84288b87 0x8be117874e8bc3 0x1d0c11783a90d3d)) (q (w 0x1c6c30e835c845f 0x186e21c89b086bb 0xc92117c22f0e81 0x187620a84130036) (w 0x141a185c3df0615 0x1862193c311064e 0x84c2ce4619861a 0x33c08e469f841e)))) (q (q (q (w 0x1cf61ab83a28d43 0x151a3a3c2ab05f9 0x2042342c6130d0a 0xfe434248398b82) (w 0xd941d149b184ae 0x15e44d885729407 0x20561b088149363 0x1384442837b0a51)) (q (w 0xd841cf4a078782 0x23ce1e088f29413 0x14ba4bec30f12f9 0x33c4084a0b833a) (w 0x283e0ea82fe941b 0xc2a508c8310ab5 0x126432686330c7e 0xb34120888a8617))) (q (q (w 0x1d3c23387408c67 0x2642117c743045e 0xcbc26547418306 0xffc1f6432f8306) (w 0x264622783ec9117 0xcac21480af1341 0x131c1a888369427 0x285e29e8538942b)) (q (w 0xbba50cc3a9105d 0x180424e855b0a32 0x1a942d3886d0d1a 0x19dc2904a1b908a) (w 0x28761ef84148cef 0x179250fc3df0825 0xf7c32845e58a7e 0x2e446146518182))))) (q (q (q (q (w 0x1d0c2c0874e9443 0xe0c294422f845e 0xac42b543838632 0x1d3e0fe82fa8e87) (w 0x1532329c6530931 0x28962b38a238812 0x522513c2670acd 0x10a2514c025015e)) (q (w 0xa7c3b24a2b865a 0x10a41ff883c945b 0x26d2517c917065a 0x24da518c4db09ba) (w 0x3cc2cd4a338892 0xb541754a3581de 0x9542bb4a37852e 0x165a51cc2d505d6))) (q (q (w 0x166251dc1ff0406 0xbaa51ec0f101ea 0x54a51fc2c7052a 0x205a520c1ff0406) (w 0x2c387481786c2 0x1c3e003875d001a 0x7da521c0c10da9 0x14940fb4a458452)) (q (w 0x291e10e81f68a4b 0x172a524c07d074d 0x8a40fc4a4b8072 0x293e27c852c949b) (w 0x216a387c75d0e1d 0xb6c17e485b8456 0x294e2c7884494a3 0x1c3e16e82db0e1d)))) (q (q (q (w 0x16252ac19b0311 0x295e082810703a6 0x1410c822b0101 0x1e41d24a598012) (w 0x59c0f34079865a 0x246c4ba892094b7 0x25d644c8a5a9237 0x108e2118a290851)) (q (w 0x7da52dc24104e1 0x17740f34a5d8a4e 0x297e1bc83d08bbb 0x245c530c88b0851) (w 0x2b40a64a63865a 0x219e43383a494cb 0xa0a533c1bb11c1 0x5240fd4a6982fe))) (q (q (w 0xffc2144a6b8296 0x1afa48bc32d122e 0x82410387cb0792 0x23d42eb827494db) (w 0xcac26645d782de 0x29be18d84be91eb 0x56c0cc824b0501 0x2382538c9ef030e)) (q (w 0x159a0b5c17102d6 0x90429c417184be 0x29d646287de94e7 0xc8a53bc4a50a05) (w 0x14e2181c3030c32 0x904137432391ca 0x12c44ed87d28c33 0x219c4a749db895e)))))) (q (q (q (q (q (w 0x20f2433c32b1222 0x238220dc3ff0836 0x132a470c309094e 0xd242144a798656) (w 0x1940f34a7b86a2 0x42d4805094fb 0x16a601089ee80a3 0x8c2664a7f94e2)) (q (w 0x14fc2ab40238042 0x2a0e1de87ec9503 0x1cf2542c1a50a05 0x5bc3e4473d8752) (w 0x2a2627084c8950f 0xb3e11e82cf0579 0xcda463c8c712e1 0xd1c19b43498692))) (q (q (w 0x2a2e274852892e3 0x2a3603780610d71 0x1482547c3210729 0x19d40f44a918766) (w 0x2a4e03788c28ceb 0x1dba44bc16f112d 0x2a1c3ac4a958d2a 0x1dc409886b6950f)) (q (w 0x2a6607486f6952f 0x257a54dc4710931 0x240c2bd495f8b16 0x8943bd4903859a) (w 0x1c3104a9d8d8e 0x1a54fc7db0016 0x1bc2550c21f0432 0x7ca551c21f0432)))) (q (q (q (w 0x2c003814b0292 0x343894aa5801a 0x2a9e3ba80070016 0x7ca199c9d50665) (w 0x7ea0ccc19d0332 0xef43cd4aa9835e 0x11a43834aab8762 0x11243664aad88ce)) (q (w 0x112436f4aaf8e0a 0x29ec2784ab18f82 0x2ace0be828489e3 0xe1255ac17d03f5) (w 0xfb44cd447988f2 0x1f0a4cdc30f062a 0x2ade55686fb08e2 0x150c39a84d70fd5))) (q (q (w 0x1b1a55cc4a90a7e 0x1efa55dc6cb0a7e 0x18dc50e4abd8a7e 0x19ce55b86728c6f) (w 0x7e255bc2b10601 0x265255fc01f004a 0x2b062b3856906a2 0x102418889950ad5)) (q (w 0x1caa4cacac10a9a 0x6fc0c8825306da 0x14742ba85730a36 0xc3c1ea451b8afe) (w 0xc541e843d387a6 0x1cae1d7849a87ab 0x4f2561c8550d1d 0xf3418c4ac58792))))) (q (q (q (q (w 0x20660fe8818958f 0x18d2564cac50a59 0xd4427946359146 0xc02565c5630346) (w 0x161c3fb4acd8242 0x1dc2455c8ab0fa2 0x9fa43ec92910fa 0xa3449949298556)) (q (w 0x108a567c1390b1e 0x13ca568c0030052 0x10dc4214ad3869e 0x1bb421c87ce9087) (w 0x20d43d248439086 0x2b561548300906b 0x2b5e12f80b50495 0x29761a78a5d09dd))) (q (q (w 0x20d642188350f61 0x1f3256cc25f04fd 0x52256dc6eb0872 0x1240f94add8016) (w 0x2b7e056824a8093 0x22f2570c28304fe 0x7240ea81f302fe 0x1240fc4ae382b2)) (q (w 0x159c20488c68093 0x66c0fc48c78ad6 0x29741d24ae5833e 0x48c35443498692) (w 0x10b42b588348d53 0x12c4229856494bb 0x2b9e18984b5062e 0x2ba63b083af0ea5)))) (q (q (q (w 0x2a5a521ca430ea9 0x160c4fe485790ae 0x2666245899893fb 0x2a2a378c00d0de1) (w 0x15f42fd43c5878a 0x28762438a1c8bf7 0x2aca545c1af148d 0x122c4e34a9781ae)) (q (w 0x269624889a4938f 0x21424efc34d13bd 0x122412848518916 0x27ee18989fa84a3) (w 0x28da559c855045d 0x123c3504a378afa 0x1a862428a52891f 0x1caa470c14711c1))) (q (q (w 0x163c4e5472b8b16 0x242618389089397 0xd72342c4ad0d09 0x12241c4435d860a) (w 0x294e4628ac08713 0x24d2419c5851065 0x162c41449358afa 0x23462c188d09053)) (q (w 0x28c24dac4ab1369 0x160c51c4a318952 0x194624586509473 0x135a0b5c14102d5) (w 0x150455c44d78952 0x1aae24886aa9573 0x27ca4a2c5891289 0x11fc18549f38922))))))) (q (q (q (q (q (q (w 0x37400280de8617 0x37e240861a81bb 0xc9a240c487143d 0x120c395432788a2) (w 0x186e2418828890f 0x240a395c5831385 0x23f41a448298b06 0x14362c2850c8693)) (q (w 0x27ba47ec2cb1019 0x158c295490382fa 0xa42628a549387 0x1e841d886ca943f) (w 0x1abc1d886f69583 0x2bb615282fa95d7 0x7e2577c3210979 0x7da578c05b02ce))) (q (q (w 0x96c1404af38a02 0x92c002818695eb 0x2be612d8af795c2 0x2bee25884b30a55) (w 0x2bf63d083210fd5 0xa0a57fc3350851 0x23c09e4b01803e 0x2c160bf8a529607)) (q (w 0x27542794b078506 0xc6c45844c98992 0x13443fb44f3899e 0x1ec1d248b18fd6) (w 0x2c26270856693ab 0x2c2e35f83b30f25 0xa02586c24704fd 0xbf2587c56704be)))) (q (q (q (w 0xb4c2fd4b118242 0x1f9c26887f29627 0x2c5e0068a6a962b 0x86410f8aa10016) (w 0x2c00685fe9633 0x2a8610f82191542 0x1c005800d0cb1 0xccc2664b1b8fbe)) (q (w 0x1ed450e87a48667 0x14fc3d94b1d8f9a 0x8cc4804b1f8f5e 0x2c861ef85349203) (w 0x36a591c19b15c1 0x14fc3f14b25804e 0x2a7a3efc7df0fb6 0x3432c887f0a7e))) (q (q (w 0x1f7e3ef80070016 0x1c005800d029d 0x5fc2644b27895e 0x2cae00681489653) (w 0x100c2a64b2d8016 0x1fc429f87ec965f 0x1c1423587c09663 0x2cd626885569667)) (q (w 0x166a59bc0290749 0x1a7c30a4b39817a 0x2cf620f80da9677 0x2c0259fc43d1439) (w 0xd342b54b018042 0x354140434f869e 0x2d0e0bf827e9683 0x2d162be86990bf5))))) (q (q (q (q (w 0x13ac5a3ca251389 0x159c511856a9693 0xa9c1568b269697 0x2c00686d0969b) (w 0x2d3e37280070dca 0x52a41fc063107d 0x1c2a5a8c00d000e 0x1e5c006800b000e)) (q (w 0x2d4e07486fa8e17 0x6125aac11b10a2 0x19f42dd418589c2 0x30c2f34b578a6e) (w 0x2d4e07b8b528bcf 0x1b725accafb1549 0x28ca5adc0cf017e 0x21543e686eb0b0e))) (q (q (w 0x3400387229467 0x10c02c4b5d8016 0x20ba02cc10d020e 0x12441ca4b5f8b0e) (w 0x290e5ad8a4296c3 0x5bc5adc0bf0dcd 0x4a409686be96c7 0x794424885096cb)) (q (w 0x2d763e38b5c96cf 0x2c00680070bfd 0x3454f45ff8fa6 0x2da657c8984953f) (w 0x14ba5b3c06116cd 0x15fc3534b6b8792 0x78c01b8a6696db 0x3a43544b6f83ce)))) (q (q (q (w 0x2dc610482ec8d53 0xbaa5b9c12b0dc1 0x9d25bac28d0256 0x9540a9423f847e) (w 0x1d0a5bbc4ad031e 0x1bc2ec4b7989ce 0x2dce5b9877096f7 0x29ca58ec6391639)) (q (w 0x12c42b24a7387be 0xa3c4994b7d896a 0x2dfe11282fe9267 0x46a084c4610211) (w 0x155a5c0c0f700c2 0x11b430948319062 0x2e1614f89ca9707 0x1b7216ac2d505ad))) (q (q (w 0xb5e2bd8609170a 0x2e1e237846d0c29 0x2e0a4b0c44512c1 0x15c424d4b8388de) (w 0x6cc0fb45718a3e 0x2e2e233849a9713 0x7e2279c4f30729 0x24da5c6c07f02fa)) (q (w 0x2dd436e4b8f906a 0x3cc2c84b758c02 0x1c262e287089723 0x26a624281331351) (w 0x45e52d8117057d 0x25e4300810f05d5 0x45a087c5a70bea 0x2dd412080fb0be6)))))) (q (q (q (q (q (w 0x1db41668583021e 0x19ec3aa87af0482 0x17d41368962821f 0x22b407b85f4822f) (w 0x43c3aa426d8f46 0x17540d5410f8eda 0x11bc1a185090c2a 0x148428f82bd07ee)) (q (w 0x16842d2882f133a 0x2db42bd83bd01e6 0x1e0442a87a50bea 0x7c21a1c57f0f4e) (w 0x9d402d850982ce 0x69436e8a4310c2 0x17042f785a5057a 0x21543d285810af6))) (q (q (w 0x17563aa87af0482 0xef42d0886d0ae1 0x21543d28b6d108a 0x16044bc45718afe) (w 0x19ee14388550f4a 0x8943d683430d75 0x9040ec81fd044e 0xd0e3d785d50eaa)) (q (w 0x8943d685710d75 0xbea2b8c1fd044e 0xb1452185710cf6 0x1d543d782410686) (w 0x4b436e410f821e 0x15c609486dc8687 0x43c1a1c3430f49 0x15fc1de8b8a821f)))) (q (q (q (w 0xef4238899c8bab 0x19ee2bf88550f4a 0x7d2456c0cb0b21 0xcfc30641f5834a) (w 0xc41fe809d0026 0x126424d857706e2 0x40407f811b0232 0x16cc452886d0d2e)) (q (w 0x11c415f85f90be6 0x160424282d301d2 0x27611289ce8063 0x121407b846710e1) (w 0x9643d440ff8b02 0xed459d437184b6 0x16ce0108a5487fb 0x15222fcc46913c9))) (q (q (w 0x9042fa454987ea 0x16162c28b34939f 0x1eca59ac4691339 0x32c08e410f821e) (w 0x3bc079859100d6 0x1a8408b8a3b114a 0x45e09989a9101a 0x45e08b82891351)) (q (w 0x1e925bac2090e55 0x1e9c3c08855022e 0x160c39f87550e32 0x43c3d9876d059a) (w 0x15ec30489f0822f 0x1b7643086dc93e3 0x9d25b5c23516d5 0x2e425c5c1e9022a))))) (q (q (q (q (w 0x2e4e2cb8b9181de 0x2e2c168816d02d2 0x22644bb82bd059e 0xb3e2bd85a50bde) (w 0x9b62c0824104d9 0x1aec30c813b130d 0x1be436e806103c2 0xb3c13682c505a6)) (q (w 0x21142bd88a50bde 0x1e942c087af0482 0x1c643d3878110aa 0x1ecc087873f0eaa) (w 0x314456410f822e 0x5b40b488de822f 0x1e8a136c1a70352 0x119c2bb42cf88ce))) (q (q (w 0x1b762c789a885a3 0x152629b85490a75 0x171c39fc68702ca 0x14da2e3c5970b3a) (w 0x19740a981650a86 0x1ac03385988cbb 0x78e0d381e28eab 0x79239fc65f0e7d)) (q (w 0x215416b48499092 0x1ec416687a50b1e 0x18f422642d78f66 0xf2c56348ad861a) (w 0x2b1e42a872a9353 0x265e2c7899713e1 0xd7c18e83ad0721 0x204218ec6230c2a)))) (q (q (q (w 0x215440643918172 0x12455f8a648c47 0x27c60bf8a6904fe 0x169c34b82cf132d) (w 0xb343d2858f10aa 0xb3e3b682d70f66 0xb5e529825f1329 0x1e943b688db059d)) (q (w 0x68e0d1898c859f 0xf3627183cd0a5d 0x138e12d826104fd 0xbac0fe828713e1) (w 0x236e166858313fa 0x2b824c6c06f10a1 0x24b45c0499782ee 0x14aa5c5c58108ce))) (q (q (w 0x71402848c7918e 0x2ec05e83770066 0x253408082c10af2 0x17042da85a51146) (w 0x3a416986570c9e 0x138411389848067 0x14fc38340518556 0x2a543bf41018e06)) (q (w 0x1fdc23387c0838b 0x16d618d84ca86ef 0x2904309836f0af1 0x7e4117464f8512) (w 0x7f402d816703be 0x2e5610882ee952b 0x21925cbc2890b2d 0x15a25ccc1d5039a))))))))) (q (q (q (q (q (q (q (q (w 0x1fc0fd4a17942e 0x1ae41d786c49737 0xf7c4e34aab9556 0x3ae075892e938f) (w 0x1f2a273c4e716b9 0xec43c8457f8afe 0x24be24c849d08ce 0x159c203835108a5)) (q (w 0x119c4bf4b9d8ad2 0x2e7e10d81f692ff 0x28b64768a2d0da9 0x23b6476890b0dad) (w 0x4722dac1670b69 0x7e2485c0c100de 0x2032110c22102ee 0x2c5a84ba18412))) (q (q (w 0x1914208845a96a3 0x2e8e1b585ca8823 0x258a5d2c31b0901 0x104649b88450822) (w 0x1052075c46901d5 0x24dc4b1863908ae 0x1f6c54f4ba7908a 0x2ea60a4827e953f)) (q (w 0x19de1d78677090d 0x2eae36584670d79 0xa0a5d6c4610215 0x3dc208497592ea) (w 0x15ec05c8974975f 0x5ec57049759186 0x22940ee88509763 0xb34422872b0d36)))) (q (q (q (w 0xb240a941dd81ee 0x1cae3098297053a 0x1d5a5d9c4e10ad5 0x19ba5dac7a3019e) (w 0x19be2b9857706de 0x2674454836908b9 0x1c0a1b4c46512d6 0x1407e4bb788e2)) (q (w 0x5345d44bb98006 0x34e2d880d29753 0x7722d8c8dd04e9 0x16345d041dd8b06) (w 0x2e860d381e491bb 0x256622e895908b5 0x12fa577c16f15dd 0xeb441744bf8642))) (q (q (w 0x343254bbb886a 0x14ea5dec00b000e 0x23f25dfc24107be 0x41209bc58f026e) (w 0x1832082c2df03a6 0x75429548fd87b6 0x71e0e38b509783 0x1bec037812716a9)) (q (w 0x4c43574bc38f22 0x16043f846af824e 0x57c11b4bc58b16 0x82c35c4bc782b6) (w 0x49c4a646b98f36 0x2e2e0988b8a9793 0x2f2e099812d0dad 0x2f3636d898d0dbd))))) (q (q (q (q (w 0x2e9e21c80c1174d 0x3400580070e3d 0x2f461de882e979f 0x2f4e09681270d99) (w 0x258a5dec7d71779 0x11243cf4bd59532 0xebc4174bd78db6 0x2f6e4c686bc97b3)) (q (w 0x1f025eec98d0f79 0x1ee45e74bdf81ee 0x2ac44c68bd6979f 0x1b2422486ac97c3) (w 0x126424d8bd70762 0x1bbc22487f697c7 0x2f9e339893697cb 0x1e825f4c4710e09))) (q (q (w 0x2b025f5c6f708e2 0x2fb624e849908ce 0x2fbe3f884710e01 0x1bdc3d087150065) (w 0x1bde32b85c1131a 0x2f3407b845b060e 0x18fc32b85c1155a 0x119c5f24aad8c9a)) (q (w 0x10e43d94bcd97c6 0x2fa43fb4bf18dde 0x2f365e68bec97d3 0x2fce118813b156d) (w 0x203a5fac13b0601 0x126424d8bd7075e 0x2e3e3398b8e97ef 0x2fe6098812d0d59)))) (q (q (q (w 0x1bba437c2a910dd 0x24d454f4bfb88ce 0x2ffe2718ae097fb 0x114c282834f1209) (w 0x15ac29e84090ae6 0x20421a7c4e11612 0x1bc2229c467125a 0x8ac17c457394ea)) (q (w 0x223442649058276 0x20bc1d486a51186 0xb7416d8bce909b 0x30062298790925b) (w 0x2f52426c12d1099 0x223c4084bd59526 0x2a4c3c8879d143a 0x300e0608439025a))) (q (q (w 0x300c06084391099 0xbec16e86f8909b 0x1e043d3822d0062 0x300e2df87b30e32) (w 0xa0c21580291219 0x4640378a98980b 0x8c409e4a99823a 0x56c17082fd05f6)) (q (w 0x11442774c0782b2 0x302615589a70ace 0x195c2e088111785 0xbec0e7810a9817) (w 0x74c17d4c0d85ba 0x2fda0e9c22b0132 0x2f72605c6731816 0x2f0a105cbdb0416)))))) (q (q (q (q (q (w 0x170431f8b550e92 0x302c5fb86570c9a 0x3fc55847498ce6 0x1bdc5e14bdb97ca) (w 0x2fdc18386570b82 0x1af237bc6730e92 0x12745f68ac1125e 0x24ba3a4c5b70c9a)) (q (w 0x2f345d587c31562 0x21443e1492f97c6 0x2a34413892e979b 0x1e845eb8c00904f) (w 0x241616e890497bb 0x4f42ec82dd0e9d 0x1d3e0ec89b7151a 0x2f061168bc105f5))) (q (q (w 0x2fb61188bf5180d 0x17040f3820b0d71 0x2a3449786571132 0x1ae607b87c28417) (w 0xb74564c1d51591 0xbf416d8adc980f 0x2f3a56ec9050276 0x216a607c73701fe)) (q (w 0xcc37c885b8276 0x119c5c584990d76 0x1c643c085bf106a 0x304609687a30f66) (w 0x10a2609c85b17cd 0xae01581a106a6 0x46403080f70d79 0x35c0a741a1823a)))) (q (q (q (w 0xe7c3c7435381aa 0x1eb452e83af098a 0x19341ab834f0932 0x16e42db86831146) (w 0x3fc40884670752 0x1e821a7c7b30f46 0x27b40fe8b7b1802 0x2d1c4e28267085a)) (q (w 0x1e3e15584e11612 0x4f4600c2db15d9 0x8de0af89b7046e 0x303a5eac12d17a9) (w 0x2b74555874f046e 0x4b40ec878f17aa 0x1d3e0b382ab118a 0x138450389f51389))) (q (q (w 0x2dc1be8c0c8f1f 0xf5c466813d0016 0x1d402389b7046e 0x5241b288851222) (w 0x2d043a783270f1e 0x2314426812d069e 0xaac0ec89851252 0x2de05c8929004a)) (q (w 0x4ec35d8b8b0f45 0x1e043d380310df2 0x11e21a7c7b30e32 0x8dc02b80950276) (w 0x55c4fa84fb09ea 0xaac46284cd1612 0x1d2408e4057934e 0x8d429388af151a))))) (q (q (q (q (w 0x35c20f80571812 0x159c05c81d9069e 0x15e4d3842d0556 0x195c55685c11785) (w 0x27b402b874686fb 0x9ec125825b04be 0x4b405b823b015a 0x114c3d14057909a)) (q (w 0x1fca05bc7b3106a 0x11245588aaf0d62 0x1934229c49917ca 0x16dc43c88a91146) (w 0x1bc339811d0b72 0x4b44138bdd13a2 0x4745ed894888f3 0x2444442805b0752))) (q (q (w 0x2fd23a4c14906ca 0x11e45bd8c0b03fa 0x59c3a4882717ba 0x3540ec827f130a) (w 0x2e402b80b701ae 0xb4223cc12d109a 0x1cdc5e787df058a 0x1d2609d885b0e8a)) (q (w 0x19343a4867308a5 0x16dc43c88a91146 0x2f74037811d0b72 0x2c6a229c12d104e) (w 0x2f5a3a4c73717fa 0x6823a7c12d1526 0x209e096878f908e 0x2ac24a4cc130e91)))) (q (q (q (w 0xa94413894912d2 0x2e40968479050e 0x8d43c7447980ae 0x2fba3c7c0b9025a) (w 0x1d3c5f5849d075e 0x2a642db864d17ee 0xd940a6474f825a 0x23409d874f0746)) (q (w 0x35c3c78237012a 0x213409681d9016e 0xbf457680570172 0x2b4125827b09c6) (w 0x2d1a02bc47904ee 0xaac12d8af909c2 0x254c4c88c04816f 0x149c2168029069e))) (q (q (w 0x2c3c4d38b0914e2 0x8d4378825f048e 0x2dc4f68747045a 0x8ec14188c503b2) (w 0x153205bc2ab0502 0x30342158b9d0816 0x131405880a9016a 0x4f45a385730496)) (q (w 0xb5c2a789b7046e 0xaac1418281118a 0x113c1f6842a846f 0x269c262842d069e) (w 0x97c1238b0f0e8e 0xa0411d828304b6 0xc437c42778556 0x1ecc38c87810f4e))))))) (q (q (q (q (q (q (w 0x131448280b50856 0x9dc5a385730496 0x76405b82d7046e 0x8ec14188c50a9e) (w 0x1b1a05bc2ab0502 0x24b211bc79d0762 0x79c0fe82fb10a2 0x195c44c85c116aa)) (q (w 0x9de0968a8d125e 0x29821a7c835069d 0xbf41a7894f0656 0xa0411d825b048e) (w 0x300c05a894e8817 0xa0411d840b0496 0x58c48b88f28817 0xbf41258953069e))) (q (q (w 0x61c57c80050052 0x2dc0ec82770816 0xa0411d812d109a 0x9de02b828302ce) (w 0x2f0405a84a30855 0x96c378824b1806 0x9dc11a82fb15f6 0xa0c096884d016e)) (q (w 0x9de02b82810476 0x16945aa81150585 0x140c32b81a50b82 0x114c1b3849d10b6) (w 0x253c1d483d10982 0x144445e852d0a56 0xc5c18a86f1045a 0x109c1a3842d08aa)))) (q (q (q (w 0x2405a823b0856 0xa9460889ef050a 0x4b402b80b704ee 0xe041e84347909a) (w 0x694483852d03ae 0x7a4116851105ba 0x17045f08b550e92 0x24bc54686571132)) (q (w 0x10a41ff88f2869f 0x253c19589db12a6 0x245c1f64381896e 0xe040c38005122a) (w 0xd3e0b381d9069e 0x130c04b804b0a05 0x14440eb852b05e6 0x2bec00580550362))) (q (q (w 0xfac2154055846a 0x14ac1e584a30632 0x52400685110a5a 0x60c1e6802b00aa) (w 0xae11a8afb054a 0x61c45e8511000d 0xd3c11a8afb0056 0x2dc0ec8c11068e)) (q (w 0xa1c096884d00ae 0x1eba015c277054a 0x1ecc3d88835126a 0x2c6c224874880ab) (w 0x6c642d86f6812f 0xef403088510f79 0x20b424c849d1756 0x2f9c42d81d7908e))))) (q (q (q (q (w 0x25c02a8427085a 0xa1412380b5050e 0x15c05b89ef0506 0x156015812d109a) (w 0x1ecc41a86950f45 0x19cc1be8bf684ef 0xa9457a82fd0276 0xf3c0e94347810e)) (q (w 0x115418b83150de2 0x10ac213801d10be 0x92c00480b5010a 0x6c404b401d8502) (w 0x21c1a3801d050e 0x9dc0b381d90416 0x213402b80b70056 0x2074442401d825a))) (q (q (w 0x10a450a83ff09f6 0x744a7832b13b6 0x2dc25b818304ee 0xac096884d00ae) (w 0x2c7c419401d80aa 0x1ec441a87ad0f56 0x1fc449a87ec810b 0x2145308914812f)) (q (w 0x740c380050052 0x15c05b81d900aa 0x76015812d109a 0xae08088210dfd) (w 0x276c50a8329106d 0x29c202ac4b70656 0x15e4f78a7f166e 0x13644f7802914e1)))) (q (q (q (w 0x6c60ad8bb0816f 0x2b840cd8a190a5d 0xaa4119815b025a 0x2fb40eb41d3803a) (w 0x7415481d3025a 0x29c426c842683a7 0x1b2403088c30172 0x5e40cd8a5d138a)) (q (w 0x6c40ad81d915c2 0xaa45f6842d0552 0x4b400e81d30892 0x25e04b87ee803b) (w 0x1b0c3628abb1041 0xaa40d841d38d92 0xaa40ad8b4883af 0x9de19584288417))) (q (q (w 0xc5e00580071655 0x1e42194c0f71359 0x464037834781ee 0x65c17d434f823a) (w 0x20f21bec27f130a 0x28d430a43818656 0x9c20f892a879b 0xf465288b4e879f)) (q (w 0x2d12205c4e11389 0x99c4f6445388ce 0x211c5c04455978e 0x7435681310dbe) (w 0x23144ca8ae088f3 0x13060148186893b 0x1b34018884f1791 0x1b6436786e317a6)))))) (q (q (q (q (q (w 0x24145f683d08063 0x211445280310276 0xc623c801d0dde 0x11e21e8caf71309) (w 0xaa41528b4f10b6 0x1baa23cc031003a 0x1b3423882d3168a 0xaac37786ed08f2)) (q (w 0x1bea00ec01d0062 0x2fba018c94d1022 0x24dc41781d3077a 0x1eca23cc5a70d16) (w 0x1aec3d686f90cf6 0x11e62a78479086e 0x2ea233dc15911dd 0x11c457546c586ca))) (q (q (w 0x1bde49b882f1582 0x2f8c5f28471155d 0x169c32686af0dee 0x1ba421c87ac8def) (w 0x1b2c5e887f08df7 0x1b3421c86f88e33 0x1d3e29f88328e93 0x1c143f986b10f81)) (q (w 0xb742f447818fee 0x1e3e0a08b768bd3 0x2a3a3d6c7d31541 0x11fc2fc47d3891a) (w 0x20761538b0e8bf3 0x142410c48312c1 0x11fc2ea405189d6 0x209e57d88bc8bab)))) (q (q (q (w 0x2bd2416c31313fd 0x12ac384483784c2 0x9b60a2826c8e13 0x21c2246c48d1215) (w 0x51446f4485890a 0x21362c0897e908f 0x2a4a075c47f01d5 0x11fc31b44918922)) (q (w 0x213e1558b468c6f 0xb5a42fc8c51329 0x2bec46342d7918a 0x20862c3882090e3) (w 0x20b2168c58105a1 0x122c5c0434d869a 0x19de2c586768917 0x2132416c5891265))) (q (q (w 0x49c075447f88fe 0x2136244895881d7 0xc72244c489107d 0x160c327431d8906) (w 0xf5618883d48907 0x2d420e9c3bd03a5 0x23241d3464f8396 0x8c456a483f874a)) (q (w 0x56c1548b22910b 0x28c42ba44f189e2 0x1a3445184730aaa 0x1a944b58b450532) (w 0x11ce29f82d3126a 0x1ac03383e31375 0x136c08e8415082e 0x20cc2aa80c1091a))))) (q (q (q (q (w 0x1f3c3c288430dc2 0x17042d3868b0e42 0x1236352888d0af6 0x136e09089551185) (w 0x1843c98b6b0d7d 0x19443e1455580de 0x1afc03084da917b 0x3044a648c7803a)) (q (w 0x4ec37086fd1193 0x48442288a5118e 0x26da463c01d0f4a 0x1ac43da48df8362) (w 0x2416076870691df 0x242e3e08b33133d 0x2c6c2df843d1055 0x1fda2dfcb4f0fbe))) (q (q (w 0x22c2485c7051216 0x2d1248aca11126a 0x1f3c3e687d10ce6 0xa1c15485be922f) (w 0xb6c16e8b1a9257 0x252616d8b5c9267 0x2d9442d82fd0362 0x123437e82870f92)) (q (w 0x14fc23989351066 0x1f443e588350dc2 0x1e143e787210f4a 0x2532246c8c7003a) (w 0xb6c58d49538246 0x7424687cc92b3 0x7344a486fc891b 0x229417e830112a6)))) (q (q (q (w 0x24d40608845050e 0x1f343e888350dc2 0x7443787cf0f4a 0x1bf2246c48d118e) (w 0x25263e888ef91de 0xb6c42784e70939 0x1a5c43c88a91292 0x743e685a712d6)) (q (w 0x1d1c1558301039a 0x213a273c8c7091a 0x2b720cfc15b033e 0xb845708007001a) (w 0x99c02885669293 0xf42028c2ab04b6 0x139c028884f09c2 0xaac3a38301033e))) (q (q (w 0x67e46381d9091a 0x2aca246c3b30fa5 0xaa40cf815b132e 0x213e233863689cf) (w 0x231e3e889350f99 0x1a2c23381d30f79 0x169c49b8719105e 0x1f2238cc8350242)) (q (w 0x1f443e687cb0e9e 0x258641a8719126b 0x1b241de8843105d 0x25843e787b10fde) (w 0x258609082fb044a 0x231c38c813b171d 0x258441a82870242 0x1f024b0c19f1566)))))))) (q (q (q (q (q (q (q (w 0x25843e787f70d2a 0x36a4b0c121106a 0x2c9c5348b01161a 0x22cc0f9821905ee) (w 0x25840bf84c909fa 0x1326273819f1566 0x258650889151629 0x1bba4bfc0e91261)) (q (w 0x1b3636686eb1626 0x1f2c37084730df9 0x1e1439087d10f9a 0x1b824c8c8350e32) (w 0x1e1439087cd08e6 0x2324377447392da 0x1a2c452802b08e6 0x1262015c5a7108a))) (q (q (w 0x1ba438084710066 0x1f2c39487870fe2 0x2144c880870056 0x2d72015c121106a) (w 0x4ec16d82dd0e32 0x242c3f9402b8056 0x24cc238c7b10067 0x5fc5ff402b8056)) (q (w 0x67c559802b08e7 0xae26482f309ce 0x14bc1d4882f118d 0x1bb2264ca11099e) (w 0x16c26487b11372 0x2bec55281cb03ee 0x89c14382a5104e 0x2404090822f0f52)))) (q (q (q (w 0x13260cf802b106a 0x14b4266839b0665 0x2a940e584fd0046 0xa940f981f915f6) (w 0x8bc3d4817f044e 0xac0cf89010992 0x1fdc5f486528667 0x4042ba439b8f9e)) (q (w 0x13262d3896d0d2e 0x1e9437086890df9 0x14140fb81a50992 0x132426d87a489cf) (w 0x141409084e700b6 0x30407587c28993 0x1f443d987070dde 0x209c282839b0992))) (q (q (w 0x8bc17a82c50242 0xbcc4788835033e 0x2a92075c02b0666 0x3ac16d82dd132e) (w 0x8bc23982f515f6 0xac19982f3033e 0x15d423581008057 0x3ae2ba8abd0af2)) (q (w 0x87c14382a50b7d 0x1abc23c41018432 0x20d41128471126a 0xbc415282fc85e7) (w 0x87c59484af164e 0xbce17983338432 0x20d449a8bd3171d 0x72444380850066))))) (q (q (q (q (w 0xbcc44a82ff05c2 0x1f7c41987ac8067 0xbf416d8bbd1636 0x87c01988350202) (w 0x24aa042c3330432 0x225417f830105ba 0x67c5598033010a 0x258404b40338056)) (q (w 0x89c44a8b58810b 0x8ba04bc86f045e 0x58411682ff15c6 0x67c0158033012e) (w 0xd5441f8b0a8057 0x12f41d483bd0636 0x1bfa019c4d10a42 0x20bc4b686c30276))) (q (q (w 0x40609087eb0f92 0xbf410f821912b1 0xb6c5de419f8602 0xc0417e821f0432) (w 0xd5616e889e85e7 0x20c21cdc1230df9 0x1f3c3e8853f1012 0x17fa238c7cd0f96)) (q (w 0x2ef43ef855709a2 0x11e618d89ae88e7 0x12be570819707a1 0x12f2080c80b0201) (w 0x59c13d80b51392 0x132612d8ae10496 0x136e26a84d31105 0x11c2273c0b912a5)))) (q (q (q (w 0xef435645bf97ca 0x2f943e846538892 0x1b0e47c81f68d5f 0x7b653b81ed0745) (w 0x1b3237fc8ef0f99 0x19cc37f84990892 0x19342bd85a50242 0x25ac45485a70d2e)) (q (w 0x1b1437b86fe8d9b 0x22a407585050a06 0x169c4b585a50d2e 0x2a5c11281eb0af6) (w 0xb8412d8b41130a 0xb145ff81cd032e 0x129401582fd0602 0x19cc4b240eb8d9a))) (q (q (w 0x193409086ef0fa2 0x139c37746c58b4e 0x1b1417e84c90502 0x15ec35285c10cc6) (w 0x1fc445887eb0e0e 0x11c2075c02b01d6 0x13260758287003a 0xe741cb88bb0f31)) (q (w 0x140c21483570636 0x75402d816704f2 0x6bc17f81f703e6 0x1994264822f0432) (w 0x10b42528b6d0c52 0x169c3458473010a 0xaa4152802b0d9a 0x21440780eb050e)))))) (q (q (q (q (q (w 0x24521cec0eb050e 0xe743f887f50d5e 0x265a075c0eb050e 0x1124419439d82b6) (w 0xbea239c7df169e 0x74a264c2dd0432 0xbec0fe85210ca6 0xe74264847305b6)) (q (w 0x1a2c268801d045e 0x26d428d41d38b4e 0xa8414c844b0886 0x1f1437089350a7e) (w 0x200c0e984710f9a 0x199426886971002 0x2db408085a70b42 0x14fc37542998276))) (q (q (w 0x258423885570892 0xa64268868b050e 0xca080c1010b4e 0x1b042d08665005a) (w 0x2c642168b6d0626 0x1f7c2ff84ed1066 0x89410f816703de 0xb7416d81fd095e)) (q (w 0x40417e830117fe 0xd545a7402d81d6 0x7411789610892 0xa1c075810108e2) (w 0xb601682a9054a 0x1f2c40786950f79 0xb6c25740338242 0xbf418082f30203)))) (q (q (q (w 0x203c41540338066 0xb45988033050e 0x74c3e8402d81d6 0x1fc42d386710276) (w 0x87c39b40338fd6 0xc0416e82db095e 0x156a019c03305fa 0x1a2c01982870b7e)) (q (w 0xb43f888b10b4e 0x16943c0402d81d6 0x22a42d386970af6 0x1f02019c02d12d6) (w 0x4ec3e786c90baa 0x40418040eb8242 0x1f02080c19f05fa 0x8bc030812910a2))) (q (q (w 0x1bb442d83550d92 0x40415282a91636 0x1704326803301d6 0x1fdc3f7857b0b4e) (w 0xb4c48b402d805a 0x74019c7d10dfa 0x288453440eb845e 0x22cc0f9805b05ee)) (q (w 0x3ac0bf8b2909fa 0x40601681d70242 0x67e16980e9057d 0xbfc0f981c911a9) (w 0x3ac0bf83330602 0x1972080c02d0202 0x69c15d84dd0b32 0x79408d85570352))))) (q (q (q (q (w 0x239414380bd0176 0x230c44c85c10d16 0x15ec2d3896b12ea 0x1843e681d38a7e) (w 0x1f2c37086bf0ff2 0x1f443e287850e42 0xb425b81210276 0xa66117801d0202)) (q (w 0x29641eb82791335 0x2b4c4ef82ff0996 0x2c9c488839f05ba 0xa94195805509f6) (w 0x1fe45b281d285e7 0x1e1439086e10f9a 0x7425b822f0f8a 0x2a3400e87cb045e))) (q (q (w 0x8bc0eb88df05e6 0xac01681010532 0x1f0c094848883a7 0x74c3d086ef0d96) (w 0xa640eb88df05e6 0x74e015802d0202 0x1e5c2bd806f1135 0x2c9c4a4816700aa)) (q (w 0xc0416d8bff03fa 0xbce42d81d705fa 0x17044c680e1023d 0x3dc385857b00de) (w 0x2f3c5a780551056 0xa1c1528b270fbe 0x75c0e9885b05e6 0x8bc080802d0056)))) (q (q (q (w 0x87c4f840558532 0x189427940e18552 0x2aac5ee864d0cee 0x12243c941d3925e) (w 0x74e0e986bf0f6a 0xa6655580f712b9 0x74c3e5880f0f7a 0x11c020810b08c2)) (q (w 0x2e41a9825d00fa 0x484534827f15c2 0xccc17b82f5044a 0x22cc0f9805b03fa) (w 0x384594810109fa 0xb4080c02b02fe 0x743e7405580aa 0xb408080550e9a))) (q (q (w 0x15621689bc805b 0x170409d848b0d7d 0x4843da857b0066 0x1552019c22f003a) (w 0x48c08d80b909e2 0x2942080c0e912a6 0x17a45ae81d3854a 0x1b8408086fd05e7)) (q (w 0x740158845114a 0x8bc019802d10de 0xbd62358b128203 0x75c00e82f301d5) (w 0x8bc01681010066 0x56c154867a8067 0x188417a887e81d7 0x1a6432a871f0cb2))))))) (q (q (q (q (q (q (w 0x5f45a0813d00e6 0x7cc0fb8371054a 0x2bec28884f9154a 0xcc11380eb104e) (w 0xe72075c02d0056 0x300455241018552 0x209c57d80eb0a22 0xb401982270202)) (q (w 0x3ac507809681d7 0x89c0ec8101104e 0x20a04bc02d0066 0x23c27e88f50046) (w 0x193c0e4852d05fe 0x3844f882a5154a 0x5fc0f981f90092 0xcc1138afb012e))) (q (q (w 0x2612011c02b005a 0x69415e402b9296 0x2094428402d858a 0x1cc5c440338baa) (w 0x1bac2688a80812f 0x202c5f2880f0d16 0x21604285a70892 0x1de43bf874f0ef5)) (q (w 0x1d3c37540e18eee 0xa7c37486ef0dce 0x144a042c08501c2 0x7dc53b83a303a2) (w 0x3860d9836500fa 0x1b5c166853f08fd 0x11245f28ab10dd6 0xb42042c023010a)))) (q (q (q (w 0x1e42075c46710d6 0x1d450141d792d2 0x10dc21382ce8553 0x16ac38d42f3885a) (w 0x2e44088ab085eb 0xee417a807085ef 0xc4e06086e685eb 0x2ea40aa81570569)) (q (w 0xcce0118bca82ab 0x135a1ebc5a50d85 0x2e1451f8a110592 0x110e2d38601053e) (w 0xeec406872b05dd 0x2262d386010112 0x1fbc3a68b750fed 0x112e04280230efa))) (q (q (w 0xee41f8824f1675 0xbac49b83690bea 0x4dc0768b350bf2 0x169c30082cb08d2) (w 0xa8a09bc8450c8a 0x11ec29080e309aa 0x93e338864d077a 0x41ab80a308bd)) (q (w 0x1c402985ad009e 0x25dc0d2824f0d92 0x2e400982810476 0x1f440980f710a2) (w 0x112c0ec826b070e 0x211432288a5005e 0x1f743e081370e0a 0xb1c16487310f16))))) (q (q (q (q (w 0x18041778287101a 0x1df43f787e90b4e 0x136a027c023010a 0x121c290846508c6) (w 0xb1c027879f075e 0x1e2c398880d0592 0x1934011877d0fba 0x1fbc3f485a70ce2)) (q (w 0x2c6a027c0850f82 0x16b40d685c5049a 0xe1c038822103ee 0xbc0ec87dd0e62) (w 0x1ffa127c6c900e6 0x21143158bbb1366 0x169c326848708c6 0x21741a580988547))) (q (q (w 0xa8c1678429066a 0x93c3cf8bd9085a 0x204c42880b90026 0x84c364807300a6) (w 0x13c0fe8215041e 0x1cc43e081370e0a 0x8c3be87dd0f16 0x1fa442288a50896)) (q (w 0x2422027c0850fde 0xef417a40538146 0x1ec45d386ec8133 0x116a09bc0850f82) (w 0x2114322893700aa 0x167426a84b8849f 0xfa416482c70a66 0x18bc22f869b12ee)))) (q (q (q (w 0x1c6c1818039006e 0x19141dc80990c2a 0x2663528663108a 0x109c1ec8a4b08bd) (w 0x118c04c882f085a 0x19144288013049e 0x21144b48369114a 0x1df43ee878b0e62)) (q (w 0x354207809b0046 0xe1c3e0809981ee 0x24ea151c7ef03b2 0xe5423e833900da) (w 0x1f04283831b066a 0x121c1f5842d07ee 0x1e7c48683af17b2 0x2114326862b0546))) (q (q (w 0x26c09b80d50b4e 0x1cc4225804f0cb2 0x2143f787e90fba 0x258c05c824e809f) (w 0xee421a882e826f 0x31c231860c8547 0xda44098baf019a 0x1f743c587310f82)) (q (w 0x2114452802f01ce 0x4da017c7b10546 0x1df4027802f01ce 0x2143e087ef0046) (w 0xbc23387f6805f 0x1ec2017c0850f82 0xb1c12241378822 0x117c34d897707be)))))) (q (q (q (q (q (w 0x178c2cd8039006e 0x33423186130c2a 0x1914409813710a2 0x21141b482a3114a) (w 0x1f743c587310f62 0x4de3e0809b01ce 0xe1c22581d90131 0x9ac3e08137121a)) (q (w 0x8c3be87e90fde 0xbc32c80b30156 0x1df40998085009e 0x1b7a017c023010a) (w 0x1a3c467404f928a 0xc441ff8afe810b 0x51c29d409987da 0x1cc52240b3828a))) (q (q (w 0x91614f86de826f 0x2ae417781bf05d5 0x180423287f50f1a 0x24dc34a8a111056) (w 0xea402742a38b4e 0x1804352868d16be 0x13e0178ab10b4e 0xb2e004832914e1)) (q (w 0x2e5204cc0991219 0x4fc08342f5853a 0x118c23280888607 0x1cd43c686cb179a) (w 0x2d7c452877f0fc2 0x2264228695126e 0x1f41d185250a05 0x114a194c1b306ca)))) (q (q (q (w 0x2f9436b86eb059a 0x6cc09b80890892 0xb2e01780230596 0x118c23284430ddd) (w 0x1dfc39a878d126e 0xbca1a5c6950fd6 0x2de17b8429016e 0x29042ce805b1741)) (q (w 0xa741d286150c26 0xc6c19d8afd052e 0x1cd43c684810546 0xea43fa87e10efe) (w 0x18e444c846308ca 0x15ec49b882f0d2a 0x2da151c437108a 0xa8c1678845114a))) (q (q (w 0xd2c2168023045e 0x1ec04440b78046 0x120418d8afd074a 0x1a5431c83a90fea) (w 0xb3c21b8845105e 0xd2a044c023016e 0xb3446840b78046 0x1b5c5f284670a7e)) (q (w 0x1bac01182870892 0xbcc05a8b410892 0x2240aa80d5016e 0x1dba044c2cb0046) (w 0x13e0448023009e 0x29c2044c0b51311 0x23cc1cf40b789b2 0x16609f805882ab))))) (q (q (q (q (w 0x93a117c8190cad 0xccc027424f88ce 0xa8e1e482a8809f 0x23f2154c1330ee9) (w 0x7743fb42cb87c6 0x8c3be81330f82 0x262a179c04f0e9a 0xbde3d8859307be)) (q (w 0xca625283290cb1 0x26943648229012d 0xca43cf8845114a 0x1df409987c101ee) (w 0xbc17986590046 0x16c17b42f3809e 0x3dc452864510a6 0x1fcc011877d0d42))) (q (q (w 0x1fda17bc04f0f82 0x3dc06a8133049e 0x8c3be82f305ee 0x1062127c04f0f82) (w 0xc8421786ab13b2 0x18e41ef83891776 0xb343fb42f7908a 0x243404482870dba)) (q (w 0x1e7c17b87b101aa 0x1f7439887f3049e 0x8c3be81330fd2 0x13c3e082f30136) (w 0x93e00289028113 0x2a179c00514c5 0x1ff217bcb19113a 0x14a2194c1fd03ee)))) (q (q (q (w 0x23d2199c4b10966 0xcac5098423029e 0x6c60d181b08697 0x1b921cac5f711fd) (w 0x17bc52d43e38526 0x69c42343e98d22 0xc2449f43eb8352 0xffe42a85a68613)) (q (w 0x1f0a208c8ed0ea1 0x18c35e4423920a 0x110e42a89691186 0x112e3ae80bf0dc9) (w 0x75a229c0f70edd 0x256a0ebc8550886 0x18c365444390aa 0x2044320844288d7))) (q (q (w 0x11ce42a884488e3 0x2d94370447b90da 0x4cc3b7447d97f2 0x2f2c5b9448b8f6a) (w 0x134609686de895f 0x11da26ac855126d 0x2ada187c30f0622 0x228c4ee43118466)) (q (w 0x21544b589370dba 0x21540b7867488ef 0x18042db898c89b3 0x1376275898289b7) (w 0x2482124c0ad0491 0x21544ce44e796fa 0x1e441d787bc89db 0x13ce4c687b489e3)))))))))) (q (q (q (q (q (w 0x144e0908b7f08f9 0x1e8228dc0f7057d 0x1332292c7930b02 0x1f420c0c3310302) (w 0x1a92198cbc50afe 0x2154416453390aa 0x15fe307866c8aab 0x24e22d3c1330f9d)) (q (w 0x3540a545ab90aa 0x23622dfc285152e 0x29a414282870476 0x215408c428582fe) (w 0x47642a811c8233 0x1262209c8550825 0x215408d449990aa 0x47e42a811e8237))) (q (q (w 0x116a22ec85508b9 0x215422c445b90aa 0x126e42a849a88b3 0x105a24bc855092d) (w 0x215420c441790aa 0x105642a84148833 0xe4a22fc85508bd 0x21541cb439390aa)) (q (w 0x171642a88c2872f 0x206a2eac8550bb1 0x215430345d990aa 0x17de42a894c8bc7) (w 0x20aa2fcc85512f1 0x21542bd45ff90aa 0x181e42a896a8af7 0x274a307c8550d4d)))) (q (q (q (w 0x21544e6462590aa 0x194e42a89768c5f 0x1ac232cc85512c5 0x21544b9467590aa) (w 0x187642a861c8cef 0x20a233dc855105d 0x21544f2468d90aa 0x1a4642a8a008d1f)) (q (w 0x20ca34cc855159d 0x215435146a590aa 0x17d642a85f48d47 0x2d7a353c8550d51) (w 0x21545b646a990aa 0x1ac642a8b748d5f 0x225a360c855175d 0x215454a46c390aa))) (q (q (w 0xda642a83688d8b 0x77234dc8550d35 0x215446e41dd90aa 0x1b3642a89ce8d93) (w 0xc200ec8550039 0x21540d0403190aa 0x1b7642a8a9a8343 0xd3a37bc8551421)) (q (w 0x2154011434f90aa 0x13e42a804e8047 0x3aa042c8550109 0x215401740eb90aa) (w 0x1bfe42a8bd8805f 0x25a2380c8551435 0x2154044470590aa 0x1c6600f8ab48113))))) (q (q (q (q (w 0x1d0a395c5810fe9 0xabc24a474389d6 0xac451287428e9b 0x199a3a7c15b09d6) (w 0x18e420b47818d3a 0x1e5e4c083a48f17 0x6223d6c1f91565 0x97c1e840218042)) (q (w 0xaac20589a7130a 0xac41578aa48313 0x7cc2d981f687a3 0x1ec603086ba8b67) (w 0x2d823efc0630239 0x209424d447988f2 0x2ecc1328b2e8ffb 0x111c30a47ff9326))) (q (q (w 0x99415948018882 0x200e18d8b608567 0x132a404ca351001 0x16d45b048039006) (w 0x201c4f0480b83ce 0x13740c4480d90a2 0x7f44f88ab28313 0xbb45b882eb050e)) (q (w 0xa9c56c856889bb 0x204e1238b40901f 0x147a38bc0d50e2d 0x1934338849b06e6) (w 0x35c515451f876a 0x206e0378b609033 0x20961d584650935 0x13240ea8b030a59)))) (w 0x82991f6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,869295341987176495),(16,1035927981128999055),(17,136352395354240),(21,8486331036855090684078),(22,172636010537010),(23,74962256289190918019350625),(24,157240632016918),(25,37783101264017013849858062),(36,96768768655499),(39,74961887142613322904313953),(40,75264524470952838343073969),(41,282280555275775397087943393303),(42,118207567044691),(43,69520909405721580576882834),(44,544755279586764162646475440272),(60,968388282986668167),(66,4722659247634904252433),(68,9150620989088540393569),(75,96768768483467),(76,8486470661086043586694),(78,869298093920854161),(89,203417369329699),(91,8486452634044761030790),(105,118477903405421912725274630),(110,14362787991),(111,12618009843415447429145),(112,1080990368299081867),(117,316950433269001831834041417760),(124,1278107),(125,3383607),(127,4612122917624390877206),(128,106115154436265),(130,544751652698588818922605330580),(132,6936696433977169379421),(135,14362787926),(139,14351864157160289263626),(140,157232310468630),(141,157232310468622),(142,157232310435854),(143,157231907782670),(155,1085463728873414795),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,8892357580805170086086),(171,99515601338502),(178,23757373539),(181,2089335797133173826439968242941962),(184,1121523862913589427),(185,10847144907794660253702),(186,10847144912192706764806),(192,1040455773166362759),(194,75264524642109965081100456),(195,1035923583082487942),(196,9187564034977762304174),(204,101716571013289),(207,172631714578461),(208,1288108661419540502),(209,1040455771153162409),(213,1342097980676988938),(216,127008761110697),(218,95669055742090),(226,864744460675186720),(227,1026919682966642856),(233,869295345544462493),(235,927820696665718806),(238,562999985562837024),(241,1360113478899441702),(246,71335109796399563205386415),(250,792729752825872427),(261,1121528811319910569),(272,824254950418817166),(279,13024198523546094731296),(283,927820695726727249),(287,1396146123604934675),(290,66526493810745),(292,12416606359),(293,12081062034),(295,100617059221639),(296,103367400792108542938767439),(310,30225580708309479234822183),(315,1040450275608486038),(318,828762947891413043),(322,4685689757393953524971057843535898),(332,4868288379698638787929316222304278),(337,132505043869835),(340,125906967076897),(345,1103487474238668968),(357,19109680895795185690677187267669344262),(359,14362869846),(360,14020088509750865256508),(362,123617277192009961460531234),(363,9187559539074112315559),(372,1441220604597829680),(376,69823878667341090608521391),(377,118211392749703),(378,96718788480624495413166097),(379,68915892971990466314748043),(385,66498004475291961021071504),(388,3763581666092763922438),(389,1427404239544368080549184251248593072717840416),(390,14499591248083033849922),(391,1810633),(392,1121528811319795872),(393,126450683011095),(395,1026919682631073959),(398,555396320173131399113672140928788847935498),(401,1878064824006098994),(402,12027736546106405347334),(403,136903627759817),(404,8855202846491604951089),(407,1044962121035997319),(408,1966209),(409,16175112400),(417,14362001441),(419,13825064987),(420,576949579437753854169768378502),(421,8523368657784717525126),(422,16711819465),(423,1288142746280001558),(425,1022435325195247754),(426,869290946961080477),(430,30226244894692669982834698),(431,1486237360156401674),(436,4722803382066446860314),(440,1085473625216540847),(443,136347495702621),(446,69520355917831526730317998),(448,69823878775441777262977166),(449,72846340947973834312122568),(452,38689869442725882091987023),(456,157240296955936),(457,1504246261309063182),(458,1670898687700033562),(459,1504245711217672206),(460,7969961829225159319755),(461,85768349687833),(462,101167352111273),(481,1026937277300465809),(482,1121528814205788361),(486,247613398103517356855681835014),(487,119310837670039),(488,75264044855604722401665196),(489,131955422773392),(490,117112015798416),(491,15975673097583686287386),(497,125902202019895),(499,12470404365078758055954),(500,1697920285195821078),(501,247607957162471253891663331334),(510,153824247165813226898073070772647151149090),(511,3383424),(517,9187564043225643098295),(520,1116998272918487097),(521,1540279456911474758),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,8412692696942356586638),(529,10469998619),(530,972895731106103367),(545,190221686366290),(549,15369420823),(553,12885426203),(554,616568195125877223662843969680),(556,1558296054712647754),(557,1558296054712647706),(558,1558296054712582170),(559,1558295504352788506),(565,79173159346191),(568,414381199000338454),(569,3506304),(571,316950433453469273119349243936),(572,100953275899579284265820174),(573,2891904),(574,1179681),(575,563013731606028348),(576,12618090910408166268998),(577,2329486767356351424437063343924869841002446768916767563810),(578,38689205310393581574504470),(579,12987016787981905813536),(580,576510785384349713),(581,12885639201),(582,100949475365900790123339790),(583,1288077325875019790),(584,576504186167099414),(586,1121515068766748853),(587,12987084341976316444752),(588,12987084341976316444704),(589,12987084341976316379168),(590,9187559539074112348340),(592,23757471843),(593,136355079839911),(594,1884387),(599,1572897),(607,13208332681419566997542),(608,1035937327380496551),(612,869295894897729693),(616,6510297121),(618,576514084792107040),(619,2454431560583041301546289728946210),(620,4722830383870988599310),(621,1445705513466978336),(622,792351447360810974627047637024),(623,13282160193960348811304),(625,103916131229862),(627,9187577558973267247304),(630,576514084792041504),(631,1080992019110232232),(632,1080977166776877137),(633,1288082275288080416),(643,118761685942470),(644,792729753094307879),(645,1639371844329504812),(646,500916249596007452038377671161135122415682),(649,106115489980449),(653,172629432959026),(655,124524082295749764014538784),(658,13825482830),(665,3440768),(675,13724918087124272185396),(676,921139219441970303187357696050),(678,16443408564),(681,911162559004888571988586995760),(682,544971292731113504),(696,117653515804689),(697,6789212565475876470904),(701,3539072),(703,2990435),(706,13872496542763753201720),(712,14351864145614343323654),(713,8486466158039661658246),(714,14499438098204019736582),(715,14315123789751604543522),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,3449143),(720,3481969),(721,1292559484488826894),(722,3547451),(723,136347495440417),(724,824241204979949703),(725,576511335945879578),(727,3514641),(728,16624574905800796888285198),(729,8597218666330316988586),(730,127558851551271),(731,3383583),(735,64986515114354248252702858),(736,3547423),(737,2271877479334687806636249575604240),(738,70370891841550),(739,503638508511097501600358499547805483597858),(740,3187015),(741,23576857725373137717116934),(746,1771099121151471960078),(747,31131869222130632009891854),(748,38688024556625685391785998),(750,316946806048744545341571121166),(752,972895730972352647),(753,29319845722916825407553568),(754,309521584070535900715876286496),(755,26296350433632499542474777),(756,1085473624679514269),(759,3547447),(760,1121523315305275561),(761,3383611),(762,70372771119130),(763,157232310493206),(764,576491542320398358),(765,14020088512500852293692),(767,576527280542253112),(770,3088705),(771,3408000),(772,3547457),(773,3219787),(774,2028448957264014187361744988487686),(775,3473536),(776,14647165200672710262850),(777,14942313105852063088706),(778,15052993570294320398402),(779,3252597),(780,1396179110161997862),(781,508960090381549647),(782,846849518089030855946956030024),(783,3318091),(784,80273610948722),(785,576496490458251296),(786,100957481194278136622710854),(787,2810191),(788,3481935),(789,3514703),(791,8296332496021207130562548075782162),(793,316950433231964209254878150678),(794,3121495),(795,2596433184796295188168745448374294),(796,3514711),(799,3383643),(800,2842911),(801,3039579),(802,3514715),(805,1080944184179867760),(807,1067478468093370536),(808,34759975017706602023297038),(809,70372099964954),(810,702641815480746012),(812,70370891874326),(813,1288077325875019802),(814,67133518578307852587661242631723483170),(816,3039591),(817,3449191),(818,3481959),(820,2271889873848535090615370251567138),(823,517250467903347459517481587828144619454530),(825,1278045),(826,940939013525417482116043333661),(827,1504253408134668358),(828,1661878291956678673),(829,576514084523606048),(830,3449203),(833,414381198463467542),(834,297140974714950986839901093940),(836,391846155748876313),(838,68723839221802),(839,1558296054712647709),(840,576524531696156754),(841,4722803380417313587217),(842,563003285842886688),(844,436884901674221593),(845,70372771053594),(846,1950088878576943126),(847,123616834470152191827386402),(848,28723388481),(849,576529479565672540),(850,544999334170386520),(851,157233853997081),(852,544988887132012576),(853,38688983926947801589170246),(855,28455182449),(856,563012080190742560),(857,14564376781),(860,1015835),(864,4722803382617142648864),(865,4722830383871055749134),(866,3288653839),(868,508942496047685664),(870,576523978249003034),(872,80273610948632),(878,106390195055573522660458525),(888,1026919683100868776),(891,576527279736946744),(893,1080981565830078553),(895,4722875442959758254112),(896,316949224232501751111798423584),(898,70374851346454),(900,33853944681719847509622818),(901,927840490828922958),(903,7121294492848293650486),(905,864771402066083904),(907,972895731307700371),(908,824254950485975175),(909,14315123807345938333762),(911,80273610948698),(913,80273610948704),(915,11806492703664302719005),(917,8657977441),(919,1950089428668399638),(921,123615875086320927223398406),(923,98967590600828),(925,123615579938415747535069194),(926,113808983597131),(927,1010270902270517682980363075634),(928,1040455772629557383),(929,1121528812863496361),(930,1085473625686147217),(931,1121502422705299616),(932,963856088674541596),(934,1121515068766822581),(935,136905372475561),(938,14942159963120948363279),(960,1616822506151526422),(965,1932092624492609558),(967,1819518574713471015),(971,7674777880953391005831),(980,1085473625686343855),(982,96768164479022),(984,963849490866233359),(1001,12322888959833724805134),(1007,1288072926284922897),(1020,783705507583754289),(1021,1639378441399271468),(1022,10589007612394074669088),(1023,1121528813870317779),(1024,123314123386405014953541657),(1025,100953866267494516076961806),(1026,125359158403281),(1027,2629919),(1028,2028481147634192094949027464028166),(1029,6775072593529606585026371066912782),(1030,38690238323549864955478030),(1031,1121515066753458342),(1032,157236269940758),(1033,968375087236817043),(1034,113813211979918),(1035,113813212225681),(1036,972895730905047175),(1037,1504246261309030447),(1038,1121523862846480534),(1039,12987084341976047943712),(1040,12987052816778052313120),(1041,15435874331),(1042,106390194929469433955590176),(1043,9150670557827942449320),(1044,596745436580047717321472843937),(1050,16644751449),(1051,103916131229846),(1052,238050374582294),(1053,1026940026280878283),(1054,8412692695292820635790),(1055,8855369510467901980814),(1056,11142297321521979711530),(1057,16643727447),(1059,247607957162471252242194317318),(1060,1292559484488859662),(1061,6040510487),(1062,57491443542417847953778846112267059206),(1063,2596457949037431551480811812552726),(1064,157236269940750),(1067,12886081569),(1068,11437526296992653131814),(1069,106114483200145),(1071,9187559539074112323751),(1072,1288082823433101326),(1073,2629947),(1074,1121528814205984944),(1075,8523422700980246069390),(1076,1044962122311065775),(1078,3514721),(1079,1085473625350676640),(1080,1121528813937164464),(1081,3121473),(1082,2892123),(1083,2842939),(1084,3416379),(1085,2580767),(1086,1572993),(1087,80273610948732),(1088,869295895233167516),(1090,869295344739156113),(1092,3481903),(1093,14564352146),(1094,3449175),(1095,2810143),(1096,3088727),(1097,2547999),(1098,106115020226720),(1100,3547439),(1104,1040432131183337622),(1105,3416445),(1106,3514655),(1107,1116998272918749241),(1108,3416411),(1109,2031745),(1110,2434136767347830231678982132613144),(1111,7674777888649368436870),(1113,1040432130981970062),(1114,126450683011155),(1115,10469515325),(1116,105558955417664),(1117,13208413754460270542886),(1118,37480943555555055724863502),(1119,16443138194),(1120,869295345141883022),(1122,16711983288),(1125,8855414550312466382990),(1126,131955691233424),(1128,37783211921949166198521888),(1129,1035927975893524519),(1131,113812742193233),(1133,96722588789187335254712352),(1136,29922832695026112912244742),(1137,13872496542762679066649),(1138,3416435),(1139,66526896463929),(1140,936862532081139847),(1141,13651153631026661179442),(1145,1085492868750647503),(1146,1040455773166624934),(1147,11622025295916583059516),(1151,1414193508939915290),(1155,132506990485680),(1158,8486470663288824971398),(1159,936862535235461255),(1160,1040449725315760270),(1161,864776898751234109),(1164,1026940026280837319),(1165,75264487744119319828267208),(1166,113643749955257344492765209),(1167,136903694680169),(1169,96218408665227),(1170,136904768684244),(1171,106115221528736),(1172,1121502422369714342),(1174,869298643206905946),(1176,1288077324331466777),(1181,2028466290842674116885172300431366),(1182,157783945461786),(1184,1085497268139204777),(1185,1121528813870252208),(1187,8412733230438581674154),(1191,1040449725517127830),(1192,12765709902292852490266),(1194,6443163671),(1195,316941969902793790644325449754),(1199,13577312604388730871887),(1203,1035925232752582790),(1207,1288079522884927505),(1208,1035947225669755014),(1213,8486475169637500305608),(1214,1035945575999725773),(1215,1288077324331491353),(1216,109413756493959),(1218,8486331036855090659496),(1219,106115489857593),(1222,1288079526509010976),(1223,8560329705974331457736),(1225,1121530463808970968),(1228,190221686366282),(1232,1040450275608510671),(1233,1121528814205984976),(1234,1288072926284955665),(1235,1121530462130938039),(1236,1085492868750647441),(1237,940873120095320660024565923891),(1240,4237315833064303522959802078134545244209348674),(1243,72542670448848202592682128),(1245,2068998919981883390543564107759622),(1247,132506721845421),(1248,940909693458729988909940834361),(1249,9187564045974489211056),(1250,1121523865061171383),(1251,12765709912188457246749),(1253,11806353092076122865689),(1256,1085473625417687185),(1258,936862535235526801),(1259,15200693613226860347424),(1264,11806492736650255728672),(1265,118761684885527),(1267,75264229494205337832972438),(1268,247603725590029681966163705866),(1269,1666395641519685651),(1270,1121502422705299632),(1271,100616455241874),(1272,1040432681274704047),(1273,465561775549399985527666119131376627761186),(1274,1121521666105204940),(1275,316941969755201819254737551385),(1276,9187564043226448634072),(1277,136905372664009),(1278,1441220604597764128),(1282,16443408573),(1283,9187564043225576104141),(1284,114363102503110),(1285,1085495067505270953),(1286,1288079527045947424),(1291,111834825765780588316999730),(1294,12618090910408166268950),(1295,128106460790951),(1297,16443449524),(1299,1121523863249158325),(1300,116009685147786),(1302,136351656190009),(1303,8412683685340961161351),(1305,66528104644640),(1306,1842008533760172038),(1307,11806479223652350337056),(1308,114859759342597481028821024),(1309,117269494144196338226946082),(1310,14942272563556993163270),(1311,11806492703664101392409),(1313,14362787863),(1315,1085463729074946190),(1316,932356186829086859),(1317,23576857725373137717157894),(1318,1085463728604979342),(1319,132505111232683),(1321,9187577558973266985127),(1322,1049465169229701254),(1323,544755278406032920444406988938),(1325,1396179110161997846),(1327,941365585442832528),(1330,98416425255046),(1331,16616688737389691836617105506075492358),(1332,1040432681274695830),(1333,788210208669253766),(1334,7711671320714378879023),(1335,1612398074918617126),(1337,13651113095329869389879),(1338,15369437304),(1339,129757808771242),(1340,1044962121573064870),(1341,128107534688406),(1342,11142189231282564939793),(1345,1080926589241925649),(1346,129757540335659),(1347,1035927976296177703),(1348,1121528813870399654),(1349,132502896615566),(1352,111225898279992691517685777),(1355,968374537145409671),(1358,797233348962942992),(1359,98967590600818),(1361,68915892971992665942253714),(1362,8412526042313250930856),(1363,864790096045736000),(1364,96218878623886),(1365,1080977169931051089),(1368,136345952141401),(1369,1425454),(1375,96768768532615),(1376,927820696397815889),(1377,2629760),(1378,1085482423054246044),(1379,68723839205408),(1380,72845418435105021737836700),(1381,131957033476281),(1382,106115221553185),(1384,118761685573767),(1387,16443400371),(1388,1103483076057931942),(1389,7651139671),(1390,4624867290104531573915252033724550),(1391,12081062039),(1392,101167352152230),(1394,128104850071694),(1395,16711983318),(1396,8855364996965891448886),(1398,869298094457921712),(1399,108202698242195238399959087),(1400,96768767614991),(1401,111612242813070),(1405,16175112368),(1408,101167351849095),(1410,75264635363083714307678375),(1411,75264635363083714307678358),(1412,1121530463808970936),(1413,927820695659610193),(1414,828762948898177171),(1416,106115490054177),(1419,564555066033151200969620537478),(1422,1932161894329286678),(1424,13651113095330339184727),(1426,117661100073106),(1427,124806650757288),(1428,74962256293718160435437736),(1430,8412526040113757872262),(1436,123615100178949695544115210),(1438,977390530680995974),(1439,103367622207080622914215958),(1440,968375087236792467),(1441,1040432681274720431),(1445,136904768422068),(1446,1121521114201645228),(1447,98967590600728),(1448,1026919682631098536),(1449,1277979),(1451,1292596872448065586),(1453,126450682748951),(1454,98967590600800),(1457,1035858154019414039),(1458,9663946777),(1459,3357523620038594265105),(1460,8486353555403318870184),(1463,3367548648892260790728930442054176270729756678),(1468,1121523315305357481),(1473,122408351372412926619615298),(1475,123315045737123898500644930),(1478,932345739992227975),(1480,1751936541212762118),(1481,247607957051759260403119644678),(1483,960671696029278924051612762146),(1484,1121528813870096557),(1485,932341341542989959),(1486,1121530462466654392),(1487,788225053955334286),(1489,28110403335904291960471558),(1490,12618469225971206258775),(1492,828762946549137542),(1493,79171347521552),(1494,6936682921528617173085),(1497,1121528813870317752),(1498,117659958722583),(1499,702630268997738589),(1500,1269895),(1503,13651108582384393183287),(1507,1080963428250927248),(1509,12885696545),(1510,157238484533262),(1513,10469777441),(1519,16643981339),(1528,117656066465881),(1529,1121502421430018193),(1533,53332555816984),(1535,103916198355110),(1539,72845418453126567274324129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0409e81370291 0x89c18082db06e2 0x29ec277413782fa 0x20b6074811a9057) (w 0xe72417c0bb0b35 0x212408e4831833a 0x2b64584483380c2 0x2406d4845854e)) (q (w 0x193440f48498006 0x29430648538b6e 0x63c533485587e6 0x79404f803b0032) (w 0x226408e811b03ce 0x250a04fc2530b82 0x21920e8c9a303a2 0x27c176485d8a22))) (q (q (w 0x1baa04fc60905de 0x3dc08f486b825a 0x221e2e0857a9107 0x21ac3e64897823e) (w 0x226e4e2802290d7 0x1a6a44ec8a30c0d 0x1a543df489f834a 0x230e50e876e9163)) (q (w 0x1b5a463c07d0299 0x35c38948c98252 0x14fc448891c919f 0x189c1284891967e) (w 0xd5c22f42518fa6 0x23561ef85aa8c4f 0x117a46cc6390901 0xe5453948dd87be)))) (q (q (q (w 0x237e320845e872b 0x2e0058007162d 0x268c4be48ed9516 0x23be1e288f30632) (w 0x1052478c1f31565 0x30c3a8488f911e 0x3dc22f48f98dae 0x70c0de82c091f7)) (q (w 0x1046516841091fb 0x9d2055c0ab0e25 0x3b41ca49018482 0x2416274852e9207) (w 0x242607b88df10a1 0x46a485c3ff13ad 0x16c2e2491580c2 0x247656182ea922f))) (q (q (w 0x248629083ff0ce1 0xd164c78345098d 0x183c48585a10aa5 0x154e0d78b9e898f) (w 0x1062495c12b1261 0x824485492f8c72 0xc8e19186069267 0x23040bb80490105)) (q (w 0x24d6037811e8107 0x117c08f838f0831 0x18c2b88850871f 0x15c6314860e8833) (w 0x188a49bc3c90a59 0x119c24c4939840e 0x25160e08578927f 0x15aa4a4c261144d))))) (q (q (q (q (w 0x7ca159c5650566 0x126a010c1f70042 0x64c3344565877a 0x19a6443811a8327) (w 0x15e24a5c46709d9 0x2224307489d913a 0xfc401c860c929b 0xda434789990146)) (q (w 0x229408d80130c8a 0xcfc074865908e6 0x185219fc4ed09aa 0x11ca306c42f086a) (w 0x1e2e190868f8f16 0x1a8a44ec2cd1139 0x249c43e46a38a7e 0x25665e382fa92a7))) (q (q (w 0x1240fd80730471 0x257609586e892b7 0x258606a80d70c95 0x79a4b1c87d0c0d) (w 0x3dc3de494d929a 0x25a65e5877092cb 0x15ea1b9c3730e11 0x904329469d8d3a)) (q (w 0x25b643d819e92d7 0x67c074887b023d 0xd461a884ee92e7 0x22742ba83fb0a8d) (w 0x151e1ff8697059a 0xa2c1648b930235 0x188c2e080cb0512 0x21f42bd85c51216)))) (q (q (q (w 0xb1c2cb497585c6 0x25de08a8117057e 0x19642fc8b91172d 0x15ec2d2884712ee) (w 0xdca4bbc2e310fa 0x1b44bb43738382 0x25d4164828b00d2 0xffc30082ed05de)) (q (w 0xbaa4bac2e310fa 0x6340c8826f056e 0x1baa15bc2e310fa 0x218437549798d4e) (w 0x25f605f870490c3 0x17524c1c06f072d 0xea4527498980c2 0x2c14216847b103e))) (q (q (w 0x2d4413082670ad2 0x21f43f181c902ee 0x1dfc37787d10272 0x35434487b288f7) (w 0x1c1c37781b31752 0x96c140847b05b6 0xb140bb8b5104c2 0x7e40e481a50fc6)) (q (w 0x1f2409686e684c3 0xbb443982d088f7 0x1f8e45489628d13 0x285a439c4910f25) (w 0x19442dc842d11ca 0x1afc1ef8061023a 0x1f343d286e10f6a 0x1dec461876c9317)))))) (q (q (q (q (q (w 0x263e4fa80da9187 0x22d63c588b50829 0x1f2a4c8c87d08e5 0x100c1f646fb8df6) (w 0x1f1a1f6c88b0ad2 0xd9448842a98552 0xcde20f83369117 0x16c55587fd0239)) (q (w 0x20b23fec92300fa 0x21424cac05b110e 0x21ec28d4887910e 0x1e9437e87b512fe) (w 0x11f44c4451b8dc2 0x17d243dc6bf0ff2 0x25fe05c82810476 0x105a4cbc4670d81))) (q (q (w 0x232a4ccc4390186 0xc9c1a4499b967a 0x8944cd889b1236 0x8c012817f03de) (w 0xa0453482d69237 0x267601182ab0506 0x57c10c89f10939 0x75a4cfc0230556)) (q (w 0x2bb43a382250242 0x5dc582870b04ce 0x267405c80230556 0xa643c9499f933e) (w 0x1d1c21681210f22 0x89455184e3101e 0x2b405c82ab118a 0xbea14cc0231252)))) (q (q (q (w 0xaac4cf829917fe 0x127214cc99d0046 0xbec5ff8b0504ce 0x267e01182ab13e2) (w 0xd2444d89711079 0x20f601182ab118a 0x152c41e8b411235 0x2c140f581ef093a)) (q (w 0x2314012827b02fe 0x266a0f5c0230556 0x231a41ec8cb004e 0x2b4407883d003e) (w 0xaac0f5892915c2 0xa644cf82250046 0x131446541eb933a 0x8c15589a70ace))) (q (q (w 0x1a3c3d885d48533 0x102446583810636 0x48405c8ab3085a 0x1394262883e8703) (w 0x1d1c14c83811136 0x65c59681cd0456 0xaac46281fd0056 0x9ec01281670046)) (q (w 0x1bf407486588703 0x1ec6090801d09cb 0x231459682fb05ba 0xaac1c083010172) (w 0x2acc012817b0046 0x26140cd8b4a8703 0x9ec01182ab0702 0x8c22a82988337))))) (q (q (q (q (w 0x48409d84e48533 0xe941d489208703 0x25240fe84cf098a 0xe040118747112a) (w 0x61c14c87cb003a 0x2acc00e819b02b6 0x12720cdc0250172 0x1fe42ea42998556)) (q (w 0x5ec4db81210f96 0x16c0b380b90556 0x294c1338298898b 0x7415584c506fa) (w 0x1d1a14cc27b1566 0x1ec2046c9ed011a 0x48c2e2437d8172 0x7416d86e10dfa))) (q (q (w 0x23402d80b91566 0x1316011819b0532 0x221418081cd1659 0x139409d837c89cb) (w 0x66c14c808d098a 0x8c15588c5004a 0x2ffc3a3408d9566 0x741c0819b8556)) (q (w 0x17da14cc0230172 0x1842e2437d92da 0x27b45e38ae08703 0x23414c80230556) (w 0x8c1558bff1566 0x7342b9408d811a 0xb4c07685f48533 0x7437e87d10f6a)))) (q (q (q (w 0x221412d8298898b 0xaac2a787470602 0xa6409d84c48533 0xaac04682810476) (w 0x253214ccab30046 0xa6435f87f900c2 0x23414181670f96 0x2acc00e80230556)) (q (w 0x7ac559801d0f26 0xf94313408d8662 0x16e40b58a771152 0x69c0d487c30d72) (w 0x20cc5e685d5034a 0x1b2c3f587f500c2 0x27d20f5c78d0fc2 0x69453b898b06c2))) (q (q (w 0x7ac2c086bf1066 0x7f411a85230242 0x93427189ed0e8e 0x2c2405c823b118a) (w 0x2b445f8567134e 0x23415589290506 0x254c60382fa83d7 0x24a40f58573045a)) (q (w 0x7ae046854f0556 0xa6615284e305f9 0x15ca0f5c1eb1155 0xa6614c8301045a) (w 0x27b411a83810d7d 0xa640908adf09c6 0xaac49482830172 0x7ac011801d0a9e))))))) (q (q (q (q (q (q (w 0x149c02b41eb811a 0x91c12f881d1612 0x22ba02bc2ab04f6 0x231447980db083e) (w 0x13dc1d1427b8556 0x268c13d80090102 0x102c584854b11e6 0x15c140802b004a)) (q (w 0xae15588c5046a 0x96c1338b091309 0xae155802b13da 0x26140128b991659) (w 0x2e645b440258502 0x153c4f680250ae6 0xc5a012c2ab118a 0xaac4628025045a))) (q (q (w 0x22ac01140258056 0x2acc0f580250057 0x13044874025811a 0x1d3c0154057830e) (w 0x1c2a012c08d004a 0x1d1c1808051045a 0x720f5c2ab10de 0x2acc01287930a4a)) (q (w 0x110c29882d0804b 0x22a445182bf04b7 0x214407b85b910f2 0x2e4242427b88ce) (w 0x293c1b883a90502 0x9ec02d81f711da 0x1e743c8846701ee 0x1e84155879315f6)))) (q (q (q (w 0x27b416281eb0242 0x7ae11385250046 0x921c0c97f0cb1 0x21c20f5c08d03d6) (w 0x8c15581eb09d6 0x23401282270a4a 0x7ae155802a8047 0xcdc56289d50279)) (q (w 0x5f414084e9134e 0xdc44a4826705b6 0x27c418087a909c6 0xcde015822703d6) (w 0xcdc55284c91591 0x7ac18087a915f6 0x8c0f5839d044e 0x2562011c08d004a))) (q (q (w 0xa9416d81d30276 0x236275852e804b 0x15a0e9c4b30c9d 0x170408f417982f2) (w 0x160436e41eb8c76 0xcde2c189e0854b 0x24fa205c58b0ac9 0x161c027441f8b02)) (q (w 0x3ae2c080ea809f 0xbd2259c58b0a3d 0x15f444842f58b12 0x13162c1880c8983) (w 0x109a264c14313d1 0x12a40c9451f816a 0x149e2c186328327 0x215226ec58d09b9))))) (q (q (q (q (w 0xc1c165454b860e 0x15962c786888597 0x11da2c3c58f0e01 0x82c5b444778b1e) (w 0x4de09b87a88417 0x140a241c2e50905 0x12c53b852b0986 0x6bc0f98511148e)) (q (w 0x21f417644c3843a 0x16dc30082ed85c6 0x153c0274589823a 0x1636056851e809f) (w 0x22722bec57d0d45 0x162c37f45838b06 0x20e10f80828b17 0x21c2105c2ab0415))) (q (q (w 0x168c08f421f89c2 0x1e8c20c86ba8b1f 0x116407381088833 0xc5c13f410988be) (w 0xaac2a78a750ae6 0xb844f645738056 0x1c6427e84cc8bab 0x1afc3fc8a7c8bef)) (q (w 0xaac0af885e8c4f 0xb5c4c246338056 0x1afa327c02b0556 0x484170813b0912) (w 0x56c0cb89ed0602 0xaac01186330c9e 0xcc4559801d0056 0x4ec0cf86fc8913)))) (q (q (q (w 0x181c44488790c4e 0x1ed20cfc9270d5e 0xcc4559801d0912 0x1244090819a8913) (w 0x8c24482830172 0xcc4559802b0556 0x1bf40128ae08913 0x8ec05c806f12e6)) (q (w 0xaac01189290506 0x2acc00e87d10056 0x67c00640258662 0x153c53a823b048e) (w 0x743e887cb0046 0xaac0b383311566 0xb6c272419f8056 0x48409187470dfa))) (q (q (w 0xac155854f14ea 0x2e4370887b10e6 0x60c391819f0502 0x1224012816702f6) (w 0xe1c559801d0f96 0xcc401582ab0046 0x299401385f68247 0xaac0bf8b4314d2)) (q (w 0xd442b3419f8056 0x1274080825f101e 0x24a4091819f0556 0x2e40eb41018056) (w 0xb5c14087470242 0x99c17d82250662 0x67c0808a53093a 0xe1c091802b0556)))))) (q (q (q (q (q (w 0x15c424641018046 0x2e4415881c8247 0xaac24e815b0b8a 0x1e940cfc3310056) (w 0x1afc3e480630246 0x48e01183310f96 0x1eac19883130b89 0xb5c3e9841885af)) (q (w 0x183c2398629114a 0x48c5558331033e 0x2c1a0cfc023070e 0xe1c140890d15ae) (w 0xc01582ab0046 0x18c0cf42d78202 0xb5c35d419f8046 0x2eac07f86c10172))) (q (q (w 0x2aac0cf86cb0d7a 0x745598023070e 0xbda091c3310246 0x294c0bb819f84ce) (w 0x404039854f14ea 0xac155822513da 0x6b417041778246 0x4ec0bb84e303e2)) (q (w 0x89403989ed0602 0x48c080802b0556 0x4ec1be86fc82ef 0xa0c0cd823b0172) (w 0x6b601582ab1252 0x56c0ac8bf30ba9 0x1f440d6818712ce 0x48c0bb8ab3003a)))) (q (q (q (w 0x40400183310056 0x7bc0cb819e8247 0x153c53a8a5312ce 0x1d1c180819b0006) (w 0xac15581230242 0x4840d641238202 0x2a420bbc02b0336 0x1afc37087b50cf2)) (q (w 0xe1423087fd0f96 0x13ec491898f0082 0xf3c26784cd09ea 0xf4c40785670242) (w 0x89455188bf0e8e 0x944f881fd05e2 0xe1c49482830172 0xaac2a78a750046))) (q (q (w 0x2400183310056 0x288a012c1230202 0x133c2b389c508aa 0x1afc58580650bba) (w 0xac15583870ff2 0x743e5802302ce 0x48c012817f1566 0x168c41641878662)) (q (w 0x163a0cbc12100de 0x20dc05c806f01d2 0x2b7437e81970e8e 0x404004800302f6) (w 0x61c155854f14ea 0x5fc5598331003a 0x8c01281670246 0x8c0cb88810056))))) (q (q (q (q (w 0x61c56e86fd02ce 0x404004800302f6 0xac155854f14ea 0x940bf8ab3003a) (w 0x1ed20cbc3310246 0x22a445187cd0cea 0x1bc41685b910f2 0x65c0fe83010242)) (q (w 0x2b7437e87d10046 0x24001817b030e 0xaac2a78a750202 0x5fc559801d0056) (w 0x961988123004a 0x94155821f0415 0x72080c02b13da 0x76408041238b02))) (q (q (w 0x484279802282f7 0x79c2ed88a5030f 0x59c01186bf00ca 0x1443a3823503fa) (w 0x9411682330ae6 0x2f320cbc02b02f6 0x1bc0f385db114a 0x1d1c09081970246)) (q (w 0x8b4119857300a2 0xac0b3817b03fa 0x2d9a028c023004a 0x27d45328363150a) (w 0x1bc12887b301ae 0x1fac25285230242 0x10b414c86cb1582 0x8d43e18b090ace)))) (q (q (q (w 0x6243a7872b03fa 0x29d41c38101117e 0x2b401181d90a9e 0x14449482ab0506) (w 0xac0128123003a 0xa642de8186803b 0x24a4012801d0e9e 0xac2a780510556)) (q (w 0xd5c1f289088247 0x69c0d4850302d6 0x22240f381e5034a 0x129429181210246) (w 0x159c14c824d0f92 0x1f340fe87b51612 0x40445f874f15c2 0x1f440bb86bf00ca))) (q (q (w 0x2b400e87c50f0a 0x76402889290506 0xac155854f0046 0x6cc5d4401d804a) (w 0xc843d28813026e 0x8c4a484cf097a 0x59c11389f10f92 0x943d48bff02fa)) (q (w 0x74559802b0556 0xd9c1e58a5e80a3 0x6bc261852d0a06 0x2d2c2b984e90a22) (w 0x12943a78023070e 0x2acc012822713e2 0x2b601582ab003a 0xa0433380b91071)))))))) (q (q (q (q (q (q (q (w 0x1ed4056837100a2 0x2acc11383010242 0xac1558025003a 0xc0441487a880a3) (w 0xaac00e8ab3044e 0x1952056c0250056 0x1be2080c87f054a 0x4045a087b3054a)) (q (w 0x48408e85b70c9a 0x7455982270602 0x2c0402d8051004a 0xac15582810172) (w 0x22d431a85788203 0x22f43fa41238b02 0x40433981230dde 0x1cc047852d0a0a))) (q (q (w 0x269c05c842d027a 0xb841b882670502 0x1ea416289f10046 0x2acc11383010242) (w 0x14401582ab003a 0x23e02d80ad004a 0x274416d80830ae5 0x8c1c38b01011e)) (q (w 0x9400e8ab30f52 0x8e056802b0556 0x269c216867309a9 0x2d442c082db04ce) (w 0x7dc460817d04c2 0x29d4056802303f2 0xc0409087a90a9e 0x9400e8ab3044e)))) (q (q (q (w 0x76028802b0556 0x10e45f884670dbd 0x8e207881f0936 0x965e9839b0dc1) (w 0xae22d86410235 0x1d5a028c3d908b5 0x1d9a041c6df017e 0x432047c6ef017e)) (q (w 0x10e07e80f90086 0x1b82056c105020d 0x3e63da875912fa 0x1dba080c1af0041) (w 0x188c45281059022 0x169c3be410d88e6 0x4de234833e8247 0x46a09ec28f066d))) (q (q (w 0x2fc36b416b90a6 0x5ee23387a082ef 0x1e42021c043020d 0x135c0c9410782f6) (w 0x61e190841282f7 0x54c34f829b05dd 0x62645686130c2a 0x1dc42578439109d)) (q (w 0x22820cbc6d710fa 0x127c252853b0476 0xb3412087f48337 0xe0a0cfc2c10586) (w 0x43a0d6c407100a 0x1daa0f3c2cf003a 0x2320f8c779075e 0x6cc4ad408d8446))))) (q (q (q (q (w 0x207c1d68b868417 0x251410b42238932 0x85e1d683af170e 0xaf401d81b90991) (w 0x6b44fc4251857e 0x25f4375426189c2 0xa6607b87568503 0xa2c51d81e30b2d)) (q (w 0x32411f41e38512 0x6540c784ba847f 0x21941bf8942832b 0xc644798904854b) (w 0xb3e43e857a8557 0xb020aac36102a9 0x9b434d42c191ee 0xd94524426d8bea))) (q (q (w 0x41216bc34b0656 0x9c4f74105819e 0x7425740298052 0xbc61ef88fa85c3) (w 0x21f405c88c90b89 0xa41d342f7803a 0x1dec1ef845f06ae 0x3dc43e84730c8a)) (q (w 0x16a2014c01d0ede 0x743898029003e 0x27a014c01d0eda 0x19c399431380c2) (w 0xc4e1038312867f 0xd2e3d7892b0dd5 0x1edc3ec8b210f4d 0x2c721b1c4ad094e)))) (q (q (q (w 0x1a1b3c4730cf6 0x1fc0be8aa915ce 0x22dc2f1851a800f 0x20c400343718ce6) (w 0x1e03f817d03f2 0x1c153817104fd 0x24c081417182fa 0x1d041a84093812a)) (q (w 0x24c1d084ff101e 0x7e45cd801d0472 0x2604271815b00fe 0x5f4153827f04ba) (w 0x29345ce83028127 0x138c554801d0126 0x2ee413f825d04be 0x1c153807f02fa))) (q (q (w 0x2fc41be87488127 0x24c45b83710a36 0x7e40fe802902e2 0xa0c05c800505c2) (w 0x1c153827f0476 0x1e03f800302fa 0x1f42049c3130af5 0x24aa04ac7cb0d62)) (q (w 0x1ca451f8a3b1722 0x5c637487870faa 0x242c45286090412 0x7443e89910af6) (w 0x1ba211ccab30022 0x24c212ec9651256 0xb242cb825f9722 0x1f2c51f829b0d92)))))) (q (q (q (q (q (w 0x1e143e287210dc2 0xc0e008801d10fa 0x185432c833f013d 0x12cc37186cf0db2) (w 0x10bc21a86fb0872 0x1e5a189c3ff0af6 0x7443e867b0752 0x1b6451a860c867f)) (q (w 0xc4c25986e30d9e 0xc4e1ff86fb0872 0xb941898b01067d 0xa4008801d10fa) (w 0x2acc0f38003000a 0x5c43114313800e 0xc4c2bd86090d92 0xa400882390606))) (q (q (w 0x22940f38003000a 0x18240038ab31322 0x5c600e887d0af6 0xa40b882870471) (w 0x1c0f38003000a 0x8e6270832e82e3 0x1bbc3c6825f1475 0xcdc16387e10e6a)) (q (w 0x44143891d1216 0x79c00180050052 0x1c5598991114a 0x7443e857b0c12) (w 0x1f2c4fb86e884bf 0xc1a982f28607 0x259418143138e82 0x2482181c1e70df6)))) (q (q (q (w 0x9f2181c3030412 0xd2c08c85490172 0x19b430b86b90a9e 0x1474164836f0ff6) (w 0x182433888e513fa 0x242c12f8253114a 0x26442bd83ff0c0e 0x1d0424f82090d92)) (q (w 0x12bc0038ab30606 0xc00280290306 0x8e419784cf0626 0x223a0c1c01d10fa) (w 0x1ba412e83df0182 0x60c37d87ed0f7a 0x79c00180050052 0x20420c1c2390626))) (q (q (w 0x24c211cc337100e 0x23a212ec6ef0d72 0x15c4f7425f803e 0x1c0028183055a) (w 0x5e4141405784be 0x1c0c1825f00ae 0x5e60ee87ba80af 0x20641968a0913e9)) (q (w 0x8ba02bc33300ae 0x2bec170881f050e 0x27d43ba87c7118a 0x7443e8819085a) (w 0x60e02b83c10752 0x2fc435682cd1271 0x188a117c1e70872 0x8bc3e88a6d059a))))) (q (q (q (q (w 0x8be1e4801d10fa 0x19ec5368ac70fa1 0x1c55982e1045e 0x15c1d481830052) (w 0x7443e80050006 0x1e06b82f2800b 0xb3a002c00502e2 0xb840024057803a)) (q (w 0x1dec4e386f4800b 0x13b428b858282e3 0x131c3544183958e 0x154423f422f8412) (w 0x1bf213ec91d09aa 0x2c9c54442cf8b02 0x282c2b542e1862e 0x2fc40842f389d6))) (q (q (w 0xc4e43a84588607 0x7be02d81ef1005 0x151a18bc5811295 0x2e42196c69f0d0e) (w 0xcbe08e811900be 0x2e4a199c13d0ec5 0x1cac3e6433f947e 0xd4616289868697)) (q (w 0xb14143826d04e5 0x15ec2f782ff0602 0x1d8c435828084db 0xa063df834b003a) (w 0xa4c4cc85b504e5 0xeac0bd43538186 0x95c0df83fb0682 0x242c2ff86f70cf6)))) (q (q (q (w 0x1e24396891d1466 0x1dec14f813910fa 0x5ee3ce86eb0892 0x4e4140887d12f9) (w 0x1bac3df82810ef6 0x4e434a87f484af 0xd063df82810ef6 0x180425982c90311)) (q (w 0x24cc36483ff052a 0x1f643c4872d0412 0x1dec09c887d0e96 0x112422384410502) (w 0x15a42c688be8313 0x1dea1b7cbb3130a 0x15a1b8c281066e 0xdbc14383710c12))) (q (q (w 0x1fb41e482f30fea 0x11243d787f30312 0x4e41a0842d15b6 0x1d8c140877b0dd6) (w 0xb243bd405784ae 0xeb430a41898502 0x200426a867b08c6 0x95e239886d104a)) (q (w 0x1d2c0ff81890c45 0x626140887d0ef6 0xa544e582d50fe9 0xffc300872d0b3a) (w 0x6243c487d904ae 0x15c3ce87bf10fa 0xa043bd86eb0272 0x80c14d890a80af))))))) (q (q (q (q (q (q (w 0x21f43a5805705ab 0xa043bd86eb0272 0x20041ba808a80af 0x16bc276867b01ca) (w 0x118c3df408b88e6 0xeec400861309aa 0x16740a9808b076e 0x1cb404282950312)) (q (w 0x4e443e87d90f12 0xa043bd86c7040e 0x22e02b86eb0e96 0xa6c09c80850d8d) (w 0x1d2c37580570116 0x1f34140887d0ef6 0x2161ab895080af 0xa1c14789f10ec5))) (q (q (w 0x15c563891d03fa 0x22e3fa82cd0696 0xb4c02b889f03ed 0x1fd41a5870301d2) (w 0x744bc876281cb 0x15ec56385c10ef6 0x1fd4072812103fa 0x4844ca87030696)) (q (w 0x46a072c7030696 0x31c1c7418980b6 0x89c541428187c2 0xb4e02b877b153a) (w 0x20021a0c2591141 0x21ac19b434b905e 0x1fd423387be86df 0xdc6395886b09da)))) (q (q (q (w 0xffc30089fd0fe9 0x1b1a1bac86b0e56 0xebc1de879d13aa 0x13521bec3a900ae) (w 0xedc0a98b831362 0x934363820d0776 0x7cc0fc81d300f6 0x1e243968167031a)) (q (w 0xffc34b886b0fb2 0x2342a787f50e56 0x7f402b852d0a0a 0xdfe1b883a906ea) (w 0x1b1c1f783b70799 0x62403d82ab0036 0xe7c1d2837b122e 0xdfc25e831b0676))) (q (q (w 0x1f6c3ec87890e5a 0x2294299866310d6 0x1f9c296872b08e6 0x15c29784cf1286) (w 0xdd40fe83710752 0x10a421688b08313 0x1cac43585c50172 0xc6c190838d0f5e)) (q (w 0x7f44a187e70fea 0x6243ce83a906ea 0x177c10b42ab86e2 0x23842c8859b037e) (w 0x46c2e2803d0032 0x1dc12686210136 0x1240fc839703a6 0x59c0c686c503e6))))) (q (q (q (q (w 0xec415584bd0972 0x133c0c4879d046e 0x250c296852f0fce 0x1f643c4872d011a) (w 0x14cc331886b03b2 0x183c31483ff0d2e 0xea43958473114a 0x1fd41ba81fd06e2)) (q (w 0x1ec0bd404980ae 0x1fcc28a82e300ae 0x10fc26a40778092 0xedc0a98b830c26) (w 0x28dc17a820d0776 0x13a04dc3ff0c02 0xccc0bdc17d02fe 0x15c0fe807703f2))) (q (q (w 0x26c36383ff0c02 0xdd43fa80490fe6 0x1f64435872b06e2 0xcb2024c72d0f12) (w 0xdbc3b182890116 0x59c25e87e702fe 0x1b1c18d807b03f2 0x145c28c837d0f3a)) (q (w 0x1243f683af077a 0x1cb41ba81fd0fea 0x198c43580570fb2 0x1cac1ff86010a66) (w 0x2744072404986e2 0x72c0e983d1112a 0x2344a1852d0b66 0x7402b87db0a5e)))) (q (q (q (w 0x1ec57983a280ef 0x1dc3f683af0f3a 0xb4c1d480570d8e 0x1de024877b06e2) (w 0x22543d482db01c9 0x16cc0e581d307a2 0x14bc04689430a5a 0x1f6c03b83bd0fda)) (q (w 0xdc416983a900ae 0x1de024877b003a 0x21ac09d8bb71465 0x1dc3f980490ef6) (w 0x1d140ea8a9e8117 0x8dc3fa808b112a 0x1e741d787ed0a5a 0xea402482d30ef6))) (q (q (w 0x16c430408b86e2 0x14bc0458ae5011b 0x15c3ce83af0fda 0xea43958473114a) (w 0x1dec00e876305a6 0x1baa045c3710092 0x1f9c19587af06a6 0x128c29787ed1176)) (q (w 0x7e41d281670636 0x22342cf805700f6 0xea439585330cc6 0x1dec00e876305a6) (w 0xdc403b87f30092 0x287c1d240778116 0x14bc046809b83f2 0x1dc36383bd0fda)))))) (q (q (q (q (q (w 0xb4c00e87630116 0xdc41d480490ef6 0x1cac02b8473114a 0x15e04d852e8093) (w 0x1372024c0490f99 0x11c0554077859a 0x98c09f8102808f 0x745a1817f09c6)) (q (w 0x7ba020c04100e6 0xecc548808b899e 0x104553821d0ef2 0x168431486750dea) (w 0x16f443c88a91146 0x1dbc07b811f0b72 0x1dac35b80490efe 0x21f4389807d00e6))) (q (q (w 0x16c5a181990172 0x11c0bf81f303fa 0x10600e88a11166 0x110c0e681cf1759) (w 0xa9c454800d02e2 0x130408f877d0b72 0x1243bf876f01ee 0xa1c00e87751172)) (q (w 0x230c07b81ea811b 0x23436b409b8ede 0x10406a80a70eda 0x7cc0cc805b008e) (w 0x2d0c00e817f1166 0x1dba020c8a10172 0x2e4024877f032e 0x6cc0bf85bf0eda)))) (q (q (q (w 0x10600e88a10082 0x2d343be843d0ded 0x133436b876d099e 0x7c54b8aa90996) (w 0x2d0c1438041004e 0x5fc00e887d1142 0x11e43e86f68083 0x8a435b806305ed)) (q (w 0x70c2cb40a7803a 0x16945c8851d057a 0xffc2bd86530ce2 0x11c15080a70ef2) (w 0x7f426581a5099e 0x2afc01387190ed6 0x1c4c014824d0022 0x1c4443e824b13de))) (q (q (w 0x8ec0bf87730ed2 0x662014c01d0082 0x2b8415a81a309fa 0x1040bf801d048e) (w 0x27bc4248028808f 0xa62a7817f008e 0x19c4314808b0a41 0x7f41d983ff0c1e)) (q (w 0x16c060809a808f 0x2b841568aa71552 0x1db4020817f048e 0x22e00e80290efa) (w 0x147415e856d0a6d 0x19c42d288e50e7e 0xffc2bd8607146a 0x694267849f0ca6))))) (q (q (q (q (w 0x9c38c84cb099a 0x82c0fe87130022 0xa9c42289f10ef2 0x27bc0ad815f049a) (w 0xa43be808b0496 0x12dc3b4871110fa 0x124020823b02fe 0x3040464029803a)) (q (w 0x6bc55481f300b6 0x92c55380b10152 0x1df440785f115c2 0x5fc014842d087a) (w 0x1b5c00e876d0082 0x147a014c01d0e72 0x2b8412582491596 0x140a045c15f043a))) (q (q (w 0x55c105804b0a46 0x60404586f1048e 0x5fc00e877510d2 0x22e45988310082) (w 0x1dfc08e853f16ad 0x211435b81290efa 0x299410580730dae 0x9644f78b010172)) (q (w 0x5fc3ba86f1048e 0x7402480410476 0x11c3b5407380b6 0x1adc12480b5129e) (w 0x86c570824b0ef2 0x127c039815f043a 0x5fc43e88b30116 0x11e418801d0082)))) (q (q (q (w 0x71c12388cf13dd 0x1dd441880470366 0x11e020817f003a 0x6bc37884fd0345) (w 0x11c4f881f304b2 0x5fc3ba80410052 0xb7a014c01d0e72 0x8ec5a140419732)) (q (w 0x8540978ac6808f 0xb344e0833680e7 0x18c23c87de8117 0x26e00e8a42811b) (w 0x29e23184650e35 0xaf2054c1330dc1 0x2ae120861903b6 0x1b82058c5810ddd))) (q (q (w 0x109440d40b597a6 0xf64315842d0172 0x16ac239861b112e 0x396058806f075e) (w 0x17d413782530b2d 0x6e40d48847022e 0x2d8c36184d9040a 0x2e4065894f0dce)) (q (w 0x1b8c36c86cf112e 0x1bb2081c57b0bde 0x22ec25e842d123e 0xe9c1d4831b092e) (w 0x9cc14380b10746 0x44c48886e702de 0x11741ab810300b6 0x198c1ec864d0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x16ac1ff84730bde 0x7436a857b0a66 0x1b8405486d70162 0x39436d86df01ee) (w 0x39636f80f70dc2 0x17d434d818b07d5 0x225416280cb169e 0x17a411a874504da)) (q (w 0x1b8c36c80e50dd2 0x7436a86e10162 0x1b7c07b80a90dae 0x662072c121016a) (w 0xb145a7869b034a 0x216c1808513112a 0x2c405a86df01ee 0x1b5c11281210dc2))) (q (q (w 0x392054c6d30152 0x1b7c37080a917f6 0x1ad403187528153 0x2c605886e080c7) (w 0x2d65ae85810e6d 0x3963e485810fd5 0x40e36585810d7d 0x743ac85810ecd)) (q (w 0x30c058412990fa 0xb3c383412f8252 0x3a449e86a68277 0x4a443e82db0276) (w 0xa1c58840e9858a 0x1d344fd831882af 0x2ecc48c84ca82b7 0x4a40b3816f01ca)))) (q (q (q (w 0x1f0c2c087b482e3 0xbf4090898882fb 0x60643e82af04ce 0x72453b839912f5) (w 0xc642af840305f6 0x241c432852d0a56 0x56c05a822d0a22 0x12d443e89f50e86)) (q (w 0x1f0c21183948313 0x160448187b48317 0xb1416e813b0316 0x2d4116804905f6) (w 0x4a42af84eb02b6 0x62408784b50a7a 0x26fa0adc87d003a 0x2d20c5c87d045a))) (q (q (w 0x65e43e82b1055e 0x56e0ad818b0ad6 0x40c05a81710301 0x7f411a82330186) (w 0x15740c588710162 0x43c0ad85610812 0x21f4094801d0312 0x5c6359815b896a)) (q (w 0x17ac292866515dd 0x12d4120827511de 0x43c0ad850f062a 0x21f4094816f003a) (w 0x2ecc072856b099e 0x65c00e810f025e 0x4be024817110fa 0x19fc44c86291015))))) (q (q (q (q (w 0x29dc24f85370d02 0x5c641d83a9128e 0x13f42eb818501c9 0x1941208171034a) (w 0x14a42b583c10a4a 0x14f409481d9003a 0x56c2878315096a 0x8d408181fd0092)) (q (w 0x2d40cb826705f6 0x1e0425e418190fa 0x5bc283831b0482 0x133c2ae84e101ca) (w 0x56c18a81290302 0x14e20c0c12f0092 0xc6c1ec84bd0cc2 0x9040248507084e))) (q (q (w 0x157427080e502de 0xc5429e8129099e 0x2620c4c04902b6 0x6d40c280030012) (w 0x194120817109fa 0x14a42b583c10a4a 0x4bc0c080b90312 0xbec0fe82350206)) (q (w 0x65c05a82670092 0x21f409481d9003a 0x143c18a84b50a7a 0x57c2a6400982b6) (w 0x13ac4a04065862a 0x56c28780650012 0x65c2b3400990fa 0x17bc48040658012)))) (q (q (q (w 0x3940b78a1d0c76 0x4a400481971612 0x4be024817d085a 0x5f40adc06f1105) (w 0x90413a85ed114a 0x14920afc12902de 0x12f418d815f02aa 0x90413a85eb0cca)) (q (w 0x4a458480e502de 0x65c03284b1099e 0x27d422780490012 0x21f400e812f021e) (w 0x2c2032c0650962 0x15a40328129017e 0x2c2032c009032e 0x27d4076810f0bce))) (q (q (w 0x124120856902fa 0x5bc0b08009003a 0x4ec162812901ca 0x72453b837905ba) (w 0x1444296886505f6 0x2643e8065045a 0x24dc0be896f0205 0x30c577852501db)) (q (w 0x17b445285eb0cca 0x5bc05880490c32 0x21940c584cf01ca 0x1940948511045a) (w 0x40e004828710fa 0x144443e822d01d9 0x3b40ad852481db 0x43c0be84290172)))))) (q (q (q (q (q (w 0x229425e831b0206 0x18642f585ed0cca 0xa1c2b180b10092 0x133c072816f0012) (w 0x8b4288818b10ca 0x21f400e812900ca 0x82004c8ab0662 0xac443840659732)) (q (w 0x22ac00e85b30042 0x21f40048ab3044e 0x396143821e8043 0x4742dd859f04e6) (w 0x48401080b1017e 0x16c0f981671156 0x24559822703ee 0x65a010c12910fa))) (q (q (w 0xc0417f831100ca 0x89c455801d0042 0xcc40048ab310fa 0x2455981af0043) (w 0x1d0c13380b480cb 0x22ac0cb82fb0ad2 0x245598331044e 0x1ea2032c06510fa)) (q (w 0x21f40e481cb1386 0x8445580091566 0x89c198406580ca 0x2c407480b481db) (w 0xbec01081a50e9e 0x22ac43e8065032e 0x2455980ed0662 0x8648b800990fa)))) (q (q (q (w 0x17bc032c0090af5 0x26aa05ac2750163 0xffc2fa85ab0d2e 0x1bc33440e98012) (w 0x7743c840ed8012 0x92081c0ed0f42 0x4a6090896906aa 0x1ef2097c00908e5)) (q (w 0x4ee3e186bd00e6 0x50c0a281410b61 0xf7c29f869082ab 0xb3415f415f8012) (w 0xd6c22f417181ee 0x3c4140417d81ea 0x90414482508303 0x78434e41858322))) (q (q (w 0x626004896b0482 0x207a0c5c00905dd 0x2424c41978012 0x68e00485588333) (w 0x155a0dac0090ab5 0x242bc41c38012 0x72e00485748393 0x15da0e6c0090935)) (q (w 0x2417541cf8012 0x756004852083a7 0x17620f0c0090b89 0x2426a41eb8012) (w 0x82e004869283df 0x255a10ac0090bf1 0x2435542178012 0x87e00483fe8437))))) (q (q (q (q (w 0x181a116c0090a65 0x2430742338012 0x8de0048652846b 0xe22123c0090cb1) (w 0x2451f42498012 0x946004830a8497 0x1a42129c0090cf5 0x2427642598012)) (q (w 0x99e004848484c7 0x188a136c0090be9 0x2436042818012 0xaae00486c28543) (w 0xda215ac0090cdd 0x2434d42cf8012 0xb76004863685a7 0xba16fc0090d99))) (q (q (w 0x24382402f8012 0x226004808885d7 0x1362142c0090509 0x242d542ef8012) (w 0x75e00481d685eb 0x27a17bc0091049 0x2446a409f8012 0xbf6004890a85f7)) (q (w 0x1c9a17fc00912d5 0x243c5430b8012 0x4de00481368623 0x1a3a196c009112d) (w 0x244cb43318012 0x8e00480228667 0xc8a1a9c0090701 0x240b543238012)))) (q (q (q (w 0xd56004891c82d7 0x4321adc009110d 0x24111410d8012 0x3e600480f88447) (w 0x24a16ac00905a9 0x2449940938012 0x60e004818286d3 0x8ba160c0090581)) (q (w 0x2413e422f8012 0x95e004825684fb 0xd9a19fc009067d 0x2404543678012) (w 0x2600485708117 0x1dc21b7c1b905d9 0xa341aa4095812a 0x7f41eb865686e3))) (q (q (w 0x8521bac5e30332 0x33c13a43798482 0x87c338437b8482 0xdfe31c812e86fb) (w 0xff21c0c05b11ad 0xdfc50e43838772 0xe1601c88dc86ff 0x29c2c880f50236)) (q (w 0x33435481ef0676 0x1914452837f018e 0x4b43ac4389825e 0x104419b438d8daa) (w 0x2e413b8a42871f 0x12ec3328234872b 0x70c30281d28733 0x62419641c3851e))))))) (q (q (q (q (q (q (w 0x5943c785368313 0x6b618781ac8737 0x1d5a187c3a904a5 0x1d64216838d0d2a) (w 0xf6c1fd82588743 0xe861d0876684b3 0x171a1d9c3df0c39 0xf7c06f43cb8592)) (q (w 0xf361b487ca81bf 0x74a1e7c3770f9d 0x24bc09741d3851e 0x5942bf850a87a7) (w 0x22dc489877e87af 0xbec2b7832287b7 0xf8612083df05be 0xb7a09cc1390dc9))) (q (q (w 0xaa456343eb81ee 0x5840ae8737154e 0xaa657d81fd02c6 0xfbe14784370b0d) (w 0xbc1fdc0d7049d 0x60c23387b887fb 0xaa43eb87c7154e 0x58c0b0815d0e6e)) (q (w 0x57455387c70272 0x29d209cc16302c2 0x743ae828707c6 0x112c52d415d8272) (w 0x1942f7875d02ba 0x4e609c801d0092 0x17bc16f835114b5 0xa1c1f6415d80ca)))) (q (q (q (w 0x58e18981cc82c3 0x1c4c368812b03c1 0x2e41d3805b00ea 0x107440c801d015e) (w 0x2e442b81e08553 0xaa602d82a9003a 0x7cc14381fd03d5 0x1840f043139752)) (q (w 0xaa615483a686a3 0x6841f1c0f711bd 0xd441ab83ed8d7a 0xaa400e885707b2) (w 0xf8c40843518172 0x1f8a1ffc6bd07c7 0x4fc0844407803a 0x101c1ec845f16a6))) (q (q (w 0x17c19f4109803a 0x62c08e81190536 0xb2403286090b82 0x1c743db86df0ede) (w 0x215c16281090f06 0x215c086405f803a 0xffc022805f003a 0x29ac02681f703fa)) (q (w 0x2acc057841d1032 0xd5c00e885706a2 0x11605c83d90552 0x52c38983130101) (w 0x11402d804b1452 0x7405780b910ae 0x116154841d1032 0xf24559836912c1))))) (q (q (q (q (w 0x1c4c14383a514d6 0x2bc20e8819003a 0x1c4c368812b0042 0x206400e80af0172) (w 0x1dc2010c045083a 0x100c2738089079a 0xf1c4458ab3095e 0xe940fd83c30792)) (q (w 0xa1c20e8819003a 0x84022807504f2 0xaa4010804d0272 0x2ea41b282a88043) (w 0x2bc20e88190042 0x223441a84148043 0x36c00281e7045a 0x8405783d90172))) (q (q (w 0x1161f187b48043 0x2bc01084211649 0xea41ab81628043 0x7c013825f074e) (w 0x12e01080dc804f 0x9a026c1310d79 0x89c579402788ce 0x1145a9826680bf)) (q (w 0x17c09f8a570ce6 0x11f41ec80b901fa 0xd5c06c801f0006 0x58452d4003815e) (w 0x65c48487571562 0x16dc030859f0c9a 0x68402283ed0b76 0x10742f083a90172)))) (q (q (q (w 0x108400f83a706ae 0x2bc01080d908fa 0xc55983d90096 0x17841d383a9119a) (w 0x2bc01080d9003e 0x141c2008405062a 0x12c20e84210092 0x1edc40486de8007)) (q (w 0x9c23787830e3a 0x91c13182530d72 0x2e402280110172 0xd5c00180790752) (w 0x364210801f074e 0xf6402580af0042 0xfac16280428007 0x10142688bd30242))) (q (q (w 0x841c680af0802 0x107421085070006 0x117a013c04b0092 0xb1407b88ff10ee) (w 0x9c3da80250086 0x36400f83a706ae 0xf640018121071a 0x10042028021015e)) (q (w 0x107421080490a0e 0xa1c13f40038096 0x8609c8318803f 0x27d2006c1390019) (w 0x4e451740278272 0x11609c88668087 0x2a92025c1390835 0x4e4476405f8272)))))) (q (q (q (q (q (w 0x1e609c89a880eb 0xf42005c1390015 0x4e40e340818272 0x2be09c82608113) (w 0x6b206cc13905c1 0xc13b40db8272 0x37601380039342 0x6144fe40fd940e)) (q (w 0x23ea084c2cd066e 0x4bc3228307060a 0x241cb410d8f06 0x1a407a811a8013) (w 0x43405d8b3881eb 0x784078873a8263 0x95c07a81310232 0x1c443b986d7095e))) (q (q (w 0x43403285c10ee2 0x1b8405f82468273 0x46c403818a827f 0x68c2a181928297) (w 0xbac3da4161836a 0x564080416383de 0x56649e81188203 0x5620c9c54b0829)) (q (w 0x4d4185415981ee 0x68605c8044826b 0x43412b82d50b39 0x3c400b89ba8347) (w 0x91c1e98435006a 0x4341ef837f03c2 0x51c25f8724835b 0x2c3457041b58282)))) (q (q (q (w 0x9c44498118838f 0x98616282bc84bf 0xb60f9802d05f1 0xefa0d1c24b0345) (w 0x45c31680f500ba 0x43423180a70c22 0x6086800083e7 0x166a133c10d0b31)) (q (w 0x4342864271821a 0x9e6086861084ef 0x185213fc10d0e35 0x43418642a9821a) (w 0xb86086859085ab 0x18ba182c10d0b29 0x4343424307821a 0xc3608689f28617))) (q (q (w 0x28d2128c10d04a1 0x4345b74313821a 0xc660868b86862b 0x1d5218ec10d0639) (w 0x43408b4351821a 0xd960868846822f 0x120a1cbc10d1721 0x43415a43a7821a)) (q (w 0xefe0868a3c856b 0x200204fc10d013d 0x4344bb43c3821a 0xf360868974878f) (w 0x18321e8c10d1159 0x43409b43eb821a 0xe0e0868382826f 0x24a111c10d0445))))) (q (q (q (q (w 0x43412b4093821a 0xcfe086833e84af 0x29a197c10d065d 0x4341a540a7821a) (w 0x43608683888697 0x1c3a1c4c07d0c95 0x49c09b43ed803a 0x4de15c81e4824f)) (q (w 0x5fc42242b985da 0x10e06b804287ff 0xee15e803b057d 0x132206bc95d0ef1) (w 0xbfc1ad82c9006e 0xa24145824104da 0x1006099877e84db 0x86c21a842f1275))) (q (q (w 0xc8412483df0302 0x4bc3228639114a 0x2619080088437 0x92614980bf04bd) (w 0x1b6a1a0c34114d1 0x1e7c3a982410492 0x9261208248880b 0x101e47f886303a5)) (q (w 0x3d44108117014d 0x1cd43f088a510da 0xf942e5441188ce 0x41c4a882f50072) (w 0x4bc32287150f42 0x1b4078827087cb 0x95c09881e1048e 0x229407a870d0eb6)))) (q (q (q (w 0xdac13140f1825e 0x4bc31583ab0726 0x46c036884c8263 0x7ce123811b03e6) (w 0x15f2069c30501a5 0xebc0f9425788ce 0x191445283ab075a 0x6342e141f3825e)) (q (w 0x155442c82c70592 0x27c032418d83a6 0x4b4054847c813f 0xb8425685968153) (w 0x9040d381a90a6e 0x6a41b243938286 0x169415f82d3034e 0x2a1c05a41a980ca))) (q (q (w 0x104e1bc8048816b 0xe3405f8acd050e 0x106605486e1003a 0x2fc16d81570825) (w 0x1064118822b16ba 0x2a4370801d071a 0x1c22012c47d004a 0x190c47540a9837a)) (q (w 0x94257415788b6 0x7ec0ce8088804b 0x10043e8419d83f2 0x7ee2168002837b) (w 0x8ae16f82e706f1 0x1dc2118c07b1565 0x14fc12b81cb059a 0x87c30081a284af)))))))) (q (q (q (q (q (q (w 0xeb41fc830a8347 0xb44074827d1472 0xb3423383170d2a 0x180411988a3059e) (w 0x82404f427d843e 0x10a4025842a813f 0x91c4f182f48097 0x105c19d819685a3)) (q (w 0x65e237831907d6 0x9fe13f85c90649 0x2aca16dc06d0625 0x4d423a421d843a) (w 0x1674324829b066e 0x180415482790496 0x204423885b706d6 0x56209ac0c107c6))) (q (q (w 0x16dc164860106de 0x1dc42578811026a 0x4d606087c50e42 0x23620acc2cd06e1) (w 0x64a086c6a1021a 0xcec00b803506da 0x91c0f081ef0c72 0xd9c3da812f0662)) (q (w 0x64e1bf871d0f6e 0x1edc3da8271032d 0x58c35c84570e3a 0x1054052803510da) (w 0x18e420b8017048e 0x29a052c1e1025e 0x120419d83b30b92 0x4bc0f782530c72)))) (q (q (q (w 0x58e1888792814f 0x40600e82190201 0x1a408d803d0011 0x19dc1d681870596) (w 0x3342e0888d0c52 0x8b411a81ef04a6 0x26190831100ca 0xf60b982670b9d)) (q (w 0x46a0c3c0f70f69 0x229416788dd1496 0x61210cc12f0c8a 0x3cc196418585ca) (w 0x5cc2e6830500d2 0x90452d82750522 0x2ca20b9c0650bde 0x19dc18641b18362))) (q (q (w 0x8d624383af0642 0x10dc20f87350219 0x31c0668270821b 0x29c0d682cf07d6) (w 0x1e642c587e4814f 0x198c0da800884f3 0x1cc35e4009845a 0x180408440738f86)) (q (w 0x4261198879043e 0x6d63e18a0d0ecd 0x7a2148c6b10211 0xd6a14dc1430282) (w 0x1d6414c80a7070a 0x2394059812f0c8a 0x61a165c3df0466 0xb2c067865b035a))))) (q (q (q (q (w 0x229447283630166 0x43c1ef812f0466 0x6760ce8a68835b 0x8ce25082710cbd) (w 0x6760bf83410339 0x1c3437981270ead 0xe2c22e42cb8eb6 0xb2c3ac42e584c6)) (q (w 0x2e402d819c8597 0x4bc45282470236 0x1f0a185c0f705cf 0x1824014830b11b6) (w 0x1d9a190c1d900ca 0xb941e784670822 0x4bc452811b048e 0x1d6409e87d085cb))) (q (q (w 0x3dc17287710f9e 0x19430489631152 0x10b404643258642 0x5845da83b1011b) (w 0x74c0df8379031a 0xf3414788210482 0x1ed43b787c10eae 0xc84192871d0f6e)) (q (w 0x18ac4528515096e 0x17bc304812f10da 0x76410f868b00ca 0x57c47e83d682c3) (w 0x117c1ac81bd04ae 0x122c09183df01ee 0x12dc0b080250686 0x228c45488790a2a)))) (q (q (q (w 0x1bc1ad416192c6 0xc860b08ab3031b 0x197c0b2815f0379 0x56c0be80cd04e2) (w 0xd0c09183df0302 0x22a425b8321004a 0x4bc31c88a512c6 0x584559806f0536)) (q (w 0x5d20adc0651132 0x137c2a082c70386 0x19ac1548a3b0b9a 0x6413882e1060a) (w 0x6c4c140198406 0x197430f826706be 0x7fc00c81e90576 0xae407980ef0406))) (q (q (w 0x208409880ed069e 0x1ed4245876f0f82 0x1bc14d815b0f6e 0x182444c81611566) (w 0x2394452862b10da 0x12dc4b1812f00ca 0x6602483870a2a 0x11a00dc0b90509)) (q (w 0x21e411c8171050e 0x101a023c8110b72 0x6c0234131859a 0x1b5a00dc0f7059a) (w 0x1792023c7510492 0x1f0436f8ab1053e 0x58602d81a082b7 0x31c46e80b31745)))))) (q (q (q (q (q (w 0x1140f383df05f6 0x2e402d806700d6 0xbac1ad864511ca 0x5d607b812f12c6) (w 0xd1c17381031565 0x2aca0bec0190ed6 0x64185817582ea 0x7ec0f3417d82fa)) (q (w 0x1d4c09e87a08303 0xd6a0d0c76b0f3e 0x5860d682eb02c2 0x5f403286090342) (w 0xe7a00cc019096e 0xd5c1d4888d174a 0x2144484816b0b76 0x23d20b5c3df01ee))) (q (q (w 0x64024417d8292 0xb340ad87b48033 0x643b780490f86 0xb9c5594019895e) (w 0x2ac42c5415b81da 0x70e3c887bd0f6a 0x2aca0f4c0f70205 0x640e181e90616)) (q (w 0x7ee08b859683d3 0x3dc097864505c9 0x7a407b84050473 0x1a410983c68493) (w 0xb24065835b0aaa 0x1f2c120840704be 0x229c39087c50f9e 0x3dc12487930eb2)))) (q (q (q (w 0x640e181e90032 0x7a616687c28387 0x19430487bd09ba 0x11405381e68493) (w 0x2acc05c805b00ce 0x12dc1ad82eb05ce 0x672053c0f7070e 0x180402d85b70722)) (q (w 0x52e07b818b0296 0x3dc1c382e702e9 0x6412441758386 0x12dc0b0417582ea) (w 0x5860ba81c3070e 0xfbc14781810b0d 0x1f043de87b50eae 0x5d40e1801902c2))) (q (q (w 0x58400c80d682c3 0x57c12c847481af 0x9c4323865f02ca 0xe4170417585c2) (w 0xf4c08f8647002e 0x14ec05c84750486 0x127c0cd815f04b2 0x2cc03285c10362)) (q (w 0x4bc322845f06d6 0x57e07b82fb07be 0xcf400b843104fd 0x24d41e9837f023e) (w 0x117c1b580650b82 0xbec1ef812f0c8a 0x79401f8174802f 0x5c08980cd018e))))) (q (q (q (w 0x48c0af8ab30412 0x117c1b180b306d6 0xbec44c864511ca 0x64032812f12c6) (w 0x3dc1ef81250266 0x584012834301ae 0x58409586df096e 0x33c07b822a802f)) (q (w 0xde200cc0250686 0x33c00c87c1051e 0x941a18017071a 0xc0c36b401782c2) (w 0x1940ad85c10ea2 0x66229876f0ed6 0x1c443b880a7008d 0x64229876f0ee6))) (q (q (w 0x12400b877d095e 0x6603f8388802f 0x732023c1fd03e9 0x88a03fc3ab08de) (w 0x1fc14a859d0786 0x2b1c2aa8766819b 0x6ac13385d281af 0x1704315808c8227)) (q (w 0x236032812f04a6 0x91c051854113d5 0x16741cb82e10552 0x19c16488e50b2e) (w 0xa741da83b900d6 0x27c3648963052e 0x51c369045e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(1,127008090284239),(2,136903090692231),(3,118211393020039),(4,4665238966182449475760085959041056),(5,810744151738220686),(6,98967590600851),(7,657604719695413264),(11,16644890816),(12,8855369496720516964464),(13,69822218379274472909185056),(14,1581239),(15,100617260679225),(16,14228750536),(17,1585320400987488288),(18,1761313),(19,136903762043084),(20,127005874454574),(21,3394610782210772647950),(22,777484682131209767372270600242),(23,9150666050926625734753),(24,157240632016918),(25,37783101264017013849858062),(29,172627352502283),(30,252553672137058329290067755014),(32,9187564043224032452788),(33,968387731620216967),(34,1040449725315334286),(35,788221203784802347),(36,114),(37,968387732626915470),(38,79171347496993),(39,1035928528602734689),(40,1558361475721682970),(41,282280555275775397087943393303),(42,118207567044691),(43,72845455409661261185933454),(44,544755279586764162646475440272),(47,810744701695393960),(49,927841588460568591),(50,432),(57,79172421238849),(58,1085466477988216974),(59,96722588789159846658711584),(60,132505379938449),(63,12987070831176561827872),(64,9187347845152077373612),(65,12214550551),(66,12766061198457352970266),(68,98967926169768),(69,940931153109909574209830920224),(70,7932536844844729106449),(71,12214829079),(73,3689641574558494621713),(74,1080969470128021536),(75,96768768483467),(76,8486470661086043586694),(77,14362877975),(78,869298093920854161),(79,34155844045687832680071182),(81,31903926355160387681639943208165457952),(82,48384350355478),(83,4685749180932399464285156382359584),(84,33853944681719847442513954),(85,777520040665260330118545809455),(86,66498004439264813470924948),(87,1121528813870358728),(88,311),(89,203417369329699),(90,69519949675059811975553046),(91,8486452634044761030790),(102,3925101312742167678799194081404364583195639833),(105,212942008510136900825406062598),(107,819721656997380128),(108,9187564043223227007144),(109,132506722214105),(110,1121523315238363340),(111,103367400765086945107173401),(112,1080990368299081867),(114,1121528813869989945),(116,4612203982968177786906),(117,37783211944481459865616416),(118,43433863675930),(120,55009703870686927526297625),(122,1288079526508888075),(124,12214599712),(125,3383607),(126,1121528813870309583),(127,4612122917624390877206),(128,126456790638765),(129,927777260520603674),(130,10552402349123369885728),(131,113256207982670),(132,37783175064489815462756384),(134,7139707796735202150890486196871200),(135,14362787926),(137,13904270432720198832308230),(139,1751930493898776586),(140,157232310468630),(141,157232310468622),(142,157232310435854),(147,450413295158181917),(148,96218877788193),(151,428),(152,37783396492972694387818522),(154,475397992662956057429168160793),(155,11142108166489272180750),(156,105559223820352),(157,131951059746881),(158,11806479223652350353440),(159,52780249382938),(164,91819019944070),(165,571983612962863345390458372128),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,247723820377620494),(171,309521584070553929409513275418),(172,562985691240464409),(173,1040432124538388506),(174,7121163851617876000790),(177,7600522481912418852886),(178,23757373539),(181,512541936460539580647104315406),(184,1414199008578510898),(185,20106906165914918848272833110343827462),(187,105557411684375),(188,8486065279939270533152),(189,824254950284402785),(190,69823804979453880693768326),(193,4612194978517769265184),(194,777461104978174313282885001262),(195,786459),(196,517944196871700502),(197,1441187618644951072),(198,50033081049120),(201,7895724425889186054166),(202,1612345298024603689),(203,67797768039999964398932169738355474454),(204,1585320401323098144),(207,1414166020813570074),(208,96723216082077982483136544),(209,16617317566371968456493733050986004505),(212,30225359347378395227045894),(213,1342097980676988938),(214,64684246482195529471737888),(218,1288129557308301344),(222,12885917729),(226,864744460675186720),(227,101167352037523),(228,1711436585126035516),(229,1711436585663037500),(230,1585320401323032608),(231,1711436585662906428),(232,1121528813870252205),(233,11806461178467179749408),(234,1657386792259289136),(235,113259361599510),(238,562999985562837024),(240,2147663886),(241,7870322672226120318008302663680034),(243,1753174),(244,6040330301),(245,2398328957551801188366),(246,71335109796399563205386415),(247,53332488683552),(248,8855365002463449587776),(249,19109680920556404512522981911174578202),(253,247604632505755320172889169930),(261,436897547668373521),(266,30790016974870),(267,29319845736440270149648410),(268,19109620058471104049384393071046836230),(269,2332732150294759455681992286552070),(270,132503030833198),(271,413),(272,824254950418817166),(273,1010265462141132823407404638240),(278,420),(279,36574175444396339576037408),(280,113809185431598),(281,4206303523861793161222),(282,3925396716716939097658544245706517913192906784),(283,3355787290),(284,9150404769024540532768),(287,1396163716931960851),(290,66526493810745),(291,2147696662),(293,1441187618443493401),(295,100617059221639),(296,19109721485375914416294164928947044384),(297,53332220182560),(299,114855036976130557658103899),(301,7708172341677995295244048086302771),(302,157238484983840),(304,172636009545770),(305,53332488618016),(307,1823976541990764550),(310,2332724719933259904506728106164250),(312,1841990940500246534),(315,61147003124512628422653524311662002248),(316,72544035606949261717733408),(317,37783175050993310567235598),(318,37782510941178462524932122),(320,35738154827808),(328,37783175123055852743221280),(332,12214255643),(333,166029410197518),(336,436899747497435168),(337,132505043869835),(338,1121528813870227632),(340,1837523629186318408),(341,463901001410535438),(345,9187523502581048852648),(346,7707625169460437396075983185518664),(347,792375319291987964199147216928),(348,792372901440317208643156271118),(352,4612208486565724635162),(357,12215091254),(359,436899196801646618),(360,7969961764346053001242),(361,4026875930),(362,1769969634775760968),(363,8523368657784717828230),(365,1842015680585752591),(366,284755528881373903497283764246),(367,63225945579546),(372,1441220604597829680),(373,6107168790),(374,1441187618913386528),(375,463901001343385614),(376,1558308699096408138),(377,1121528812863619241),(378,50583642456090),(379,12986944727088460570656),(381,517964540790104090),(382,35737886392352),(383,63225609928730),(387,1012735900393213761052850970642),(388,3763581666092763922438),(390,56831271429370115420857680558029373474),(391,114905475383328),(392,463919145969901590),(393,224852409802758),(394,411077715827796721407849408258558233034758),(395,563003285842821152),(396,15053106169082507141192),(398,67797402364884203993368181265721294858),(401,63779392602162),(403,136903627759817),(404,8855202846491604951089),(406,1745010702),(407,14352854937533304455185),(408,48384350666774),(409,563003285842878496),(411,1441220604597829664),(415,53171148233302504850202539672243216390),(417,14362001441),(418,8560329705974331482318),(419,13825064987),(420,576949579437753854169768378502),(421,2028481147634191950828891317288966),(422,16711819465),(423,1288142746280001558),(424,1823983689890152463),(425,828762940776906778),(426,35738154893344),(429,6107168782),(430,30226244894692669982834698),(433,24832032869),(434,30225174861921610354475014),(436,508942495779250208),(441,33853944758281041510465570),(442,3549773284930045095105665733754906),(443,136347495702621),(445,1396179112242372646),(446,369),(448,113812741693455),(449,2292159902540046377447467346436130),(454,12214255649),(455,96723216019022086316498976),(457,61479127524809651412527141993708666886),(458,1040450275071410199),(459,213857293524998),(460,57181517660198),(461,8195009662498524279108251458830375),(462,101167352111273),(464,14564114486),(467,34712057819312087065533747433459632737751801389090),(479,1824007879146037254),(482,1121528814205788361),(483,16616668440122389751175401861950816262),(485,4125806661722910733110137307960512432700719138),(486,30226060368693591047159840),(488,297135835857889432578000748568),(490,117112015798416),(493,12886179901),(496,4612203982418153496602),(498,4178461133881088529195087310217222),(499,12470404365078758055954),(500,1697920285195821078),(501,15052993577442018517068),(502,869298643206905910),(509,118209782341767),(510,74962256289208513494114401),(511,9187564043223428407471),(517,12987016787981905428497),(527,12987070831177367224352),(553,12885426203),(557,1558296054712647706),(565,79173159346191),(568,414381199000338454),(571,37783396411922745173442592),(573,15435874337),(574,1179681),(575,563013731606028348),(576,12618090910408166268998),(579,12987016787981905813536),(581,12885639201),(583,1288077325875019790),(586,1121515068766748853),(599,1572897),(601,15200626076826045120544),(610,4612095881731364880398),(612,30225064158939170161885194),(621,1445705513466978336),(622,96722588789153246367678496),(631,1080992019110232232),(632,1080977166776877137),(644,792729753094307879),(659,37783174906858880702349334),(681,96218878451854),(690,309520072249192106574746091552),(705,68726725247041),(706,13872496542763753201720),(708,2398346971950310670350),(709,508960090113040416),(713,8486466158039661658246),(715,14315123789751604543522),(718,15089887040847405711394),(719,3449143),(722,3547451),(731,3383583),(736,3547423),(737,2271877479334687806636249575604240),(759,3547447),(761,3383611),(765,14020088512500852293692),(772,3547457),(773,3219787),(780,1396179110161997862),(786,100957481194278136622710854),(789,3514703),(796,3514711),(799,3383643),(802,3514715),(808,34759975017706602023297038),(813,1288077325875019802),(814,67133518578307852587661242631723483170),(817,3449191),(830,3449203),(833,414381198463467542),(838,68723839221802),(842,563003285842886688),(844,436884901674221593),(850,544999334170386520),(856,563012080190742560),(860,1015835),(866,3288653839),(868,508942496047685664),(900,33853944681719847509622818),(905,864771402066083904),(907,972895731307700371),(911,80273610948698),(913,80273610948704),(919,1950089428668399638),(926,113808983597131),(980,1085473625686343855),(982,96768164479022),(1023,1121528813870317779),(1032,157236269940758),(1033,968375087236817043),(1034,113813211979918),(1035,113813212225681),(1038,1121523862846480534),(1040,12987052816778052313120),(1041,15435874331),(1043,9150670557827942449320),(1050,16644751449),(1056,11142297321521979711530),(1057,16643727447),(1061,6040510487),(1064,157236269940750),(1067,12886081569),(1070,1121528813869990061),(1078,3514721),(1084,3416379),(1087,80273610948732),(1094,3449175),(1100,3547439),(1105,3416445),(1106,3514655),(1108,3416411),(1113,1040432130981970062),(1128,37783211921949166198521888),(1129,1035927975893524519),(1137,13872496542762679066649),(1138,3416435),(1139,66526896463929),(1144,96768433111086),(1146,1040455773166624934),(1148,864791189852258327),(1150,172630640795674),(1162,1288055334098911249),(1170,136904768684244),(1174,869298643206905946),(1179,1085497266461343889),(1185,1121528813870252208),(1194,6443163671),(1199,13577312604388730871887),(1201,3408064),(1202,16107044891),(1222,1288079526509010976),(1225,1121530463808970968),(1233,1121528814205984976),(1234,1288072926284955665),(1267,75264229494205337832972438),(1277,136905372664009),(1278,1441220604597764128),(1282,16443408573),(1297,16443449524),(1307,11806479223652350337056),(1309,117269494144196338226946082),(1317,23576857725373137717157894),(1322,1049465169229701254),(1325,1396179110161997846),(1333,788210208669253766),(1335,1612398074918617126),(1340,1044962121573064870),(1355,968374537145409671),(1369,1425454),(1379,68723839205408),(1384,118761685573767),(1394,128104850071694),(1396,8855364996965891448886),(1400,96768767614991),(1412,1121530463808970936),(1445,136904768422068),(1447,98967590600728),(1453,126450682748951),(1458,9663946777),(1468,1121523315305357481),(1478,932345739992227975),(1492,828762946549137542),(1497,1121528813870317752),(1498,117659958722583),(1503,13651108582384393183287),(1510,157238484533262),(1519,16643981339),(1529,1121502421430018193),(1533,53332555816984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf1a08fc3af045d 0x83c109806900da 0x17ea091c3cd03c2 0xec40464125859a) (w 0x4ae14e85c2811b 0x1e5438a80a30f35 0x12a4255895e8147 0xaa421f82228267)) (q (w 0x2ea20afc07f1042 0x4720b0c17f038e 0xb6c12341758196 0xaec13a418183c2) (w 0x1fbc037809e8337 0x27e3ee87310f3e 0xae414d83971475 0x1ac43d0419d8236))) (q (q (w 0x10e021804e8363 0x47e1a3811f12c9 0x28e08f80ed0145 0x3dc1cb87b70b2d) (w 0x31c1b58a4a823f 0x70e00982fb05e2 0x45c1cb80690235 0x32c1aa82c70b2e)) (q (w 0x48c0c2820f0426 0x79c1fe8765079a 0x1e7c04f82351566 0x1fbc3f487310fba) (w 0x18ac452821f0c9a 0x1942d2812f0c72 0x208421f8276813f 0x4cc1d7858b090e)))) (q (q (q (w 0x28e0518ab2830b 0x1fdc3cf80f704f9 0x5ec0fc41c78f82 0x16c2358ab30452) (w 0x3dc1ad898d04fa 0x2a20fac12f114a 0x72c18982d3053a 0x57c1668337146e)) (q (w 0x1edc3e1853f00fe 0x180428a81f50e3a 0x2a610f86970c9a 0x2a408381250f41) (w 0x1a5c0e3804f0022 0x23f40954011843e 0x95c19b8ac7146e 0x1f443c9898d134a))) (q (q (w 0x61c39087c50f9e 0x87c34b86010f6a 0x1942d2812f114a 0x1f0c09e87568153) (w 0x440e381a10472 0x87c30085150152 0xa741b94011802e 0x2b1c51b81cf0396)) (q (w 0x1f4429f82cd066e 0x3a2054c7210f9e 0x1fdc3e0837701ee 0xad2092c7f7059a) (w 0xc5c34a843f088a 0x4ae10f869708ce 0xb2401b82b703f5 0x1d9c0e9819f058e))))) (q (q (q (q (w 0x16c0f3804301ae 0x1cd45e682eb021a 0x18043e186b90fc2 0x4bc452821f0c9a) (w 0x1942d2822d0b3e 0x70438e870881af 0x72c23f829d08de 0x2b1c19b8a3708ee)) (q (w 0x180406b853f059a 0x5c092821f0d2e 0x87c30086970152 0x5c2008c0110a2a) (w 0x17cc31f88a304b6 0x2a616686010c06 0x6e451b829d0991 0x2a4468875b006e))) (q (q (w 0x9ec2b281310582 0xb3429f80f708ce 0x35c3d0410d83ba 0x87c3268671030a) (w 0x35e3f587f70fe2 0x7f404f8b8d005d 0x2b1c2338ab30eca 0x1fbc0c186b10522)) (q (w 0x1a943de402f8fba 0x28a04fc0eb0f76 0x5c02783fd000e 0x1ef41488756800f) (w 0x79c003810d0f6e 0x14fc166809f086e 0x5c06b8017005e 0x239c1aa40078022)))) (q (q (q (w 0x1c3e787d1059a 0x79c0608196800f 0x17408d40118b3a 0x2f405d833f04ce) (w 0x54c2cb85c3065e 0x1dfa017c191052a 0x4ac3b7409f800e 0x1df404f853f0ee6)) (q (w 0x1c3b88515000e 0x91c07186d68147 0x1de4352858508a6 0x27c29f87770146) (w 0x1c10f868b0efa 0x5ec1414007802e 0x84c10783c6813f 0x8da034c3cd00d2))) (q (q (w 0xa1c11d82fd008e 0x13c04f817b152e 0x13e1438352808f 0x40a04fcb5b0ebd) (w 0x2e40238ab30086 0x9740f34043848e 0xd6c02d87d10086 0x1fdc09788a50f86)) (q (w 0x91c04780170d72 0x9141aa40438d72 0x13e0278354808f 0x11c3e0408f859a) (w 0xb3402782cd01ee 0x10b416840478086 0xe3a051c4670d2a 0x11c021821f0c02)))))) (q (q (q (q (q (w 0x116c02a841e8087 0x16e42db88a90c9a 0x16740cb404788ce 0x3fc39e868280ab) (w 0x14c17a40bb88ce 0x119c1998445087e 0xbac3b9877f038a 0x1df4003876f059e)) (q (w 0x10c3b8804308a6 0x1ae41054007895e 0x2b1c3e887a10d96 0x2494152842d03fa) (w 0x13841a683d50042 0x288c13480588087 0xf6c2b58b0901b6 0xbf41408287058a))) (q (q (w 0x250c4d181fd0a1e 0x1c270804303a2 0x40c56386b88087 0x250c0fe82291566) (w 0x2b4048810a80a7 0x91c018804101ce 0x264c05c8265081a 0x113c3ff84271766)) (q (w 0x2bc03c812f114a 0x7a2020c007069a 0x14f41aa853507be 0x19f45d98993050e) (w 0x94c4aa4059845a 0x127c02c842d014a 0xea402081e7068a 0x1c270804300a6)))) (q (q (q (w 0x1f540f940418092 0x13c44b2879b0e52 0xd6c00980688087 0x1f2c3ac812300a7) (w 0x1c843e287930f6a 0x1a61be813280b3 0x41c16680a909b9 0x2aca03cc79b0f42)) (q (w 0xb3400d84dd09b6 0x1e4c3da87d10f96 0x246109818a8037 0x259203cc0790f21) (w 0x56c30086b900ee 0x6e00d8079043e 0x16943d0824102e1 0x13c40218065075e))) (q (q (w 0xb3416f404395d2 0x1de4b287f10ec2 0x1d9c35c8053048d 0x142029c7c30e6a) (w 0xe8432684270c7e 0xb7c0f381cd0172 0x3dc199846701fe 0x32c144811e80a3)) (q (w 0x48c1aa8213041e 0x1c743ab82df079a 0x1a402982cd00a2 0x1e84166805080a7) (w 0x10c03b80530f22 0x6e020801b00b2 0x182c16a833d0c49 0x6e00d80488083))))) (q (q (q (q (w 0x5d2021c28b0121 0xa9c409405180da 0x79c11080750132 0x1b4559821b049e) (w 0x3b405c805b08d6 0x1f8439a82eb06b6 0x14e07b87a10fd6 0x14c166846701d1)) (q (w 0x6c024800701ee 0x76401786de80a7 0xbe3db871d0a2a 0x6dc38f881300bd) (w 0xe7401783fb012e 0x1b7a017c28703fa 0xbc55981ff019a 0x1edc38e808d0d7a))) (q (q (w 0x4bc452864d0f22 0x180419b8ac70322 0x124c045402f843e 0x79c004830d085a) (w 0x18043db871d005e 0x4bc31c862b0d2e 0x1eec10f864d00fe 0x6c00387c30f22)) (q (w 0xcd2004c04900a6 0xd2c21483d10672 0x10b423180b90026 0xbac1ad82cf01ea) (w 0xebc452825304c6 0x1fc43f08735025e 0x3dc207854f07f6 0x3dc0c68ab304fa)))) (q (q (q (w 0xbc05187a0805f 0x24003801b01ee 0x9e418f8480805f 0x31c13882a907d6) (w 0xb3c23180390026 0xa8417882eb06b6 0x19f41b180b301ee 0x4bc11686390c8a)) (q (w 0x6c01781e707be 0xc1c0c0402f8012 0x334226831d067a 0x83c31e80f301de) (w 0x1fc020804f0426 0x1f0c1668ac7066e 0xfdc3db871d0a9e 0x4bc315825304c6))) (q (q (w 0x87c3268601046a 0x1c7409786390c56 0x1eec27887910f7a 0x24003801b005e) (w 0x88400540098092 0x23c3e8400b8aa6 0x26004801b830e 0x9bc0fe81a50a11)) (q (w 0x90413683cd033e 0x1e843f087351566 0x16c05181030ece 0x8b42cf835b01ee) (w 0x672017c0650b4a 0x14419b806f0512 0x1e443ab87c30212 0x229410f86010f6e))))))) (q (q (q (q (q (q (w 0xe60328899025e 0x9f40da802f03cd 0x3dc00982cf07ca 0x229401c82eb06b6) (w 0x3e40248009025e 0x7f407240098012 0x27ea017c9fd066e 0xab41ce403988a2)) (q (w 0x13e0f186188083 0xf2028c1590dd1 0x24b201ec18f0282 0xc435e809d17e6) (w 0x21c55980319022 0x4bc45281d7069e 0x1d4c07886d480a7 0x3dc05140598eae))) (q (q (w 0x7404186e10dde 0x1a60f3805f817e 0x14e029806d819e 0x3bc38e801502e5) (w 0xd3c13a8bdf068e 0x22940f0824705d6 0x904116859f025e 0x22944c681aa80df)) (q (w 0x174416f81bb025e 0x32c1ad80370002 0x3dc17f8143018a 0xb640a8865c80ef) (w 0x1e543c981270146 0x99c2fe80770f3e 0x50c0dd8037022e 0x3dc1ad82ff05be)))) (q (q (q (w 0x8b433e84b705c6 0x20c06580c50482 0x7403780cf03ce 0x14e0298049096e) (w 0x18e031809d1565 0x1d4c3ab82390eb1 0xfb4031406f803a 0x1d5c165835b01da)) (q (w 0x2de400e82990ea6 0x7402983a100de 0x3bc01e827480a7 0x20a01ec24114b6) (w 0x11402d801d06b6 0x14c06781e70172 0x1be0a7817c80c7 0x10b41d2830f030d))) (q (q (w 0x64a03bc0030656 0x79c1238187086e 0x91c02d8bdf00ee 0x18e031805303c2) (w 0x1e60f0838104a5 0x11402d88510105 0x11605c80cf03ce 0x1ef40ef84b307d5)) (q (w 0x545d9803d0626 0x10b452d837b050e 0x6b40c981870e3a 0xd403b81e706c6) (w 0x1140f0824700b6 0x14c1c384b7003a 0x167c09788a5043e 0xd6031822d0cfa))))) (q (q (q (q (w 0x7402983a10729 0xc6c03c403d806a 0x1d6436a84390662 0xe8400181e7007a) (w 0x124029801d006a 0xa4c1f488e2806b 0x1f0436f87c30a7e 0x89423e403d8106)) (q (w 0xa1c022c1210602 0xe340678241042a 0xd40128343003a 0x7940b2839280a7) (w 0x19444c822d0cfa 0x76c13082f880c7 0x95429b407783fa 0x197c03b806302ca))) (q (q (w 0xdec0b681690626 0x19f42d2828702aa 0x85408880ef0b3e 0x9040c4822d00ca) (w 0xe340678121096e 0xd40128343003a 0xd40298ab2806b 0x99c32f839a806b)) (q (w 0xaf40778313034e 0x19f412082df0076 0x50403285a5045a 0x44409b405382da) (w 0x48403b80530312 0xa1c03285a51132 0xdec12080cf042a 0x941a1822d0b3e)))) (q (q (q (w 0x61a029c01d071a 0xb2026c0f7009a 0x85413a828702ce 0x1942d2822d0b3e) (w 0xd601a8048805b 0xe34029816f06f5 0x14e00e80250686 0x18e102820106c9)) (q (w 0x14ec29b83f507cd 0x121c205807080ef 0x413885ad0632 0x1c6067815c8003) (w 0xac41578129169d 0x208a03cc04505c6 0x134c0ea407f806a 0x5436283bd0002))) (q (q (w 0x17c0f082750062 0x87c338864d03b2 0x8b42cf812f114a 0x1c7400e803d0482) (w 0x1fc07780f30f6e 0xc607b86b912ca 0xdec21a80150001 0x79c5da8193091e)) (q (w 0x1ae438e87b70062 0x3cc07b81d912ca 0x229410f864d01de 0x74116859f025e) (w 0x61c024801d0532 0xdc0dd81128003 0xb7c17f80c50286 0x28c3b340158026)))))) (q (q (q (q (q (w 0x1d643ab81e70063 0x4bc452811b002a 0xde00e81d9048e 0xdc063821b0431) (w 0x1d6c38687590eae 0x46c00980150ebe 0x740978247114a 0x12400081d9006a)) (q (w 0xde07686da8003 0x3dc469808304e9 0x8b42cf8ab3003a 0x1a201ec241006a) (w 0x229401e82470cb6 0x210201ec001025e 0x20a02fc2bb00c6 0x17a031c0f7003a))) (q (q (w 0x18c0f0827500d6 0x208c4b288d30f6e 0x167c00e80f701e6 0xd40328899045a) (w 0x1a60a3823280bf 0x27c025816f14dd 0x19c0f38069006e 0x31406580bf00b6)) (q (w 0x91c08d865b0172 0x2acc00e803d00be 0x8b4331812f114a 0x1d62000c0350002) (w 0xa6400e87570062 0x1d9a018c01d0002 0x1d5c01881e70666 0x600e80010eb2)))) (q (q (q (w 0xc655980b100a5 0x4440b7819b05dd 0xde0128343019e 0x1c401682250099) (w 0x48412080531566 0x167c1c68343019e 0x740008025045a 0xf60df83148003)) (q (w 0x209a000c0010091 0x2b943d48ad10ac6 0xb4c29582c514aa 0x7dc0fc81a509f2) (w 0x33c08d81e700b6 0x740978247114a 0x15a025c035044e 0x9d2026c3c900f6))) (q (q (w 0x8b42cf81e115e2 0x4113824100c6 0x12e000804b0092 0x14e025801d0531) (w 0x281202bc01d00b1 0x15a421387a90806 0x741d082270102 0x28422480d280b3)) (q (w 0x55c10b801300ba 0x109c02383d90236 0x1d9c23380b9081e 0x1643b283a10e1a) (w 0xb0a009c01d0172 0x228c01f82b50a62 0x16e41ee835d10f2 0x11c434183bb076e))))) (q (q (q (q (w 0x4c23380ff0232 0xe1c02686b50ece 0x89c28a875700ae 0x12c3ad81010002) (w 0x4e01a801d00a6 0x14c009809b048d 0xfcc0f740138092 0x95419183e707e2)) (q (w 0x18640d3819102a6 0x5940b782ef0556 0x197c3188077094e 0x45414d831304ce) (w 0x3cc07b82410196 0x8b433e859f01de 0x9d201fc0651132 0xfa023cab311a6))) (q (q (w 0x8b42cf8047019e 0xfe1208ab301ee 0x7401f806d048d 0xfe02480350026) (w 0xf243ab80850745 0x46c3a986b500b6 0x191414c80ed122a 0x11e0978767114a)) (q (w 0x4009803f1566 0x4fc0c38013803a 0x4e009801d0eb2 0x33c09082270059) (w 0x741c680250686 0x741c682410062 0x1b6a016c0010026 0x11f402688350622)))) (q (q (q (w 0x33c113807908f6 0x741c680250686 0x167c01b847a8063 0x2acc00e838d045a) (w 0x401a812d0062 0xf40d440378026 0xe641a884a902a6 0x1a40a2823d032a)) (q (w 0x5bc11f827504e6 0x2264035806708f6 0x194196859f0cc6 0x941a180cf045a) (w 0xdc01ec01d071a 0x4b401680311566 0xb60098001006a 0x1340b14037830e))) (q (q (w 0x4040408b651086 0x33c11380450062 0x741c680250686 0x90401e40318f92) (w 0xdc0188ab3016a 0xd0c1c680cf005a 0xd400e8013004a 0xc245df40018002)) (q (w 0x37c3e1401381a2 0x6cc559401d8dde 0xc60d78ab2805b 0x2aca01ac17f1565) (w 0x205c559403780fa 0xfe5358ab2807b 0x2aca022c8b31565 0x7b4559404b8692)))))))) (q (q (q (q (q (q (w 0x14e0ec80b6809b 0x2aca02bc0e11565 0xb5c559405980ea 0x17e1ba8ab280bb) (w 0x2aca031c3ff1565 0x2c55940198032 0x1060208ab28017 0x2aca034c1611565)) (q (w 0x941a1406b8296 0x10e4001810e804b 0xefc0a9406d885a 0x1e000800680e3) (w 0x14da03ac0010209 0x1dba03bc4ad094e 0x1e6000817705d6 0x9424580f707c1))) (q (q (w 0x1ee0008025837a 0x2f3435c8015048d 0x170433e80770212 0x561208065045a) (w 0x1f635881dd0f79 0x1dba028c6b100a1 0x1fe3bf81f1062e 0x12ba040c7090b05)) (q (w 0x114c05140838002 0x45c02740858ede 0x1f0c175816f00ce 0x13e39a87eb179a) (w 0xec0a181fb04e9 0x5bc0ff82030512 0x2b1c19b82cd0d1a 0x1dc00a804f02f2)))) (q (q (q (w 0x226410f86010482 0x1942d285ef0b82 0x12403c822d0cfa 0xd84026852c809f) (w 0x1cba026c50f0782 0x1bbc31d828d0186 0x763bf87d1003a 0x13a033c43905b9)) (q (w 0x149a027c04900f6 0x1bba03cc28d0186 0x13a043cac70d32 0xba200bc001002e) (w 0x18242f785a50156 0xec009408b859a 0x180406486810be6 0x90419b85270116))) (q (q (w 0xe9c0e64013859a 0x3440b682748077 0x1a5c01d82ec811b 0x1c201dc6010c9a) (w 0x23415e82bf034e 0x1e6a038c0fb0be6 0x5403a408d8362 0x9403ac0650b82)) (q (w 0x5c06e810f0002 0x1dc2012c04f04d6 0x400a807f80fe 0x9603d8025011f) (w 0x43c3b880850efd 0x9ac0008075002a 0x401e8857002b 0x1ec0474025804a))))) (q (q (q (q (w 0x1b436b4025804a 0xa443e1403d838a 0x8b433e80770f7a 0xa241e5406d8482) (w 0x1fc41b486c90086 0x10e12080770e6a 0x180433e803d00a2 0x153c25b821f045a)) (q (w 0x1c401d403d84d6 0x4c21a82890516 0xb341208251085e 0xf404a401388ce) (w 0x1ec00b804f0002 0x80c14480808077 0x22c2338729034e 0x1ac417b868d158e))) (q (q (w 0x904046806d0086 0x12dc000809500fe 0x1804032854f009e 0x8b433e821f0c9a) (w 0x9403d80170076 0x42578014804b 0x23e42338066802b 0xee3b8876f0dae)) (q (w 0x1b8437186cf0025 0x7401d80790dbe 0xe1c07e810f0482 0x9425b826b0002) (w 0x4e00a804f002e 0x1bbc04381ff0345 0x1e843e187e10e6a 0x54000877f0fa2)))) (q (q (q (w 0xbcc15940138026 0xc5c34a83a9085a 0x5627087710ede 0xba00ec1dd0f69) (w 0x4c00a821f0c02 0x5c027826b0002 0x12400084af004a 0x1d5c23381828027)) (q (w 0x1d443b087590ece 0x79a00ac0130002 0x1dbc22980a30666 0xbf200bc0010efe) (w 0x3414380310652 0x35440e8b4b0016 0x4ea012c005007e 0xbe02d823106b6))) (q (q (w 0x15c19384ef0049 0x9341c18022804b 0x2b1c0c1800b08da 0x1ef43e1871d00e6) (w 0xd8c2c9835705e2 0x5c017802503ce 0x87c45488e50c9a 0x104002800112c6)) (q (w 0x1dc2005c015000e 0x400a800b0036 0x400b87708017 0x2e0058048802b) (w 0x21fc3918033001d 0x8c402d80190e3e 0x6b43ab400f806e 0xe1c00983a10006)))))) (q (q (q (q (q (w 0x1a2001c00b096e 0x1eb40168089054e 0x5e01a8041008a 0x1bc53c80d513cd) (w 0xd4002805d11ea 0x7ac035884a8033 0x3401888f103fa 0x16c0148035001e)) (q (w 0xa1c153801903ce 0x1400b803700d2 0x1c00580030082 0x1312001c0830092) (w 0x1c4c0a68149003e 0x212a005c71f10fe 0xcda006c11d10a2 0x2a402f86d501c6))) (q (q (w 0x1d5c14c80bb08ce 0x43a88767059a 0x1d5a007c0130eb2 0xb34007805b04f6) (w 0x1d6400087510ece 0x82007c0490026 0x5e01c8027092a 0xe401387170041)) (q (w 0x15ac20480208033 0x13dc02583c50ace 0xa9c00b85930a02 0x5e026800500b2) (w 0x16c00280190015 0x3c0018001006e 0x84410680548017 0x19342c4824b0332)))) (q (q (q (w 0x30421c888d0c02 0x3436f85bb0b6e 0x1dbc35e87c3059a 0x2fea006c71d0f6e) (w 0xf7c0b5802b0872 0x2c0f3800d01ee 0x8c402d804d0002 0x3c0038041002e)) (q (w 0x10cc09a400d8006 0x1b841ef86510876 0x343da800b03ce 0x5c02d804d0002) (w 0xc00780070082 0x87442e400b8092 0x1c031804101b2 0x20c007800b0006))) (q (q (w 0x1d4435887668007 0x1d840008003071a 0x11c001400b8026 0x2c3ac8013071a) (w 0x14c213400b8026 0x70c40a81e7004e 0x18412386cb0172 0x1cd435c87c300b6)) (q (w 0x1f445488a5179a 0xe1c0008963025e 0xc003800b000a 0x1dba006c049002a) (w 0x1c443b98771014e 0x3e006800b0002 0x1cd43f080a70f85 0xc000807d012a))))) (q (q (q (w 0x124007800d0016 0x21fa006c001095e 0xa8c40a81e70032 0x22a4365805b0386) (w 0xbac4b1809306b6 0x1cd43f086b90f86 0x141c380010efe 0x1c00680030016)) (q (w 0x1b7c2a28010801f 0x143c0e481cb0032 0xa8c49b871f0a0a 0x80c38e87b70d7a) (w 0x21b40fe820703fe 0x740ee88a30c72 0x44b1812f158e 0x34001800b000a))) (q (w 0x3c00a82cd000e 0x22001c0830092 0x1dba002c0030002 0x4001876b0272) (w 0x84af000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h76 h79 h95 h97 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1186,(R u98 Z2148 98),Z3614⟩,⟨(R Z347 u79 79),(R (R Z1390 u95 95) u123 123),(R u63 Z2388 63),Z3841⟩,⟨Z695,(R (R Z1657 u95 95) u128 128),(R u125 (R u117 Z2746 117) 125),Z3957⟩,⟨Z962,(R u98 Z1944 98),(R u63 Z3267 63),Z4081⟩⟩,⟨⟨(R u65 Z126 65),Z1214,Z2211,Z3668⟩,⟨(R u1 Z420 1),Z1414,(R Z2511 u53 53),Z3881⟩,⟨Z777,Z1763,(R Z2884 u55 55),(R Z3999 u112 112)⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),Z3335,(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1248 29),Z2236,Z3735⟩,⟨(R u15 Z519 15),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2623,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2968,(R Z4024 u109 109)⟩,⟨(R u18 Z1089 18),Z2040,Z3467,(R Z4131 u109 109)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1325 82),Z2329,Z3786⟩,⟨Z572,(R (R Z1551 u93 93) u126 126),Z2678,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u82 Z912 82),(R u117 Z1881 117),Z3113,Z4046⟩,⟨Z1141,Z2077,Z3546,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,(R u98 Z2157 98),Z3619⟩,⟨Z363,Z1395,(R u63 Z2396 63),Z3854⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),Z2768,Z3981⟩,⟨Z967,Z1959,(R u63 Z3271 63),(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R (R Z2221 u111 111) u123 123),Z3684⟩,⟨(R u65 Z440 65),Z1425,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u15 Z782 15),Z1780,(R (R Z2906 u119 119) u128 128),Z4009⟩,⟨(R u29 Z1037 29),Z2011,Z3375,Z4117⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u93 93),Z2242,Z3745⟩,⟨Z528,(R u29 Z1502 29),(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2991,Z4030⟩,⟨(R u82 Z1107 82),Z2047,Z3495,(R Z4135 u112 112)⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1334 82),Z2333,Z3794⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z1628 u31 31),Z2690,(R Z3936 u76 76)⟩,⟨Z922,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z4065⟩,⟨(R (R Z1155 u31 31) u55 55),Z2088,Z3575,Z4156⟩⟩⟩,⟨⟨⟨Z88,Z1199,Z2174,Z3635⟩,⟨Z394,Z1403,(R u63 (R u15 Z2402 15) 63),Z3864⟩,⟨(R u15 Z726 15),(R u98 Z1736 98),(R u117 Z2783 117),Z3987⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),Z3317,(R Z4104 u109 109)⟩⟩,⟨⟨(R u1 Z195 1),Z1225,Z2226,Z3706⟩,⟨(R u65 Z449 65),Z1438,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u15 Z786 15),Z1792,Z2922,Z4013⟩,⟨(R u117 Z1059 117),Z2020,Z3424,Z4122⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1293 18),Z2257,Z3760⟩,⟨Z532,(R u29 Z1509 29),Z2652,(R Z3921 u76 76)⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),Z3087,Z4035⟩,⟨(R u82 Z1115 82),(R Z2059 u112 112),Z3521,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z323,(R (R Z1364 u31 31) u59 59),Z2345,Z3826⟩,⟨(R u15 Z631 15),Z1643,Z2697,Z3942⟩,⟨Z936,(R u34 Z1918 34),Z3197,(R Z4070 u112 112)⟩,⟨(R Z1176 u95 95),(R u34 Z2119 34),Z3582,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1210,(R Z2196 u59 59),Z3644⟩,⟨Z402,Z1410,Z2458,Z3874⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2878,Z3995⟩,⟨(R u82 Z998 82),Z1985,Z3325,Z4108⟩⟩,⟨⟨(R u1 Z207 1),Z1234,Z2230,Z3722⟩,⟨Z512,(R u29 Z1455 29),(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z796,Z1799,(R (R Z2935 u59 59) u61 61),Z4019⟩,⟨(R u18 Z1077 18),Z2028,Z3462,(R Z4126 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),(R Z2297 u61 61),Z3765⟩,⟨(R (R Z559 u76 76) u79 79),Z1526,Z2656,(R Z3926 u76 76)⟩,⟨(R u82 Z906 82),Z1854,(R Z3094 u59 59),(R Z4041 u112 112)⟩,⟨Z1129,Z2064,Z3540,(R Z4147 u121 121)⟩⟩,⟨⟨Z333,Z1375,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3832⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R Z1653 u95 95),(R u125 (R u117 Z2735 117) 125),Z3950⟩,⟨Z951,(R u98 Z1932 98),(R Z3201 u61 61),Z4075⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1187,(R u98 Z2151 98),Z3615⟩,⟨(R Z348 u79 79),(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3845⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R (R u117 Z2749 117) u119 119),(R Z3958 u121 121)⟩,⟨Z963,(R u98 Z1948 98),(R u63 Z3268 63),(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),Z1215,(R (R Z2217 u111 111) u123 123),Z3670⟩,⟨(R u1 Z421 1),Z1418,(R Z2513 u53 53),Z3882⟩,⟨(R u15 Z778 15),Z1768,Z2898,(R Z4000 u112 112)⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3337,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u29 Z1254 29),Z2239,Z3737⟩,⟨Z522,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2624,Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z2969,(R Z4025 u112 112)⟩,⟨(R u18 Z1094 18),Z2041,Z3488,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1328 82),Z2330,Z3787⟩,⟨Z575,Z1606,Z2679,(R Z3932 u76 76)⟩,⟨(R u82 Z914 82),(R u117 Z1888 117),Z3117,(R Z4047 u121 121)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2080,Z3560,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,(R u98 Z2160 98),Z3620⟩,⟨Z379,Z1399,(R u63 (R u15 Z2398 15) 63),Z3858⟩,⟨Z722,(R u34 Z1719 34),(R Z2776 u53 53),Z3982⟩,⟨Z970,Z1962,(R u63 Z3272 63),Z4099⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1222,(R (R Z2222 u111 111) u123 123),Z3686⟩,⟨(R u65 Z443 65),Z1427,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u15 Z783 15),Z1789,(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R Z1046 u53 53),Z2013,Z3382,Z4118⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1286 u93 93) u121 121),Z2243,Z3756⟩,⟨(R u15 Z529 15),(R u29 Z1503 29),(R (R Z2645 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z3007,(R Z4031 u121 121)⟩,⟨(R u82 Z1109 82),Z2053,Z3496,(R Z4137 u112 112)⟩⟩,⟨⟨(R u15 Z317 15),Z1341,Z2339,Z3800⟩,⟨(R u15 Z622 15),(R Z1629 u31 31),Z2691,(R (R Z3937 u76 76) u121 121)⟩,⟨Z924,(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4067⟩,⟨Z1156,Z2094,Z3577,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,(R Z2191 u59 59),Z3639⟩,⟨Z395,Z1404,Z2446,Z3866⟩,⟨(R u15 Z729 15),(R u98 Z1737 98),(R Z2805 u126 126),Z3988⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z3318,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1226,Z2227,Z3716⟩,⟨(R u65 Z450 65),(R Z1441 u76 76),(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R u15 Z787 15),(R Z1794 u97 97),Z2932,Z4014⟩,⟨(R u117 Z1065 117),Z2021,Z3456,(R Z4123 u126 126)⟩⟩,⟨⟨Z275,(R u18 Z1299 18),(R (R Z2271 u76 76) u112 112),Z3762⟩,⟨Z536,(R u29 Z1510 29),Z2653,(R Z3922 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),Z3091,Z4038⟩,⟨(R u82 Z1119 82),(R Z2061 u112 112),Z3524,Z4142⟩⟩,⟨⟨Z329,(R (R Z1366 u31 31) u59 59),Z2348,Z3829⟩,⟨(R u29 (R u15 Z632 15) 29),Z1644,Z2699,Z3944⟩,⟨Z940,(R u34 Z1922 34),(R Z3198 u61 61),Z4071⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3589,(R Z4165 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,Z2198,Z3651⟩,⟨Z406,Z1411,Z2459,Z3875⟩,⟨(R (R u15 Z748 15) u31 31),Z1746,(R Z2880 u55 55),Z3996⟩,⟨(R u82 Z1000 82),Z1991,Z3327,Z4110⟩⟩,⟨⟨(R u1 Z211 1),Z1235,Z2232,Z3724⟩,⟨(R u15 Z513 15),(R u29 Z1464 29),(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨Z817,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4020⟩,⟨(R u18 Z1081 18),Z2029,Z3463,(R Z4127 u109 109)⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R Z2299 u61 61),Z3769⟩,⟨(R (R Z560 u76 76) u79 79),Z1538,Z2664,(R Z3928 u76 76)⟩,⟨(R u82 Z907 82),Z1867,(R Z3096 u59 59),Z4042⟩,⟨Z1130,Z2067,Z3542,(R Z4148 u121 121)⟩⟩,⟨⟨Z336,Z1381,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3835⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R (R Z1654 u95 95) u128 128),(R u125 (R u117 Z2743 117) 125),(R Z3951 u109 109)⟩,⟨Z952,(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4076 u121 121)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1189,(R u98 Z2152 98),Z3616⟩,⟨(R Z352 u79 79),(R (R Z1393 u95 95) u123 123),(R u63 (R u15 Z2392 15) 63),Z3848⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2753,Z3959⟩,⟨Z964,Z1955,(R u63 Z3269 63),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R Z2218 u111 111),Z3680⟩,⟨(R u1 Z424 1),Z1421,(R (R Z2538 u97 97) u121 121),Z3883⟩,⟨(R u15 Z780 15),Z1769,Z2901,Z4005⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3339,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1259,Z2240,Z3739⟩,⟨(R u15 Z524 15),Z1500,Z2630,Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2972,Z4026⟩,⟨(R u18 Z1095 18),Z2043,Z3489,(R Z4133 u112 112)⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2331,Z3789⟩,⟨Z585,Z1617,Z2681,(R Z3933 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u117 Z1894 117),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨(R (R Z1153 u31 31) u55 55),Z2083,Z3572,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u98 Z2163 98),Z3632⟩,⟨Z387,Z1400,(R u63 Z2399 63),Z3860⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R Z2778 u53 53),Z3983⟩,⟨(R u18 Z971 18),Z1965,(R u63 Z3273 63),(R Z4101 u126 126)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1223,Z2223,Z3691⟩,⟨(R u65 Z446 65),Z1429,(R u34 (R u18 Z2561 18) 34),(R Z3895 u76 76)⟩,⟨(R u15 Z784 15),Z1790,(R (R Z2909 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨Z1052,Z2016,Z3385,Z4120⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2247,Z3758⟩,⟨(R u15 Z530 15),(R u29 Z1504 29),(R (R Z2646 u119 119) u123 123),(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z3016 u121 121) u126 126),Z4032⟩,⟨(R u82 Z1113 82),Z2056,Z3500,(R (R Z4138 u112 112) u121 121)⟩⟩,⟨⟨(R u15 Z318 15),Z1344,Z2341,Z3813⟩,⟨(R u29 Z628 29),(R Z1630 u31 31),Z2695,(R Z3938 u76 76)⟩,⟨Z934,(R u34 Z1916 34),Z3195,Z4068⟩,⟨Z1158,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3578,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R Z2193 u59 59),Z3641⟩,⟨Z399,Z1406,Z2453,Z3868⟩,⟨(R u15 Z735 15),(R u98 Z1739 98),Z2859,Z3993⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3319,Z4106⟩⟩,⟨⟨(R u1 Z205 1),Z1228,Z2228,Z3718⟩,⟨(R u65 Z452 65),(R Z1446 u76 76),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z789,(R Z1795 u97 97),(R (R Z2933 u59 59) u61 61),(R Z4015 u126 126)⟩,⟨(R Z1070 u93 93),Z2025,Z3458,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z276,(R u18 Z1303 18),(R (R Z2275 u76 76) u112 112),Z3763⟩,⟨Z554,Z1513,Z2654,(R Z3923 u76 76)⟩,⟨(R u82 Z901 82),Z1850,(R Z3092 u59 59),Z4039⟩,⟨(R u82 Z1120 82),(R Z2062 u112 112),Z3525,Z4145⟩⟩,⟨⟨Z330,(R (R Z1367 u31 31) u59 59),Z2355,Z3830⟩,⟨(R u15 Z633 15),Z1646,(R u125 (R u117 Z2731 117) 125),Z3946⟩,⟨Z941,(R u34 Z1923 34),(R Z3199 u61 61),Z4072⟩,⟨(R Z1178 u119 119),(R u34 Z2125 34),Z3591,(R (R Z4166 u121 121) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,Z2200,Z3661⟩,⟨(R u1 Z408 1),Z1412,Z2460,Z3878⟩,⟨(R (R u15 Z749 15) u31 31),Z1752,(R Z2881 u55 55),(R Z3997 u109 109)⟩,⟨(R u82 Z1007 82),Z1997,Z3328,(R Z4111 u121 121)⟩⟩,⟨⟨(R u1 Z212 1),(R u29 Z1236 29),Z2233,Z3726⟩,⟨(R u15 Z517 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),(R Z3908 u109 109)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1801 34),Z2965,Z4022⟩,⟨(R u18 Z1083 18),Z2031,Z3464,(R Z4129 u109 109)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1322 82),(R Z2300 u61 61),Z3773⟩,⟨(R (R Z561 u76 76) u79 79),Z1540,Z2665,(R Z3929 u76 76)⟩,⟨(R u82 Z909 82),(R Z1875 u53 53),Z3111,Z4043⟩,⟨Z1132,Z2070,Z3543,Z4149⟩⟩,⟨⟨Z342,(R Z1388 u95 95),Z2384,Z3837⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R (R Z1655 u95 95) u128 128),(R u125 (R u117 Z2744 117) 125),(R Z3952 u112 112)⟩,⟨Z960,(R u98 Z1942 98),(R u63 Z3265 63),Z4077⟩,⟨Z1182,(R u34 Z2137 34),Z3598,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1190,(R u98 Z2154 98),Z3618⟩,⟨Z353,Z1394,(R u63 Z2394 63),Z3849⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),Z2767,(R Z3960 u126 126)⟩,⟨Z966,Z1958,(R u63 Z3270 63),Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R (R Z2219 u111 111) u123 123),Z3683⟩,⟨(R u65 Z434 65),Z1424,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u15 Z781 15),Z1777,Z2904,Z4006⟩,⟨(R u29 Z1025 29),(R (R Z2010 u111 111) u119 119),Z3341,Z4116⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2241,Z3742⟩,⟨(R u15 Z525 15),(R u29 Z1501 29),(R (R Z2641 u119 119) u123 123),(R Z3915 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2989,Z4027⟩,⟨(R u82 Z1103 82),Z2044,Z3491,(R Z4134 u112 112)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1332 82),Z2332,Z3792⟩,⟨Z618,Z1618,Z2682,(R Z3934 u76 76)⟩,⟨Z917,(R (R Z1900 u97 97) u109 109),(R (R Z3119 u123 123) u128 128),(R Z4049 u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2086,Z3574,(R Z4155 u121 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1197,Z2170,Z3633⟩,⟨Z388,Z1401,(R u63 (R u15 Z2401 15) 63),Z3861⟩,⟨(R u15 Z725 15),(R u98 Z1735 98),(R u117 Z2782 117),Z3984⟩,⟨(R u18 Z972 18),Z1971,(R u63 Z3274 63),Z4103⟩⟩,⟨⟨Z194,Z1224,Z2224,Z3697⟩,⟨(R u65 Z447 65),Z1433,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u15 Z785 15),Z1791,(R (R Z2910 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u117 Z1053 117),Z2019,Z3397,(R Z4121 u121 121)⟩⟩,⟨⟨Z244,(R u18 Z1290 18),Z2252,Z3759⟩,⟨(R u15 Z531 15),(R u29 Z1507 29),Z2647,(R Z3920 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z3071,(R Z4033 u126 126)⟩,⟨(R u82 Z1114 82),(R Z2058 u112 112),Z3505,(R Z4139 u112 112)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1363 u31 31) u59 59),Z2343,Z3816⟩,⟨(R u29 (R u15 Z630 15) 29),(R Z1631 u31 31),Z2696,(R (R Z3939 u76 76) u126 126)⟩,⟨Z935,(R u34 Z1917 34),Z3196,(R Z4069 u109 109)⟩,⟨Z1161,Z2117,Z3579,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1205,(R Z2195 u59 59),Z3642⟩,⟨Z400,Z1407,Z2456,Z3873⟩,⟨(R u15 Z737 15),(R u98 Z1742 98),Z2875,Z3994⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z3321,Z4107⟩⟩,⟨⟨(R u1 Z206 1),Z1231,Z2229,Z3719⟩,⟨(R (R Z509 u66 66) u76 76),(R u29 Z1452 29),Z2594,Z3903⟩,⟨Z793,(R Z1796 u97 97),(R (R Z2934 u59 59) u61 61),(R Z4016 u126 126)⟩,⟨Z1076,Z2026,Z3460,(R Z4125 u109 109)⟩⟩,⟨⟨Z277,(R u18 Z1306 18),Z2283,Z3764⟩,⟨Z558,Z1515,Z2655,(R Z3925 u76 76)⟩,⟨(R u82 Z903 82),Z1852,(R Z3093 u59 59),(R Z4040 u109 109)⟩,⟨Z1126,(R Z2063 u112 112),Z3539,Z4146⟩⟩,⟨⟨Z332,Z1370,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3831⟩,⟨(R u29 (R u15 Z634 15) 29),Z1649,(R u125 (R u117 Z2734 117) 125),Z3949⟩,⟨Z948,(R u34 Z1924 34),(R Z3200 u61 61),Z4073⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3593,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1213,Z2205,Z3663⟩,⟨(R u1 Z417 1),Z1413,Z2488,Z3880⟩,⟨(R (R u15 Z750 15) u31 31),Z1754,(R Z2883 u55 55),(R Z3998 u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z3333,Z4112⟩⟩,⟨⟨(R u1 Z213 1),(R u29 Z1247 29),Z2235,Z3733⟩,⟨(R u15 Z518 15),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1810 34),Z2966,Z4023⟩,⟨(R u18 Z1087 18),Z2034,Z3465,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1323 82),(R Z2302 u61 61),Z3774⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1548 u93 93) u126 126),Z2670,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u82 Z910 82),(R Z1877 u53 53),Z3112,Z4044⟩,⟨Z1135,Z2076,Z3545,Z4150⟩⟩,⟨⟨Z345,(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),Z3839⟩,⟨Z694,(R (R Z1656 u95 95) u128 128),(R u117 Z2745 117),Z3955⟩,⟨Z961,(R u98 Z1943 98),(R u63 Z3266 63),(R Z4078 u126 126)⟩,⟨Z1184,(R u98 Z2145 98),Z3613,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
