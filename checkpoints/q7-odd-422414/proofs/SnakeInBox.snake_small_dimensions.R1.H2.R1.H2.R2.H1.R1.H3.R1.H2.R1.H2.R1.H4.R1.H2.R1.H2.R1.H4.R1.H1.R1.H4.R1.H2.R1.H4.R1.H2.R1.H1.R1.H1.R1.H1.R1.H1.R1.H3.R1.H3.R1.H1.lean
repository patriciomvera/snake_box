import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2545692 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138548935098396) (lf 141838208024582) (lf 141838208024582)) (lf 97318524493969) (lf 62127843434569) (lf 13724936103172250435636)) (node (node (lf 11745222795) (lf 136355683172466) (lf 11745222795) (lf 11745222795)) (lf 100617327796375) (lf 12617996333166656897094) (lf 3285391)) (node (lf 10537361549) (lf 139100906021037) (lf 778331) (lf 3244363)) (node (lf 32438747488267) (lf 7047028807) (lf 8389533805) (lf 3473779))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 941365585509941392) (lf 66527500640313)) (node (lf 14161191059) (lf 106115288719529) (lf 8120901717) (lf 3227941)) (node (lf 160532187676712) (lf 4362592303) (lf 1884387) (lf 3424599)) (node (lf 7315267629) (lf 50033081294923) (lf 1974503) (lf 3391869))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 133603213631667) (lf 120410953392339) (lf 68727329366077)) (node (lf 14429642899) (lf 11584825526706189451290) (lf 12765570287405265141786) (lf 3277107)) (node (lf 100616656707719) (lf 630857) (lf 15503777959) (lf 3490145)) (node (lf 34637770711055) (lf 6241755211) (lf 16175177937) (lf 113259361976336))) (node (node (node (lf 774704907479523466) (lf 131955757547606) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685058227) (lf 7852433491) (lf 778303)) (node (lf 14698127515) (lf 68723839311931) (lf 8389369941) (lf 3350935)) (node (lf 7046897705) (lf 118211393167559) (lf 136905372803241) (lf 3506539)) (node (lf 35737416622125) (lf 1695823) (lf 133605898215603) (lf 1884262)))) (node (node (node (node (lf 9799024774) (lf 113261375242286) (lf 9799024774) (lf 9799024774)) (lf 132504104607917) (lf 7583965261) (lf 139104664576213)) (node (lf 13892968591) (lf 101167352037526) (lf 119311441748167) (lf 3449251)) (node (lf 14832607389) (lf 106115557073053) (lf 6376087631) (lf 3440975)) (node (lf 10994520702001000833034) (lf 14027399367) (lf 8389500973) (lf 3309941))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 1728595) (lf 13872528070709319761976)) (node (lf 12013756563) (lf 136902151184553) (lf 136903762043081) (lf 3162407)) (node (lf 12081004712) (lf 1581121) (lf 57731273482279) (lf 3211609)) (node (lf 11611234445) (lf 6107521035) (lf 1892527) (lf 3383707))) (node (node (node (lf 11476770955) (lf 133053792796736) (lf 11476770955) (lf 11476770955)) (lf 1089973376620331187) (lf 133605361377491) (lf 14020102025498824769596)) (node (lf 14429905047) (lf 103916399583387) (lf 120410684874907) (lf 3424567)) (node (lf 127005875298439) (lf 1745101) (lf 62129454243913) (lf 3359079)) (node (lf 11142112669538808283150) (lf 5436448781) (lf 132507057856689) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 7852499029) (lf 1056893)) (node (lf 12550627475) (lf 35738221977629) (lf 8389369885) (lf 3473729)) (node (lf 15637749927) (lf 127008023109831) (lf 1080992019110232232) (lf 3309933)) (node (lf 35737416622097) (lf 12322848423588720590862) (lf 1099011914909499570) (lf 2064508)))) (node (node (node (node (lf 4764852231) (lf 131953073193006) (lf 4764852231) (lf 4764852231)) (lf 132504104607889) (lf 101553901283135817486237712) (lf 136905641074869)) (node (lf 7674638247921714299016) (lf 35737953558569) (lf 118761685926086) (lf 3383707)) (node (lf 1237135) (lf 139100905906333) (lf 1585318752055656528) (lf 3211601)) (node (lf 102266259734699) (lf 14564335817) (lf 139104396091597) (lf 3408249))) (node (node (node (lf 109960827576454) (lf 117660227125306) (lf 109960827576454) (lf 109960827576454)) (lf 11289920813158069854226) (lf 63227623530515) (lf 136904835801273)) (node (lf 116558702747794) (lf 1116998273120780456) (lf 136354006204616) (lf 3408175)) (node (lf 30239724199943) (lf 11806492703664705601592) (lf 1612345848116068390) (lf 3473755)) (node (lf 15906250925) (lf 120410282221707) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 1089990970954121427) (lf 139104664395965)) (node (lf 50031738724379) (lf 103366643826842) (lf 990912328639266970) (lf 3326265)) (node (lf 1035927981128999046) (lf 56630687899719) (lf 66528037642281) (lf 3506535)) (node (lf 97318524477583) (lf 15906480331) (lf 64329148555315) (lf 1277980))) (node (node (node (lf 43433863536647) (lf 138553095848026) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796967) (lf 14832836821) (lf 8658034753)) (node (lf 14698373275) (lf 68723570810909) (lf 139103053766813) (lf 3178821)) (node (lf 12416524425) (lf 1035945575865450695) (lf 7315677227) (lf 3441009)) (node (lf 35737416572945) (lf 113813078204559) (lf 66528306159701) (lf 105563585773596)))) (node (node (node (node (lf 10134560903) (lf 102266795671606) (lf 10134560903) (lf 10134560903)) (lf 8855301943827497287824) (lf 114912858284177) (lf 1135043461982617780)) (node (lf 3422773267) (lf 11511056563710617616424) (lf 1777753) (lf 3244315)) (node (lf 1581213) (lf 9298010295745849426076) (lf 1585337443753328720) (lf 3293523)) (node (lf 1417261) (lf 14564270217) (lf 138554573168844) (lf 3506553))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 133602945179827) (lf 63228026183699) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 33539064422427) (lf 50033349713947) (lf 3522863)) (node (lf 10846928735012546469894) (lf 12953559225) (lf 15638257863) (lf 3375457)) (node (lf 1433647) (lf 119860459298954) (lf 13577380161132188991536) (lf 95667175669776))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825639445) (lf 1089990970954113170) (lf 139104597278908)) (node (lf 10404368996933625331722) (lf 1548349) (lf 6241869901) (lf 3473723)) (node (lf 3825541159) (lf 56630687883271) (lf 136905372803303) (lf 3359083)) (node (lf 11745452175) (lf 15906611405) (lf 1666395641519685682) (lf 1572928))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 11437260579116744491030) (lf 16443416725) (lf 3162371)) (node (lf 1286173) (lf 139101174472891) (lf 995415378645057692) (lf 3293509)) (node (lf 1400875) (lf 1035945575865442438) (lf 199018853187626) (lf 3539313)) (node (lf 91882494582086001678942224) (lf 1712209) (lf 68727597867093) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 100067235512366) (lf 1138823) (lf 1138823)) (lf 106114751783057) (lf 7583965263) (lf 139104933028083)) (node (node (lf 13892706443) (lf 138554706460786) (lf 13892706443) (lf 13892706443)) (lf 828762948696850582) (lf 12617996333166656897046) (lf 3293443)) (node (lf 12684861595) (lf 139100906021021) (lf 778327) (lf 3342667)) (node (lf 3959808043) (lf 5973352521) (lf 7584194637) (lf 3506547))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 1080978823360118928) (lf 13872528070710125199448)) (node (lf 10403111059) (lf 136902151184567) (lf 8120901705) (lf 3260709)) (node (lf 1417385) (lf 4228341815) (lf 1982691) (lf 3473751)) (node (lf 7315365933) (lf 6107553867) (lf 1974479) (lf 3416479))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 133602945163411) (lf 133605092925651) (lf 68727329235005)) (node (lf 118209782145171) (lf 11584834533905444192282) (lf 121510733439179) (lf 3326259)) (node (lf 127005875314855) (lf 178126521466952) (lf 1044962122311188646) (lf 3514795)) (node (lf 11142112670088899674150) (lf 7315497035) (lf 16175177905) (lf 117657408552976))) (node (node (node (lf 918820095555379338) (lf 133055269191766) (lf 918820095555379338) (lf 918820095555379338)) (lf 16443154611) (lf 6241853525) (lf 210015311609918)) (node (lf 102814874558611) (lf 68723570860085) (lf 6241820701) (lf 3375425)) (node (lf 11879653543) (lf 113812943986823) (lf 136904835670185) (lf 3539307)) (node (lf 35737416622121) (lf 43435743043599) (lf 134156727894226) (lf 1966192)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 7583965257) (lf 139104664576181)) (node (lf 7600842263877932630150) (lf 100617260679318) (lf 119311441748119) (lf 3482023)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 6376054863) (lf 3457359)) (node (lf 102816082665643) (lf 14564270279) (lf 68727060930637) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610002451) (lf 50033618231379) (lf 136905641238745)) (node (lf 14161240211) (lf 864792845495992488) (lf 119311374647496) (lf 3309863)) (node (lf 1368103) (lf 35738356260921) (lf 56631493189671) (lf 3359067)) (node (lf 15906218155) (lf 12175256455500821782538) (lf 1695919) (lf 3408255))) (node (node (node (lf 13624254603) (lf 136352327729216) (lf 13624254603) (lf 13624254603)) (lf 1089971177462849682) (lf 120410953375891) (lf 14020102025498287898684)) (node (lf 118209782145159) (lf 102816351084699) (lf 120960977617098) (lf 3473719)) (node (lf 819750800968704134) (lf 14228750536) (lf 62129454243881) (lf 3408231)) (node (lf 97318524510375) (lf 7315628109) (lf 1085497268139327664) (lf 133050571571216))) (node (node (node (lf 43431850270727) (lf 131956025983066) (lf 43431850270727) (lf 43431850270727)) (lf 16443220149) (lf 14564368595) (lf 8658067521)) (node (lf 14698111123) (lf 68723839311925) (lf 139103053766869) (lf 3506497)) (node (lf 12416589993) (lf 118211393151111) (lf 1117020816129196200) (lf 3342701)) (node (lf 62126769446959) (lf 12322848423038629232654) (lf 133605831098546) (lf 95667980976156)))) (node (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 8855301943827497320616) (lf 132505178595533) (lf 1135043461982863540)) (node (lf 1204243) (lf 66524816023607) (lf 118761685926038) (lf 3244303)) (node (lf 10403111055) (lf 7084401006900703232156) (lf 1585337443887579224) (lf 3244369)) (node (lf 95669055742090) (lf 15638077641) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 109962438189190) (lf 119859250413626) (lf 109962438189190) (lf 109962438189190)) (lf 11289920815357093109778) (lf 63228026216531) (lf 136905574121688)) (node (lf 116560313360530) (lf 1116998273120764072) (lf 1794139) (lf 3440943)) (node (lf 56628540203047) (lf 11806492703664705601584) (lf 1612345298024710182) (lf 3490139)) (node (lf 12684992653) (lf 120410416439435) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 981902380739747986) (lf 139104127525053)) (node (lf 50031738707987) (lf 103366643761306) (lf 120410617757850) (lf 3359035)) (node (lf 1035927981531652230) (lf 56630687948871) (lf 13282160193960348811304) (lf 3211625)) (node (lf 11879702695) (lf 14832771277) (lf 63228563054643) (lf 1425454))) (node (node (node (lf 9961593089371192508422) (lf 131956831289446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11437260579666835947558) (lf 16443449557) (lf 1056881)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3195205)) (node (lf 15637881001) (lf 963883583378350214) (lf 7315480619) (lf 3457393)) (node (lf 62126769446953) (lf 13893197967) (lf 66528306159669) (lf 113260167282716)))) (node (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 8855301943827363070096) (lf 132505178595473) (lf 2039929)) (node (lf 5570256915) (lf 11511308765289750364200) (lf 5973401685) (lf 3490077)) (node (lf 1581201) (lf 9298023808193998979228) (lf 1859683) (lf 3342675)) (node (lf 4094009387) (lf 15638012041) (lf 138554573168812) (lf 3187075))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 102816485367955) (lf 12470404365078758055954) (lf 136904768684216)) (node (lf 47832446984199) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3211569)) (node (lf 10847144907794660253702) (lf 12953559217) (lf 15638257831) (lf 3408225)) (node (lf 26941189349415) (lf 119860593516682) (lf 13577380161132188794928) (lf 100065222246416))) (node (node (node (lf 95117487743115) (lf 138552290541646) (lf 95117487743115) (lf 95117487743115)) (lf 7852204085) (lf 1744981) (lf 139104060407996)) (node (lf 10537361555) (lf 35738222026805) (lf 8389369947) (lf 3506491)) (node (lf 7046766631) (lf 12027664488512367419398) (lf 136904835915977) (lf 3391851)) (node (lf 11745419407) (lf 14832738445) (lf 1666395090623021106) (lf 1687630))) (node (node (node (lf 96216999387271) (lf 133057014022256) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957927) (lf 1761367) (lf 3187075)) (node (lf 51131384569883) (lf 103916399665309) (lf 1135028616763703452) (lf 3342661)) (node (lf 32438747504683) (lf 1646665) (lf 199018852991018) (lf 3359091)) (node (lf 106114751783085) (lf 5436465229) (lf 68727597867061) (lf 131951865233436))))) (node (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 5436465169) (lf 136905641320661)) (node (node (lf 11745222791) (lf 138555109113976) (lf 11745222791) (lf 11745222791)) (lf 101167352135846) (lf 12617996333166656798742) (lf 3326211)) (node (lf 14832345243) (lf 106115557138589) (lf 778319) (lf 3359055)) (node (lf 3154468875) (lf 7047094345) (lf 7584194605) (lf 3539315))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 63225475784723) (lf 1080978823360086160) (lf 13872528070710125199416)) (node (lf 12013723795) (lf 136901614297257) (lf 12691900403601495457864) (lf 3309861)) (node (lf 1482921) (lf 4228341807) (lf 1892455) (lf 3490135)) (node (lf 11879686315) (lf 50033081278475) (lf 1974447) (lf 3506557))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 133603213598867) (lf 118211795902611) (lf 14020102025498824900700)) (node (lf 12282159239) (lf 103916399648939) (lf 121510733439131) (lf 3359031)) (node (lf 100617059360903) (lf 1679561) (lf 1908841) (lf 3539297)) (node (lf 11142112670088899674126) (lf 6241787981) (lf 16175145169) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 136353804124246) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685090997) (lf 7852466261) (lf 8658067577)) (node (lf 102814874558603) (lf 68723570860077) (lf 8389369933) (lf 3408193)) (node (lf 12416524455) (lf 127008023060679) (lf 1117024664621465800) (lf 3178861)) (node (lf 26941189333009) (lf 12322848423588720623686) (lf 134156727894194) (lf 1982578)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 132504104607913) (lf 5436416017) (lf 139104933028053)) (node (lf 1187857) (lf 1515577) (lf 119311441649815) (lf 3514795)) (node (lf 1269911) (lf 139101174472861) (lf 6241853521) (lf 3490127)) (node (lf 102815948431499) (lf 15638012103) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 63225878437907) (lf 63227757764691) (lf 136905641238713)) (node (lf 14161436819) (lf 1116998273120780468) (lf 136354006221012) (lf 3162411)) (node (lf 56628003282983) (lf 35738222010417) (lf 1612345848116297798) (lf 3391835)) (node (lf 12685025453) (lf 120410416455883) (lf 131956832059566) (lf 3441023))) (node (node (node (lf 10403045515) (lf 138551351017536) (lf 10403045515) (lf 10403045515)) (lf 1089973376486105234) (lf 133605092909203) (lf 139104664527069)) (node (lf 963870385950048390) (lf 846779546229620890) (lf 120960977617050) (lf 3522871)) (node (lf 1035927981531660455) (lf 1630279) (lf 66527500755017) (lf 3424615)) (node (lf 97318524510351) (lf 14027432139) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 43433863553039) (lf 133055537627226) (lf 43433863553039) (lf 43433863553039)) (lf 9002857885867424759956) (lf 14832804051) (lf 8658034801)) (node (lf 12550627467) (lf 68723839311917) (lf 139103053766861) (lf 3522881)) (node (lf 11879653513) (lf 127007486173319) (lf 1117024664621220008) (lf 3285391)) (node (lf 62125695688721) (lf 14027448523) (lf 2007157) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 8855234388183685070992) (lf 114912858316945) (lf 1117027414004367540)) (node (lf 3422740499) (lf 66524816023605) (lf 118761685827734) (lf 3162391)) (node (lf 10335993998) (lf 9298023808194401697948) (lf 1585337443887579216) (lf 3162451)) (node (lf 102266125508746) (lf 14027399305) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 109962438246537) (lf 126456320278586) (lf 109962438246537) (lf 109962438246537)) (lf 102816619602099) (lf 50033618214931) (lf 136905574121656)) (node (lf 116560313417877) (lf 1531963) (lf 51133398278219) (lf 3457327)) (node (lf 56628003266567) (lf 11806492703664705568816) (lf 15638257891) (lf 3539291)) (node (lf 15906349229) (lf 119860593524939) (lf 62129454063665) (lf 1179664))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 1089988771796639890) (lf 139104597410012)) (node (lf 50031738707979) (lf 846779546229620890) (lf 1810525) (lf 3391803)) (node (lf 1384489) (lf 47834057990151) (lf 13282196222757367775272) (lf 3309929)) (node (lf 96218744414351) (lf 15906513101) (lf 1666395641519816786) (lf 1490998))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 11437260579666835947542) (lf 14564368533) (lf 8657969217)) (node (lf 120409073868939) (lf 106115557187765) (lf 139103053652125) (lf 3227973)) (node (lf 15637749897) (lf 1035941177416278150) (lf 6644391979) (lf 3482023)) (node (lf 62126769446929) (lf 13893165199) (lf 68727329415253) (lf 117658213859356)))) (node (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 132505178579089) (lf 66528306077785)) (node (lf 5570453523) (lf 106115288719541) (lf 5973401673) (lf 3178789)) (node (lf 12953297041) (lf 4362592315) (lf 7718363235) (lf 3359063)) (node (lf 4094042157) (lf 8560262142083443769480) (lf 131957301805228) (lf 3219847))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 133603213615283) (lf 12470512451469814947858) (lf 1121530463204868280)) (node (lf 1252030384766599174) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3309873)) (node (lf 100617059377319) (lf 12953526449) (lf 15504007367) (lf 3440993)) (node (lf 26941189349391) (lf 1679437) (lf 13577380161131920359472) (lf 102264245534736))) (node (node (node (lf 95118293049483) (lf 119861129461846) (lf 95118293049483) (lf 95118293049483)) (lf 7852236853) (lf 5973385299) (lf 1056863)) (node (lf 10537361547) (lf 35738222026797) (lf 6241869853) (lf 3522875)) (node (lf 3825606697) (lf 12027736546106405347334) (lf 136904835915945) (lf 3441003)) (node (lf 792729753094504590) (lf 15906480269) (lf 134706483716275) (lf 1753174))) (node (node (node (lf 113809185431687) (lf 136355548954736) (lf 113809185431687) (lf 113809185431687)) (lf 101717107957911) (lf 48934106587159) (lf 3227907)) (node (lf 10478164998020038606868) (lf 139100906021045) (lf 1135028616763637916) (lf 3162439)) (node (lf 3154485291) (lf 5436416071) (lf 199018181902378) (lf 3391859)) (node (lf 97318524526737) (lf 62127843434573) (lf 13724918087124272185396) (lf 133051376877596))))) (node (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 106114751766673) (lf 62127843434513) (lf 136905641320629)) (node (lf 13892706439) (lf 101167352135830) (lf 12617996332616565440534) (lf 3350935)) (node (lf 14832345229) (lf 139101174472885) (lf 6376087639) (lf 3408207)) (node (lf 3959775243) (lf 7047159881) (lf 8389501005) (lf 3277173))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 1080978823225868432) (lf 13872528070710125068344)) (node (lf 14161207443) (lf 136902151184565) (lf 136903762043093) (lf 3326245)) (node (lf 1482925) (lf 4228309039) (lf 57731273482311) (lf 3539287)) (node (lf 12684992683) (lf 5302214667) (lf 1892559) (lf 3359103))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 837769598330101906) (lf 133605361361107) (lf 14020102025498824900668)) (node (lf 14429642887) (lf 103916399648923) (lf 121510733373595) (lf 3408183)) (node (lf 127005875364007) (lf 1745097) (lf 66528037642343) (lf 3342691)) (node (lf 11142112670088899641358) (lf 7315529805) (lf 16175145137) (lf 126453501706256))) (node (node (node (lf 918828892453732493) (lf 138552827412566) (lf 918828892453732493) (lf 918828892453732493)) (lf 12416622741) (lf 5973385237) (lf 8658067569)) (node (lf 120409073885339) (lf 68723570860061) (lf 6241755165) (lf 3440961)) (node (lf 11342766217) (lf 118210990497927) (lf 1117024664621465768) (lf 3244397)) (node (lf 62125695688745) (lf 12322848423588720623630) (lf 134156727763122) (lf 2031736)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 7583965201) (lf 139104933028021)) (node (lf 11879456909) (lf 35737953558581) (lf 118211661586583) (lf 3547567)) (node (lf 1269903) (lf 139100905971869) (lf 12987084340327049003088) (lf 3539279)) (node (lf 102816082649227) (lf 13490512009) (lf 13429788193594314162220) (lf 3375481))) (node (node (node (lf 92368641532038) (lf 113262180548666) (lf 92368641532038) (lf 92368641532038)) (lf 11289668611578937106450) (lf 63228026200147) (lf 136905641107641)) (node (lf 7748434236364146507923) (lf 1116994424628740264) (lf 136354006221000) (lf 3359023)) (node (lf 56628540153895) (lf 96718788228421268288241712) (lf 1612345848116297766) (lf 3440987)) (node (lf 11879686285) (lf 113813212455051) (lf 1974385) (lf 3473791))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 133605361344659) (lf 139104664527037)) (node (lf 1269787) (lf 103366643826858) (lf 120960977551514) (lf 3211577)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 66527500754985) (lf 3457383)) (node (lf 11879702699) (lf 14832738507) (lf 64329148555347) (lf 138548129792016))) (node (node (node (lf 43433863536651) (lf 136354072559706) (lf 43433863536651) (lf 43433863536651)) (lf 1499191) (lf 16443416787) (lf 1056889)) (node (lf 14698111115) (lf 68723839311901) (lf 121510733389981) (lf 3547567)) (node (lf 15637815465) (lf 127008023044231) (lf 7315677259) (lf 3375473)) (node (lf 62126769446957) (lf 114912858300559) (lf 68727597867123) (lf 102265050841116)))) (node (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (lf 8855301943827497320592) (lf 132505178595529) (lf 1135041812513849524)) (node (lf 5570224147) (lf 66524816023593) (lf 118211594469526) (lf 3162395)) (node (lf 1286289) (lf 9298023808194401632412) (lf 1585337443887546448) (lf 3277139)) (node (lf 102266259726474) (lf 15638143177) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 100617462112403) (lf 63227757748243) (lf 136905573990584)) (node (lf 1237015) (lf 33539064487979) (lf 51133398212635) (lf 3506479)) (node (lf 56628540137479) (lf 106115557171377) (lf 128108608643271) (lf 3318163)) (node (lf 8707709976289488486540) (lf 113263389532298) (lf 13577380161132188991568) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 1089990970819895442) (lf 139104597409980)) (node (lf 10404224881745549475850) (lf 102816283967642) (lf 6241869909) (lf 3440955)) (node (lf 3288670247) (lf 56630151012359) (lf 13282196226605859799080) (lf 3342697)) (node (lf 11745452199) (lf 14027432077) (lf 1666395641519816754) (lf 1523770))) (node (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 11437260579666835849238) (lf 16443482325) (lf 1056833)) (node (lf 8043618171440365453450) (lf 106115557187757) (lf 1135028616763703500) (lf 3260741)) (node (lf 8560118009301034123400) (lf 1035945575462789254) (lf 199018853187658) (lf 3506545)) (node (lf 91880723694654925561987088) (lf 936862535504150670) (lf 68727329415221) (lf 119857237147676)))) (node (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 132505178546321) (lf 66528305946681)) (node (lf 12013707411) (lf 136901614297269) (lf 8120901719) (lf 3195173)) (node (lf 12886179984) (lf 4362592311) (lf 194621209362531) (lf 3408215)) (node (lf 3288702989) (lf 1663051) (lf 138554371571884) (lf 3375485))) (node (node (node (lf 2885902347) (lf 113262583201856) (lf 2885902347) (lf 2885902347)) (lf 102816619585683) (lf 12470512453668838203410) (lf 2072701)) (node (lf 12282159251) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 3162419)) (node (lf 96218610196615) (lf 106115490054320) (lf 15504007335) (lf 3473761)) (node (lf 34637904994319) (lf 5436448843) (lf 16175177961) (lf 105562780467216))) (node (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 12416622771) (lf 6241820755) (lf 1056831)) (node (lf 12550643867) (lf 35738222026781) (lf 68725718605853) (lf 3277117)) (node (lf 7046832169) (lf 12027736550504451858438) (lf 136905372803273) (lf 3457387)) (node (lf 1450033) (lf 8707854109071898132620) (lf 134706483585203) (lf 1785946))) (node (node (node (lf 11745239183) (lf 138554572243056) (lf 11745239183) (lf 11745239183)) (lf 101717107859607) (lf 48934106488855) (lf 3260675)) (node (lf 10478164998020038606860) (lf 103916399599773) (lf 1135028616360984732) (lf 3211591)) (node (lf 3959791659) (lf 5973286983) (lf 1941613) (lf 3424627)) (node (lf 106114751783081) (lf 5436465225) (lf 13724936101522781667380) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221e0f681f5100d 0x221c3dc81eb0f7d 0x222628283e4910f 0xe441a5488b8806) (w 0x223e3d48748911b 0x1f82448c7950d65 0x1ea437148938a8e 0x1bb634786ec912b)) (q (w 0x12c244bc7950f25 0x1ea435748998722 0xc8418f88029137 0x227e3ca873c913b) (w 0x189c28b87938f26 0x228e2a386229143 0x229634887a70cc5 0x1e9a453c7a90e71))) (q (q (w 0x198c39c88a98f52 0x1b4a456c5171157 0x22be39c86d38f52 0x22c6439840f0f8d) (w 0x14cc459c68b0e9d 0x22a6454878e916b 0x1aba45bc8a30cc6 0xa3414346af912a)) (q (w 0x22ee02880089173 0x1e9c45ec7a90edd 0x105420c834a917f 0x230e1ef834a9183) (w 0x145a462c0550011 0x4cc0e148c78e72 0x232e44d876e9193 0x1fea466c1eb0669)))) (q (q (q (w 0x198a467c86b09ba 0xb7c3fd48d18f62 0x2356192880691a7 0x201246bc1830389) (w 0x1f7246cc321063a 0x18842de48db893e 0x1dbc19a851711bb 0x2246fc6e30e72)) (q (w 0x1e6c35f48e1848a 0x8c609082310d3a 0x9ca35fc0c90229 0xb8419748e38526) (w 0x239e134861891cb 0x1252474c01b0065 0x1d22475c3890722 0x150424a4749917a))) (q (q (w 0x23b612f8246917b 0x23be0d381ab0cad 0x482478c6d30dc5 0x179a479c6810d46) (w 0x1bdc1a148f58c06 0x63c00446f78d02 0xb44169823f11ef 0x1e843d1873a91f3)) (q (w 0x23f62af863291f7 0x23fe40180891039 0xcca480c6910f3d 0x1d0c3a04903863a) (w 0x1454483c6eb120b 0x1c2e3ba870a9213 0x1adc386c7430e19 0x243618381289217))))) (q (q (q (q (w 0x22487c6890d91 0x1caa488c0e301ca 0x245639c89138f52 0x1b5248bc68d0db5) (w 0x245c39949198f46 0x246e33b882c922f 0x1e7a48ec6771085 0x374004491f9226)) (q (w 0xd0c34386fa9243 0x112c00449238d4e 0x1eb63d68662924b 0x249e27683ad099d) (w 0x1ad2494c4490921 0x20c004492b8d16 0x20fc2d58806925b 0x24c60778008925f))) (q (q (w 0x1ea4362493381d6 0x24d63ca87208d8b 0x1eba38ec7a90e39 0x1ad633186b50eea) (w 0x1a3c35c4937838e 0x24e649a87088d73 0x20a249dc4ed0695 0x1ce240fc81f093e)) (q (w 0x1e8c3d0493d8e3a 0x25060b48128927f 0x484367879d0d3d 0x1a343a085149287) (w 0x25160fd81288d1b 0x1a8c11986810d81 0x1a0637883428467 0x1a1e09086870d4d)))) (q (q (q (w 0x9661a182590df6 0x18da351c3b3099d 0x7fc4a246a78c06 0xcfc0d282ce928b) (w 0x181c4a0494785ee 0x4824a0c6370c76 0xbe4168469f8d3e 0x252e02782d69293)) (q (w 0x4524a6c9070665 0x112c249494f81e2 0x254e074800892a3 0x20408a495581da) (w 0x20fa4acc0ed12af 0xc9c403495b925a 0x20fc40d8089100f 0xc8418f88fe92bb))) (q (q (w 0x22408a48ff92ba 0x257e10287e292bb 0x14624b0c2410fc9 0xecc004496391f6) (w 0x259e28e87e092cb 0x1f6a4b4c6030bc9 0x8fc004496b8a0a 0x25be075800892db)) (q (w 0x1c124b8c0a712c9 0x25ce39c87058f52 0x1e8c396497587d2 0x212a4bbc71f0e5b) (w 0x21fa4bcc66b0cca 0x14c24bdc8790ab2 0x81443f497d8e9a 0x180c319497f902e)))))) (q (q (q (q (q (w 0x1a26344897c9303 0x25f633b866f1095 0x1b224c1c8b30e45 0x98414246c99122) (w 0x132a448c94503a6 0x10cc43449858766 0xb7c400498790ea 0x22543d3498985c2)) (q (w 0xbbc44ac6630666 0x20d416f87f89317 0x210c2198848931b 0x26462a38530931f) (w 0x213a4c9c7490b79 0xa6a4cac48507d2 0x111424949439286 0x1ec63a187b0888b))) (q (q (w 0x265e339866f10f9 0x266617a8235059d 0x20524cdc68b0ee5 0x109a4cec80b093e) (w 0x1d62213c3470692 0x60c15f47598f52 0xab24d0c2e7133f 0xaba156c2b1024a)) (q (w 0xcd2158c123024e 0x10a426949a383d2 0x2a412549a5873e 0x1dfa4d3c2cf05a6) (w 0x26ae36b89a98f2a 0xeda3d4c7a90ef5 0x26b626684d3079e 0x8fc16849af8112)))) (q (q (q (w 0x26ce0b2814c9363 0x21a24dac36b0055 0x1b1a4dbc8210266 0x13fa4dcc77d0f46) (w 0x24043bd49bb87a6 0x2406043892c8ef7 0x224dec78f0c51 0x14624dfc0c70182)) (q (w 0x31c49848af915e 0x99416849c18146 0x24fc3c849c384be 0x27160d281288f23) (w 0xb5c4e3c1a70325 0x1e6c33c49c985a2 0x484000869d1397 0x273e0be8185139b))) (q (q (w 0x3c44aa80790f89 0x274e3d1877c93a3 0x27562eb87a90f1d 0x1d2a4ebc1830391) (w 0x24ecc77d0f46 0x2233cc67b0cf2 0x276e062867b817e 0x1ac24eec5ef0bb1)) (q (w 0x1b5636a89df8f46 0xafa4f0c2930fcd 0xe5401a49e391e2 0xcfa1cac14d136a) (w 0x49410689e58632 0x60c40a49e78246 0x60c3eb48159076 0x27ae07884cc93d3))))) (q (q (q (q (w 0x92a4f6c5010fbd 0x105c1a549ef84c2 0x1a3e34786dc882f 0x45236ec5ef0c91) (w 0x4cc29949f1816e 0x27d6369879e93e7 0x17624fbc68b0d95 0x7b42de49f99372)) (q (w 0x27f632e89fb881e 0x1ba24ffc5470c51 0x17b432a468b8d16 0x58c0b689b49403) (w 0x280e17e812882db 0x1962345c68b0ee5 0x16f23b9c5ed05b2 0x2140044a05881e))) (q (q (w 0x24ee275893a940f 0x9c0044a098996 0x283623986149417 0x1df2507c2630cb1) (w 0xc04094477d93be 0x2802508c2fd13bf 0x1d7a500c5d50afe 0x15f436c8a138eea)) (q (w 0x196c1358654942b 0x1d3e4fb874e942f 0x196c32a826b0c29 0x286611482bc93ef) (w 0x1d6a50dc1830af5 0x2876363875b8f46 0x92a50fc46f08a9 0x15fc32d4a2184c6)))) (q (q (q (w 0x1dfc3ca875c9447 0x28962ea85770eff 0x712513c68f0575 0x4cc13948cb9196) (w 0x28ae23b865a9453 0x1bc438ac79b0e29 0x28be2f7885a945b 0x19624b7c96f10dd)) (q (w 0x7a43e44a3185f2 0x6e40f58a339022 0x28ce4438a32946b 0xa1a51bc5810c95) (w 0x18642f24a39843a 0x99c23a80b49477 0xe2c1ba40af815e 0x99e24b8493016b))) (q (q (w 0x16ea51ec44909a5 0x1e543a64a3f8b02 0x1e5612682868e9b 0x125a520c2e70fe1) (w 0xd2a521c0250052 0xa41fb4a4588e2 0x21c4ad4a478042 0xeb41a5495b907e)) (q (w 0x11cc1cc834a9493 0x29360d683129497 0x70a527c36b092d 0x48c15946c98d92) (w 0x294e236834a94a3 0x18cc31d82690c2d 0x864091821694ab 0x8660d381dc842f))))))) (q (q (q (q (q (q (w 0x15da52bc51d1089 0x1d3c13b4a019402 0x29662f686328e9f 0x97c1554a5b8a8a) (w 0x18dc0b9856894bb 0x6d42ce4a5f8c66 0x53a530c6550cb2 0x29961438a6382ca)) (q (w 0x1e7c3254a678516 0x272c37846918d22 0x1482378c3430002 0x89c4e649cb8b52) (w 0x264c2974a69843e 0x18624c9c5470266 0x1792535c65104d6 0x19744c94a6d9396))) (q (q (w 0x29be28d85e49327 0xb5a538c2410515 0xbdc1694a738482 0x248e491812094eb) (w 0x196a53bc5a10a41 0x11cc32a4a7985b2 0x29f6301865494f7 0x168c3e081e91011)) (q (w 0x1b2413c4a7f9466 0x1f82364c1330cc2 0x9ac18d4a818266 0x29c0664a838ca2) (w 0x19a433b884c950b 0xdce1c58372950f 0x13f24a6c94d0a25 0x145a27dc4fb0692)))) (q (q (q (w 0x1d0c3bb44fd881e 0x2a2e0b281289513 0x178a546c4490925 0x111c2668a8f88ee) (w 0x158c25486329523 0x18cc0b986369527 0x125c1c58492952b 0x8ce1198120952f)) (q (w 0x2a661e983db0121 0x2a6e26983cf0999 0x251254ec2410bd5 0x8dc1434a9f853a) (w 0x198c45486269543 0x144a551c5ef1153 0x1cb43d54aa59156 0x2aa633184bb154f))) (q (q (w 0x2aae280866909b6 0xe861d083a50de1 0x13342658055076d 0x2ab60da8128874b) (w 0x2abe33582ef0661 0x2ac613185df0c29 0x1caa559c0f105a1 0x15da348c4bb0d22)) (q (w 0x24f428b472b8b02 0x10ac3784ab5890a 0x1dd4398442b886a 0xe8c2be84bb0ebe) (w 0x98c13582ce886b 0x1dd61b484968ebf 0x144a55bc4db097d 0x1e0a55cc4bd122a))))) (q (q (q (q (w 0x2aee39985d50e86 0x16e23a0ca890e81 0x9042f24a8983e6 0x1e7439484a4957b) (w 0x16da252c3430de6 0x2a22394c5490816 0x25cc1f24a898aa2 0xb641694abf8a2e)) (q (w 0x2b0e15481289583 0x1c86390889f0a25 0x2a9244fc4030b6d 0xffc28b4ac589ba) (w 0x198c3d88724958f 0x2b263d586628f63 0x2a92565c4e91549 0x1e8c3d54acd89b6))) (q (q (w 0x19143d0c6630f42 0x1bee37d83428f47 0x4a23d5c2a10251 0x1e7c3234acf8282) (w 0x1e9c453850e95a3 0x1c963a187248f4f 0x1eca453c0590011 0x198c1618ad38d1e)) (q (w 0x1b3637786cc95ab 0x1bbe33182750f66 0x2b5e24880270925 0x124256cc2e70579) (w 0x16ea56dcad706ea 0x940a74add8806 0x2b86142828715bf 0xa14143812515bd)))) (q (q (q (w 0x145256fc8e70c32 0x96c2ff4ae3922a 0x2b9e2378a5e95cb 0x4a245fc8bf0cc5) (w 0x151c2964ae9854a 0x2bb60b5828895d7 0x2bbe39e89350905 0xa1a578c2a10509)) (q (w 0x8e42f24af3814e 0x1bd41a14af58c0e 0x2bde2ac86328deb 0x15a257cc62f050d) (w 0x17b43244afb82d2 0x2bfe258849295fb 0x186237cc6f90685 0x2c062f185eb04c6))) (q (q (w 0x17f2581c7930c45 0x56c2ab4b058f12 0x198a0adc52d0a66 0x25cc28a47a78f4e) (w 0x28b41a14b0787ce 0x25d64ba8516945b 0x134a399c7430e65 0x2b4c3314b0981ea)) (q (w 0x82c0944ad3857a 0xb6419f4b0b841e 0x198c55384bc961b 0x2c3e0b9833e954f) (w 0x222a588c35307c9 0x2940044b1386a6 0x2c5e1b48490962b 0xa2a58cc12b0a5d)))))) (q (q (q (q (q (w 0x941424a6394c6 0xa8c31b4b1b850e 0x59e0b388e8963b 0x29aa474c3291465) (w 0x19b44514a3388ee 0x29ae1948a7e9147 0x239253fc501156d 0xc7c47148e5863a)) (q (w 0x13f633984fc91c7 0x253255ac5031569 0x141455f494d8cee 0x2afe2808acc956f) (w 0x262a55cc5011571 0x19c446f498b8cd6 0x1a0e341800091bf 0x2342c6850001))) (q (q (w 0x19fc000467d8cfa 0x19fe34e81208003 0x48234ec6a10241 0x1bcc1a141218d4a) (w 0x1a863d986628687 0x1a6a331c7af0cc5 0x1e6c37e469b8e86 0x1a563cd86948d4b)) (q (w 0x1aa234bc79b0d2d 0x1e6c35646a98f36 0x1a7e3ce869e8d5b 0x19f21a1c79d0685) (w 0x1e3434e467d8f1a 0x1bce3c686f48d3b 0x1c62000c76d0001 0x1cdc34146f58e6e)))) (q (q (q (w 0x1be639b86f88d07 0x1b42361c6e10d85 0x1b8434246d18dc2 0x1b862378ab08d0b) (w 0x224237ec66b11c9 0xc944d04337866e 0x1cde3348abe8e33 0x1c1a3a1c3a31621)) (q (w 0x34456c476d8e5a 0x1e6e13e88ec8f1b 0xa2a3cec9f50c8d 0xb7c19847af8042) (w 0x22461c189228f67 0x23962a6854f1245 0x299a4d0c0530325 0xb42558c005014e))) (q (q (w 0x2ac4e449c7938e 0x22943714abf800e 0x2b6645f85ba959b 0x16ea588c2b90af5) (w 0x8340944b1f8d16 0x2c8e1d884ce9643 0x2a3a592c93907d5 0x11bc2f54a8f88da)) (q (w 0x25dc2604b278bca 0x2cae06f82d09653 0x22596c2ed0d0d 0x247c25f4b2f81da) (w 0x2cce0a480089663 0x114a59ac72d1591 0x2b42294b37814e 0x2cee28d85ea9673))))) (q (q (q (q (w 0xcca59ec04f0325 0x2b3419a4b1f963e 0x2d0600280f6967f 0x87459dc4291675) (w 0x2d160bf89229687 0xa1a537c21d14dd 0x225a3c243017e 0x87445c4b49818a)) (q (w 0x2d3617c865a9697 0x120a56cc58115b1 0xdbc0044b4f8852 0x2d4e0b1828496a3) (w 0x178a5aac4290999 0x271c5394b578bda 0xdbc24b49c78482 0x17544d4870896b3))) (q (q (w 0x1ac1ab83e896b7 0x2d7e21c83a096bb 0x1d2a3b6c76d0975 0x1e7c324474b927e) (w 0x16041d1869096c3 0x12ec39987508d23 0x2d8e1d183530a5a 0xcc2561c2a71585)) (q (w 0x15bc3224b65959a 0x15be49f84bb0baa 0x225b3c46f0cb1 0x1d525b4c07900ea) (w 0x1a143ab47558df2 0x1da637c876896d7 0x1d4e34f87530aa5 0x12042bb8a130e45)))) (q (q (q (w 0x10cc1d183530a3a 0x16342c5892296db 0x2dbe45f85b68b1b 0x29825b8c5810b6d) (w 0x183432a4b738c1a 0x2dde214849296eb 0x2de619a868b0b79 0xb42558c0ad1561)) (q (w 0x12ea5bdc0cf043a 0xd3424b4abb9576 0x10f6516843c96fb 0x2dfe21483a30975) (w 0xd7a554c3a31551 0x2414287435f8022 0x1e9e20187a69703 0x2e0e27984f50695))) (q (q (w 0x1daa5c2c3490961 0xe8c55b4b878d0e 0x29ee2388a7a9713 0x15442de815d0c49) (w 0x2e362c086449717 0xd345c7c4290921 0x115a445c88b0976 0x2e4624a8491014e)) (q (w 0xd7e1f3835f07c9 0xd54242800d07d5 0x2b96572862886ab 0x2e4e30484430bc5) (w 0x1792572cae50c45 0xf041f24b958c16 0x343424b97878a 0x1a161f483e5007a)))))))) (q (q (q (q (q (q (q (w 0x12042428097087d 0x10fc342871a9733 0x10fe2408485012e 0x4a25cdc3d1076d) (w 0x11bc4fb4b9d8472 0x28b45cc4b9f8caa 0x2e8e05380089743 0x10ea5d2c4290bc5)) (q (w 0x2e9e2eb85d5013a 0x12c25acc0cb16b1 0x125c2398ba98716 0x15da5d5c0c30bce) (w 0x1d5a1e0c3cb0782 0x1e40044bad8d0e 0x2d5e2148b56975f 0x2ec632488fb0a25))) (q (q (w 0x4a25d9c5ef1719 0xc040c94bb584c6 0xbe41694bb785ae 0x2bbe57785129773) (w 0xb4a5ddc36f0929 0x2e125dec2d713de 0x87413a4b85868a 0x2f063718334977f)) (q (w 0x11525e1c0e505a5 0xa1a5e2c4cf0156 0x2b344814bc78152 0xd4c2404bc985c2) (w 0x2f3630f86489797 0x115455fc0ad157d 0x162e2c585b6979f 0x2ac5e8c3b7099d)))) (q (q (q (w 0x2f4e1d28455000e 0xa12545c2651515 0x1dcc1984bd58482 0x31c5dd47739152) (w 0x2f66063849497af 0x23425edc3670929 0x2f76201868d8d1a 0x192a5efc2a3067d)) (q (w 0xb9c28a88fb91f6 0x164432a4be189d2 0x10a41cf8a0097c7 0x932500c4cd099e) (w 0x2f96145828904be 0x18da5f3c0c50292 0x129c1a54be98932 0x32c5dd4beb8952))) (q (q (w 0x11c41e9888c97db 0xd1c2af8a54911b 0x2fc630b863697df 0xcc25e2cbc50995) (w 0xb844814bf385c2 0x59413f814a97eb 0x52e24a8543004a 0x2fde307829f0c69)) (q (w 0x52e1b2814b0c75 0x2fe630782fd0cb1 0x62633f86ad0311 0x1ab63d689a90ba9) (w 0xa2a5fdc9b10011 0x15142984bfd847e 0x191452d85b697ff 0x1cec49f873f1336))))) (q (q (q (q (w 0x300614f863694b7 0x196a601c26b0c2d 0xa9431d4c058622 0x18ea604c55d180f) (w 0x183c0944c0b82d6 0x15a40928616981b 0x2d7e2178b5e981f 0x50c608c2350251)) (q (w 0x2f2e2198bca9827 0x2be42f247b18f62 0x30063038c0095f3 0x172a60aca950251) (w 0x16562ca8c178416 0x222a60cc1b50cb1 0x132a445c7051226 0x29f260dc3d907a2))) (q (q (w 0xd242554c1d89da 0x306c5f54c1f868a 0xf4c1a54c218892 0x309612082d09847) (w 0x179a5b8c40316e1 0x3072613c607047a 0x13e260ecbeb1842 0x180c53e86570606)) (q (w 0x30a62c986569843 0x30ae1a5859114f9 0x1792616c4471276 0xcfa59cc5e31672) (w 0x9045704c2f85ee 0x30ce05680089863 0x14b261ac16f0ad1 0x18da61bc34d0a3a)))) (q (q (q (w 0x1a7c35d46118c22 0x183452f41f983f2 0x15640a746bb868e 0x2dcc1a54c398ac2) (w 0x24ec5ba834a96e7 0x30ee207851496eb 0x17b431cc28d0c71 0x30fe13582d0987b)) (q (w 0xd72620c7410b75 0xd762418481002a 0xd861a383611721 0xd6a3c9c7930a25) (w 0x14bc1a180170dfe 0x310e1a186fe802f 0x13e2486c30b1219 0x7cc3434c45868e))) (q (q (w 0x4bc2974c4783de 0x944118412f8a9e 0x2c1637c8b048a9f 0x2d3a624c3cf1489) (w 0x11945824b4f816e 0x30c2494c4b84ba 0x18142f14c4d889a 0x312c3224c4f8886)) (q (w 0x10541a54c4b8c96 0x104e209841698a3 0x10f220bc44d0925 0xf3c529443d88ba) (w 0x1b06360822e94a7 0x145a629c6f90f11 0x145a62ac5b70e82 0x61c2be4c57893e)))))) (q (q (q (q (q (w 0x316e235845698b3 0xda424a80a7162d 0x2c0e581851698bb 0x27da62fc7250f05) (w 0x18d2630c3490b22 0x1672631c55d054a 0x16d419a4c658692 0x225c37185170c52)) (q (w 0x23443d688a5120a 0x31a63a085bc98cf 0x120a635c40f09fa 0x10cc2404c6d8866) (w 0x31c62a385bc98df 0xafa639c8e105a1 0x8741424c75922e 0x8bc36186fa98ef))) (q (q (w 0x19544468632845f 0x31e638687608d87 0xafa63dc2091641 0x164c5614c7d8d1e) (w 0x320623583a498ff 0x195a641c2a90c75 0x23ec2894c858362 0xbd409448fb89d2)) (q (w 0x32262398616990f 0x310427e4c8b8c6a 0x13a45d84c41881e 0x17ec2fc858c9763) (w 0x24fc32f8bb28b1b 0x34425e45f98e76 0x32360128ba29767 0x962647c36b0929)))) (q (q (q (w 0x5740cf83c908ce 0x134a07ec0ff01fa 0x3fe225849707e2 0x67e26d890917e9) (w 0x28fa12cc2e70c95 0x5434143c98d16 0x2426250892288cf 0xbee17f82fb0251)) (q (w 0x324614a82eb0661 0x324e0f081e30cfd 0x48264ac3c70b1d 0x134a64bc1e103c6) (w 0x98416b4c9981e2 0x39c1694c9b85a6 0x327e26e8ab8993b 0x3286239846b0bc5))) (q (q (w 0x4a2651c30305a5 0x188a182c3050612 0x26fc24b4ca58bde 0x329e2358452937f) (w 0x2cda654c8970c45 0x101455b4b3788d6 0xd4c5928bca9957 0x10cc5948bca964b)) (q (w 0x13044bb84809653 0x32b611e82ce92ef 0x12ba657c97307cd 0x2b92256c4ad068e) (w 0x1d0c21f44af98a6 0x10fe38e87050a16 0x196a572c24505a1 0x181c2f24cb18362))))) (q (q (q (q (w 0x18743224cb3847a 0x32de17b8c86996b 0x32e616980a9059d 0xe7265dc1ed0389) (w 0x134c1db83f107de 0xfbe266893b09da 0x28da1f8c1710069 0x27d6173871913ea)) (q (w 0x32f61b5807d07ed 0x28da65fc93b0999 0x297a4b1c40f12c6 0x175252aca55181e) (w 0x1a7438049d993b2 0x17544dc82768d3b 0x18cc31d85ed051a 0x124464684948e03))) (q (q (w 0x303e35c81c49373 0x232e51f81831195 0x4521e6c3cd0841 0x240a646c0c101d6) (w 0x98418d49e393c6 0xb5a661c1ad1983 0x316c24a4cc58502 0x133c2368c22998f)) (q (w 0x98c1234c2389a6 0x4a2664c5eb0bc6 0xcf408f4ccb8356 0x333e2258266999b) (w 0x17aa668c4490bd5 0x334e22485e304c6 0x112466982470bd5 0x335e1b384b099ab)))) (q (q (q (w 0x2fd266cc18f1779 0x19a1e4c1f50792 0x16ac4b54067820e 0x293c2358494820f) (w 0xbd41254cdb86d6 0xaea66ec2d305ae 0xa7412646d58daa 0xd2a66fc28b0512)) (q (w 0x5943ca4ce186ca 0x1e565f2814f024a 0x338e28089330fbd 0x339609a812d1399) (w 0x339e51f87410a31 0x196432b83d909f1 0x33ae2f282c719d3 0x60c2b885d51071))) (q (q (w 0xafc4d585d499db 0x209e40c882719df 0x19840e181330a52 0xd6c2718c4299e3) (w 0x4cc48285330a32 0x33b440c87ef0f06 0x22cc67881830ae2 0x17521adc65d1256)) (q (w 0x1e0e41c85198a3a 0x1e046768c43857e 0x16ec2a4835b0db2 0x7b4330865d13fa) (w 0x70c099881886b7 0x1a3c35c8661057e 0x27f40c1878293fb 0xd6c3bc876f0f52))))))) (q (q (q (q (q (q (w 0x26ac2ec435b83da 0x17544d582bc8f07 0x20144d5c51d0452 0x1eea401c8031026) (w 0xd6c3e587bd1356 0x18bc12682871006 0x27dc16c826b0bda 0x10541ea865b0caa)) (q (w 0xf84330834b077a 0xd21adc3f90932 0x53418b89b50236 0xe520a6c125024e) (w 0xc5418c811b0246 0x314408f414d829a 0x23ac14384b10546 0x1b8c369899e9007))) (q (q (w 0x267e4c481eb1206 0x267a4d5c4e913e9 0x18d24cfc6610cba 0xa8c57d824d04c6) (w 0x23ac2588be51006 0x5b4154833e9007 0x12c4401814d072a 0x168c628899f0fb2)) (q (w 0xfdc475835b0b4e 0x38422484c50992 0x293c21489ed01e2 0x2c66d836b092a) (w 0x33c0868ce3000a 0x1ef20a6c10708f6 0x13a420a8ce703da 0x5343f7883d0696)))) (q (q (q (w 0xd6c1fc84990cba 0x131426483f711d6 0x27b407880e10892 0xdac24a8a4f0852) (w 0x338c002800b19b6 0x41c23d80cf021a 0x258c20a87b8829b 0x201417384e90696)) (q (w 0xd6c0a687eb102e 0x33c23d81070cba 0x10a466d800b000a 0x38407884950932) (w 0xfdc47584c50892 0xdac52789ed0992 0x17620a6c10d19c6 0xa1c4d488230452))) (q (q (w 0x18bc15f824d0dae 0x27dc16c85ed04d6 0x26ac43c865b0caa 0x1fe41a5818307aa) (w 0x5344078875106a 0x33c08386610cba 0x10a424a8cdb000a 0x131422480e101e2)) (q (w 0x13241fb88eb0b4e 0x338c1b58a4f13da 0x17b4677414d821a 0x198432d865505b2) (w 0x13a4457871882db 0x14741ea816d10fe 0x21ec41b834b0306 0x53443988110ff6))))) (q (q (q (q (w 0x169c1fb83f911d6 0x112426484c50b46 0x19744f680f101c2 0x10a466d80cf020e) (w 0xdac24a8499149e 0x1a4a0a6c10d19c6 0x28da039c0730cfa 0x7ac19986e5127e)) (q (w 0x5e410e86c882db 0xb843eb82d305a2 0x19740f5816d05b2 0x26ec1fb416d8cc2) (w 0x133c269848f0882 0x31c060811912ca 0xd6e4f6814d022a 0x133c26a816d0fa5))) (q (q (w 0xd6c3ec80090766 0x30406389ed0fd2 0x5340838115016e 0x5b60a686bf0faa) (w 0xd6e0a686bf0fa9 0x264a1cac9d30bb1 0x1c043da87e703da 0x24ec28e83930832)) (q (w 0xfe433081330fca 0xfdc05b81070fa6 0x134c214848b091e 0x5341d98a3d099e) (w 0x70a083c35b02da 0x41c4f6416d8d72 0x41e06080c70012 0x4521adc22904e5)))) (q (q (q (w 0x195a083c14d020e 0x169c3f0414d84c6 0x1abc0e14107820e 0x106628e8a14882b) (w 0x1f8a32ec209185d 0x1252083c1070b46 0x25aa349c397071a 0xb9c3fd4107820e)) (q (w 0x99419c82aa8d5f 0x300a364c637152a 0x8c05a46e58ca2 0x2f9205ac4970926) (w 0x72238cc7950042 0x17cc49146d58daa 0x13c0cb48038be2 0x205e3498564900b))) (q (q (w 0x44408780ff1201 0x1f744f6810712d6 0x29c08a41078a06 0x13c426748af81d6) (w 0x1c066496b81c2 0x2edc16849938006 0x115423684ce933f 0x26d61d989ab9612)) (q (w 0x16724ddc9db0229 0x27b619f86570362 0x70c15d812b18ed 0x2c524fac6b90d1e) (w 0x27de1448285018a 0x11523c8c7910c8d 0x14842f249fd88da 0xd2c2238cbe942b)))))) (q (q (q (q (q (w 0x13ac5b38cbe9613 0x58c4f24b67868e 0x3140a781250246 0xaea4f2c287050a) (w 0x2ede191821f05c6 0x191a628c38d06ed 0xe2c1bb4ce38b02 0x33b628e85d686ef)) (q (w 0x133a677c6031579 0x7ac3ec4cf1858e 0x33d61a983e899e7 0x16f267bc4030f81) (w 0x1ad40e44cf9880e 0x2274403881a8d6b 0x19cc2018c54900f 0x24de0998936913b))) (q (q (w 0x145a62ac3270fa9 0x33ee3398403195e 0x33f643f8acb0ff5 0x1fa2514ca290fa5) (w 0x34063ef8cff89b6 0x1ed2681c16b0c69 0x199c2db4d05881e 0x342620183e69a0f)) (q (w 0xb4a44fc673113d 0x1a243844d0b81e2 0x1a82344c3531626 0x34361708a27944e) (w 0x197c26e8ae3097d 0x13545a64d0f8cc2 0x69c0ca4d118afe 0x345607882d69a27)))) (q (q (q (w 0x5460ee85a902a1 0x2ae268bc49f1571 0x11b422b4d198866 0x2cc451b4d1b898a) (w 0x2cc6330865f0746 0x18924eac9d50c49 0x4a23c8c65f0f22 0x151c3c84d1d8316)) (q (w 0x2c9c47347918b02 0x101468748e78bca 0x2045034d1f8746 0x34860688d1e940f) (w 0x53a3c9c7930c4d 0x2c1a691c0210112 0x198432f84050746 0x235646a882c960f))) (q (q (w 0x349642283531081 0x345a693c265059d 0x1cc268bc65f0866 0xc044d34d29916a) (w 0x34b623684529a57 0x1672515ca2b0c29 0x195c0c983d90b4a 0x64a697c8ef0cb2)) (q (w 0x6ac2ce8d318b4a 0x34bc1a484770cb6 0x306660c86549a67 0x203269ac4dd160d) (w 0x34de26a84dd099e 0x772693c25f1a4d 0x184a69cc16b02ca 0x103c42a46139456))))) (q (q (q (q (w 0x13744004a2b880a 0x347c4194d3b89b6 0x34f641787bd0fde 0x34fe06780ed01de) (w 0x33c07480eb1a79 0x1f5a69ecd3f0012 0x4a269fc7d3064a 0xc743eb4d41853a)) (q (w 0x35162d583749a87 0xe2c054828b028e 0x2405584970926 0x33dc28b4d478192) (w 0x33de330865f09fa 0x198432f81ed1881 0x352e2a08a669a93 0x125c054828b1a8e))) (q (q (w 0x351e06480090156 0x353605a81470115 0x1f4a691c7751a45 0x197c64f4d4f864a) (w 0x350e6a187d8993f 0x125445e8d45029d 0x11ac2584d4591d6 0x22726a2c8eb1a8a)) (q (w 0x1fec3f98d518a8e 0x21a26a9c7ff0ff2 0x21bc428886b1aa2 0x35463308d53193e) (w 0x354e06781470b4a 0xc944068c9f0fd5 0x6dc2bf8d531a7a 0x126424483f70252)))) (q (q (q (w 0x3bc02380dd019e 0x1540b28d450852 0x11e064804d00a6 0x14542a3840310b1) (w 0x244c45987390a62 0x198432f84bd0e62 0x35163e887df09ba 0x16ac2d287e10fc6)) (q (w 0x12541a68d3f028e 0x3740678429008e 0xa74151812b01de 0x350c19c811b067a) (w 0x99a023c0c91a8e 0x352c06481470b56 0x32413d8047092e 0x235646c88d4808f))) (q (q (w 0xcf409481fd023d 0x34fc46ccd3903ba 0x374023828b04be 0x3246a3804d00a6) (w 0x136349856a808f 0x198432f840512e9 0x2b40ed828a92eb 0x22406485a9016a)) (q (w 0x1afc04080090d7e 0xa2a023cd3f008e 0x2354159814504be 0x2140ca81dc9a87) (w 0xa840b5816511aa 0x335a6a3c0030246 0x178c249849708e6 0x45407b89cb0892))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c0028003010a 0x337c3eb8119064a 0x140648d471a86 0x51469f4cd7808e) (w 0xfc266bc04719ae 0x337e24a802b0952 0xeec0d584251185 0x272c2d58c4f032a)) (q (w 0x230a69fc1dd0b4a 0x6c44e58c4f0776 0xd9c69f821b084a 0x337c08280e10202) (w 0x21408a8003023e 0x124c31785e28203 0x3dc08b81008437 0x16ac4e5821b0892))) (q (q (w 0x2145f281150b4a 0x335c15188d5028a 0x11c00180051a8e 0x2c1c3dd40478192) (w 0x13743f74101903a 0x12641a689749187 0x1f5266bc493092e 0x1f5c0238d3f8646)) (q (w 0x351e38283e69a87 0x147a6a5c5a904cd 0xf926a9c6870e8e 0x11341334d558746) (w 0x356669c81509aaf 0xaac12f82650599 0x356e69c8151067a 0x3240868009031e)))) (q (q (q (w 0x35765038d43018e 0x357e5218029198d 0x343e1d184031a1d 0x210c3f8883f108e) (w 0x208468788249ac3 0x358418f881d0fda 0x3c406785ab0b4a 0x281c6ae811501be)) (q (w 0x46c3da4d0f9a86 0x4a2687cd0f1ac3 0xb2c46c4d6383fa 0x240a2828b04be) (w 0x45407680df1a1e 0x23666a18a071aba 0x1ed2057c0af0925 0x3a4060811500fe))) (q (q (w 0x45246ccd4311b2 0x3232687c0c7010a 0x343c004844b135e 0x4524d7c18f01e2) (w 0x343c00480c103b2 0x402646cd43031e 0x1fb4410882b09d2 0x136c58387da8203)) (q (w 0x35960a2828a9abb 0x1254015839907e1 0x2b5c24c8ab687e3 0x1c1c39684c10852) (w 0x198432f83a307ca 0xd343ef87db1456 0x16942d581d707e2 0x347c40e43f1811a))))) (q (q (q (q (w 0x236255bc7ed1042 0x246a189af07e2 0x33c087810d01d2 0xfc66a1818f191a) (w 0x3b404086bf1ab5 0x37c08f4c8d8006 0x236404680091a1e 0x356e6a183f1191a)) (q (w 0x24042814503b9 0x200426d8ab89acf 0x35a63ef8c9f0cbe 0x35ae4288c9f0fe5) (w 0x92c3178ceb1ad1 0x10a424c846b055e 0xa44dc8d27059e 0x33c07889cb1486))) (q (q (w 0x2146878d3903ba 0xcf46b383390232 0xfc46a18c8d1ab6 0x356408782d29ad3) (w 0xcf419c8d671ad2 0x350c1f88c8d1ab6 0xfc419c8cb89ab3 0x23fa6adcd591a86)) (q (w 0x2ff247fc06919ae 0x23447f80051a9a 0x2241f88c8d11b2 0x3046a180e9022a) (w 0xb5a46ccd5b1ab2 0x3a446c88ff815a 0xfc66a183f11ab2 0x1f4c46cc3210fb1)))) (q (q (q (w 0x226acc3f1191b 0xa2a6adc04f0046 0x3b416580091486 0x32424b8d5b0d7e) (w 0x348c08b8d4c9ab7 0x2ff4057811502ca 0x1400380e9047e 0x402057c0c91ab6)) (q (w 0x1f4c19387bb00da 0x169c29f8d6b19d6 0x115c0048cdf1366 0xa8c06780e9021e) (w 0x11ac24c84290236 0x356424584890c5e 0x350c0768d4307e2 0x1fac69b8b069367))) (q (q (w 0xc9c3dc880d1012 0x21c47783bb0202 0x2afc02780690012 0x18bc4d9811505a6) (w 0x2b0c1518d430916 0x356419c811b07e2 0x26ce01181148203 0x2afc00480c7092a)) (q (w 0x1faa691c2d3031a 0x1ee440688091a3e 0xc9c55b87ba9a6f 0x1254004836b1a6e) (w 0x33c08680ed01d2 0xa8c6a181011a46 0xce408d83f11586 0x92c16841019ab2)))))) (q (q (q (q (q (w 0x3c42258449156f 0xa9c1518d430202 0x452080cd590672 0xdac1fa8d23962a) (w 0x353604581149a6f 0x31c4d94d5b962a 0x26fc69b8d5b1367 0x350c16982d1031a)) (q (w 0xce408d83f11586 0x335a4dfc1011ab2 0xc9c3dd881d00da 0x3a40048a4f0fa6) (w 0x4044df810d01da 0x35641518d430236 0x4066ac811907e2 0xd141a4845715fd))) (q (q (w 0x19843b683ea937f 0x357442d476d8746 0x1db669d876d0f82 0x24076818d05a5) (w 0x2bfe6ac83391a86 0x20824e1c9c3156d 0x350255bc80d064e 0x31543e94cd78542)) (q (w 0x2bfc66b83f11a6f 0x3a44d84aff9ab2 0xfc46a18aff1a6e 0x1f4a4d8cd590672) (w 0x5242904aff87e2 0x335e1208a7111ce 0x290c01480f1198d 0x31c002828b05a2)))) (q (q (q (w 0x1fdc2748870998f 0x17643f24d3b9a76 0x1f3230ec61d1a83 0x145430e8859080a) (w 0x22cc4d487390a62 0x1cc439789130382 0x2ae425e876d0fc2 0x26cc0678d3b0fbe)) (q (w 0x11ac5dd8495069a 0x46c330865f08ae 0x335c663821d000a 0x46457f8c55018e) (w 0x356419c89b10202 0x2f420e0c4291a86 0x1254258834509fe 0x70407884411366))) (q (q (w 0x4644d880c70006 0x7066ac8d430202 0x21643ff8d1f0f99 0x1db651788568c3b) (w 0x197c30e86270746 0x28be47288788c3b 0x244c44b861d097d 0x1f7c28987390e7a)) (q (w 0x342c1698d3b019e 0x70456b80af0932 0x46c14686610cbe 0x46457f8c5519ae) (w 0x356419c89b1018e 0x1f2a057cd430202 0x1e4a0e0c7cf0bde 0x115a30ec6610cbe))))) (q (q (q (q (w 0x21c66d86bf01e2 0x315466b80af149e 0x140808d4315fe 0x1962057c9b1018e) (w 0xe2c50684b108e2 0x290c56b849714e2 0x4a40d58b4c8f27 0x9041a282cf09f2)) (q (w 0x1423584570962 0x346c370865895ff 0x26cc0148a710516 0xa743c98aff092a) (w 0x34dc06380050542 0xce408c810107e2 0x350c05789b11ab2 0x125c3708d2e8f27))) (q (q (w 0x3c468589b305a2 0xc06380af0f26 0x35646a183391362 0x92c16b40af8202) (w 0x1e4e6508b008203 0x204641283271021 0x31b24d8c6030cad 0x147441147218e42)) (q (w 0x198432f8aee95ff 0x1ee419387ba95df 0x20741938808998f 0x236e46d87e699af) (w 0x16726a1c1cf1a4d 0x356632c865707b2 0x25d26aec2fd059d 0xc7c4214d6786a6)))) (q (q (q (w 0xc7c4154d699042 0x1ec0ee4d6b909a 0x13e203dc201027e 0x11dc5c183d31276) (w 0x35be1cb8afa9adb 0x18ea6b8c6350c6e 0x185c239834715f6 0xf144484d739ae2)) (q (w 0x16dc0ce815d04ae 0x199c2dc86470c8a 0x108c1a284249123 0x10961a484208847) (w 0x16e26bac4030a29 0x35e60f58d778a8e 0xf96240893907c9 0xcfa64ec3031939))) (q (q (w 0x35b432d4d7b85f2 0x16842b54d6d8cae 0xbf432b4d7d8b96 0xe8c25f4d7f8c1e) (w 0x360e20f834a9b03 0xdd24ecc9d90a59 0x2e4622b8b91000a 0x2dbe333858116dd)) (q (w 0x329a187c30f0cb1 0xe5c2b64d8597d6 0x15e20b9c63102e6 0x242c0e34d878306) (w 0xc5409383169b13 0xc5e1518c2e862b 0x22d628e88b50cc5 0x18ea09cc1390a5d))))))) (q (q (q (q (q (q (w 0x127c3f34d8b8546 0x363e056824c9b1b 0x2cc26c8c2630bbe 0x24bc42384df05ce) (w 0x33c2d28843109a 0x93408a80ef0c06 0xc9415a8a070012 0x17aa598c263063a)) (q (w 0xc743ec4d938852 0x365e15188da9b2b 0x13742078ae31765 0x2b8e330865f0ffe) (w 0xd34214812b1a89 0x11c24a84930512 0x36343f087e30fba 0x244c6c040478932))) (q (q (w 0x198432f8d750e72 0xc2c69d87db0fc6 0x74c131833f0252 0x2c741448287027a) (w 0x46408680470546 0x16942d580cf0932 0x98c14240478b52 0x34fc15a80469a8b)) (q (w 0x2192023c7df1b2a 0x51414483f10546 0x43407580ef0012 0xfc61f88d969b33) (w 0x3bc00481450512 0x34fc023810d01d6 0x1dec32340479b2a 0x12441c68ada8ef7)))) (q (q (q (w 0x124c04089249b2f 0x249606486bf1a1e 0x1f8a3a5c74b0a5d 0x1a263ed87e10d12) (w 0x2184515858117c1 0x1a243fa87c310ce 0xc2c0d98059073e 0x2fc13580090252)) (q (w 0x74c0eb8115067e 0x5142d585a503b6 0x197c095813d028e 0x2c7408d81190cc2) (w 0x249446d8d8b0a8a 0x365424c8d3f008e 0x180c30284fe8d13 0x364412684cd1536))) (q (q (w 0xa2414280bf04c6 0x236c58e81190d12 0x365415a8047124a 0x236c15184991a7e) (w 0x365469f8499124a 0x2046194689808e 0x1afc6878493050e 0x76c14449258192)) (q (w 0x86418c4c33822a 0x251419f42198676 0x98c12686030432 0x14842f543198502) (w 0x367630284531b37 0xcfa6cfc5a51ae5 0x36746cf826b03a6 0x46418c8285028e))))) (q (q (q (q (w 0x30cc05f8111056a 0x11c49288db163a 0x36543448d3f07e2 0xc2c09446898932) (w 0x183c0e9833f1b3b 0xc64142813d0d12 0xad461980bf0222 0x249446d8b1d0232)) (q (w 0x34fc6ca804707e2 0xc2c19f40478932 0x294126431983f6 0x4a21f8c289050a) (w 0x11c3e94689827a 0x317c2ed4047864a 0x1afa492c43318da 0xe3431d4c3392aa))) (q (q (w 0x8fc1434c5f8922 0xd4c55a4da1817e 0x1f044b188549b47 0x258c4304da590b6) (w 0x236a6d3c7c310ce 0x20726d4c4990c76 0x34a42604dab863e 0x34a633083a30a3a)) (q (w 0x36aa6d6c9550229 0x36ae0dc892f0b56 0xb44169818f1629 0x13542668d3a9b5f) (w 0x2094201881c9b63 0x2cde2458b369b67 0x346a372c4770dc9 0xc7c3ea4d1b8156)))) (q (q (q (w 0x2fd63358bf49b6b 0x28fa2cac41d0b29 0x199436e4a3f8cce 0x28de3338a368dbb) (w 0x3592636c50718d9 0x14243a14d658196 0x2f2e2848bca8e87 0x2272648c6651921)) (q (w 0x19cc6ba489d8a0a 0x35e63368d789aeb 0x2f9a62fc4a918bd 0x19cc5b84be7800a) (w 0x1ec628487b096e3 0x22da1e4c6750791 0x199455148b78cda 0x10d628484349547))) (q (q (w 0x1e9a1aac50b06a9 0x19b45c547a78ce6 0x2ca62848b289717 0x25da0cfc501033d) (w 0x19cc62049778a0e 0x36de3348bb09883 0x34325e4c31d1791 0x19cc4b14d0d863a)) (q (w 0x339e3338ce692c7 0x2c0a1f2c50b07c9 0x142c5b14b038cde 0x296e3338a5a96c7) (w 0x1ca24fac32513e9 0x141c63747298ce6 0xd86254836098df 0x352a684c5051a11)))))) (q (q (q (q (q (w 0x14146ba4d4b8b56 0x33ee2828cfa9aeb 0x1e9a66cc00719b1 0x142455447a78a0a) (w 0x2f863348be09553 0x2c920cfc677033d 0x19ac5e44b258a16 0x34363358d0c9793)) (q (w 0x232a5b6c50b16d9 0xb7c44a48cb8cce 0x36ee0d5859c9b73 0xd4c202806d07d1) (w 0xac461745038a06 0x15426383b89b7b 0x28ee5938a3a9b7f 0x7726e0c14517c9))) (q (q (w 0x10cc64f4d139a26 0x2ad403489f09b87 0x13324f8c65f12ea 0x68c4914dc589aa) (w 0x197c0688d189b8f 0x14742974d19808e 0x2d060018b409b93 0x20226e5c2b1067d)) (q (w 0x16942d187b9080a 0x198432f88fa9b9b 0xa74183833e91f7 0x216c20287ce9b9f) (w 0x1edc20287f29ba3 0x375614e833e9ba7 0x2a826ebc3530a61 0x169446a4aa1817e)))) (q (q (q (w 0x210c1d18b249bb3 0x1a4044883f135a 0x24cc08a4089822a 0x1fe46908868964b) (w 0x16946a74ddb8f8e 0x2405682669bbb 0x9326efc0af050e 0x140a74de18152)) (q (w 0xd4c43c4de3849a 0x4441444de590b6 0x37a61ba84949bcf 0x2ec26f5c01f0511) (w 0x2ba25d8c6610cbe 0x24fc51b4ded853e 0x51c6b84def8e76 0x37ce1a989f09be3))) (q (q (w 0x45414382631bc1 0xa8c0ed8de69bc3 0x379e19287d31a7e 0x203468cc4dd1a31) (w 0xc943f588131016 0x4f46ce8d9e9beb 0x287c2668df50b52 0x1b94064810d017e)) (q (w 0xa8c15a83f11bc2 0x1b9613581191a7e 0x145c67b8a2b0f91 0x219a6cfc6610cbe) (w 0x1c7424187f51762 0x10a43308d9f0e72 0x2dc06482810bd6 0x21c25d8cd3f008e))))) (q (q (q (q (w 0x369443c8dd10e86 0x197c69d86491b4e 0x1cec49f87390e0a 0x36446a589331b3e) (w 0x5145d88115050e 0x8642d485ab1396 0x9ac37286030fa6 0x11c19282b50bda)) (q (w 0x379c16c8d3f0546 0x12aa10cc1190236 0x49406483f11942 0x272c6f885690512) (w 0x1f4c31a83970b52 0xc9415a8219163a 0x37745ef8d3f0546 0x2ca442442199a7e))) (q (q (w 0xc5442186030746 0x45406781031266 0x16a442281db028a 0x2a404488488207) (w 0x281c04082430113 0x364409481a703ba 0x40c144828b054a 0x40e13585a9108a)) (q (w 0xa246c881451a95 0x40c42080af050e 0xad446a8d3f008e 0xc741928219125e) (w 0xc566f882888207 0x212442184331a51 0x4542f280cf1266 0x4ac0ed814504f6)))) (q (q (q (w 0x21041a989cb1a7e 0x23542d48845015e 0xc74192892f056a 0x90c05680888dcb) (w 0x774044ca070102 0x4a40d386e50516 0x2bc14f82a51082 0x37740238103062a)) (q (w 0x23542d488451a7e 0x40e18e8219056a 0xe8c3f880e11085 0x284c160857b05ce) (w 0x120439387230d1e 0x21342f185810852 0x2a40bc88ef049a 0x22408a81dd019e))) (q (q (w 0x4a41458353043a 0xa7c15286e51082 0x11c3308315015e 0x24bc6ee88471a7e) (w 0x16a442289cb064a 0xc7410c82b511aa 0x197c3ce82c08dcb 0x210c2018b888f3b)) (q (w 0x1e7417387f101c2 0x9344d8884d0b02 0x33c05481790356 0xd4c044811503ba) (w 0xa9410e88410252 0xa2414580af053e 0x211c69f80470cbe 0x2114192892f1bba)))))))) (q (q (q (q (q (q (q (w 0x86415a88d50b52 0x1b942f68103063a 0x2cc406e87f08113 0x34fc0a280a90012) (w 0x40e18e82b511aa 0x2ca44bb8d931091 0xa1c057884106a6 0x24cc42183a30206)) (q (w 0x76c0a28115019e 0x34fc02386e50112 0x21144e58325125e 0x86415a88d50b52) (w 0x13542894089863a 0x198432f8843099e 0xe7c1d1831d008e 0x1c2c39c810d1626))) (q (q (w 0xd4c24287230e3a 0x22405b80c91082 0x235449785a9108a 0xad43308219108e) (w 0x34fc18e8047064a 0x1c2c58940899bba 0x198405b84850e46 0x16a44228353008e)) (q (w 0xc9449782b511aa 0x1b3c14c4103863a 0x96c0ae81a10d3e 0x76e31485b70b7a) (w 0x21644328d670f99 0x367c39e889713fe 0x2246ee80470cbe 0x24ec43c421980d2)))) (q (q (q (w 0x21a42f78299899e 0x33ec68c88a1073e 0x214c42f87f9081e 0x86443b87c710ea) (w 0x22402386610cbe 0x43c6ca811900d2 0x3246f988608433 0x101469f8047021a)) (q (w 0x1c07589ac8d3f 0x1a7c1458be5015a 0x1fec3e48d2110d6 0x34fc15a81190236) (w 0x21cc2d588551b2a 0x1202367cddd0b52 0x21841a9843f08c2 0x225c14680af0c4e))) (q (q (w 0x1ce439e82890e3a 0x1f246cf84050d3e 0x11c330865f0236 0x22443e8d951a7e) (w 0x1b3c2e68ddd10aa 0x16ac2d48ddd10e6 0x1b3e4ed8d3e887f 0x18a43cc890519ed)) (q (w 0x1f9c372c65f0a8e 0x21e23ccc089008e 0x1a3c69782c105ce 0x367c45087450bda) (w 0x21dc3e387f9081e 0x77406781790f32 0x197c0048085022a 0x2246ee80470cc2))))) (q (q (q (q (w 0x46421f85ab0b52 0x365419c828d0236 0xb0669f828b043a 0xbc08a839d0431) (w 0x1412180a906f2 0x108c21f828b0582 0x159c146811b0b56 0x16a46ee8d3f0542)) (q (w 0x2246ca80af095a 0x44468942198d9e 0xad410c8289067e 0x368a10ccd951a7e) (w 0x11c3ee82c18cbe 0x2c0c5ab84828d9f 0x1b3c42c884f0a8e 0x367c51587390e3a))) (q (q (w 0x2246ee80470cc2 0x1f0c20182c08d9f 0x1b3e02386cf0f82 0x133c21484d515dd) (w 0x214c42f8ddb09a6 0xb044324799808e 0x2162372c6e50806 0x1cf444b86e513fe)) (q (w 0x932372c65f1b3e 0xa1419f82610d9e 0x2dc3cc86e5051a 0x14c02b81150d7e) (w 0x864003808103ba 0xad421f81190236 0x2246ee8d3f008e 0x272c2d585a91b2a)))) (q (q (q (w 0x21e42a388848433 0x1b3e1a987da887f 0x198442a8cf510c1 0x1e7626e87c48dcb) (w 0x100c20785ab0f81 0x28aa4bbcd950236 0x37744bb87c90b56 0x1b924ffcd950236)) (q (w 0x3ac08a8ddf00d2 0x16ac42a8d2110d6 0x21cc0a28007017e 0x1fec69f8219028e) (w 0x1c1408d87c90232 0x37746ca85170e72 0x27fc330865f008e 0x24cc34f81148dcb))) (q (q (w 0x1a7c690886a8d3f 0x51c439814510aa 0x2042d587c91a7e 0x37743fd86e50012) (w 0x46469f8219028a 0x377a34fcd950236 0x214a372c0bf000e 0x1f1c4c380eb13e2)) (q (w 0x223c38e84811322 0x198432f85170e72 0xb9c2f78db69653 0xa64598c0470cc2) (w 0x45403483e7073e 0x21d468c886901d6 0x1c1469f80bf10a6 0x197c02385170e72)))))) (q (q (q (q (q (w 0x24ec32a42998cc2 0x3464598885110b6 0x17b42db88570afe 0xa64451854706a6) (w 0x225c39f899b1652 0x197c02385170e7a 0x25bc4f842998cc2 0x1f3444083531796)) (q (w 0x1c14c887710b2 0x159c2118379073a 0x4f408d802f1bba 0x145c39c871d095a) (w 0x1a7c2d581450dca 0x4ac69f81471b2a 0x197c02380890432 0x14ca14cc9ff0cc2))) (q (q (w 0x21641a984811676 0x25be023866110ee 0x25bc45085ed14d9 0xa645a38243051a) (w 0x145c39c888f0e3a 0x4ac69f81470b56 0x197c02380890432 0x1b943ee89ff0cc2)) (q (w 0x34fc10c8147028a 0x225c0ed42998b56 0x2c0c39f873d1336 0x11c330865f0a2e) (w 0x76e2a38323063a 0x20435f89331bb5 0x514004885f10a6 0x46469f8219028e)))) (q (q (q (w 0xc8e2d58d950236 0x36642148ae310dd 0x20406482670d7e 0x76c00488650f9a) (w 0x51c0a280890646 0x46c08c8d3f0432 0x16ac34f89ff1b2a 0x2c9443741db8532)) (q (w 0x2041608d19016e 0x21dc00488591102 0x34fc0a38145008e 0x223c36789908583) (w 0x2d3c65f43238e72 0x21a443c8933022a 0x21d40408d191662 0x1ce438e83230012))) (q (q (w 0x11c330865f0a2e 0x34fc0a381450256 0xde4256839d0582 0x51c2b381db08f6) (w 0x4f40a2802f0112 0x1a7c4ff8d3f0432 0x377408d85ab0846 0x2ce20edc2991b2a)) (q (w 0x216c32a893b151e 0x146c0ae857f0b1a 0x18a41a883530bda 0x228c29785bd0b6e) (w 0x11ec32f85471322 0x2c2449d8b228583 0x225c16087e08647 0x1cfc39e888f1336))))) (q (q (q (q (w 0x198432f85170e72 0x1a7c4ff812b008e 0x108c256839d03b6 0xbc0448ddd0ace) (w 0xde409e8d950236 0x5142d5814708f6 0x2243f38d3f0432 0x4a418c88708583)) (q (w 0x33c64f8d510b02 0x112435f84290472 0x2bc0648267050e 0x4f40448ddd008e) (w 0x46410c8147028a 0x76c2d5869f1b2a 0xb043ee80811a7e 0x8640a282990012))) (q (q (w 0x365408c87d11a7e 0x1552044c3250fa6 0x14fc2f241db975a 0x27dc0a280088433) (w 0xc74192892e8533 0xc964bb8d4e8583 0xa1a1bcc26b0c69 0x1dc22aac63504c6)) (q (w 0x151c44045679952 0xc4c32c458d90ea 0x197c2b385bc8b6f 0xc9404481df008e) (w 0x1a7e54f88448acf 0x34fc18e8a9f0fb1 0x2f1a372cd4f0112 0x180c18a4771817e)))) (q (q (q (w 0x121451f80b7109a 0x10cc49a876f1092 0x1d0c1f287090e0a 0xc74023866106a6) (w 0x353c04481df1a7e 0x1c261d183250b5e 0x5141338d911be1 0xad406482870512)) (q (w 0x25be2d78d4f1a7e 0xf844b787091081 0xc7442185250582 0xb042d488448583) (w 0x452160cd4f063a 0x7444998709817e 0xa620e8c9f70012 0x19a0e8c1d1000a))) (q (q (w 0x133c0d7808f07b6 0x73c081839f00b2 0x1afc42081150112 0x353c0408d3f01de) (w 0x212c16081d1063a 0x353c0448d3f063a 0x160462040678dca 0x19843e38879011f)) (q (w 0x40e04481df008e 0xa220e8c5ab10b1 0x74c14242c1821a 0x16f42a2863504c6) (w 0x197c28b873f1336 0xc940ef80470cc2 0x1b940ff81291a7e 0x19c0448d4f03f6))))))) (q (q (q (q (q (q (w 0x74c14440678fce 0x353c0448d3f053a 0x353c0ff81fb0252 0xe8c26046e58112) (w 0x1b963728d9492df 0x146c2e785e90fc9 0x34fc140812b0a5e 0x1c742418429111e)) (q (w 0x198437280b70ede 0x19c2b385ed008e 0x34fc6a781470fc2 0x353c0a380671126) (w 0x224c2de45679a7e 0xc940ef865f0ace 0x353c044814700ce 0x1b9406487dd1a7e))) (q (q (w 0x17bc43341479a7e 0x197c28b456790c6 0x16f43bb89050cc2 0x2240ef80470cbe) (w 0xec44f64047864a 0x4343cc81031bb6 0x4a419b82630232 0x1a7c0048853050a)) (q (w 0x16bc18e85a90b56 0x32406280bf016e 0x7ec1018d3f0dca 0x2246a78d9503fe) (w 0x19c0238547028e 0x19e1d1857c808f 0xa1a081c0dd023d 0x257c6ca4147815e)))) (q (q (q (w 0x11e02380891a9e 0xca044c46f0925 0x38c004431d8736 0xcde13d82ce864b) (w 0xc5a1cdc0470fad 0x28c16845cf8412 0x1b964d082d08d3f 0x1dde17a81271332)) (q (w 0x196a3ccc24111cd 0x184c614495f8b26 0x1d2c32349778b26 0x1d2e32f85810a3a) (w 0x2686618816317a9 0x1664031c063036d 0xcde19b81dc8b33 0x185a4f6c1fb185d))) (q (q (w 0x17bc43d49f188de 0x72c19f49ff90fe 0x6224ccc2f51332 0x23cc36f4a9f8336) (w 0xaa40ff833e8dbf 0x2c262a3862495c7 0x2b5a592c4490bc5 0x197c61d4b298892)) (q (w 0x50414146618cc2 0x2bf657e86369663 0xb5c16982ff1821 0x2d3e2fc85129677) (w 0xa225abc241059d 0x941434b89804e 0xa1a5d8c24117aa 0x9601281411822))))) (q (q (q (q (w 0x103c28a8741147d 0x30c662386fa978f 0x195a61dc9470251 0x197c4ea46138c26) (w 0x1b8468d865893ab 0x125c1c58a449883 0x13142294a458926 0x184c6328614993f)) (q (w 0x32a61348c659ab2 0x33ee30684710c6d 0x18ea010c0211bd5 0xfda68cc3930722) (w 0x8d430b436386c6 0x28c1434d218482 0x22694c23f059a 0x151c3a54d3f8042))) (q (q (w 0x6c4309474b8bde 0xe7c2694d4f98ca 0x359e06182869aa3 0xa226c9c4291b89) (w 0x1b72609c2871826 0x362a3d0c6650f42 0x36562b08c8b9916 0x18ea5b0c8a516c1)) (q (w 0x15746ccc6351912 0x8a413a42a98552 0x1dee3bd85d69b3f 0x322430b846f15ad) (w 0x368e17e82d08c2f 0x28f261fcc3f1579 0x18da6d2c05300ae 0x272c3e94da78556)))) (q (q (q (w 0x376e55f85e69b8b 0x33c21487830585 0x1e0e02384cf0996 0xa1a6eec18b1971) (w 0x20726efc28b1516 0xcfa6f3c8530266 0x32bc2884deb841a 0x18d2288c06d0746)) (q (w 0x172619f86570b92 0x14746c3877f0bad 0x70a657c2290eff 0x17223bec5d70efa) (w 0xcfc1048deb181a 0x54a606c90d0b93 0xc406081771bc2 0x107404580050956))) (q (q (w 0x104c2d28d190696 0x180c30685a10b96 0x1c31a863b0c9e 0x17242b082f9000a) (w 0x18d20a9cc0d041a 0x1d542ab44138c06 0x20bc26e85109bd7 0x41c3f788330f7a)) (q (w 0x16408882668a23 0x26cc24b4df18006 0x115c6f88009018e 0xc1334df19846) (w 0x310a6f9c45701ee 0x209a48cc91913a6 0x7241f481330a56 0x14ae48c86b10e0e)))))) (q (q (q (q (q (w 0x1c1e02383271031 0x20d43de806d0a55 0x14643e548278e0e 0x1466383852b00da) (w 0x208c43a82290f05 0xafc36b89a90a32 0x1c1c2658429104e 0x37cc3ed810713d2)) (q (w 0x33c086810f1bc2 0x108425583d71be2 0xf3431d81910fa6 0x172c2d283f91a32) (w 0x1944327860d0b42 0xb642d186350bda 0x1724186830b05f2 0x15842098153041a))) (q (q (w 0x10741a54153981a 0x193c30685cb1a32 0x30342b0820d0b92 0x30342b0863487af) (w 0x31fc0a9c15307ae 0x361c50e827287af 0x8a4193851d0266 0x14ae17c82ce8a33)) (q (w 0x155c1e184610ea9 0x176c2eb838102be 0x70c29785330afa 0x24ac28e81830a32) (w 0x274c3658a131166 0x4cc11482730d8e 0x2b0c0a94519864e 0x1b1e17c86568b93)))) (q (q (q (w 0x1f4a36bc62d1851 0x46427c47558b4a 0x18b42e583d30c1a 0x8240a9830b0cae) (w 0x26b23c1c3d70b92 0x63416889c3015a 0x168c3c18d0b01e2 0xc2c4d881530546)) (q (w 0x18a3c1c3d70b92 0x14743804063832e 0x209e03688568e03 0x20e43e581830392) (w 0x9dc365892b0e02 0x8a44fc46cb8266 0x1b2c41a88751b3e 0x134c05b84290faa))) (q (q (w 0x11402586cb822a 0x15c36540458e0e 0x6e402281b7100a 0x3bc2d185a10e0e) (w 0x46c08c84f900c6 0x8242e583d30372 0x17b4316862f0c1a 0x54c151828d0cae)) (q (w 0xf5c2e4830b1362 0x2062022c7830eaa 0x11432d40638306 0x1161eb85c90616) (w 0xd6a0a9c66f1159 0x11c456435b808e 0xf9a2e4c7d707af 0x1a82365c1c51216))))) (q (q (q (q (w 0x4cc43b416d82da 0x101428847019052 0x1332288c7bd105e 0x1c1e2248a9b148a) (w 0xe361c683971251 0x1e0e1c483911251 0x29400483b31b2d 0x2ca449485e70a6e)) (q (w 0xd2c6248477151e 0x2a6c3838a3d071a 0x198a402c449099a 0x2b4a485c0470cce) (w 0x17b45374919808e 0x1d3431288e30a5e 0x2e524f4c897121e 0x7ac19949f9847a))) (q (q (w 0x29be1138278943b 0x320a569c2a30509 0x183c4be4c0d8aba 0x17b45f44c29950e) (w 0x310e1d183e697d3 0x31fe51a8887108d 0x2cfa641c16b0425 0x26641424b3f8526)) (q (w 0x27b40ff81291822 0x9042f34df1867e 0x37d64e581929be7 0x12fa528c12714a1) (w 0x138437c4c7598ea 0x2cb61758b2c9bef 0x1e2a2c5c4090b15 0x8040944df9988e)))) (q (q (q (w 0x138437d4dfb83fa 0x37e42fe4dfd89ca 0x128c5634dff84b6 0x37de2728df6958f) (w 0x354a700c5cd07e1 0x76a2fdc5ef0bf6 0x4c09d4d5382c2 0x4ee65a850e8027)) (q (w 0xa12021c0430311 0x2bcc2f541899822 0x284c2bc4af38486 0x380e26d8514996b) (w 0x2a92702c6a30011 0x37f4452879f179a 0x32441988ac70d0e 0x229437188a50e72))) (q (q (w 0x381e46d8aa4979b 0x18d2704c1d51b59 0x32d44854e0b8ab2 0x31f43504e0d8b02) (w 0x383e472852e98fb 0x114a67cc1f519f1 0x1a32708c5eb164e 0x384e3fa84e9080a)) (q (w 0x38563258573097d 0x18da70bcdf70241 0x380a70cc607054e 0x2292701c667081e) (w 0x13745d94e1b808e 0x387623086009767 0x16ea354c6a90cfd 0x11c50c4e1f881e)))))))))) (q (q (q (q (q (w 0x388630186589433 0x1a32711c64d0c65 0x155a712c04709ba 0x389e29785330702) (w 0x16e2714c57f1b0d 0x128c2874e2b8b02 0x11c0c18a269c5b 0x175c70e85da944f)) (q (w 0x5ee0bd81c29c3b 0x1962717c0ad048d 0x1b44274e318c12 0x38d629185429c67) (w 0x360a71bcdf7192d 0x60c15d4d83883a 0xaec04c854e9c73 0x38322a7c047057e))) (q (q (w 0x98c6b94e3b8a3a 0x99432b4e3d9ae2 0x14742ed4e3f84d2 0x104c1cb8c349c83) (w 0xe5c5c14c358d4e 0x390e35384131c42 0x183c2b483970c6d 0x1b41f34e4597ee)) (q (w 0x392611c8b949c8f 0x189431484650bfd 0x17fe5c3858e88cb 0x15f25c3c3c30b1d) (w 0x392e28e8ac90eb6 0x239623483c511c9 0x393634387571c4d 0x393e13082650509)))) (q (q (q (w 0x286a728c1eb1791 0x4f41f84a1b8746 0x395666182d29ca7 0x395e44284db10dd) (w 0x1762463c405118d 0x63c5e14e598866 0x396e0d4810a9787 0x145424f840510b1)) (q (w 0x69c18d4e5d8a26 0xcd272fc2d105ae 0x398614881f183e2 0x21fa179c6df05e5) (w 0xbbc3f946df881e 0x39961a989f29cc7 0x399e1a585630c75 0x3974289849f0f99))) (q (q (w 0x1ffc6e98c569cbb 0x22146e88c569cd3 0x315e72e8e6909d2 0x28ac3e084030f91) (w 0x397620287c69457 0x30be61781a514e9 0x3482734c40f0d19 0x10144284e6b88ee)) (q (w 0x11c41cb84aa9cdb 0x1c82737c6370c6a 0x136c5b04e7189b6 0x39d64f087d49ce7) (w 0x1f124f0c9e10fb1 0x7ac44a4e77880a 0x39ee3018b389cf3 0x16f260ac6031829))))) (q (w 0xd4c45a48bf917e 0x1b941674e7d8266 0x257e180895e8dcb 0x7a43e682930f75) (w 0x73fc3330662 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(11,59485062437019035034756677438475403335),(16,101167351849095),(18,6899911046515666509959),(33,22669499174299319677575208),(34,139104932995265),(35,516155),(38,9150634525731381903510),(49,837769589873303595),(51,1630356947285434410),(57,2877773149089082458118),(61,788223404620783751),(68,1103500670391722134),(71,4612194976868233248785),(87,14429921343),(90,8486470663288824971407),(126,47189460052425859839010432891090083866),(127,66196621656182437750923407),(128,73146911988722732079726738),(129,105563519320203),(131,95),(144,222104838832168),(151,13208413748962376736809),(156,7261830578286269596016752739024902),(157,63145469524914422804438884659791364176),(163,968374537145204799),(165,616564265785070719723181252782),(166,1139540460714762419),(168,55012618834602977764950150),(169,544987237864570942),(173,891425031574052344718489616454),(179,13423141001),(182,38689094494803559316799526),(185,131957033476281),(189,91276187042908412123127846),(196,6899911046515666518182),(207,4612095889978306289712),(224,9298248963432396005392),(232,136351186878542),(237,36271648864101102147436584),(248,96718788228421268019683345),(252,33851841631294956146851856),(267,1080969475564880016),(268,1099011915244781735),(269,75264598406562216347639958),(279,207996898847108949220239237138),(280,34456378341592113233592338),(281,34456525915544702910005266),(300,114852675792881974466011165),(307,8486470663288824971398),(332,828762948495360138),(340,76171514204268461733347497),(342,136352328261814),(344,136351858475181),(352,101167352037531),(377,37478951172067865624117276),(381,103916399558813),(386,106115557032093),(391,1139544860908757149),(394,75264635363083714307678358),(395,9187347846252058771629),(396,1139516820946280621),(398,128104380047494),(401,9335146996416430424203),(402,842259452384067718),(411,465521978879489530049099808910),(417,216059672625224),(426,103375480398456633684475911),(429,11437499272096421175334),(430,6937391252185562137352696987500616),(431,6775131975356348764950071230414920),(432,9187568539678377894089),(433,7674777890850203615367),(441,977398780709625990),(443,1035947225669755014),(444,1121523863249158325),(454,1094502817254269129),(458,1878064824006098994),(461,1523775),(464,27506161805062804009533446),(466,990912328639299788),(480,199018182058061),(484,4612194969170108440593),(486,941365585442832528),(491,576512435256164411),(498,26599578134329822517215302),(503,5132024100098759596887591351304328),(504,8929061902373466046630),(521,1139547611231748280),(522,11843088944889862635558),(523,1094493471136465043),(524,1418697111453122602),(529,131955422773392),(530,959381633421082768),(531,131955691233424),(533,27506272503542194532073478),(538,3615976219646072840234),(542,34457669766817254566592530),(543,9298276032309361516649),(546,972895731307430035),(562,7627107077052457967525339045756980),(563,1823996883291488266),(594,4427619445341766123592),(598,16644776150),(599,62476312257366017395436919340032163912),(637,138553297944732),(638,1585329197550338065),(641,12322888959833657434129),(648,539804123671027389391081783343),(652,297140370178339762276472905775),(661,1139516821147631786),(679,6368958884011645846577117779017768),(682,9187523484988258820246),(691,9298249001915302977622),(695,567652471836961082712777695856753157824594),(709,13577380167729594302541),(710,9150675058121249792105),(714,1085495067303846033),(716,41875550150666088433361839619449159818),(731,626471412470831097305934168220),(740,837739905744044112),(743,9187564022332975931565),(764,106692315812008236470206527),(765,37783396502000237560561704),(767,37480832969660159670714408),(776,1121515068766748853),(777,9335169527061367193780),(779,9298262528113656627335),(782,4464634533977927442488),(796,1121530463204868153),(814,1085473625619234989),(816,1585329197415915537),(817,233105055793214),(828,213856219643910),(829,100615448510598),(830,218254266155014),(831,213308745809960),(832,213310893555784),(833,222652312666118),(834,1012735900909727103666564030482),(835,224853617901608),(836,824257699600760999),(837,3023169),(838,576512435524599870),(839,3547451),(840,2596457948432857965714303527542844),(841,128107534688406),(842,3186967),(843,3186971),(845,3514653),(846,181972664418344),(847,846779546229465235),(848,237503102304318),(849,990912328437547147),(850,3187015),(851,1139547611231617208),(852,162181455118376),(854,38689906390261073732845630),(855,8855139785649448001595),(858,38689094494803009225408526),(860,3547439),(861,9335174029561080512725),(863,118209782169742),(864,14757656497436332810258),(865,9335174031760506552529),(866,3383607),(867,1139544861982597307),(868,1121530462130905270),(869,1906744597028558015456429025345550),(870,3547447),(871,113256610586695),(872,3350841),(873,3383611),(874,153522700935622380045549748238),(875,76473745654669618575777965),(878,14020088512500852293692),(879,1135039055814860817),(880,136355885244595),(882,846779546229653676),(886,3547457),(887,38689094494807957900247062),(888,3099395317538511470598),(889,218258695880776),(890,3318099),(891,220457719136328),(892,222656742391880),(893,224306009833544),(894,11806479192865622130736),(896,9150620988537844391975),(898,3383631),(899,1094495120403939478),(900,100615649910926),(901,3481935),(902,3514703),(906,3187027),(908,599232499111764944048062873743),(910,3383639),(912,316947410142773538019747749910),(914,3514711),(916,1657386792527913033),(917,1630371792168960074),(918,3416411),(921,3514715),(923,68725584363582),(928,3023201),(929,12322888962033217830991),(932,3023207),(933,309521584070648511597482836006),(934,3449191),(935,13245041498890371907606),(937,33853797224871843798024232),(938,1974318),(940,3383659),(941,3416427),(943,134702725243050),(948,200666509836360),(950,9298248997517256466510),(952,101167351947411),(953,53174251825758666165099982740552925240),(954,1040449725517127830),(955,7121285486199667310766),(957,316950433269082905973854011442),(958,2353044269853599608671035514503206),(959,35063092006406587828027439),(961,1094495120404390089),(966,94905288935628472513347613),(968,309521584107541999744901939256),(969,9298276039463033053394),(970,599232499111764944048062873734),(972,76171477315281164759933111),(973,837771247530205330),(974,981863889845329936),(976,37783396492988639789695036),(977,38690238436163497690366014),(979,508957341333971006),(980,3383667),(981,869296445190471852),(982,230906032537662),(983,824256598411174023),(984,316947410474810426097557692478),(985,96718788228421268221132829),(1025,36574323099411523991601192),(1026,1094502817254269082),(1027,105565331505215),(1032,1080963977804906559),(1034,1116994973847191595),(1035,9150666052579047956630),(1039,1117010367546597430),(1043,8929151935873978343439),(1091,864786795631353905),(1092,1504246261309063238),(1093,8377170021389043361204896317169738),(1094,14832836817),(1095,3383655),(1096,63145794036037720617211347521329856569),(1097,126451958292585),(1098,4722789856972907184176),(1099,3449209),(1100,136354006204625),(1101,3383599),(1102,508966138500808783),(1103,1657386792527921231),(1104,38690090862203211029807160),(1105,13872496542763753201752),(1106,227057741840446),(1107,61057026477158451064701062),(1108,38690090862203211029659704),(1109,194072393007166),(1110,576512435256164414),(1111,120410684416142),(1112,1080990364070625361),(1113,3481959),(1114,38689869442727530151264294),(1115,36574286196931022201487422),(1116,100617260548153),(1117,111610229284998),(1118,1040450275608158358),(1119,38689795660254835611516976),(1120,116562259992721),(1121,837755298839748666),(1122,111610833289350),(1123,15200693629171926687761),(1124,91277699689437103546294314),(1125,309519164927507489408206364686),(1126,96718788444595699803684911),(1127,1080983767806247005),(1128,235304079048766),(1129,8855139778499468304443),(1130,105565599940671),(1131,11142112676136280776718),(1132,12885418031),(1133,16644751449),(1134,911162559004888571988586995760),(1135,1020099166546584232057572409392),(1136,1094477525801844870),(1137,11437526296992653131814),(1138,299616854461565931802300153900),(1139,9298276039463032791218),(1140,1080959577744744497),(1141,118211527385238),(1142,837771247731761298),(1143,139104596893867),(1144,2629947),(1145,220455571390504),(1146,1139547611231568050),(1147,842269349062525062),(1148,6936818045462168944774),(1149,4612172455569883889693),(1150,1121530463808848073),(1151,950362337122140307),(1152,13892731023),(1153,11806492703664571375664),(1154,3514721),(1155,2892097),(1156,36573289906100810423828520),(1157,1909594969065898043),(1158,139101174472872),(1159,3449143),(1160,102814874558598),(1161,3383643),(1162,2892123),(1163,2842939),(1164,4722789854223926706202),(1165,105565599572026),(1166,119859653386330),(1167,3121499),(1168,86322065850502),(1169,3099395317540793450536),(1170,284755831186615783449415794710),(1171,1139531116141191322),(1172,1094495120471548102),(1173,3481903),(1174,113809252540550),(1175,105558351282222),(1176,120406926311558),(1177,14698111110),(1178,3449175),(1179,316943783365179566349508534286),(1180,2810191),(1181,139103053766856),(1182,2892119),(1183,3416445),(1184,9187573042176412975271),(1185,4427475312559356477480),(1186,106114953126063),(1187,869297544769192109),(1188,1139516821147631770),(1189,842270997189091467),(1190,28413151358205853660839984),(1191,120409073827982),(1192,986407080079573139),(1193,102814740201606),(1194,12550627462),(1195,96217603424395),(1196,102816082477195),(1197,864771402401169472),(1198,113811198787734),(1199,1139543211641364653),(1200,102816619585650),(1201,4612194975768721719313),(1202,986402131471908998),(1203,15435980899),(1204,1139547611231699122),(1205,139102919409821),(1206,842273747645841542),(1207,12765570287405265182746),(1208,8080624277619236593798),(1209,2892111),(1210,3246982779830578323470),(1211,76473708765689468830515373),(1212,136352327803005),(1213,9298280537558256320614),(1214,16644571265),(1215,9298028305192797995054),(1216,1139547611231748312),(1217,2941271),(1218,990912328639307915),(1219,8929260079443331440723),(1220,1134992872366907451),(1221,4612109392530649776157),(1222,8486340029205837258813),(1223,8929206021953145167936),(1224,13208413754460270542886),(1225,117659959222411),(1226,56831271674513373186796507878004015118),(1227,16644964481),(1228,58337570707452373950128295),(1229,3481969),(1230,1117010367009726510),(1231,9334894772295564476554),(1232,73450729886136926427553966),(1233,96718788228421268019732497),(1234,120406858686539),(1235,8929070911221921120426),(1236,3449203),(1237,599229175598864247485581377675),(1238,986403780940742794),(1239,986406528444915883),(1240,1139547611231781052),(1241,118210855911559),(1242,599229175598886765483718230155),(1243,8486484158686758821927),(1244,972895730300936330),(1245,100615649869962),(1246,15200693644016407478328),(1247,74962330022141614280065170),(1248,120410952917143),(1249,73146948904731627220058258),(1250,98967926169768),(1251,8965959893570152513674),(1252,842270998531358858),(1253,1859759),(1254,1918659564040838266886),(1255,1918673076490464280582),(1256,842258352066740240),(1257,3416435),(1258,299616552599050415966396022834),(1259,11142112676136213594126),(1260,35063091988392191936053318),(1261,12282159242),(1262,13651153631026661179442),(1263,1139514622124392616),(1264,136352327213111),(1265,316932297389292601654705995802),(1266,5111736730875826035725387250909340),(1267,76171218835662161023672476),(1268,69955552220664109067963232467118645286),(1269,120960977617083),(1270,869297544769167533),(1271,1089975025887764626),(1272,1135041812513841332),(1273,13208332681418425950255),(1274,1072111691360620170398830813226),(1275,101167352037514),(1276,1139544311555645621),(1277,13577380161131920089105),(1278,1089992620221554834),(1279,9298249016208954138736),(1280,916185046192899940987576410210),(1281,1139514622124327080),(1282,13577380161131920097297),(1283,11745247375),(1284,1139531116342493384),(1285,109411541598346),(1286,1117027414004408500),(1287,1139531664621740211),(1288,139100906021032),(1289,3481963),(1290,134156727926962),(1291,139104060407989),(1292,11585073225236054728730),(1293,13355929148158552530991),(1294,96718788444595699803717679),(1295,1103514963975757970),(1296,1103514961828012178),(1297,139102986403949),(1298,4280162598437968822346),(1299,4722789854223926706223),(1300,93698170950976262201860146),(1301,131955220938833),(1302,186372858675272),(1303,5111736710019457214804648511569964),(1304,1139544860908855483),(1305,136355885326525),(1306,1080943079768596527),(1307,1711436585461579836),(1308,101167351906355),(1309,9298276039463032750258),(1310,1094495120404332698),(1311,1657393389933035568),(1312,7084252354570109820987),(1313,118211594215559),(1314,995413729243398294),(1315,936862535503896711),(1316,986404880519880904),(1317,134704738697353),(1318,7084401006900703273116),(1319,968389382498336903),(1320,136352328261805),(1321,121510196502728),(1322,623997044361407791259610415304),(1323,1035933475129811008),(1324,136904768684149),(1325,874060931337305936670510252112),(1326,864792845495984296),(1327,9187577558973267247304),(1328,1139544862251253964),(1329,69520060747405050101547142),(1330,69519986937908557633470598),(1331,8486326530506415587462),(1332,17833685210871661313736710),(1333,783705505234690097),(1334,134156727500975),(1335,93694038682141518159069203),(1336,1094477526070509718),(1337,1094477526070542490),(1338,869297544030929050),(1339,1974499),(1340,139104060407869),(1341,139104060383445),(1342,1139547611231781084),(1343,1558314196654440474),(1344,126447528566823),(1345,9039899997201130422428),(1346,963886330949066886),(1347,16913006721),(1348,111225898316026438285271081),(1349,103916265373863),(1350,1094495120471548054),(1351,133605831188693),(1352,1094498968963555482),(1353,1121530462063894697),(1354,136905573990569),(1355,118211594494102),(1356,8154384215269987958920),(1357,120410617782426),(1358,1094498968359362743),(1359,18438258805648117498970122),(1360,101167352160403),(1361,37783396492988639521259576),(1362,576512435524665406),(1363,38689094629935189986885658),(1364,4722780864068645937214),(1365,562999986703908926),(1366,130304812941480),(1367,11806479192865823457309),(1368,1035943925054292115),(1369,120409141239986),(1370,4722762847470978908182),(1371,981884786002575423),(1372,4722780864069048614938),(1373,287236849347507371761057022026),(1374,1099011914909311159),(1375,116011027513491),(1376,102815746965565),(1377,136902151184556),(1378,4722789871268303192093),(1379,12987084355170590122057),(1380,228707009282110),(1381,4722929484506019119133),(1382,176480206962750),(1383,824257699399393415),(1384,15200693646216236204092),(1385,1121502422369714342),(1386,38689094494809606832078874),(1387,118761685926023),(1388,38690238422645001287090224),(1389,8486475169637500305608),(1390,13577380161132188786736),(1391,623996742240588306150480822446),(1392,8486331036855090659496),(1393,1121502422705234089),(1394,1094478076094660755),(1395,75264487744112722557165768),(1396,1121498024323219628),(1397,13208413754460270772294),(1398,824256049930616982),(1399,3394597274164025352214),(1400,869295345343209638),(1401,1094498966614499475),(1402,1121529913046130869),(1403,1121530463808970968),(1404,75264598406563314047271062),(1405,1080992019110232231),(1406,940909693458982192140555878460),(1407,1035927977571672118),(1408,9298276039463033012434),(1409,4464634540575400067152),(1410,36272091640008665385730100),(1411,3394610780563585507342),(1412,113643749955257346237980728),(1413,132503232192657),(1414,106115221553213),(1415,1049444828667314345),(1416,13355929138811495735323),(1417,12322934004626561294410),(1418,98416425255046),(1419,1040450275608510671),(1420,1612380482799722594),(1421,101167352135815),(1422,1121530462130938039),(1423,316946806196318507278103183408),(1424,1085473625149415596),(1425,990912328303329419),(1426,1099011914909573335),(1427,133605831123122),(1428,1094495120471548039),(1429,103366643826845),(1430,1842040971433844776),(1431,102814740267142),(1432,6789226075724801294471),(1433,1040432130444902538),(1434,190773858123838),(1435,119861331779735),(1436,9003105606939157643476),(1437,6899906535768945041562),(1438,95669055742095),(1439,38690090763108074564018224),(1440,981886983818403975),(1441,133597307232307),(1442,25390246441298028774383656),(1443,133603012305043),(1444,100615448576138),(1445,100615380738099),(1446,1139540462862344379),(1447,2596457950851484462771899791507519),(1448,1040449724778430602),(1449,828762948696940713),(1450,120960977158227),(1451,1094478076094898346),(1452,1040449725516931207),(1453,1508769654561849426),(1454,100949106390483070995275783),(1455,34759974995184208725999622),(1456,38690238436155800974508092),(1457,257522661627190393526674931791),(1458,4722789856972907184184),(1459,1139531116543705242),(1460,9799082127),(1461,198463056855046),(1462,34760602274561305340469327),(1463,4612194982366194303038),(1464,1657393389933232207),(1465,9335174029560409325768),(1466,9335174027361318961352),(1467,118761685434451),(1468,316946806048744554688426737712),(1469,103366642786331),(1470,118211594076231),(1471,12766097210211606159439),(1472,15827882927678319951952),(1473,139103053611165),(1474,16644776141),(1475,13429788193594314154028),(1476,896317493198766215),(1477,113652604392412726822567977),(1478,14020102025498824941660),(1479,118761685827667),(1480,4908912642396202648349303235002568),(1481,1139544311555875029),(1482,1139544311555596466),(1483,12322848430735546228806),(1484,6937420966373282454330931436748870),(1485,130305953980554),(1486,1094475326778867880),(1487,9335169527061367455955),(1488,56826809247259901320677718976149127238),(1489,116008611299462),(1490,134156727894099),(1491,916177787583101432530488442964),(1492,136354006204615),(1493,614091709735945522443162370195),(1494,198465338834984),(1495,80274080784522),(1496,1094477526137757831),(1497,12765570287405265018909),(1498,134702188298408),(1499,11585118260682304167978),(1500,1139516821147566234),(1501,1040450275608019079),(1502,8929066404872709161106),(1503,11437787504121840328726),(1504,15200693613227263066160),(1505,846779546028187787),(1506,8929215044004330766538),(1507,38690238422645002092281873),(1508,563001634830377008),(1509,103367400792108542938767439),(1510,21270183533369012603965208392865513512),(1511,8929188018558074314926),(1512,8117553794013985980554),(1513,73148129640483477639512268),(1514,1094477526137757862),(1515,127008090284167),(1516,118761685827719),(1517,972895730502123655),(1518,4722875441310759247934),(1519,1121502422705299632),(1520,4612172458869559615517),(1521,1139544862318362829),(1522,8929061901822569136274),(1523,1089998115900416135),(1524,136901546647641),(1525,136903762043084),(1526,1040450275608289415),(1527,9298280542513911234761),(1528,76171514204260216671240372),(1529,96718788498638895332155448),(1530,1441220604597854256),(1531,1139547610493149365),(1532,1139547609687875765),(1533,6936818045460759527558),(1534,842273746773524627),(1535,1612416766616059942),(1536,1121529912375042229),(1537,1135041812513849533),(1538,1139540462862180509),(1539,1121523865061089449),(1540,1121523315305275561),(1541,1121523865061040297),(1542,1121523315305357481),(1543,15975159617400802197518),(1544,842273747646120104),(1545,8523238036351483216022),(1546,9335174031209408135340),(1547,8892393620597372199057),(1548,139104597278893),(1549,130306826453197),(1550,9335174031209609765079),(1551,14564376781),(1552,626472924476854018960980017339),(1553,986403230916870298),(1554,1094478076094898330),(1555,1121529911972421813),(1556,134703060787329),(1557,76473745663681218024734920),(1558,76473745663681217957617864),(1559,869297544769151130),(1560,34155253799430815851380785),(1561,968376736503939206),(1562,76473745663680668939780273),(1563,1612398075723972711),(1564,9187564044322335940742),(1565,7121285486749356015784),(1566,1121523865060548665),(1567,73450582312183786861117594),(1568,76473708765672976156090523),(1569,12322848429636101726222),(1570,995415378108162204),(1571,1842034374364004401),(1572,121510599155912),(1573,63140926257734053179022696360545189960),(1574,1094493471136735379),(1575,1121529913046393045),(1576,1049465171377447046),(1577,205064556347464),(1578,12214329391),(1579,7140032177226189398194074076037207),(1580,1630356946144419851),(1581,1089990971155439762),(1582,1040450275608486035),(1583,1121514518809747640),(1584,9335169527061703000269),(1585,1121530463137489065),(1586,76473708765688919074701484),(1587,316949224232488240312916361272),(1588,13023977838920633810992),(1589,38689795660254836148273169),(1590,12618090910408166268950),(1591,12618090910408166268998),(1592,111225898316026437949849648),(1593,8965964399367460831366),(1594,1906774311216278323433512003518490),(1595,101167352037427),(1596,2974031),(1597,132504104632497),(1598,38689094494810157191872538),(1599,8855301942176215605295),(1600,8117553800061904339148),(1601,8855301948225745174700),(1602,1139544858761240749),(1603,869298644482097320),(1604,1135041812513890484),(1605,623997044361371742119478616244),(1606,12886327359),(1607,972895730904776839),(1608,11806479223652350410805),(1609,1747432393037717551),(1610,13429788193594314203180),(1611,1819489987075645487),(1612,120410617757883),(1613,102816485294234),(1614,1139531114798727325),(1615,8154424767462272884882),(1616,133605831155925),(1617,1139513521471725722),(1618,113643749973274493660758104),(1619,981904030141407378),(1620,626472622319213125289305907372),(1621,4722762843072529743889),(1622,1094478076094881962),(1623,35063092006406587828068399),(1624,1139531664621707437),(1625,1121529913046163637),(1626,233653469462570),(1627,106115557187752),(1628,103366643761299),(1629,91278068624314179287916558),(1630,7933036814230610911367),(1631,1139531116342476954),(1632,9298023808193931870364),(1633,9298023808193931911324),(1634,6899906535768877908119),(1635,819750799357239312),(1636,8966135548799832473746),(1637,130304208887976),(1638,101716705116304),(1639,69521315270132641979064454),(1640,1094498968963571890),(1641,1094498968963571893),(1642,73450582456316567458594962),(1643,927841590474031167),(1644,8929066404873044705419),(1645,968391031765778567),(1646,73147133372170714242826386),(1647,5050852365374812762992500056113287),(1648,1040449725651321031),(1649,14020102025498824941628),(1650,31131758528153741401669642),(1651,4612194975768721883184),(1652,9335151499467107565724),(1653,5132053817913626334644123978662043),(1654,1666395641519857714),(1655,9335174031210079281335),(1656,8117553791813956362419),(1657,105560699969583),(1658,100949106390486919353589774),(1659,12987435648587183882303),(1660,111225898279992691517825041),(1661,1139547609755197624),(1662,623994321104969209628284616766),(1663,16912195675),(1664,16913219677),(1665,1121530463204548777),(1666,9664602193),(1667,13577366650333306880080),(1668,1504264403250921486),(1669,120409141239978),(1670,4612109392530448465962),(1671,118209245298823),(1672,1139516821147066461),(1673,57128607958316401283940490),(1674,120409074057386),(1675,36574249208860685067870234),(1676,136903225057464),(1677,133055739748507),(1678,842272098110234792),(1679,3357663240422263308305),(1680,9298262511619103187123),(1681,806229005225246854),(1682,8486466149785069477952),(1683,102816753819818),(1684,6936818046012461760659),(1685,76473487157030168680571050),(1686,995415378779332754),(1687,1139544858761191562),(1688,132502695272586),(1689,1139527816330961034),(1690,3357663240422263234574),(1691,12215238719),(1692,833262149740863630),(1693,138553096110173),(1694,62265435792441515950202938),(1695,828762946549178506),(1696,1666464910819344434),(1697,842274847292006575),(1698,1103483076057931942),(1699,15237433987234829778958),(1700,4169450597800854544401),(1701,968389380350853254),(1702,62266099870727869073277062),(1703,76473708765688919074701489),(1704,120410617364555),(1705,36271648864101102483046444),(1706,12322848429636101726278),(1707,73450730012249808406995078),(1708,1139544862250991788),(1709,62266284428242797739458694),(1710,1139513522210095274),(1711,73148055835466941607329927),(1712,1581072),(1713,810745251451175057),(1714,968374537145409671),(1715,968375087236792467),(1716,981890284097585215),(1717,1135012671428460607),(1718,1139540462124204220),(1719,1080992019110371495),(1720,9187577558973266985127),(1721,623997044361407791257462669479),(1722,193521630543951),(1723,111225898316026438285582384),(1724,111225640025577860217970735),(1725,1139516821147680944),(1726,74962293209714411527602344),(1727,1139547610761617589),(1728,12765570287955624976410),(1729,132505379938449),(1730,9187460452737296728210),(1731,1630362445313171503),(1732,12359597778953730048014),(1733,1121523865061171383),(1734,16643727447),(1735,1089987120784113843),(1736,134704335896755),(1737,120406858768467),(1738,5111783787408689352836095596200105),(1739,8597218685024632193230),(1740,9298280542513306992820),(1741,133606099534002),(1742,1139516821281865896),(1743,93695994050526330485137430),(1744,102816686727315),(1745,1139513522210095258),(1746,1094495120404078731),(1747,75264635255001721230229672),(1748,127557711626329),(1749,864791195757953087),(1750,102814404690054),(1751,6936818041062713122950),(1752,1135022565288525917),(1753,1080977172481056822),(1754,12214345791),(1755,4612208487667115458589),(1756,38689094508322055585660957),(1757,131957301805227),(1758,9150454358104572559533),(1759,121509726740635),(1760,73146875099735434166681735),(1761,34759975017706604103704602),(1762,1859630),(1763,32946327979816186408239144),(1764,1612351895497400358),(1765,9150454358654328373421),(1766,132500815487022),(1767,1139516820879220912),(1768,1135020365459718225),(1769,927827294809628700),(1770,869298094457921712),(1771,13208337187767973437478),(1772,132504037572671),(1773,9003105585495996219539),(1774,846779546028318867),(1775,851280946833752214),(1776,74055635513298410416554126),(1777,599232499111751435999570624679),(1778,9298194954321929101383),(1779,8486430115490425069607),(1780,69521204589668203077222534),(1781,36271907132035531643879464),(1782,136901614297260),(1783,1589839395522576444),(1784,7121289991998519304367),(1785,1099011913835569335),(1786,124806113878154),(1787,222659493994568),(1788,1679904787778666545),(1789,98967926202513),(1790,224308761436232),(1791,297140974715081595626671513649),(1792,6863017558368784269427),(1793,12987070839973661597713),(1794,8117553794560386285702),(1795,9150548901255248052286),(1796,6899870507521614725254),(1797,1121530463808970936),(1798,4612194979067659247658),(1799,7261402250730260869058943500255270),(1800,8966135553199758000274),(1801,4340821931163952846442690555396113),(1802,63145347830456799898220095703066435610),(1803,4612104892778641981480),(1804,1121529912375124149),(1805,227057741840443),(1806,921139219441970303187357696050),(1807,13577380161132188532753),(1808,1139547611231649980),(1809,9335174027911947329752),(1810,4722789871267766296605),(1811,891425031574052344718489354278),(1812,1630433363813163055),(1813,13577380167729594302512),(1814,106390195037557475152363593),(1815,950361788171845811),(1816,1139544311153205436),(1817,7896134252353080664079),(1818,1089998668676251814),(1819,37782363281649782474809391),(1820,11584834534455804051503),(1821,37783175123057503956852778),(1822,623997044361407791257462661287),(1823,139104060121269),(1824,1666395090958565426),(1825,9335174031207529119901),(1826,626472924366146514227314466984),(1827,100948774286038799349047313),(1828,1139544311555612853),(1829,38689869442727530419699754),(1830,7261399777570449922909246547361830),(1831,103916131229862),(1832,4612194976866689835055),(1833,73146875104243433854066857),(1834,623979815139061685968404971674),(1835,1135043460169924701),(1836,13651113095329869389874),(1837,66497856833793073716871316),(1838,1035907085978181711),(1839,76169411027718040785748122),(1840,96718788228421267952574481),(1841,7600761188634916823101),(1842,108202661326189092844003375),(1843,9187451442788792991913),(1844,4722875441310759108625),(1845,9298262516566905512115),(1846,981897974504890385),(1847,1121530462466654392),(1848,316950433232094832887740424214),(1849,38690238436155800907399228),(1850,136351656190009),(1851,981863889644429391),(1852,38689795615202895211233327),(1853,76473745663672971553325268),(1854,2596433186609757686547636059299887),(1855,6490985146439458115534816769703983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b725cdc0571735 0x1b43df4add83d6 0x2f2c4074e81907e 0x3a0e40688091026) (w 0x3a1656e87411ae9 0x1d066ba8741113d 0x31a62018c691ae9 0x1f12743c3a314fd)) (q (w 0x21fa744c7cf09b6 0x2332745c7fb05de 0x1bea746cd75120e 0x1a1a747c4e709c6) (w 0x19dc4204e9185d2 0x3a5614b8b2c9d27 0x36260998d8919e9 0x1fca74bc7050a05))) (q (q (w 0xfc274cc85101a2 0xdf45cc4e9b8286 0x4ac14682889d3b 0x286a74fc1c7066a) (w 0x156431d4ea18afe 0x1cb41df84be9d47 0x3a9626c8ac90d1a 0x3a2a753cc1115c1)) (q (w 0x368a745c331119a 0x37f2754c1291822 0xb640db4eab965a 0x3abe0b483f09d5b) (w 0x1c4e37987130821 0x2c12758c00306e9 0x7ac59f4b05870a 0x19d473c4eb38ce2)))) (q (q (q (w 0x3ad669086369cf3 0x35a75bc2291231 0x26c06bc67d0d32 0x1a6628188768cfb) (w 0x38b2599cb330a41 0x2d7c25e4e2d87fe 0x4cc6eb44bf897e 0x375e511857a96bf)) (q (w 0x19dc149849f0c51 0x3aee11e82d09d73 0x215c42c849f1949 0x3af62c08854994b) (w 0x3afe40e829310b1 0x22b2760c4f10cb5 0x36e2761c49d07fe 0x2b44764db98cee))) (q (q (w 0x1a0a762c5e30bca 0x18d206ac0d301aa 0x10a42684ec78c0e 0x3b262ee863489a3) (w 0x196a765c4dd0fe1 0x4cc6e44ecd89f2 0xbe45908c649d9f 0x3b4e18589769da3)) (q (w 0x384e3e18e1310cd 0x1f1a76ac49f1151 0x140c3de4ed780da 0x2c2441d4ed9906a) (w 0x20ea584c835106e 0xc1c6ac4edb8306 0x9ac2f24edd824e 0x19cc334887e9dbf))))) (q (q (q (q (w 0x3b8e0c188369dc3 0x852709ce13109d 0x1b52772c125024e 0x7b43e046d58306) (w 0x1b43e14ee790aa 0x3bae09581769dd3 0x1fe4776c51d1b0d 0x3bc60b78d7a9ddf)) (q (w 0x1962779c209067d 0x103c4564ef59cde 0x3be61a988729def 0x1f6c77dc4050f69) (w 0x22b277fc5151dfb 0x13a43e84f019456 0x1ffa782c7e91e07 0x13a442d4f0789d2))) (q (q (w 0x136c6e84f098fe6 0x1fea785c5170a26 0xd8a786c87f09d2 0x33fc77f43638772) (w 0x3c1e78388849e1f 0x58c0b78bd51915 0x1f8a788c2a1024a 0x3c563ed8f138806)) (q (w 0x22ae4558f178a2a 0x258e3e6896310f9 0x1f1278ccce710f9 0x71a78dc85100da) (w 0x21ac3e28f1b03da 0x3c7e75e885a9e3b 0x3c863ed87a70fc5 0xfc2791c0df05a5)))) (q (q (q (w 0x30bc6084f259c9e 0x21446e188569e4f 0x21b2794c84f0fe6 0x21bc438886b0bf2) (w 0x1f3434c88649e57 0x216c75e864a8d33 0x310c3a18ed69d7b 0x21942b386489daf)) (q (w 0x2bd40944f2d90ce 0x7b40474f2f94ee 0x18fc26d8e8910d6 0x2ce66508b38811f) (w 0x1a9c65085630955 0x28c4e34f318826 0x243471049c7800e 0x12ba799c6031cde))) (q (q (w 0x49c7694f3588d2 0x21ac738887a9da7 0xa41334e7190fe 0x17aa79bc289092e) (w 0x3b2279ccad30a7e 0x14e44944ec98a6a 0x150424b4f3b9b16 0xa0424685429e7b)) (q (w 0x3b245928f3b0c56 0x22b2764c4491e72 0x7b44654f398806 0x53c00183ba9197) (w 0x171427d828907be 0x6cc0da848b1b0a 0xcfc58e86350612 0x3cbc57082091b22)))))) (q (q (q (q (q (w 0xc2622682a30b42 0x2b4c59b853b1b15 0xa22797c2a3050e 0x2c7431a848b0a76) (w 0xc242d68f2f1b22 0x14e424843098546 0x3c3c3ef4f2f9b16 0x3a2404786de9e1f)) (q (w 0x339a047c5170a26 0x14fc29046df83da 0x29c415187991e77 0x1f2a79fc241050e) (w 0x5b27a0c857080a 0x168c1334f438306 0x145c2018f089e8b 0x60c41e4f478a26))) (q (q (w 0x205471d887c9e93 0x20ec442888110ee 0x2f940148794902b 0x49474d4e3b9562) (w 0x1ef42c08eec9d37 0x3d2e3e487cb0f9e 0x3a9e15185cf1d4d 0x3d36570865d1821)) (q (w 0x322a3bbc2350eed 0x3d3e15187770a76 0xdbc5dd81730a85 0x8fc13d818d0012) (w 0x2fc25ddc2d105a6 0x322c2b48347072e 0x2fc61518ae1046a 0x22c43e481c11145)))) (q (q (q (w 0x4946ca4f518f9a 0x37bc2894d958542 0x37be44187fd09d2 0x351e39c84051a8d) (w 0x3bca7a9c3690929 0x23ac6b64ef38616 0xc2c2c982090b96 0x13453b8e490252)) (q (w 0x26f2026c5a1008a 0x3b2459b49bd914a 0x14d479982890bc6 0x104c353855d0a76) (w 0x2e4c2584ec98c06 0x124c24b838b0a7a 0x214426e87f29eab 0x32166428d589eaf))) (q (q (w 0x180c3538b370bc5 0x124c5d484969eb3 0x3d6e3018d709753 0x22641a283b9148d) (w 0xc1b589b90962 0x3d7e2a389bc9ebb 0x3d861458f5d14cd 0x283e1268307141d)) (q (w 0x53c57080050499 0x18dc30783f102d2 0x230c4194f639b16 0x283404486149187) (w 0xa240b18c108113 0x3cd27b2cd7b050e 0x22dc3c784090816 0x151c4528153154a))))) (q (q (q (q (w 0x3abe75785ca9e6b 0xdca7b3cd951d4d 0x150c7b4c027091a 0x2b4c31a85dd0b4e) (w 0x50c606855d0512 0x8560d882148bbb 0x2f7a7b5c5591b15 0x1f327b6cee504d6)) (q (w 0x39a643e8f071cd2 0x27ea7b7cd7307e1 0xa40a749fb8a8e 0x22fe2a388be9ee3) (w 0x378e5708de307e1 0x1f3c3e485811aed 0x21ec4ff8cec9ee7 0x21d42f78ce29eeb))) (q (q (w 0x28fa671c87310f2 0x7b46354f77881e 0x3dee28e8a009ef3 0x50c12087771875) (w 0x3d1c67e4c3b97aa 0x1e8a7a3c8a50e72 0x14fc51d4f7d8b02 0x3dfe1208bd50eee)) (q (w 0x229439c8c571c25 0x3d442078f0c9c27 0x22943c78aa5115a 0x17bc24f8db69e1b) (w 0x21e443a87f910be 0x216c74b87389b6f 0x21e462bc7cf18ae 0x1f3470f887c9d2f)))) (q (q (q (w 0xc2622483089c3f 0xc01080f71375 0x3cdc1448449029e 0x374a7c0cb470192) (w 0x22b47c1cdd109d2 0x3c1477f4f85954a 0x168c7c3c8a50e72 0x3e2e08c839b1f13)) (q (w 0x1edc3fd806d1195 0x232e51584e91e12 0x60c4fa8a3f0d5d 0x16240f282308d5f) (w 0x192c12a80990f92 0x192471c82bf146e 0x1abc0ef833f05b2 0x173413781831196))) (q (q (w 0x1b7a0f2c68f1456 0x1ef43f7883709d2 0x32ea0f2ca2b03ca 0x3d2442d887f00da) (w 0x266c49f81e50f9e 0x1d1439f873b0d72 0x1f8a0f2ca2b0a2e 0xb6419f81df0b7a)) (q (w 0x1cec4cd893f0c92 0x4346d885150e7e 0x14ec14282891b22 0x17b43f48da90a8a) (w 0x8c41848f2e8463 0x28ac0f284990c6e 0x3e2c2ee81190b4e 0x103c3fd41e58372))))))) (q (q (q (q (q (q (w 0x28dc43542318f6e 0x32445e82888613 0x3e142eec49911b6 0x79608c81e50b4e) (w 0x20dc0f684e9178d 0x11c41e87bd0fde 0x3e2c08c81e50d5f 0x20c476c882e83cb)) (q (w 0x22b456582308dbf 0x1f3c77b887e9197 0x2d8265dc8cb178f 0x2d86286823105ce) (w 0x17b45b08f030d19 0x12643f487d70c6e 0x2d8608c8f8b1976 0x5b276cc8db1975))) (q (q (w 0x1f3c7a4887f03da 0x2ecc48b878c9def 0x124c21484490fbe 0x1f5c46584990fa2) (w 0x324144812b1dee 0x8747c58b611db2 0x7940dc811913ca 0x7967c581190d5e)) (q (w 0x27947728261067d 0x27ec3da46af9ede 0x39a43f087e31336 0x3db431a478d8cc6) (w 0x3de43fd49179916 0x3de443f49e58f6e 0x27945658b618f9e 0x2414682851493cb)))) (q (q (q (w 0x13a417386490f4a 0x1f5c3f487e30fa2 0x279424c86370bda 0xe6c0dc89170a8a) (w 0x27960f28f8b0232 0x221443f840f02a5 0x27942ee88cb0f9e 0x17767c581190736)) (q (w 0x266c50989fb1e95 0x205433187e10fc6 0x4641cd85dd0d5e 0x7960dc8f8b03ca) (w 0x177643f843f16c1 0x792357c5a70fb5 0x5244fb41e58236 0x168c36f48158012))) (q (q (w 0x286c3f948cb8e0a 0x3bc38349e58fee 0x322e12c87d09437 0x3e1a734c0870b59) (w 0x3b6608c839b0b4e 0xe6c76c8f8b0f19 0x46c0f282a30232 0x1e362cf85ca83cb)) (q (w 0x250425583451a32 0x173c56989a10ac2 0x2c9c06482a31d4e 0x1ddc53b8f3f1476) (w 0x3d9a4d0c2410b42 0x1b442c4ed98b42 0x209c3e54ef78f9a 0x1c8471987c2904f))))) (q (q (q (q (w 0x452413cf1b104e 0x120c7744e338106 0x1ce4382871d07ce 0x133c2148517073e) (w 0x13546d88f091f06 0x1a641a98db69dd3 0xc40bb8545194a 0xb6419d8c110502)) (q (w 0x13fc68582d7068e 0x134c2668a9b00ae 0x2bbc2428de50852 0x1ce438e8705018a) (w 0x3ba4289873d112e 0x46405b810d03ca 0x8345864f0391b6 0x24fc78181291e5a))) (q (q (w 0x2477485130e76 0x4642d18f890eee 0x197476c88db0b42 0x43405f80c5016e) (w 0x3c0e0dc81e51342 0x2bbc24286cf130d 0x217469a884e8d9f 0x209c36787c30fea)) (q (w 0x2bbe28987390e3a 0xc7269ac3cf1b7d 0x3240a3431d82ea 0x36ae6d58806828f) (w 0xaf263fc1b918fd 0x11c15f42bd808e 0xb0e02382c2857f 0x235a15dc0470575)))) (q (q (q (w 0x142c67a48d7808e 0x35562848d5499eb 0x2eca67cc67519f1 0x1147694bb38a02) (w 0x155614f85549b7f 0xaa234fc0a50d3d 0x8d461f42a9824a 0x233633a88cc987f)) (q (w 0x2b1a2c5c6670b15 0x19b46bb4ac78a0a 0x380e2808e029aef 0x39824d1c3211345) (w 0x19bc7164e61863e 0x36560228d949c5b 0x25da4fdc66d13f5 0x69c6ef4977824e))) (q (q (w 0x31d60238c749bbf 0x24da6edc2451bb5 0xc9c7594937864e 0x2b560238ad49d67) (w 0x31aa450c66f1141 0x141c6214c6b8ce6 0x2cfe18f8b3e9887 0x3a32739c6691ce5)) (q (w 0x11c63e4e8d8cee 0x1c86280872098fb 0x34f2285c50b1cf9 0x19a45524d3d808e) (w 0x4ee337813a9cfb 0x23326cfc0471b3d 0x19bc56348cd8642 0x14162828e2c958f)))))) (q (q (q (q (q (w 0x38e26c0c5091b01 0x19cc6344e2d808e 0x2b7633a8adc98d3 0x24924ccc29d1331) (w 0x19c459f45078a0e 0x2b663338ad8924b 0x3a12280c5011ce5 0xc847464b3f8cea)) (q (w 0x142e193850a9c73 0x12fa6c4c3271b11 0x34ec57744bf8a12 0x168478185a31f12) (w 0x3b6446d811b0232 0x2dc0dc81e51342 0x2bbe1068c108a13 0x142419c827d05a1))) (q (q (w 0xb42284c1e5021a 0x2bbe32e833f15de 0x39ce796864b1d2d 0x216a34cc69910b1) (w 0x10141f34ca5994a 0x145c7c185129d0b 0x3a5e2028cf49d1b 0x188c2b381c1194a)) (q (w 0x3b4e02889aa994b 0x2cf416b823f1a7e 0x6e44d080f1022a 0x34fe0f2865d0a12) (w 0xfe44368ed710ad 0x15142e586490bde 0x36dc652857f18ae 0x1ce438286991ce6)))) (q (q (q (w 0x24fc796873d112e 0x240469d85130e76 0xcec59e82d7047e 0x4540348aef05b2) (w 0x1974284811b0b42 0x3b6446d81191a7e 0x2bbe0dc81e51342 0x2b3e0048acf0505)) (q (w 0x2c8632e8b21067d 0x1ddc59082c7159d 0x197457780ed01d2 0x2b3e28481b903ca) (w 0x21a2212c3470849 0x1db46218aef8a06 0xfe42128455135a 0x159c0e085450b96))) (q (q (w 0x225c34c86270c52 0x6ac39c873d0e0a 0x13c2d18b3d1d1a 0xb441698069047e) (w 0x46c08c85a1022a 0x7944d08ed911b6 0xcf414685090372 0x2bba284cacf0672)) (q (w 0x159c0e0806d160e 0x34ec79486990c3a 0x1ce43828aa50b46 0x33c0788d3b0a26) (w 0x1684567828d0a12 0x3b6446d811b0232 0x14260dc81e51342 0x18761ec83d30b95))))) (q (q (q (q (w 0x2b3e22084cf09fe 0x115c2cf84250b95 0x240288acf137e 0x8340b48d3d1866) (w 0xa247a68f370282 0x51c057823f0cba 0x3b642d085a31f12 0x2684064811b0232)) (q (w 0x14260f285090372 0x2402b83f70b59 0x1814255838b1a32 0x2ec44a08c3b1ae2) (w 0xb4417b82d717aa 0x148451d42f78482 0xb4417a82f71efe 0xa1c5a38111021a))) (q (q (w 0x43479f42f78482 0x90417b833905a2 0xaa47a7818885ef 0x25944d580088313) (w 0xe2e73888608553 0x23c39d893f146e 0x39643e2465d96c2 0x241433087cb0f86)) (q (w 0x1e7c3d287a9114a 0x1f8c52f85ed0c92 0x34ec32e84990fd2 0x2fc10e85ad0552) (w 0xa1416c80b7018a 0x5a42b18bdf0512 0x30bc0c48bf11e22 0x46c08c89170a8a)))) (q (q (q (w 0x6e40f2850905ee 0x1f3c67387c88313 0x3af41f3806d037e 0xe7c02b82d305b2) (w 0x28ac77480091356 0x79428482f71c26 0x24fc39c87050372 0x62446d8e8d0e76)) (q (w 0x31405b81190236 0x2c3432e41bf817e 0xd342a1854502de 0x6fc69d8827132a) (w 0x1c145158523016e 0x4a40a187390e3a 0x46c46d85a71d1a 0xbdc0c48c2f0eee))) (q (q (w 0x142408c81b903ca 0x158e0f28c2f1826 0x1924325858113fd 0x3dd4439465d92c6) (w 0x103c7a8466190fa 0x198448bca3f104f 0xb440ef821d1283 0x225c32e82d9067e)) (q (w 0x1cf43d4899b127e 0x23c39c873f0e76 0x6fa32ec5dd1a76 0x236c2b1865d0552) (w 0x46c0dc82f70312 0x3140f285090232 0x8fc4964189817e 0x6fe14380210b5a)))))))) (q (q (q (q (q (q (q (w 0x1154236834917a1 0x6fc08a42a9935a 0x6e40f285090312 0x225c4a041898ac6) (w 0x1cfc39e87a91336 0x77c28985dd0e72 0xb1c71e833f11b6 0x46c1438289043a)) (q (w 0x3c469d810d05ee 0x6e4284811903ca 0x3a407688150312 0x2f7a0c4c1e50312) (w 0x7b478c4563990e 0x18a45b087cd10fa 0x28ac2d685430a8a 0x1cf40438023112e))) (q (q (w 0x148c69d808f0012 0xd1c2b6465d8372 0x16b44d6854308aa 0x197400480870046) (w 0x9ec13e8115009e 0x46416882d3047e 0xce4150828d0236 0xbdc29182a311b6)) (q (w 0x6240dc81e50a12 0x1f2c2fc87cc8adb 0x1cfc4cd891703da 0x1f8c2ee873d112e) (w 0x3ca22eec8db1976 0x244c2ee85a71b02 0x34ec04787391e56 0x236c65d80cf01e2)))) (q (q (q (w 0xbdc08d81190ada 0xa8c0dc81e50a12 0x50c0df408f8312 0x8d41448a750252) (w 0x8fc0108009009e 0x62635f80c9050e 0x43c0788d5f1865 0x8fc0c481bf8192)) (q (w 0x6260648289050e 0x8fc5dd8e690011 0xb4c1688b3d009e 0x148c17bc6bf0192) (w 0x1664094456d8372 0x6fc4df828b0596 0x15b407880ed01d2 0xa8408d81190192))) (q (q (w 0xce4151833d053a 0x14240f281b90312 0x23c0648f3f011e 0x6c4768408f83ca) (w 0x62617c87770c26 0x7963e284dd0f6d 0x23c6bd81b90311 0x36ec2698ecc8313)) (q (w 0x12ac1a289f700ae 0x18d431d8a1f0c1a 0x4a411f816302de 0xbe45dc82d1185e) (w 0x14260228d7b0232 0x2440a8a470b59 0x33ec27c83cf07a6 0x3d9414481b10cb6))))) (q (q (q (q (w 0x43407880ed01d2 0x6240228ee50a12 0x23c17c81b91af6 0x1f320c4c11b0232) (w 0x1f2c3e187c51a2e 0x21846e187fa879f 0xf3a284c87b10d6 0x35243e287b709ba)) (q (w 0x103c3ce43cf8a12 0x2a9445688cf0462 0x33c2c983cf0a13 0xb3c68582d31822) (w 0x184c46d857f1996 0x624150829d0546 0x23c17c81190236 0xf3e7728d4e8313))) (q (q (w 0x15b632b826315c1 0x21b22ccceef0ff9 0x166426e88691dda 0x4a42e1856c8b33) (w 0x17760dc83cf0b42 0x4a42e181b90ad9 0xf3c77985a1041a 0x23c19f811b0372)) (q (w 0x135430a86588adb 0x7b42a38c6a8bf3 0x20dc41a883b0f7a 0x4a40238e9b0cbb) (w 0x27ec3de479d8a12 0x266c41b88351076 0x144c552873f008e 0x249c2ce8b9e8f97)))) (q (q (q (w 0x197402388ad1456 0x245e3e584d5099a 0x1e7448b8e9b0251 0x3abc2bf8598922f) (w 0x22b4461875b07f2 0x236c1cd8aa51592 0x168c41745998b42 0x232c39c8517080a)) (q (w 0x217a465c5a10f7a 0x1e5405b84831ef6 0xfc45588f410282 0x133421485a10b46) (w 0x135449a89a90eb6 0x2a943d68ac9115a 0x6e42cc88cb008e 0xc1c18589170676))) (q (q (w 0x46408d88db0ada 0xc1c094808f0312 0x15b6047856d0616 0x17e2465c5f11245) (w 0xe6c2848aa516ce 0x245e4bb81288bf3 0xa8414e83390bf2 0x4640c4808f0ada)) (q (w 0x222b6c8db0236 0x3bc075824d1662 0x494091879d0bf3 0x2f9c49988328f3b) (w 0x20e43f7865d1b86 0x249e06780471062 0x28ac50785a715c1 0x2a9445680eb09aa)))))) (q (q (q (q (q (w 0x6e43ce89270a12 0x46c08c8189011e 0x1e762b6810d11b6 0x3b546c3851d1101) (w 0x197445885ed0afe 0x169c32c865b0fba 0x22b426a875b1456 0x23c1cd8aa51592)) (q (w 0xa3446d811b0312 0x16623cec79d0672 0x464092820d0bf2 0x6243ce856d021a) (w 0xc1c2ee8dd48adb 0x1e74779811b0252 0x231a2b6c56d011e 0x166636f882f0e0a))) (q (q (w 0xa8414e8339122d 0x15b6047879d0ada 0x28022eec12b0505 0x10cc1438833021a) (w 0x1ea42eb85d5043a 0x13f428e87390eb2 0x20dc41c87bd106a 0x2ac44b245f99062)) (q (w 0x142449984cf099a 0x19442d685f9008e 0x5042f6849917be 0xfc46b88f6302c6) (w 0xa8c08c81251d36 0x28aa284c0450236 0x3d0a2fcc8ad0b4e 0xcfc0ef87d7008e)))) (q (q (q (w 0xfc409581290616 0x6242b685090546 0x37520c4c1b9011e 0x624284c3071dca) (w 0x15b402281b90236 0x3cec7084189811e 0x43407880e90516 0x15b617c824105a2)) (q (w 0x44408680c5114d 0x167414483d107ba 0x2d1c19f865b02c6 0x314702479d8246) (w 0x8741438e11021a 0x13543ce82d9144e 0x48c0c88b470f96 0x19740dc85ad0a42))) (q (q (w 0x6242b6811b11b6 0x26941f3479d811e 0x1444417848300da 0x22b402388310f7a) (w 0x145c39c871d0e0a 0xa2451580b7021a 0x4643ce81430b4e 0x236c047856d0236)) (q (w 0x32c419f479d8312 0x1354513812905b2 0x2b8410e865d0f96 0x6242b6811b0372) (w 0x1ea63ce88db011e 0xfa4017834d0739 0xc07783230a8a 0x20bc40a8f7900da))))) (q (q (q (q (w 0x2d1c3de88370a22 0x145c39c87050846 0x169c51583d71456 0x46c08c879d0f52) (w 0x12b404781890ada 0x7b470f432391b6 0x15fc31387cd10fa 0x266c32c865b0bda)) (q (w 0x1eb433184d5112e 0x236c32e80470f96 0x169c51585c887af 0xc8c146833907ae) (w 0x23c0c4856d0236 0x16643de432391b6 0x3b0c1a98ba087af 0xf143e187c70f82))) (q (q (w 0x23443928aa5115a 0x172c32785e4895b 0xb6419d8a27043a 0x149c714865a8b33) (w 0x151438b8b990b32 0x213c42984af0dee 0x1a642568405081a 0x1d6c26a84dd09c6)) (q (w 0x374c3c7870d0e4a 0x2b2455283f9078a 0x18fc45688a511a2 0x29dc1eb80470b9a) (w 0x46c08c85a10b46 0x236c04781890ada 0xf5c284832287af 0xc8e08d808f0372)))) (q (q (q (w 0x3cc21ebc9fb0fc1 0xa8c7648f330a42 0x62604781890646 0x2912191c1a50325) (w 0xcfc1ec82f71a36 0xf3c30985230cb2 0xbe428480c90112 0x5247ae85ac85ef)) (q (w 0x34cc07880e90012 0x29c45ab82d100a6 0x32417c82f70482 0x28e451342f78236) (w 0x135432c82d90672 0x32404487cb0cba 0x62417b811b0a12 0x356a1e7c1b9011e))) (q (q (w 0x1c05480ad0eea 0x51c2fc440d849a 0x3241e78be7081a 0x62417b811b0a12) (w 0xa2a1e7c1b9011e 0x38ec5f3840d117a 0xf3c24c84950926 0xbdc08d85090192)) (q (w 0xf3e0dc808f0312 0x20c08a80cf1231 0xce41448f5d0012 0x8742ef8ce905b2) (w 0x2ea4224844d1ec2 0x148432e85ad1726 0xbdc08d81190192 0x23c0c483cf0372))))))) (q (q (q (q (q (q (w 0x50c6ce8ce8881b 0x142414382890bbe 0x3d5422184490372 0x279427c8a22895b) (w 0x3c742588bb3068a 0x1b84145812b117a 0x1d64256833919d2 0x1d1439c86b91226)) (q (w 0x28ac2888517008e 0x169c21484490886 0x464064840d1eaa 0xf3c0dc82f70236) (w 0x2eca206c08f0312 0x11243ef84ad966a 0x1f5c24980470852 0xf3c20684990fa2))) (q (q (w 0x32404781b905ee 0x3d9217bc1190312 0x1344bb43cf8f56 0xbe43bb83cf0246) (w 0xa1c6c78f36879f 0x170c0a6440d8f56 0xa741838dd5050e 0xf3c2d18dbf081a)) (q (w 0x1cd434782bc829b 0x1f5c3ef8bb301a2 0x177c67482d90fa2 0x14845c98287043a) (w 0x132206c4490852 0x2e4c5d4840d0542 0xf3c08c8521029a 0x23c0c480c905ee)))) (q (q (q (w 0x13617b85a10372 0x3d9411f81bf185d 0x5360648289050e 0x1afc6ad83f5092d) (w 0x1400380a9015a 0xa8c143814d049a 0x46c02285090192 0x5347648f5a829b)) (q (w 0x13415180450512 0x624064808f0372 0x23e0038ed2809b 0x53639689d30add) (w 0x172a0c4c2a11af5 0x17bc3f442f78a8a 0x6ac7688188879f 0xbe43098bb91996))) (q (q (w 0xfd628e85068313 0x21a2206c0d11001 0x12be2428c6d06a6 0x21a2283c40719e9) (w 0x1f4a284c7f901a2 0x4440ee451183fe 0xfc41428289058a 0xcfc09287d3027a)) (q (w 0x1446150804d0a22 0x14740958c770ef5 0x149e3a585ef0b02 0x3cb22b6c5a90fa5) (w 0x1cec38e893f0d9e 0xb322b7cf170e72 0xb2c08a45998502 0x63c0e689db0506))))) (q (q (q (q (w 0xb0416941cb8396 0x36b40868598839b 0x34a450381cd028a 0x3c341cd833d0396) (w 0x72e46d81190236 0x43c042896d0599 0x7360c583370102 0x4a40e6839b1e19)) (q (w 0x14440e58dd5067e 0x46408d804d0fa6 0x17bc2c641cb91b6 0x228444b8629087e) (w 0xb0627e840f0e7a 0x72a0e6c1cd0251 0x72e02687d30b52 0x1e3c26d882710d5))) (q (q (w 0x22945528bc7115a 0x172624f88308b33 0x1f92000c0010d81 0x18942fcc7e90bde) (w 0x1f8c3f085470c9f 0x22da32ec8a50f1e 0x17e63f187e10bf2 0x151c452878f0c9d)) (q (w 0x127c2c088fa8c9f 0x20c441e88370fde 0xf3c6f74699808e 0x338c46d8cfd116e) (w 0xc1434c88a50f3e 0x23ea1e7c2d9196e 0x192c3cf88a51b1a 0xc144428f070ffe)))) (q (q (q (w 0x2194442887d0b02 0x1f4c2d482d9079e 0x72e0e58511009a 0x72c182c04d0ea9) (w 0xf3e02687d28397 0x1e6451d899917a9 0x144612087d31396 0x2b2c458811d0ff1)) (q (w 0x4743e64699915a 0x1b0655284fd1e0e 0x72c02685110735 0x1b3e56587d08a23) (w 0x229439c84fd0f69 0x236c79a86cf023a 0x1a6634c88788d9f 0x1f8c34c86cf0d81))) (q (q (w 0x229439c85cd11b6 0x219a0e5c1cb0a22 0x16a40e54511893e 0x7420e5c04d0fa6) (w 0x21e234cc8ad0806 0xc140e546c19e6a 0x1b3e58c82848397 0x1bde43981ed0f8d)) (q (w 0xa640a280811865 0x51c057823f0512 0x8d434441478192 0x1c5e4f682870512) (w 0xa8419e83390399 0x72c0648717053a 0x58c6f141cd879e 0x74c5f2433987e2)))))) (q (q (q (q (q (w 0x25140e582370192 0x3241434735839a 0x72c1e787350e97 0x20dc29388348e6b) (w 0x14c2293c0471072 0x4ac14080ad16fa 0x1dd613083f1049a 0x1eb43a685470e96)) (q (w 0x383a3bdc2d90a4e 0x1ab4142845f0256 0x162428e821d0446 0x20dc3d086470b0e) (w 0x1dec43d89ff0cc2 0x1e7c4e9874d19c6 0x149c4528ac90f5a 0x1dd4367452785b2))) (q (q (w 0x147402387ad0e9a 0x21fc43c843f107a 0x1524491443f9106 0x3c94095852f0a96) (w 0x17dc2fa83c102fe 0x284c323864b0af2 0x160428e879f1166 0x21dc41d8e1b1216)) (q (w 0x10fc293888110fa 0x72c0e6833f05b2 0x55c021443f8e6a 0x14bc2bb85791aee) (w 0x94c44787591336 0x2c244ea878f0f2e 0x160428e87910332 0x20d409485ef0a8e)))) (q (q (q (w 0x11c41e8839106e 0xa841e781b90c9e 0x10fc14681cd053a 0x10e3f387e10fc6) (w 0x28da21fc1cd0735 0x3a22293c2d91a76 0x2dbc293811d081e 0x2c9416c8a370a8e)) (q (w 0xcfc16c86470bda 0x72c2c08d7703be 0x22943b7879f0fd2 0x1f840218521087e) (w 0x7343eb411d8fc6 0x46469d8c8a839b 0x18942f68b250b02 0x11c452878f0f3e))) (q (q (w 0x10c29081cb039a 0x1fa42a3811d051a 0x10e3f387e30fc2 0x394a08ec44315b5) (w 0xa8474d41cb824a 0x10fe2d483ce839b 0x12645bb40438086 0x161e5478b008a4f)) (q (w 0x72a021c3050085 0x43c19b45f58542 0xa8430981891996 0x62617c8d7b1baa) (w 0x368c4cc810d0505 0x7ec0ff8d4f1822 0x10c17c8189067a 0x2bc40944189879e))))) (q (q (q (q (w 0x14845ca81d70316 0x16940c4824116ae 0x62602182f9079e 0x2b82141c18315a9) (w 0x46c78042a196a6 0x62446d839b0c9f 0x3562367c3cf0b56 0xe6a39ac1d31a8a)) (q (w 0x127c43047758312 0x172441d477b90fa 0x1544401858c8b93 0xc6414689bd1152) (w 0xf1420581290332 0x21ba2a8caa5115a 0x1cd46e7479189ba 0x154414e8127060e))) (q (q (w 0x6242fa87750d32 0x15463f18043079e 0x178c41984d516fd 0x17b44898b250caa) (w 0x145c581857f0e72 0x20bc2a38403113a 0x1484023883b106a 0x3ce479a88528e6b)) (q (w 0x1cd42e6863f0d32 0x1b3c1e785510b56 0x28aa2a8c0430312 0x11c32746998236) (w 0x6242d58551106e 0x30dc3f24551879e 0x2642327c0c9092a 0x193a39ac34d0256)))) (q (q (q (w 0x1eb43a684990a8e 0x15443eb87e1008e 0x193e3f381890d9e 0x7dc2b88b5d0271) (w 0x1af43128b8b0a9e 0x1be42f682d90d56 0x160c2c286550cb6 0x227c26a85bd0afe)) (q (w 0x266c3ed8f170806 0x241434788970e9a 0x1a843d686630e1a 0x128c3eb804711a2) (w 0x6e4194826f0942 0x151c02185ab0b9a 0x25140bb81288273 0xdd418c838d071e))) (q (q (w 0x24a4249827d0502 0x39242248cd11652 0x389408c87fe83ef 0x20ec42c886f0806) (w 0x360209cc5ab0272 0x34426e8d75122a 0x1f840fb8138871f 0x14840c4864f0b56)) (q (w 0x126402183cf0d9e 0x10fc18287e30aa2 0x2411f8d668087 0x6262748b4e8273) (w 0x7de2a38a051ee5 0x113462682431755 0xf3e0618950860b 0x10fe07681171ca9))))))))) (q (q (q (q (q (q (q (q (w 0x213442481890fe1 0x24444da4189908e 0x32ec2cc80091456 0x34ea2a8c8db02a6) (w 0x45c5528f47136a 0x32342a8800901da 0x32322a8c04311b6 0x36842a845718086)) (q (w 0x1fa472887d88aa3 0x23542fc45838fc6 0xa342b8865c8b33 0x236c02185990aa2) (w 0x16ac680856e8aa3 0x2dc46d82d305b2 0x63c04080ed022a 0x338a2b7c5510012))) (q (q (w 0x77c4cd893f03ee 0x33dc0ee873f0e76 0x4541d982d90502 0x2044d58d0b05ae) (w 0x236c00480f1031e 0x7de3f1856f0aa2 0xcac3f486dd0fc9 0x159c636858c8657)) (q (w 0x225c19586270c52 0x1cf4795871d127e 0x34ec28987390e76 0x45405b81170312) (w 0x2dc1c5418991b6 0x236c4aa81150312 0xa0421f81dc8313 0x1fc08a818f05ae)))) (q (q (q (w 0x624078811513b6 0x154402181f700fe 0x70416089fe8313 0x257403f8a2b1142) (w 0x2fc074828d022a 0x154446d81891b42 0x1f942f788a28313 0x1e3c3f187e90fc2)) (q (w 0x6240e0c8db114a 0x1f5c02381c08313 0x75c3af41898312 0x29b43cc8a3b17aa) (w 0x28ea0e0c2411396 0x7de1208521187e 0xb061208a6514e1 0x271c00480ed03ed))) (q (q (w 0x6260c481c10582 0x1cdc4198e511085 0xecc2d6432b8d82 0x1f4c2c187d68717) (w 0x1f6a21fc0430312 0x15be79c85518b56 0x236c21f81890736 0x51c2b841898fc6)) (q (w 0x299a2c1c189087f 0x22422c6c23f0186 0x12843f487e30b02 0x1dbc3cf86210c3e) (w 0x1666452865d0bf2 0x32453345838b06 0x6242c182410382 0x160e1cd85988383))))) (q (q (q (q (w 0xc1426688c50995 0x2a9419584d50892 0xe6c2e680430fc6 0x7043e981890b06) (w 0x6242b787e28313 0x311a0c4c1c10736 0x162c37d8bc91922 0x242c452899b0dc6)) (q (w 0x1fa43f188930fb2 0x62425084a30fae 0x62602181c10736 0x37dc5968c971129) (w 0x2f920e0caa51bfa 0x133a195c28b015a 0x15c55e8e110ca2 0x15be16882d70a42))) (q (q (w 0x160e16983011d51 0x34722c5c4dd0e41 0x1f622ccc2d71b46 0x37ec0ee45f98086) (w 0xc0c17e8281023e 0x3b40408daf05ae 0x47a313c18f12b2 0x454181864f80fe)) (q (w 0x8fc05f80e905a2 0x236a313c6270012 0x189c2b8465d828e 0x189e1cd81890086) (w 0x4522b7c2410add 0x1af64aa86ab80ea 0x160e2c1818d1d51 0x47a2b7c0070add)))) (q (q (q (w 0x45403a804f1946 0x105620a83328d83 0x371a367c5cd0f29 0x1024390c297052a) (w 0x1dbc46f88cd1af2 0x7ac4528e790dc6 0x3cd42f888b68eeb 0x22fc20587750942)) (q (w 0x1f843e9863f03d6 0x17c631385f90312 0x126424f84930fb9 0x2dc24187dc8eeb) (w 0x17c62f887e28f2f 0x3cd43ccc5ab10a5 0x234479c872518da 0x1f7c5aa84828f3b))) (q (q (w 0x2a943ce872509aa 0x236c3ee863f11a2 0x20408a86bf016e 0x1e762f886270312) (w 0x1ea679c8f571549 0x1ea23d5c4dd1ae9 0x68c6bb47a98b56 0x1bec6238687112a)) (q (w 0x22dc14b829508d2 0x1f2e452876f1ebe 0xcd412e8df908c9 0x173414686250662) (w 0x26440958be50512 0x12b442148038a8e 0x200a256c82d0fe2 0x1eb4371878f0e9a)))))) (q (q (q (q (q (w 0xd3425687e1114a 0x3243ba84950852 0x1ea424c849f0fba 0x10c07680dd01de) (w 0x102c3e544ad800e 0x1ea60a98aa50812 0x189c0c4863f0959 0x179a256c79d0be2)) (q (w 0x30c5fe45e78886 0x1f2e24f88410f3b 0x1f2c401cf39125d 0x2411f8599027a) (w 0xa3409c45998372 0x1f745fd82d90662 0x1b8c2cc87a9093e 0x4e63f08043114a))) (q (q (w 0xcaa2ccc1b91005 0x31343ba84950e6a 0x127c3ee87358186 0x1d3400485990932) (w 0x1cd400445998f5a 0x1ea424c849f0fba 0x16663d6874d0b32 0x62402181390fc2)) (q (w 0x4e625685f10c4e 0x2a940c4cecb1085 0x4e425689528e6b 0x1dd479c87988f53) (w 0x4e400480ab0146 0x17c425687a90b32 0x133209cc0430c4e 0xc0c5fd44ad89e2)))) (q (q (q (w 0x210c4b7883e8b33 0x189e4b98cf48be3 0x4e63f381390fc5 0x102c22e82511861) (w 0xcc45528ea51232 0x36e40688e251766 0x229437182df09ba 0x94602388d10e66)) (q (w 0x12f222ec0810d7d 0x23443998aa50a4e 0x1e662b781f68a4f 0x20c4ad85031d05) (w 0x2564382871d0f7e 0x2dc39c86bd022a 0x1c26e858b0a26 0x162e4218849108a))) (q (q (w 0x349420283a307c9 0x210421985a3107e 0x162c3f881170f7e 0x21244218841093e) (w 0x144c49e8e8287cb 0x381a2c5c99d1016 0x162e2d1858b0642 0x127c3d885a30fe5)) (q (w 0x1fe43fa87fd0642 0x1f7c35ec4dd0fd6 0x162e2d287990b16 0x1ee41a983a31955) (w 0x203c4ce880b1012 0x11e408547a98642 0x98c30a804908f3 0xc0c32c82d305a2))))) (q (q (q (q (w 0x1ce45528f0b09aa 0x168c09c4615914a 0x16943d486148f73 0x162c46d81170f72) (w 0x4e4021879907ca 0xc8456689a287cb 0xf961f287de8b17 0x115c1a3846b1bd1)) (q (w 0x20c16080b50c2b 0x1c35f845d0192 0x127c56243e587ca 0x8ba3ccc8410fe2) (w 0x1e8c2eb8439078e 0x14442b382eb029a 0x1eb44d48ac91e5a 0x53643188a50f3e))) (q (q (w 0x1284251885f0a3a 0x34ec552868d093e 0x2a9424f88628f47 0x8fc4cf8d3b0f46) (w 0xad413787990012 0x1e8e2c680088f33 0x176c1be85f3045d 0x10cc24080930d5a)) (q (w 0x220c43c80090a3a 0x1cdc26b84d910ce 0x23443928aa502a6 0x1a32117c7ad1352) (w 0x218c26d851d029a 0x1284251851110be 0x9bc3ec822f093e 0x10cc720414d8086)))) (q (q (q (w 0x1e642cc814c845f 0x15c402187a3056a 0x193c08a414d87ca 0x4e42d2814c8ae3) (w 0xb5c0d38d30829b 0x4e40a6824105a2 0x15340e0414d87ca 0x2a8c6488623052e)) (q (w 0x1b8c3d688970bde 0x5343ef43e5914a 0x16660648794829b 0x120c1ac837d0855) (w 0x193e6368875090a 0x193c05b80070f29 0x2a940a9872509b2 0x1f7424f803711a2))) (q (q (w 0x185630a82668f33 0xe6c3cc80070b31 0x2dc4ab4799829a 0x54c39284d90c9e) (w 0x127c01b88d1154a 0xa5c0f8464f8fba 0xe6c22e864e83e3 0x235a327c799029a)) (q (w 0x1044422883503d2 0x10ac1aa83590022 0xdf425a83430e22 0xd663ee84850906) (w 0x104646181170dbd 0x10ae41f85030f7d 0x29ac36fcea10cb5 0x10ac51388d705b2))))))) (q (q (q (q (q (q (w 0x104408a806900ea 0x1fa470885a3043a 0x2b243ad8521000e 0xd6405b84d50e6e) (w 0x2a940a984d709b2 0x1c3439286a10d72 0x1f7424f88d511a2 0xd662d780370fa6)) (q (w 0xe8c1aa80d30de1 0x8744298ad51d86 0x20d40c18e110b46 0x148401b800706b2) (w 0x135c46887250e1a 0x1f7424f8aa509b2 0x375a01bc7d311aa 0x289c56a82d9096e))) (q (q (w 0xda069c4d50306 0xa5464b40378086 0x1be416c8b65112a 0x20bc3708ac70cb2) (w 0x3242d18a6704ce 0x1f4c09c882d107a 0x135439b88d1120a 0x235455284d909ae)) (q (w 0x87406943598086 0xd643f480c914ce 0x2b243ad8737154a 0x10c0a688d50fa6) (w 0x2aa42868d5486b3 0x234438685a3105e 0x10ae4ad86be8823 0x2aa42158d0d0fd1)))) (q (q (q (w 0x10ae67f80430306 0x34c25bcaa90fb5 0xd34208842b0b46 0x299c24a8429043a) (w 0x1c24c80c90eea 0x1d6c09c864f006e 0x53446a87d31592 0x193c01b83590086)) (q (w 0x4e42d2814d0272 0x1a0434a80bc806f 0x31b4637801506fa 0x19ec3ca80930fca) (w 0x135c468872504de 0x1ce428b851309b2 0xdc3ee88d5114a 0x3d1205ec043029a))) (q (q (w 0x2f400480c31562 0x1dd205ec139006e 0x1f7406484951c76 0x53405e8499093e) (w 0x90c55885ea817b 0x14840a6c00901a7 0x4e201bc037017a 0x1f7c01b80bd8b4a)) (q (w 0x1e842518e36806f 0xb841f28bc91922 0xd6602388a50dc6 0x325c0e086f51d39) (w 0x2f242708c9103c6 0x1b8c24f88ad154a 0x11c4688725114a 0x2294371877287cb))))) (q (q (q (q (w 0x15c00389aa8823 0x47a215cd0b17f6 0x1694646464f8212 0x1db233dc1390086) (w 0xe140e04695979a 0x1e3c45686950c46 0xa5444a81e303c2 0x70645286e30662)) (q (w 0x7044338de50901 0xecc02b82d305b2 0x2afc00488d10e4a 0x135426684cf0852) (w 0x19ec05e87d3154a 0x10fc311c5f9006e 0x21e47208882887f 0xb5c16c821d0382))) (q (q (w 0x10a41d9805705a6 0x13544d484cd099e 0x1e8c3e98aa50f5a 0x10fc31185f9006e) (w 0x22520e0c1390b4a 0x324416c86491c6e 0x127c288842b0ace 0x22943cf86e30946)) (q (w 0x1f944ee87e8887f 0x15c10e84d30852 0x1eb44d482d305a2 0x2f3442b4623806e) (w 0x15c16b821d0bb2 0x1334267842912ca 0x26a43cf864909aa 0x187c3f488a50f5a)))) (q (q (q (w 0x225419881e103c6 0x16343d1862305b2 0x1f4c45286e3087e 0x17e401b8043191a) (w 0x2d54356443f8382 0x159c3d0851d09aa 0x1446288885f10c6 0x14441e7845d0011)) (q (w 0x10fc47c82d90cba 0x70424f8499006e 0x26a43ad8f7a8383 0x2a943d68ac909aa) (w 0x45221fc8451092 0x10a439280510f2e 0x1f9446585d88a23 0x1444220834b06f6))) (q (q (w 0xb6410e889503c2 0x2402b82d305ae 0x10a455f8295052e 0x13342678c610822) (w 0x1eb426a83c51352 0x10fc55288ad11a2 0xdc0e08c8d0fa6 0x2e9a14bc0430272)) (q (w 0xa5464987150a3a 0x1b8c4d483310c3e 0xb6444a88a50f5a 0x12cc215885f10c6) (w 0x390221fc4a1093e 0x1ab2288c2d1043a 0xb64198861f0a3a 0x26a445286e30a22)))))) (q (q (q (q (q (w 0x10a43f287e10f5a 0x10a46a0451189a6 0xfe42e54567899a 0x130c329868d1b2e) (w 0x77c30f856709aa 0xb6410e88950662 0x144402b82d305ae 0x22943d686e31352)) (q (w 0x1f6421f87a30b46 0xa5c24c8c8d0fa6 0x4e40e080370086 0x1f920e0c1390b4a) (w 0x1f5c3f487e106b2 0x10c0e087d30fb2 0x2fd46488e36852f 0xa5a1acc83510f2))) (q (q (w 0x1f9214bc1390b4a 0x2a9426a87e11ef6 0x1d6c3d689a9006e 0x70446a82971592) (w 0xf3c2cc42978086 0xa5c24f87dd0932 0x4e42d280370382 0xd4c1ac8d248383)) (q (w 0xf9441742978fba 0xa5c4b28de5107e 0x1b8c392848106fa 0x22944688aa5115a) (w 0x1f4c3ee849f0966 0x349441f429791aa 0xf3e4ab800886b3 0x11240fb80bd052d)))) (q (q (q (w 0x13342678429089e 0xdc0e085cd0086 0x11240648492817b 0x2a9424c849f0fba) (w 0x135401b81c1052f 0x7dc1cd40bd817a 0x15ba05ec1c1017a 0x904539899f1b4a)) (q (w 0x133c028811483ef 0x1c943ee8483016e 0x7dc46a844911a2 0x2426684290086) (w 0x113c22487dd093e 0xdc0e080bd099a 0xf9426a829687cb 0x70405e81f711aa))) (q (q (w 0x4e42d28043006e 0xdc0768953006f 0x1f7c2d286bc817b 0x168c30a41c18272) (w 0x1cd455281c10192 0x10c05e81391bb2 0x1e520e0c0371242 0x127c3ee80c90b4a)) (q (w 0x70605e81390382 0x2a42d28a630ee1 0x39b43e241f78146 0x7040fb8138852f) (w 0x3bb442441c1806e 0xda0fbc845105a 0x230a0e0c1c11266 0xa0e10e80dd0506))))) (q (q (q (q (w 0x33c29080091c22 0x127c46a87d3154a 0x22e476a43e58fba 0x28c05585e90bda) (w 0x148446a83e50152 0x4e402185a50fba 0xf9605e81c1006e 0x3240a6828314cd)) (q (w 0x149c3e98521019e 0xf9401b80cf0192 0x7043ef804311aa 0x2f609c85a5017a) (w 0x53605480ab0bd5 0x53401b89310179 0xde01b81c10a42 0x20fc05ec51d00cd))) (q (q (w 0x1f9a0e0c8491086 0xa342ee4283806e 0x342c02786be87cb 0x88c672443f8856) (w 0xcc45a582bc8a23 0x16da293c6eb0db6 0xb1c19f45679832 0x16de0028be48b33)) (q (w 0x1f422eec21d1c59 0x115c52745f985be 0x4a2311c00519b6 0x294411a82cb1a72) (w 0x3bc719465d9aca 0x1a5662f834a8cf7 0x17aa2f3c6090bcd 0x267a35ec243089a)))) (q (q (q (w 0x3d44d546db847e 0xec426546e1800e 0x1c460c182be8deb 0x22ea351c0ef0d45) (w 0x45438ac4cf0896 0x1cd6064893304ce 0x333a3b6c0ef1645 0x3d426747738186)) (q (w 0x1bd41d247758762 0x904076894a8deb 0xecc37047959866 0x9a40b882aa8f2f) (w 0xb5a3ccc63b0c66 0x88447147a3935e 0x105e06084168f53 0x14823dcc9930229))) (q (q (w 0x3a6415f47cb8b4e 0x200e67089288ffb 0x1792404c36b17b1 0x209e31b8a9514ba) (w 0x17a2418c9890fad 0x2ca41cc46d08ee 0x21c08a40a18142 0x206a431c0c70167)) (q (w 0x3604438487593c2 0x1034438488f90b6 0x8c00f8494881b 0x224e0f587e29123) (w 0x1996332866710f9 0xdd244ec0471551 0x32435f84951122 0x4645438514913f)))))))) (q (q (q (q (q (q (w 0x11c5f948a3820e 0x22de0838bc8914f 0x1f8a45cc1071669 0x28da45dc79f146e) (w 0x1e7c2bd8d810572 0x23444528a130e66 0x160433380471216 0xb8418442b9820e)) (q (w 0x2e043d243099086 0x41c43583090806 0x1e9603686ca8613 0x244c1d18b111b01) (w 0x31c58a48c58eb2 0xd141a384f6918f 0x15f45a184ba89ef 0x1b4c1d181831c5a))) (q (q (w 0x1b4e08387591226 0x168456d84291139 0x1f6c54384f709aa 0x351c28a489d8fbe) (w 0x232e083840500da 0x227246fc3a318e9 0x1f3a44ec4fb0232 0x41c42d8dd11c8e)) (q (w 0x41c09986b491f7 0x24461468afc8d6b 0x301a48ac51b0b0d 0xb8475e49178ac2) (w 0xe8c15c4921907e 0x41c34842b9908e 0x192c2c087e28d23 0x24fc49082b905c2)))) (q (q (q (w 0x46427d42b99592 0x249e22682469243 0x227402384d50571 0x3b8c46f42b9820e) (w 0x76a46fc107056a 0x143c5b8815f070e 0x100c39c876f147e 0x20fc4238581118a)) (q (w 0x41c17082e305ca 0xb96082889e85c7 0x231651b891f1b01 0xae4333866b108d) (w 0x41c70d42b9913a 0xae649082b8913b 0x247e31985370bc5 0x178c2f282a7124d))) (q (q (w 0x1242494cb1d0c6e 0xae43ef492f923e 0x41c44542b98fd2 0x24c66b287d29117) (w 0xae423884f70961 0xb8c36988ba9283 0x16843ed83090ada 0x135429289410c36)) (q (w 0xae654382b90932 0x14042f68ba51551 0x1f64290804705c2 0x135415c87db150e) (w 0x2b8c09442b98fbe 0xae649082b885c7 0xc26428840310d5 0x1fa2280c3a30e55))))) (q (q (q (q (w 0x32466442b98572 0x195a45dc4170926 0x1252490c5cb149a 0x227c06480f71d62) (w 0x1f7c26a8aa881ef 0x22ec21487db12fa 0xad402385a10a42 0x41c02388aa913f)) (q (w 0x2ecc3f9494192fa 0x13544a0494b90a2 0x41c78b489f913e 0x332405285ea9283) (w 0xd1462249518926 0x258e0658bda92b7 0x14e606485390929 0x179c67482650555))) (q (q (w 0x18cc353853911da 0x14e620b8603152a 0x148407b88ed0bc9 0x1a9c30184170a72) (w 0xae444f82b512b6 0x1794226879a882f 0x156c34985211b2e 0x1a9c15a84171706)) (q (w 0xae444f86030c66 0x19cc33b8846882f 0xc1c07b82468a73 0x11342f28b9319d2) (w 0xad42d085210bc6 0x3de4ad82b9082e 0xc1e248853d1175 0x11c4cb8a2b0d19)))) (q (q (q (w 0x3dc26a811b020e 0x249c2f140f7882e 0x179e2d4852114da 0x3dc3cdc119082d) (w 0x35f458785ca81ef 0x256c6b6889f98f6 0x3dc3058a330c9a 0x2b6a07bc4170572)) (q (w 0x2cd44a54307860e 0x1f7a45dc107008e 0xc1c21488bb1552 0xad402384d5132e) (w 0x3de3cd895b01ee 0x1242183c66f0fcd 0x156c29b834b08da 0x24344d8852107b2))) (q (q (w 0x180c3198a951252 0xae415a841701ee 0x11c44ad84b081ef 0x1264552441781ee) (w 0x1354023897d0a6f 0x2a923cdc0f7020e 0x234c42348bb820e 0x243624c8f2091a7)) (q (w 0x105a493ce750669 0x3e0220bc79b0232 0x91c31885610b4a 0x178c130844d1242) (w 0xad42d0852112d2 0xf4c15c860319d2 0x105c23884f907b2 0x1b4c3fe424781ee)))))) (q (q (q (q (q (w 0x60c3a287390d1e 0x41c29c85128c63 0x12ec1d1894a8da7 0x16a429085e30852) (w 0x1ce448986310fa6 0xb6424c82470da6 0x105c301847119d2 0x41c26a82b901ee)) (q (w 0x1f6c789850e848f 0x34446f46d3820e 0x1b4c33988550ff6 0x3d6418a46318c62) (w 0x179c2d482a30a42 0x1f4c30180451dba 0x135412380450c62 0x33a416c8499056a))) (q (q (w 0x105c15c860308e2 0xae45c187df01ee 0x3de07b84170952 0x2132123c6730fc5) (w 0xae64bc88850ce2 0x2b7a20bc8d51551 0x222f3cabd0482 0x398c42d46318f2a)) (q (w 0x1e6e07b87d68da7 0x161a3fec3211439 0x3a9a2c3c4910a7a 0x1e9246acd8b0ac2) (w 0x211c3df83a3080e 0x1eea3d2c10718fe 0x31ca46fc7c70266 0x1ac33e49219786)))) (q (q (q (w 0xf9c25d8d810072 0x145439c87051226 0x1ae08383a3080a 0x29c233ec8e11391) (w 0xc92494c1490196 0x25965ab8c2500a6 0x12da20bc417105d 0xae429085e7100e)) (q (w 0x105c2908b010852 0xae458084290b4a 0x148454780f709aa 0x2a1c55444178b42) (w 0x10a429b8ada8bcf 0x41c54385e70a6f 0x169426a88070fb6 0x2be22f3c5a109ee))) (q (q (w 0x179c17282410192 0x148420b879b09ee 0x4643ef84fb0b42 0x2a242fd42e589f6) (w 0x284c3cf85010c8a 0xbb439889131336 0x16041d186910976 0x4ec5b84417820e)) (q (w 0x1d64482876f0f3e 0x41c20185810ec2 0x4ec48a85008277 0x20dc41d84170852) (w 0x1354417883d105a 0x259209dc2b90a4a 0x105e4948abd1466 0xc965e183251241))))) (q (q (q (q (w 0x161c2f081091655 0x3dc27d82e50276 0x161c23884b08b0f 0xae425b458789ee) (w 0x2c042148417100e 0x4ec2d48587151e 0xb9427d80f709aa 0x1d844828d748277)) (q (w 0x20bc41e88370a02 0x105e29e84908573 0x144c39c875900cd 0x2407282d302f2) (w 0x41c24c851b150e 0x3940718ae481cb 0x125a071c4d50fb6 0x105c071836f018e))) (q (q (w 0xb9427d851b0572 0x10d2071c4d501ee 0x1f6c06f82d502f2 0xae407184290bc2) (w 0x3dc17284fb0a36 0x50c14240e389aa 0x38a072c2411bda 0x2592071c4fb0212)) (q (w 0xa3477542b99252 0x1bb435c83350386 0x157451588a30e8a 0x5e40c687a50252) (w 0x85c63f803111c2 0x37c08b82d105a6 0x1f6c65987d3150e 0x2f5c40384d50fae)))) (w 0x85e08487d70572 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(11,59485062437019035034756677438475403335),(16,101167351849095),(18,6899911046515666509959),(27,74961887142613322904313950),(33,1116998822741934174),(34,139104932995265),(35,516155),(38,869295341987151919),(49,837769589873303595),(51,1630356947285434410),(53,38689020838448696840650769),(57,2877773149089082458118),(61,788223404620783751),(68,9150688575523980214422),(71,73148092724462484783751307),(80,116562393989269),(87,14429921343),(89,113809789468807),(90,8486470663288824971407),(94,13355960679953819361322),(105,8966153571994233585811),(106,1824007880823758854),(107,2139948428184489377798),(113,41875611064755450196934542299667890267),(114,75264598429064819509657769),(123,8966113035201688485947),(126,47189460052425859839010432891090083866),(127,66196621656182437750923407),(128,73146911988722732079726738),(129,105563519320203),(131,95),(142,73450730016758360065032392),(144,222104838832168),(151,13208413748962376736809),(156,74962256289190918019350622),(157,41875712506515238323955403262678007899),(163,968376736504209471),(165,616564265785070719723181252782),(166,133605830647955),(168,55012618834602977764950150),(169,544987237864570942),(173,891425031574052344718489616454),(179,13423141001),(182,38689094494803559316799526),(185,131957033476281),(189,91276187042908412123127846),(196,981890282352779328),(207,4612095889978306289712),(223,73147945028910507017592978),(224,896341736498410267312667492394),(229,8929061902373466005673),(230,8929264569304701395113),(232,136351186878542),(237,36271648864101102147436584),(242,981870490338172944),(248,96718788480624496822525969),(251,896341736941069071388714205231),(252,33851841631294956146851856),(266,8855504605810728960144),(267,12656163645954363655961179820116822250049098160347139072024634),(268,1099011915244781735),(269,75264598406562216347639958),(279,13651108585133172252722),(280,1080949682140225564),(281,34456525915544702910005266),(291,1966209),(296,38689795615217189063712797),(300,114852675792881974466011165),(307,8486470663288824971398),(321,9150620989088540393566),(331,981897978128842833),(332,828762948495360138),(336,8486331036855090684078),(340,73148092724472930144239754),(342,136352328261814),(344,136351858475181),(349,1414163272303001642),(350,1414163272303001626),(351,1414163272302936090),(352,73450729886136376067539078),(353,1414162721943142426),(369,9187347846801613250732),(370,76171292838830481711227086),(377,37478951172067865624117276),(379,1085497266528452713),(381,103916399558813),(386,1117026312680562835),(387,2031745),(388,1080983771161509969),(391,1139544860908757149),(394,75264635363083714307678358),(395,9187347846252058771629),(396,1139516820946280621),(398,15637487750),(401,97318457401482),(402,8965964399368870273158),(405,8929174493463661822102),(411,465521978879489530049099808910),(412,599232499111769452597506089134),(417,216059672625224),(426,103375480398456633684475911),(428,8486466157489234174016),(429,11437499272096421175334),(430,6937391252185562137352696987500616),(431,6775131975356348764950071230414920),(432,9187568539678377894089),(433,539804728908916651923290013831),(441,977398780709625990),(443,1035947225669755014),(444,1121523863249158325),(453,8855473103705027756171),(454,1094502817254269129),(455,508956790974013469),(458,1878064824006098994),(461,1523775),(464,27506161805062804009533446),(466,990912328639299788),(480,199018182058061),(484,4612194969170108440593),(486,941365585442832528),(487,788214607252701318),(491,13577839532692562370577),(498,824256598410469415),(503,5132024100098759596887591351304328),(504,8929061902373466046630),(506,34760417753075723381653526),(518,9298140883638609731611),(520,5131994362031248947700329339142200),(521,1139547611231748280),(522,316932297389292595607324934182),(524,1418697111453122602),(529,131955422773392),(530,117112015798416),(531,131955691233424),(533,599229175598801197092744413318),(542,34457669766817254566592530),(543,599229174639565999459250823302),(546,972895731307430035),(558,968374536943911051),(562,7627107077052457967525339045756980),(563,1823996883291488266),(572,74054823978158554413744268),(594,4427619445341766123592),(598,1139531116342124698),(599,6937153602757642903437406078885910),(607,856689267197407851383156326406),(616,990912328102002771),(635,138553297944777),(637,138553297944732),(638,1585329197550338065),(640,13356005721448121065551),(641,12322888959833657434129),(642,1585333595462557769),(643,100949475365900790123339790),(644,8486484144393913065499),(645,38689869442723682464489519),(648,2332732137901572505995236178280458),(652,297140370178339762276472905775),(659,8681324441756734285429564993134618),(661,1139516821147631786),(667,4665486585323835895321396261838910),(668,16107700353),(679,6368958884011645846577117779017768),(680,1433678),(682,1121523862846480534),(689,75262753556496865457176744),(691,76473561092630749182853276),(694,1892398),(695,626471110608410154864590667915),(696,864787346192810134),(705,9334894775043940892811),(709,4722789856972504424465),(710,69521167570066619963170950),(714,1085495067303846033),(716,7121285486749288890523),(731,8929061901822569136263),(740,1117010367815032890),(743,9187564022332975931565),(750,1414228693312036911),(760,856720401243575448699555807258),(762,8929093428670369226921),(764,85766269542459),(767,37480832969660159670714408),(776,1121515068766748853),(777,9335169527061367193780),(778,599232500292500697545736077446),(779,9298262528113656627335),(782,1085495068377850032),(785,8929206034605582499975),(787,13023865234634687766542),(792,8966085996559346057350),(796,1121530463204868153),(807,121508921319568),(814,41210429062822676362931739224911757447),(816,916151800548492188689950965810),(817,233105055793214),(818,136355549028477),(828,213856219643910),(829,120410416005259),(830,8965959888621007880326),(831,213308745809960),(832,213310893555784),(833,222652312666118),(834,1012735900909727103666564030482),(835,224853617901608),(836,824257699600760999),(837,3023169),(838,576512435524599870),(839,3547451),(841,128107534688406),(842,9187446939189568438456),(843,3186971),(844,131955221340241),(845,3514653),(846,181972664418344),(847,103366643605651),(848,237503102304318),(849,120960977592459),(850,3187015),(851,1139547611231617208),(852,162181455118376),(853,84672462856331),(854,38689906390261073732845630),(855,1892430),(858,38689426536200734379425806),(860,3547439),(861,9335174029561080512725),(862,1094498968694874259),(863,118209782169742),(864,9334917295240161443979),(865,9335174031760506552529),(866,3383607),(867,1139544861982597307),(868,1121530462130905270),(869,1906744597028558015456429025345550),(870,3547447),(871,569508639874179046496250413171),(872,3350841),(873,9298086840439994327101),(874,18740564079055466314121230),(875,76473745654669618575777965),(877,76471457997163262328856714),(878,14020088512500852293692),(879,896345061118120063517495615535),(880,8929210537655118815371),(882,846779546229653676),(886,3547457),(887,38689094494807957900247062),(888,3099395317538511470598),(889,218258695880776),(890,990912328639299723),(891,8855473062466562695215),(892,222656742391880),(893,224306009833544),(894,11806479192865622130736),(896,9150620988537844391975),(898,3383631),(899,1094495120403939478),(900,100615649910926),(901,3481935),(902,3514703),(904,1414163272302977050),(905,33853022367048455967801360),(906,66499000721098818089771142),(907,7121285486749557317782),(908,599232499111764944048062873743),(910,3383639),(912,299614435835041842712264810553),(914,3514711),(916,1657386792527913033),(917,1630371792168960074),(918,3416411),(921,3514715),(922,69521352181640139468365958),(923,68725584363582),(928,508966138500841551),(929,12322888962033217830991),(932,3023207),(933,118209849516210),(934,3449191),(935,13245041498890371907606),(937,33853797224871843798024232),(938,1974318),(940,3383659),(941,3416427),(943,134702725243050),(948,200666509836360),(950,120960977576075),(952,101167351947411),(953,69521315270132644193656966),(954,990912328303599755),(955,869297544702107822),(957,1117024663345430617),(958,2353044269853599608671035514503206),(959,35063092006406587828027439),(961,1094495120404390089),(966,76171219011314642461261996),(968,1117012562409136157),(969,9298276039463033053394),(970,8966085996559346000006),(971,8929210537655454359691),(972,9187523502581048852617),(973,8966113035201688486074),(974,968376736504135827),(976,37783396492988639789695036),(977,8080642281020952273050),(979,508957341333971006),(980,93696215650149293718151206),(981,1585329197348937757),(982,230906032537662),(983,824256598411174023),(984,316947410474810426097557692478),(985,96718788228421268221132829),(988,963870386151342219),(997,1859791),(1022,11806492730053185994799),(1025,73450766923757856256327884),(1026,1094502817254269082),(1027,105565331505215),(1028,118761685901447),(1032,1080963977804906559),(1034,1040432681274458250),(1035,9150666052579047956630),(1039,1117010367546597430),(1043,75264635376617605148704950),(1048,1135009371148263485),(1052,1094498969097773234),(1073,118211392782471),(1082,1116998272918487097),(1091,864786795631353905),(1092,1504246261309063238),(1093,1022603762376592206078753235018),(1094,14832836817),(1095,104581381537576550012780570),(1096,118761685377159),(1097,131945757810735),(1098,4722789856972907184176),(1099,3449209),(1100,136354006204625),(1101,3383599),(1102,27717009467),(1103,614091105973980459235259416756),(1104,4464634535077439209528),(1106,227057741840446),(1107,11806492736650255753272),(1108,38690090862203211029659704),(1109,8855364967278876262462),(1110,576512435256164414),(1111,120410684416142),(1112,1080990364070625361),(1113,3481959),(1114,38689869442727530151264294),(1115,68723839295536),(1116,23287824446),(1117,70374918914110),(1118,1040450275608158358),(1119,316949224232528776009104212016),(1120,116562259992721),(1121,981886983817895994),(1122,37783101241499018867474458),(1123,118209513709706),(1124,91277699689437103546294314),(1125,4722780857471039037457),(1126,1441214007528063023),(1127,1080983767806247005),(1128,235304079048766),(1129,8855301932278463569979),(1130,616566985831226315848868618414),(1131,1360119526280519694),(1132,12885418031),(1133,16644751449),(1134,911162559004888571988586995760),(1135,8486322008206566809616),(1136,1094477525801844870),(1137,11437526296992653131814),(1138,299616854461565931802300153900),(1139,9298276039463032791218),(1140,1080959577744744497),(1141,118211527385238),(1142,837771247731761298),(1143,139104596893867),(1144,2629947),(1145,220455571390504),(1146,1139547611231568050),(1147,842269349062525062),(1148,6936818045462168944774),(1149,100954604024655382099607599),(1150,1121530463808848073),(1151,950362337122140307),(1152,13892731023),(1153,11806492703664571375664),(1154,3514721),(1155,2892097),(1156,36573289906100810423828520),(1157,1909594969065898043),(1158,1080983221405712446),(1159,3449143),(1160,940909693458729988909940834361),(1161,3383643),(1163,1121528812863414441),(1164,4722789854223926706202),(1165,105565599572026),(1166,119859653386330),(1167,75264635376620353927921863),(1169,3099395317540793450536),(1170,544987236320862256),(1171,96723215973956399202287664),(1172,8966158069546815512711),(1173,3481903),(1174,113809252540550),(1175,75264635376620353927962834),(1176,968374537145081902),(1177,14698111110),(1178,3449175),(1179,38689426680315922522431502),(1180,2810191),(1181,139103053766856),(1182,2892119),(1183,3416445),(1184,1585399024055222364),(1185,4427475312559356477480),(1186,106114953126063),(1187,869297544769192109),(1188,1139516821147631770),(1189,104580127104908851625443387),(1190,28413151358205853660839984),(1191,120409073827982),(1192,73450582442805770187129014),(1193,102814740201606),(1194,12550627462),(1195,96217603424395),(1196,102816082477195),(1197,121510666248348),(1198,113811198787734),(1199,1139543211641364653),(1200,102816619585650),(1201,972895730502393991),(1202,8965964399369407144070),(1203,15435980899),(1204,1139547611231699122),(1205,139102919409821),(1206,842273747645841542),(1208,8080624277619236593798),(1210,3246982779830578323470),(1211,9335169527061702738093),(1213,9298280537558256320614),(1214,16644571265),(1215,9298028305192797995054),(1216,1139547611231748312),(1217,2941271),(1218,990912328639307915),(1219,8929260079443331440723),(1221,4612109392530649776157),(1222,8486340029205837258813),(1223,8929206021953145167936),(1225,117659959222411),(1227,16644964481),(1229,3481969),(1231,9334894772295564476554),(1233,11806492703664302841873),(1235,8929070911221921120426),(1236,3449203),(1238,986403780940742794),(1239,986406528444915883),(1240,1139547611231781052),(1241,118210855911559),(1243,8486484158686758821927),(1244,972895730300936330),(1245,100615649869962),(1246,38690090808160015501213752),(1248,120410952917143),(1249,73146948904731627220058258),(1250,98967926169768),(1252,842270998531358858),(1253,1859759),(1254,1918659564040838266886),(1255,1918673076490464280582),(1256,842258352066740240),(1257,3416435),(1259,11142112676136213594126),(1260,35063091988392191936053318),(1261,12282159242),(1263,1139514622124392616),(1264,136352327213111),(1265,316932297389292601654705995802),(1267,76171218835662161023672476),(1268,69955552220664109067963232467118645286),(1269,120960977617083),(1270,869297544769167533),(1271,1089975025887764626),(1272,1135041812513841332),(1273,13208332681418425950255),(1274,1072111691360620170398830813226),(1275,101167352037514),(1276,1139544311555645621),(1278,1089992620221554834),(1281,1139514622124327080),(1283,11745247375),(1284,1139531116342493384),(1285,109411541598346),(1286,1117027414004408500),(1288,139100906021032),(1289,3481963),(1290,134156727926962),(1291,139104060407989),(1292,11585073225236054728730),(1293,1094495120403906699),(1295,1103514963975757970),(1296,1103514961828012178),(1298,4280162598437968822346),(1299,4722789854223926706223),(1300,93698170950976262201860146),(1301,131955220938833),(1302,186372858675272),(1303,5111736710019457214804648511569964),(1304,1139544860908855483),(1305,136355885326525),(1306,1080943079768596527),(1307,1711436585461579836),(1309,9298276039463032750258),(1310,1094495120404332698),(1311,1657393389933035568),(1312,7084252354570109820987),(1313,118211594215559),(1314,995413729243398294),(1315,936862535503896711),(1316,986404880519880904),(1317,134704738697353),(1319,968389382498336903),(1320,136352328261805),(1321,121510196502728),(1322,623997044361407791259610415304),(1323,1035933475129811008),(1324,136904768684149),(1325,874060931337305936670510252112),(1327,9187577558973267247304),(1328,1139544862251253964),(1331,8486326530506415587462),(1332,17833685210871661313736710),(1334,134156727500975),(1335,93694038682141518159069203),(1336,1094477526070509718),(1337,1094477526070542490),(1338,869297544030929050),(1339,1974499),(1340,139104060407869),(1341,139104060383445),(1342,1139547611231781084),(1343,1558314196654440474),(1344,126447528566823),(1345,9039899997201130422428),(1346,963886330949066886),(1347,16913006721),(1349,103916265373863),(1350,1094495120471548054),(1351,133605831188693),(1352,1094498968963555482),(1353,1121530462063894697),(1354,136905573990569),(1355,118211594494102),(1356,8154384215269987958920),(1357,120410617782426),(1358,1094498968359362743),(1359,18438258805648117498970122),(1360,101167352160403),(1363,38689094629935189986885658),(1364,4722780864068645937214),(1365,562999986703908926),(1366,130304812941480),(1367,11806479192865823457309),(1368,1035943925054292115),(1369,120409141239986),(1370,4722762847470978908182),(1371,981884786002575423),(1372,4722780864069048614938),(1373,287236849347507371761057022026),(1374,1099011914909311159),(1375,116011027513491),(1376,102815746965565),(1377,136902151184556),(1379,193522167308361),(1380,228707009282110),(1381,4722929484506019119133),(1384,15200693646216236204092),(1385,1121502422369714342),(1386,4722789853673566847002),(1387,118761685926023),(1388,4612194976867696492592),(1389,8486475169637500305608),(1390,13577312604387052888111),(1392,8486331036855090659496),(1393,1121502422705234089),(1394,1094478076094660755),(1395,75264487744112722557165768),(1396,1121498024323219628),(1397,13208413754460270772294),(1398,824256049930616982),(1401,1094498966614499475),(1402,1121529913046130869),(1403,1121530463808970968),(1405,1080992019110232231),(1407,1035927977571672118),(1408,9298276039463033012434),(1410,297140974715045566830726447156),(1412,7626800101776549144912080545464376),(1413,132503232192657),(1417,12322934004626561294410),(1418,98416425255046),(1419,1040450275608510671),(1421,101167352135815),(1423,316946806196318507278103183408),(1426,1099011914909573335),(1427,133605831123122),(1429,103366643826845),(1430,1842040971433844776),(1431,102814740267142),(1433,1022417731935420554),(1435,119861331779735),(1436,9003105606939157668054),(1437,6899906535768945041562),(1438,95669055742095),(1439,4169450600000951689263),(1440,981886983818403975),(1442,25390246441298028774383656),(1443,133603012305043),(1444,100615448576138),(1445,100615380738099),(1446,1139540462862344379),(1448,1040449724778430602),(1451,1094478076094898346),(1452,1040449725516931207),(1453,1508769654561849426),(1454,100949106390483070995275783),(1455,108202698242195238399959087),(1457,257522661627190393526674931791),(1460,9799082127),(1461,198463056855046),(1462,34760602274561305340469327),(1463,4612194982366194303038),(1464,1657393389933232207),(1465,9335174029560409325768),(1466,9335174027361318961352),(1468,316946806048744554688426737712),(1469,103366642786331),(1473,139103053611165),(1474,16644776141),(1475,13429788193594314154028),(1476,896317493198766215),(1478,14020102025498824941660),(1479,118761685827667),(1480,4908912642396202648349303235002568),(1481,1139544311555875029),(1482,1139544311555596466),(1483,12322848430735546228806),(1484,6937420966373282454330931436748870),(1485,130305953980587),(1486,1094475326778867880),(1489,116008611299462),(1492,1117010919316668566),(1494,198465338834984),(1495,80274080784522),(1496,1094477526137757831),(1497,1558295504352665629),(1498,134702188298408),(1499,11585118260682304167978),(1500,1139516821147566234),(1502,8929066404872709161106),(1503,11437787504121840328726),(1504,15200693613227263066160),(1506,8929215044004330766538),(1509,103367400792108542938767439),(1511,8929188018558074314926),(1513,73148129640483477639512268),(1514,1094477526137757862),(1515,127008090284167),(1518,4722875441310759247934),(1519,1121502422705299632),(1520,4612172458869559615517),(1521,1139544862318362829),(1522,8929061901822569136274),(1523,1089998115900416135),(1524,136901546647641),(1525,136903762043084),(1526,1040450275608289415),(1527,9298280542513911234761),(1531,1139547610493149365),(1532,1139547609687875765),(1534,842273746773524627),(1535,1612416766616059942),(1536,1121529912375042229),(1537,1135041812513849533),(1538,1139540462862180509),(1539,1121523865061089449),(1540,1121523315305275561),(1541,1121523865061040297),(1542,1121523315305357481),(1543,15975159617400802197518),(1544,842273747646120104),(1545,8523238036351483216022),(1546,9335174031209408135340),(1547,8892393620597372199057),(1548,139104597278893),(1549,130306826453197),(1550,9335174031209609765079),(1551,14564376781),(1552,626472924476854018960980017339),(1553,986403230916870298),(1554,1094478076094898330),(1555,1121529911972421813),(1556,134703060787329),(1557,76473745663681218024734920),(1558,76473745663681217957617864),(1559,869297544769151130),(1562,76473745663680668939780273),(1564,9187564044322335940742),(1566,1121523865060548665),(1568,76473708765672976156090523),(1571,1842034374364004401),(1572,121510599155912),(1573,63140926257734053179022696360545189960),(1575,1121529913046393045),(1576,1049465171377447046),(1577,205064556347464),(1578,12214329391),(1580,1630356946144419851),(1581,1089990971155439762),(1582,1040450275608486035),(1583,1121514518809747640),(1584,9335169527061703000269),(1585,1121530463137489065),(1586,76473708765688919074701484),(1587,316949224232488240312916361272),(1588,508963938672173104),(1590,12618090910408166268950),(1591,12618090910408166268998),(1592,111225898316026437949849648),(1594,232760536037143348928926007322),(1596,2974031),(1598,4722789854223926640666),(1599,1080969473349263407),(1600,8117553800061904339148),(1601,8855301948225745174700),(1602,1139544862250991793),(1604,1135041812513890484),(1606,12886327359),(1607,972895730904776839),(1608,11806479223652350410805),(1609,1747432393037717551),(1610,13429788193594314203180),(1611,1819489987075645487),(1612,120410617757883),(1613,102816485294234),(1614,1139531114798727325),(1615,8154424767462272884882),(1616,133605831155925),(1619,981904030141407378),(1620,626472622319213125289305907372),(1622,1094478076094881962),(1623,35063092006406587828068399),(1625,1121529913046163637),(1626,233653469462570),(1628,103366643761299),(1630,7933036814230610911367),(1631,1139531116342476954),(1632,9298023808193931870364),(1633,9298023808193931911324),(1634,6899906535768877908119),(1635,819750799357239312),(1636,8966135548799832473746),(1637,130304208887976),(1638,101716705116304),(1640,1094498968963571890),(1641,1094498968963571893),(1642,73450582456316567458594962),(1643,927841590474031167),(1644,8929066404873044705419),(1645,968391031765778567),(1646,73147133372170714242826386),(1647,5050852365374812762992500056113287),(1650,31131758528153741401669642),(1652,9335151499467107565724),(1653,5132053817913626334644123978662043),(1654,1666395641519857714),(1655,9335174031210079281335),(1656,8117553791813956362419),(1657,105560699969583),(1658,12322888959833724805134),(1660,13577312602188029632529),(1664,16913219677),(1665,1121530463204548777),(1666,9664602193),(1667,13577366650333306880080),(1668,1504264403250921486),(1669,120409141239978),(1670,4612109392530448465962),(1671,118209245298823),(1672,1139516821147066461),(1673,57128607958316401283940490),(1674,120409074057386),(1676,136903225057464),(1677,133055739748507),(1679,3357663240422263308305),(1680,9298262511619103187123),(1681,806229005225246854),(1683,102816753819818),(1685,76473487157030168680571050),(1686,995415378779332754),(1687,1139544858761191562),(1689,1139527816330961034),(1690,14832722075),(1691,12215238719),(1692,833262149740863630),(1693,138553096110173),(1697,842274847292006575),(1698,1103483076057931942),(1701,968389380350853254),(1702,62266099870727869073277062),(1704,120410617364555),(1705,36271648864101102483046444),(1706,1504252308690165830),(1707,73450730012249808406995078),(1708,1139544862250991788),(1709,62266284428242797739458694),(1710,1139513522210095274),(1712,1581072),(1713,810745251451175057),(1714,968374537145409671),(1715,968375087236792467),(1716,981890284097585215),(1717,1135012671428460607),(1718,1139540462124204220),(1719,1080992019110371495),(1720,9187577558973266985127),(1721,623997044361407791257462669479),(1722,193521630543951),(1724,111225640025577860217970735),(1725,1139516821147680944),(1726,74962293209714411527602344),(1727,1139547610761617589),(1728,1558296054712623130),(1729,132505379938449),(1730,9187460452737296728210),(1731,1630362445313171503),(1732,2089320948200596116642836349575182),(1733,1121523865061171383),(1736,134704335896755),(1737,120406858768467),(1738,9187568552321285021865),(1739,8597218685024632193230),(1740,9298280542513306992820),(1741,133606099534002),(1743,11437499272096421175318),(1744,102816686727315),(1746,1094495120404078731),(1747,75264635255001721230229672),(1748,127557711626329),(1749,105565330718783),(1752,1135022565288525917),(1753,1080977172481056822),(1754,12214345791),(1756,3468280653921995063325),(1758,9150454358104572559533),(1759,1139543762806513837),(1760,73146875099735434166681735),(1762,1859630),(1764,1612351895497400358),(1765,9150454358654328373421),(1766,132500815487022),(1767,1139516820879220912),(1768,1135020365459718225),(1769,927827294809628700),(1773,1099011912291958931),(1774,846779546028318867),(1775,851280946833744022),(1776,74055635513298410416554126),(1777,599232499111769452597506064552),(1778,9298194954321929101383),(1779,8486430115490425069607),(1781,36271907132035531643879464),(1782,136901614297260),(1784,7121289991998519304367),(1785,1099011913835569335),(1786,124806113878154),(1789,98967926202513),(1790,224308761436232),(1791,297140974715081595626671513649),(1792,6863017558368784269427),(1793,1585335795895197713),(1796,6899870507521614725254),(1797,1121530463808970936),(1798,4612194979067659247658),(1800,8966135553199758000274),(1802,63145347830456799898220095703066435610),(1803,4612104892778641981480),(1804,1121529912375124149),(1806,921139219441970303187357696050),(1808,1139547611231649980),(1809,9335174027911947329752),(1811,891425031574052344718489354278),(1813,13577380167729594302512),(1814,1414163272303001647),(1815,950361788171845811),(1816,1139544311153205436),(1817,113809789468811),(1818,1089998668676251814),(1819,37782363281649782474809391),(1820,4169378535259148582959),(1821,599232500034174211926862971030),(1822,623997044361407791257462661287),(1823,139104060121269),(1825,9335174031207529119901),(1826,626472924366146514227314466984),(1828,1139544311555612853),(1829,38689869442727530419699754),(1830,7261399777570449922909246547361830),(1831,103916131229862),(1832,4612194976866689835055),(1835,1135043460169924701),(1837,66497856833793073716871316),(1838,1035907085978181711),(1839,76169411027718040785748122),(1840,11806492703664235683857),(1842,108202661326189092844003375),(1843,9187451442788792991913),(1845,9298262516566905512115),(1847,1121530462466654392),(1850,136351656190009),(1851,981863889644429391),(1852,4169387534761620635695),(1853,76473745663672971553325268),(1854,563001636642553918),(1855,6490985146439458115534816769703983),(1856,7600923328665922953231),(1858,12322848423038628798478),(1859,1558314196654481434),(1860,1135026962529230864),(1861,6490995067489639504846908025143343),(1863,224306613780509),(1864,15089729419808250069021),(1865,117660630130774),(1866,15089999668772650590265),(1867,12322888959833657188366),(1868,8043708243427744768027),(1871,53175245572228331539964294621739474958),(1873,1121528813870317752),(1875,616566985831122729758635704488),(1877,4612104892779514535976),(1878,8707655931444491026493),(1881,4464621024277013389359),(1882,623997043402050974995499638963),(1883,38689869402176441069002778),(1884,13872496536164938293303),(1885,1094478076094881946),(1887,9150512902143969075257),(1888,1139540462795194525),(1890,9003105606937009922230),(1891,1121529913448792245),(1895,13208386727914703872047),(1897,599229175598796675348692066443),(1901,1116994970222714923),(1902,1139544862251032757),(1903,1094498966950027442),(1904,16913399937),(1905,1080966172666880043),(1907,8855364976073895190575),(1912,9335101946125633388713),(1913,1139543209829400749),(1914,9335174031759029797048),(1915,9150512881256066572303),(1916,8855473044873370263623),(1917,9664340047),(1918,13825605713),(1919,12987435648588190564444),(1922,16912711773),(1924,1135020366264770638),(1927,106394770266998495117312094),(1930,16107814993),(1935,1135039061318017102),(1936,1080977166441316414),(1937,103366643761309),(1938,8929075414271926919334),(1939,58337570707452373815853210),(1941,7160314586831169612534376628437055),(1944,76473745663672971284644009),(1946,2596455474971368998528150510698558),(1947,69521167673662056447795350),(1948,4722875441310490812478),(1949,1859751),(1950,1040449725516800150),(1956,1135009369000632363),(1961,1040450275608486038),(1964,76473745663672971553079447),(1972,119310837670039),(1973,9187564043225643098295),(1975,5111783787408652625982233968566452),(1976,1035937327380496551),(1979,1657393389932773393),(1982,38690238436166246469435454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126415cc8071e41 0x24a415c441792ca 0x42424c84d5082e 0x16a407187d7042e) (w 0x13ec07b813b09ee 0x13ec08c87df05ca 0x4ee06f8d0e81c7 0xc9210bc8e105ad)) (q (w 0x3dc3eb813b0212 0xb9407185ad09f6 0x11b42388ada81c7 0xb9614989e88573) (w 0x105e43981331049 0x11dc6138a951b4d 0x41c3d6443588da 0x1b3405b8bbe896f))) (q (q (w 0x10a43508a450bd6 0x13de08384d51552 0x22aa2c3c31f0fb1 0x179e26a810712fa) (w 0x179a2fdcbdd10f9 0xbdc17245e78b42 0x379c49287ad03be 0x20fc42c881d10a6)) (q (w 0x2aa2322c10712fa 0x1bc229bc1070a6e 0x1c403780950942 0x238c13b854d0a26) (w 0x1b141728905038e 0x1b8c37386eb1136 0x41c1498133066a 0x1e403a821685cb)))) (q (q (q (w 0x25f426a8536842f 0x274459e82168d23 0x1f140ba81231532 0x77c0f485cb1afa) (w 0x21bc421886905ca 0x19141de879b0d22 0xf644ad85a50fa6 0x14845c984f907a6)) (q (w 0x179c4be84d501c6 0x5d429b882082eb 0x25f42d287d30c8a 0xf641e984d512b6) (w 0x179c2908b9309f2 0x25f429b417581c6 0xba42518908842f 0x1bb444b83310c52))) (q (q (w 0x1d1439e81ef03e6 0x151c1498d7518d2 0x21bc421886910d6 0x256c4be82170fee) (w 0x14845c984f9077a 0x179c0ba87db01c6 0x2f74412421789aa 0x13540ba87db042e)) (q (w 0x222a0bac10712fa 0xe8c6ba87390962 0x209418f8846842f 0x169415c8dab042e) (w 0x5d46b488070b52 0x2e3a0bac4d512b6 0x38e44358aa9121a 0x1f6c2d085fb0526))))) (q (q (q (q (w 0x2e0c1b2897d09aa 0x16a43e980e302ea 0x1f7a172c7d5020e 0x14844be89e109ee) (w 0x38c0ba84f50fb6 0xb963ec87d505ca 0xc9218fc1071155 0xc0c17288070276)) (q (w 0x5d63cd80e302ea 0x1694172c997063d 0x32146de431f89aa 0x22921b2c2f91ab2) (w 0x135417244f7820e 0xf6444f42e58b42 0x16b44fc84f907a6 0x38c17c85210572))) (q (q (w 0x5d418f82e50a6f 0x2a9a172c95b0f36 0x464172431f820e 0x73c6bd42e582ea) (w 0x2b6c2ef80af0a56 0xd945c9895b0962 0xb942d485a51396 0x14ae07181750f36)) (q (w 0xd944088609042d 0x335c4ad85370b42 0x38c26a852b156e 0x4643cd82e502ea) (w 0x5ac61a417582ea 0x297c59b8570842f 0x14845c985e319d6 0x180c3cd85a50b52)))) (q (q (q (w 0xb96071817512b6 0x1b040048079023d 0x33ac4138b37022a 0x168453b82b90bc6) (w 0x5d43cd895b0c06 0x11c421a42b981c6 0x5c45b48090886b 0x14d409484131906)) (q (w 0x4543608bae8a57 0x14ac2f18ceb166e 0xc0417e811f0d92 0xae42d6860319d2) (w 0xf4c30182e51bb6 0x1e6c21a84f907b6 0x24ba15cc0e302ea 0x256c6748a5f08da))) (q (q (w 0xbe436383d917d6 0x180c3cd82b9008a 0x209a15cc0e302ea 0x2fac319855b0a42) (w 0xb965c184f50c06 0xa9c66581051771 0x2e0c7218a9305ca 0x13d427983031842)) (q (w 0x1e6c0ba86030572 0x29445d8417581c6 0x2d5c02980090326 0x1af455e8a33184a) (w 0x2d5a15cc5a514ee 0x18c2029cc2500a6 0xb960ba879b1252 0x359451980530011)))))) (q (q (q (q (q (w 0xb9429085ad157a 0x5d43cd82b90482 0x14da15cc175060a 0x265c2d085a512b6) (w 0xae40ba879b0086 0x9041688105020e 0xae43cd82f902ea 0x39409442b981c6)) (q (w 0x2402982fd0602 0x180c6f9844d1252 0xb9659b828681cb 0x1e6c67780e50a41) (w 0x38e07181750572 0x145a072c1070901 0x41c2894175820e 0xc1608384bc8573))) (q (q (w 0x14521ecc1070975 0x41c28743db820e 0x12060838484886b 0x120a242c107090d) (w 0x41c2604483820e 0xf9e08383e6890f 0xfaa1f4c10707d1 0x41c4c543eb820e)) (q (w 0x12f6083894c8977 0x1bba260c10709f9 0x41c45444fd820e 0x144e08386a08a1f) (w 0x234228ac1071591 0x41c3314517820e 0x14de0838aba8a57 0x1a121afc10706bd)))) (q (q (q (w 0x41c56a45e7820e 0x18260838b988bf7 0x2e5a314c10716b9 0x41c5f04631820e) (w 0xd76083835c8c8b 0x3432331c1071159 0x41c5b74685820e 0x1a8608388b48d23)) (q (w 0x2282356c1070d59 0x41c34646bd820e 0x1b0608386ca8d1b 0x2462362c1070f41) (w 0x41c63a46c7820e 0x1b2e08389248d93 0x242a0a9c10702a5 0x41c70646ef820e))) (q (q (w 0x1e860838e148f37 0x2b623d2c107144d 0x41c72847ad820e 0x209e0838894900f) (w 0x39f2445c1071c95 0x41c0b64895820e 0x227e083893682db 0x31f2450c1071b11)) (q (w 0x41c77f48a3820e 0x22a60838db8914b 0x39e2455c1071d65 0x41c75b48ad820e) (w 0x23460838f34916b 0x3df2026c1070099 0x41c2574909820e 0x242e0838e84895f))))) (q (q (q (q (w 0x26f2486c1071e1d 0x41c5654915820e 0x10e08380429233 0x162a01bc107006d) (w 0x41c2f8458b820e 0x4e608381388be3 0x319a490c1071e71 0x41c45f4925820e)) (q (w 0x9460838250917f 0xa0a208c1070821 0x1144414107820e 0xa0e339866910f6) (w 0x1202308c2a70c21 0xd4c3f048838e4a 0xd601a802a9253 0x17a2497c0f1099d))) (q (q (w 0xa45c442e585ca 0x180c47e8c2a8bd3 0x24de1328c1491fb 0x1fc441682e71c59) (w 0x344364494d909a 0x121421987de8d93 0x1d463a8872512cb 0xe8c4348cf510b9)) (q (w 0xa9c4d3496f87ce 0x35ea4b9cd7b05f2 0x25ce4b9818b1586 0x1b024bcc2690555) (w 0x18da360c3a30306 0x150a4c4c29f1a8a 0xdce2ae8c0906e6 0x111211bc2371acd)))) (q (q (q (w 0xf2c2dd44458186 0x102439c876f07b6 0x262e0658c8e8a87 0x26461fd84d907b5) (w 0x63c07a8cc503b9 0x26663498568932b 0x382a073c0e71675 0x99a4cec29f1a8a)) (q (w 0x3a7a4d0c0051562 0x14524d2c6ed0d72 0xc8445649ab927e 0x17ee0c185fa915b) (w 0x22024dac2ef0ff9 0x3572141c66f0506 0x299a440c1291822 0x31b442147af8f5e))) (q (q (w 0x8fc05182d6937b 0x3cc05389ac8147 0xa1c0a2896c937f 0x330c0ee49c78512) (w 0xc6c08484ce93a3 0x904290856f1c22 0xa94143456f984a 0x33d449c8bca93ab)) (q (w 0x27760a183729273 0x309414381a71515 0x27861208a7114e6 0xa224f2cd3507ed) (w 0x31c0748bb1037e 0x330c0918150837f 0x307435341519982 0x10cc18f49e99eb2))))))) (q (q (q (q (q (q (w 0x107c20e8b7493f7 0x2806219848693ff 0x2d8a502c35310ed 0x146440d4a0f8a3a) (w 0x146633b88451092 0x2a1c6bf89df0cad 0xc1250ec56113bf 0x19dc4224a23819e)) (q (w 0x19dc36487f0944f 0x28e669389a68d93 0x7da526c55f1c45 0x19dc40d41f78cee) (w 0x298e33b884894bb 0x14e2532cded0a31 0x1ccc6c04a6b8b46 0x70406887611513))) (q (q (w 0x13d433b87f1107e 0x29ac5438beb01ee 0x60c26a891d12fa 0x29ac33b883e81ef) (w 0x3c21b8b6a8383 0x70c072815b00de 0x1ae449a874d11ae 0x60c0fb87630eba)) (q (w 0x16bc4be861b0cbe 0x298c28e82b50a72 0x56e0e08a2706a6 0x2db453186031671) (w 0x25f424c8a87123a 0x1b820fbce930382 0x2a4e0c98a8b80ae 0x2a66301864d17a5)))) (q (q (q (w 0x2b409482a511d9 0x2a1c4b485e304be 0xa3453288ed92fa 0x16bc4be861b0c6a) (w 0x16943e98a770b42 0x34ba532c91b0a72 0x2ba44d34a8b9516 0x2f4c3298a8b1a4e)) (q (w 0x25f429c8a990b26 0x2972545ca8714d6 0x39439386cd1452 0x178c55e821d0852) (w 0x29941468a8b12d2 0x197c2c98a990c6a 0x25f424c8a6b150e 0x3a4c1a985a514ee))) (q (q (w 0x70429c85a1144e 0x25f468189de9453 0x48c5498d0a93bf 0x342a545c5390b4a) (w 0x2a2c54cc129034a 0x277c3018bd30ca2 0x25f45358a871afe 0x6b45324a8b9452)) (q (w 0x56c30189b11547 0x172c0ef8a8b1236 0x12a474981f71452 0xd141a3837b072e) (w 0x29dc4be8499150e 0x16943e985a1144e 0x16fc532415b8a72 0x2a1c49d86551832))))) (q (q (q (q (w 0x3dc5f14a298a72 0x2a1c51481f717d6 0x16845138a7712fa 0x246c29c85a50fa6) (w 0x8741508a5c81ef 0x1644657877f0b96 0x18ac317834b14c6 0x3dc2f6860d0c06)) (q (w 0x289c4be8a871236 0x14e42d287d30b42 0xd3c37840f782b6 0x71c299818500e2) (w 0x10bc35c874d0386 0x15dc51287630eba 0x1d8e28e865f0746 0x24ec3ba80f11391))) (q (q (w 0x7041158763123a 0x4cc0ef8a87077a 0x16943e985a1144e 0xf8c2bb47638a72) (w 0x22cc50981c70a66 0x175c3c287810d72 0xa8452e81330ec6 0x197c2d287d30382)) (q (w 0x14e42d08a270a3a 0x33c432d476383be 0xe7c1d1891d1276 0x175c3c08a130aee) (w 0x14742e58763043a 0x18bc1a58a630b22 0x17b430686030c56 0x289c0e0897d150e)))) (q (q (q (w 0x3dc0ad85390b42 0x171c2e189de8ec7 0x28742e547758a72 0x32023bfc53912fa) (w 0x2fac1a581f708e2 0x1d8c3ba877f0b22 0x29ac543815b01ee 0x16845138a7712fa)) (q (w 0xe8c36440f78a72 0x13b448d891d0306 0xd2c16c84d509ea 0xe5c32b86550efe) (w 0x7044be85cb0c56 0x29ec29c85a50fa6 0x56e54380f70afe 0x2a1c3ba8aa30cad))) (q (q (w 0x1df20fbc5390b8e 0x13d632f81330452 0x60c27a833914b9 0x14740ef87d31236) (w 0x3a0219cca2714c6 0x1ae40e284f58cee 0x87458585d70f0a 0x77c29c8a6b0cbe)) (q (w 0x3a4c2548a088d93 0x39941cf891d0852 0x1d342be80670baa 0x1ac4359875b13a6) (w 0xa8452e81330386 0x16943e981c10d92 0x183c2f681df0cbe 0x180c531851d0c5e)))))) (q (q (q (q (q (w 0x3dc2bf815b03ee 0x1684513897d150e 0x228474946b18a72 0xef41e3807117d6) (w 0x27411085ff139e 0x16bc31f85d50bae 0x298c28e81df0382 0x29743e9817d144e)) (q (w 0x5e4695812902aa 0x180c31783390d62 0x14e42d085a50bda 0x15fc0ad81f70c1e) (w 0x556543897d01ee 0x1e1435c84f5038d 0x4cc094820f02aa 0x289c5358a5d1a56))) (q (q (w 0xce40ef865f0fa6 0x25f430786030c5e 0x15fc0fb85ed150e 0x16842d2815b01ee) (w 0x55635881790a72 0x3a4a19cca6b09e9 0x4ac1a982890192 0x1c2c19c81c707d6)) (q (w 0x175c3c287810d72 0x554150821d1616 0x298c28e86b10ae6 0x17b430786030c5e) (w 0x15fc0ad81df03ee 0x169451387d301ee 0x25f4543865f0b42 0x247207bc1c10a72)))) (q (q (q (w 0x27fc5138a631272 0x25f454385a114fa 0x17041fc81c10a72 0x25f46c184a71d26) (w 0x3dc29c8499111a 0x24bc388891a82ab 0x14742ea87850d1e 0x10a406782d90bda)) (q (w 0x132c6118d6d0caa 0x298c21083d5079a 0x14e453584251856 0x1c420adc97d150e) (w 0x15f20fbc91b05b2 0xe8c0c183e718f2 0xf360e0891b0a3a 0x196c1e68303023d))) (q (q (w 0x1684513815b123a 0x108461583d514c6 0x29ac5438155084a 0x22341fc853912fa) (w 0x3da0aac0f70722 0x360c53d85390b82 0xce429c8a8701ee 0x3de29c875502aa)) (q (w 0x2d6a0aace7510e9 0xce621987430a3a 0x317c299828d0e9d 0x211456d81330a3a) (w 0x197c3e98a6b0b42 0x124c05b8491069a 0x206c4be839181ee 0x19dc42084930192))))) (q (q (q (q (w 0x10a429c80f70b4a 0x365c31943cd8866 0xe42212caf70843 0x32452e85a50cee) (w 0x178a1c8c0f70926 0x2a1c531860314ee 0x10a41e6897d09eb 0x10640fb43cd8a72)) (q (w 0x60c47e865b14c6 0xe9451383490b22 0xe7c07b8a6b0b42 0x2a1c26680cf0996) (w 0x16441d244199236 0x169420c87d28ae7 0x82c666441993d6 0xedc02b804b036e))) (q (q (w 0xe7420f811e8097 0x3142db80290036 0x134c07580ef0012 0x146448b81290096) (w 0x1f4c3078651051a 0x16842d286330c76 0x13b430d85af14d6 0x24ec2af898109e2)) (q (w 0x246c54380f70832 0x30a471f863c8097 0x24720dbc0f7150e 0x10a41e6897d0096) (w 0x15c4d645b78a72 0x3c426983011a16 0x1c02b81008b83 0x4a448b89ad0203)))) (q (q (q (w 0x16dc07884d30b82 0x157c4c08a6b036e 0x3dc48e84191276 0x14e421483cd12fa) (w 0x24ec2af8e23150e 0xf344be891d0832 0x14e407b8a870852 0x25f407b8a4c879b)) (q (w 0x106449d804b150e 0x3c4543897d0a72 0x245c09445b789a6 0x260453585c10202) (w 0x2a1c07b893b0abe 0x12c4be8419098e 0xedc49d855f036e 0x14e44be841909da))) (q (q (w 0x388c2db8a6b150e 0x2a1c20c893b0abe 0x12e4be853901ee 0x289c2f6851d1449) (w 0x298c2bf85a10c66 0xe7c4be80f71302 0x3dc31943b7950e 0x32bc3e9441992fa)) (q (w 0x246c2d28a2714ba 0x4a449785a1122e 0x10642f6860f0c9a 0x3dc4c08a63076e) (w 0x2a1c2c9857f12fa 0xede1e685390b7e 0x15f404c80410a21 0x284c0fb82bb0a5e)))))))) (q (q (q (q (q (q (q (w 0x1e143c0868f1166 0x246c3e985d50306 0xc042d2851d0332 0x298c2f6812905b2) (w 0x289c5f18a170cb6 0x15645ba893b185a 0x25f42a2855f0ac2 0x56c3e94099950e)) (q (w 0x6b451385cb0b4a 0x13b42ca865b0b42 0xaaa0adca87068a 0x2f4c24a863b0192) (w 0x196c0d685cb0712 0x6dc07b898114d6 0x56c5ba83470246 0x18ca0fbc97d150e))) (q (q (w 0x3243d743898ca2 0x146455884550d7e 0x169431d87d3051a 0x260430d85af0b42) (w 0x1066543897d01ee 0x346c1c486571b22 0x56c5ba834703ee 0x2a1c4be80f71302)) (q (w 0x346c20c415b9236 0x245c124891b09d6 0x3dc4c0815b0252 0xe264be8a87036e) (w 0x183418980e10831 0x9241c486550cb6 0x246c0ad8129122e 0xedc04c8981036e)))) (q (q (q (w 0x3dc29c83cd0096 0x27220adca8712fa 0x4042d28abf1442 0x7dc4978129122e) (w 0x6dc07b89810caa 0x14e41e6804b0132 0x3c44be8a87076e 0x258c004410182b6)) (q (w 0x19444e189170b06 0x18cc31d8abf179e 0x24ec27589810b4a 0x2640ad80f10202) (w 0x3dc543804b076e 0x12e4be83cd0a72 0x169420c89c91235 0x346c22b8007015a))) (q (q (w 0x25f407b898108da 0x106448d4099950e 0x115c05680ab157e 0x26042d286550c1a) (w 0x264543897d01ee 0x114204cc04b0a72 0x56e30681019722 0x29ac5438a7d0caa)) (q (w 0x15642af804b01ee 0x6de4be85390132 0x4040718a771cf5 0x157c2ac81b708da) (w 0x3dc5358a870132 0x266025897d0a72 0x3dc54388ed0d4d 0xd5c06a410192fa))))) (q (q (q (q (w 0x1ccc3c4852d090e 0x1d743b086010e9a 0x298c28e8577144a 0x93c5fc891b0202) (w 0x148422d860d08da 0x15641a58129144e 0x18fc2a2855f0ac2 0x25f430d8539150e)) (q (w 0x296451241018746 0x260453183a30a3a 0x6de543897d01ee 0x4040db85a1144d) (w 0x2642bf85930b22 0x24741e68539150e 0x168429c40998096 0x6b417b89d88203))) (q (q (w 0x3a4c2f6812906a6 0xe4432d8655142e 0x289c28e83cd150e 0x25f404c84f50202) (w 0x17b419c41f78a72 0x9261c886551d26 0x247454381f707f2 0x26427a8101144e)) (q (w 0x7de29c804b12fa 0x289c48e8249150d 0x25f404c84f50202 0x172a124c5390096) (w 0x158412483f91816 0x14e44be80f703ee 0x283c2a2863283ef 0xe4429b8e930bda)))) (q (q (q (w 0xe8c28e81f709aa 0x289c48e83cd01ee 0x25f404c84f50202 0x3a4a0fbc5390096) (w 0x1d342968353084a 0x15dc2a285ed0eba 0xe8c28e81b7144a 0x40451381f70afe)) (q (w 0x12c48e809909ea 0x14e407b8a6b12fa 0x2a4c0c8404b879a 0x3de2c98c048133) (w 0x2f02025c04b0381 0x3b42c1410189ee 0x6de21983048323 0x1b8a0e0c4330909))) (q (q (w 0x2f920fbc33109ee 0x1f6a124c005018a 0x7ac5bc424f8b46 0xce64cd852a85ef) (w 0x23721c4cebf107d 0xe4629581011336 0x4021dbc7250909 0xe5428a43cd83d6)) (q (w 0x106617a8df0872b 0xae2228c0ed13b5 0x9941bc445b89b6 0x494093821284cb) (w 0x64c59e87b88427 0x131e1538ec686f3 0x13d631989790c75 0x2b42288ca130a55)))))) (q (q (q (q (q (w 0x14662c0866709ee 0xf6a29bc0ad0495 0x6ac3094539881e 0x25411945b79472) (w 0x170620181748467 0x103c29c8d110b75 0x98c1718c648c03 0x356231ec18b1ab2)) (q (w 0x3dda326c1270c1e 0x1d7c32b46b183ea 0x57c3a946c985fa 0x1d3e1388e268e23) (w 0x3a8a3a9c70d0a2d 0x3bca3aece0b1912 0x53464f47618562 0x114a3b1c2d10bd6))) (q (q (w 0x1dd623684c50156 0x49c53b8edf0dc9 0x263c2f8423d847a 0x121e1d184868be3) (w 0x1bea3bec9ab0c95 0x1d0a3bfc49b093a 0xff437d47438ea6 0x112412543fd8802)) (q (w 0x109c67444018896 0x19a4274868c8897 0xd4c44185168f03 0x1df6170877c8f0b) (w 0x20b2288c5110af9 0x13323d7c83b0526 0x7ac0e148759466 0xa7614e84188387)))) (q (q (q (w 0x17f220cc3970ad1 0xb843be864708d2 0x2b722fec4f70f3e 0x2afc4d646478d16) (w 0x1ff2345c00701e6 0xc0c79146478c8e 0x269c02a89f69107 0xc0c595405585a6)) (q (w 0x2376684885a911b 0x15a41a383971d69 0xe5e11a82411b32 0x3a9a476c4030f59) (w 0x8bc42748fd9b2a 0x215e428885710a6 0x18da48dce6b1cdd 0x27c422a891d88d6))) (q (q (w 0x22ec6c984829273 0x28fa4b1c4b7126a 0x33cc2de497983d6 0x5d46d487e30a8a) (w 0xb1419f497d8096 0x1324c7c94503ba 0x7024d5c7d3048e 0x6a40c941c186a6)) (q (w 0x26f442041a98122 0xce42de49bd9092 0x277e062896c93b3 0xc42c8841d0b95) (w 0xc60bb83991496 0x3482436cced10d9 0x42a23cce6b08f2 0x174255891b08ea))))) (q (q (q (q (w 0x277c07680c905fe 0x36642b081290abe 0x11d611a827d0482 0x2c2c048841b0769) (w 0x1334088811f00b2 0x24e4076834908e2 0x169447e831d047e 0x277c0c680c90006)) (q (w 0x1d746cc85610252 0x11d4120827d046a 0x203c1fa880c80b3 0x1f0a1dac8131016) (w 0x120a20dc7c70f0a 0x215c3ee8785130e 0x236425b89351352 0x6cc1694475876a))) (q (q (w 0x157c07684ab00b2 0x4a44ef818d0192 0x9f411a8d990ac2 0x23f408f40598482) (w 0x90411a875d0b4a 0x17423c41b384fa 0x1714048405d85fe 0xc74585807500b6)) (q (w 0x6cc11a81290006 0x4a402c863700ba 0x8d41208d990ac2 0x1664ef80ed04fa) (w 0x38d44f5804b08e9 0x220c54185a31ed2 0x11406480b705a6 0x1b420d405b8932)))) (q (q (q (w 0x1742d1885680bb 0x144c4d486b9038a 0x10ac1da88d9096e 0x16c0bc82c50b42) (w 0xc450f81df041e 0x245c02586350932 0x64402281230ac2 0x169406480ed00b2)) (q (w 0x2dc11f8241043a 0x277c001828104fa 0xb6402b80548063 0x6241fc87fd07ee) (w 0x45c45d8663119e 0x236427b86e30106 0xfe44be40598096 0xb64169805707ee))) (q (q (w 0x16463f89bd104e 0x13dc49a89050ede 0x12c46c84b70a2e 0x16e24c80ed0106) (w 0x218443583f510e5 0x16c02682830ce6 0x9f405b8235043a 0x126412080310502)) (q (w 0x3244ef800306ee 0x176770804c80b7 0xfe402588d90cc5 0xcfc2138c028367) (w 0x5bc0d9811b1af6 0x1720d9cd190ad2 0x31fc41343f59772 0x12c46c8059137a))))))) (q (q (q (q (q (q (w 0x15c02a82d907ea 0x20c11a81b307ee 0x314431b803101da 0x16ac1da805b0c76) (w 0x87412080b70502 0x3244ef800304fa 0x12c46c851680ab 0x5bc6bd8ee080b3)) (q (w 0x1646178129009a 0x16c31d80550e4a 0x2dc11a821d076a 0x277c2d580ed04fa) (w 0x15612080c90062 0x362c02e8ef10321 0x16e01889df04fa 0x175c2ec851d130d))) (q (q (w 0x12dc4d487dd0fca 0x18da02ec04b11b2 0x16c24c805d0bda 0x904064827d043a) (w 0x16ac3e980550932 0x9f479340558b4e 0x16b202dc9df01da 0x9f411a8111131e)) (q (w 0x16c4ee80310502 0x90429189df0006 0x2dc43f4405b8192 0x323419c87db0fc6) (w 0x6446cc85450096 0x32400185ad06e6 0xc402a805b0a46 0x8d413e828113be)))) (q (q (q (w 0x220c08f405d8482 0x4a40b782011b32 0x77447c8111835a 0x16c02e818f0102) (w 0xa0413e82350482 0x1544ef80ed0006 0x1764219886c80ab 0x6ce257885080bb)) (q (w 0x904064879700b5 0x27aa02dc9df00aa 0xdcc0c889391236 0x9f411a823f0716) (w 0x148c01880030502 0x90406487970dc2 0x2652100c9df00aa 0x3b4c02d82010222))) (q (q (w 0x3b402a842b058a 0x8d411f82410192 0x1564ef800304fa 0x115a02dc4dd0d19) (w 0x5bc1cb411188de 0x366404085a903ba 0xa0413e82350482 0xc64ef818f0062)) (q (w 0x5be43f81eb1099 0x80662d81110c6d 0x1f8c3f481eb1c55 0xdce0ef8100858b) (w 0xe2e15285611b31 0xe2c1448c131c79 0x8d41208129054a 0xa74344438b80aa))))) (q (q (q (q (w 0xe5e34f8008853b 0xfc21dacaa10011 0x354a10bc163042e 0x181c70543f5870a) (w 0xb94600441b853e 0xb9614f82390c0e 0x1f4a213c4ff13d5 0x15ba215c3270aa2)) (q (w 0x197c026447580ae 0x10ac3e987d511b2 0xdda215c7db0b56 0x1343e94479891a) (w 0x1f8c3398551091b 0x15463078edc895f 0x158615183190252 0x38642638d6f15a5))) (q (q (w 0x168457044c78472 0x12be2d184ae8adf 0x1f6a021c3070085 0xa741424307895e) (w 0xa8c4f6871700aa 0x12be02a8288853b 0x125a2e2c2a315a6 0xda61b4844d0186)) (q (w 0x181e014802714e1 0x1a2605181a70d3d 0x29c3448df51539 0xb02051c0070146) (w 0x27840a689cb0a7e 0x90400280a30516 0x90479d828a8147 0x9040788e108583)))) (q (q (q (w 0x262c31782b28d13 0x28c0a485ad0d12 0x9a4145816513c2 0x2cbc12082870bca) (w 0x2784051824f060e 0x51459742c18582 0x90414589e10582 0x3b45a442c18146)) (q (w 0x49c18082ff1cbe 0xbfe0518241060e 0x393c5368219029d 0x29ca10cc12504d6) (w 0x1abc597800908ea 0xc1c06280c90432 0xb0417f80a30482 0x14c06283968147))) (q (q (w 0x1f8a051c2c10146 0x144c3768219919a 0x2124117884284d7 0x1e8a160c8451082) (w 0x49c69542ff81e2 0x1a261d683f688eb 0xae2079c0f30db5 0x12bc14246af893e)) (q (w 0x3ce00380f2895f 0x1b8604280c50229 0xa94257471781e2 0x1a7c08a475d8282) (w 0x1e8e2ad893a8f2f 0x12a405c1eb1dc5 0x180c2f142838506 0x8f62d2823c901b)))))) (q (q (q (q (q (w 0x1dca2c6c0050b19 0x19ac4534773800a 0x1ff633a87fc9027 0x14e2424c3271191) (w 0x19a422d45398ce6 0xe5e029839688b7 0x10aa2e0c6730b81 0x25d4215486d9a3e)) (q (w 0x1b5602386d4914f 0x1bd201bc66f006d 0xc3ca46f5930a 0x232633a89b48f2b) (w 0x26fa2a1c6730a85 0x1c36d48fd800e 0x1ece02387b28db7 0x7c20e1c3210385))) (q (q (w 0x11c45441f18ce2 0x23567b588d49153 0x1df2360c0470d81 0x19dc323477d808e) (w 0x199e33389088c8f 0x2de2484c6691231 0x19b445f49198cea 0x105619084148cdb)) (q (w 0x196a21fc0ed087d 0xc8473f48bf8b22 0x1d8e41c87629237 0x249241cc3211d15) (w 0x19d417b49258cee 0x16de18085b685ef 0x149a0adc62b02b5 0xc844d24527808e)))) (q (q (q (w 0x104633884108ceb 0xcce194804b0665 0xda23cc02708f1 0xc9c35a40378c36) (w 0x19ae335877c8ce3 0x23a35ac29f1c89 0x19cc490408f81ea 0x248606189a08efb)) (q (w 0x16da17bc32105ed 0x180c0ad4321824e 0x94633b825082b7 0x1c422dbc55d0a41) (w 0x3ac5a8467783c2 0x112450d8707092e 0x1c46158894681d7 0x25fa49cc3d10cb5))) (q (q (w 0x3924a3c1df11ae 0xa8c10b49759252 0x1f4a10bc1250086 0x104c0e6497d827a) (w 0x73602182a30aba 0x27a41444217842e 0x148479885f492ff 0x261602182a3039a)) (q (w 0x26124c7c06d0f91 0x14842fa813d12fe 0xa8c18c8129039a 0xc5c2b141cd8086) (w 0x14ec31d43178086 0x35ec0e689aa8633 0x73602182a31b9e 0x73410b85610085))))) (q (q (q (q (w 0x64210bc247091a 0x73415184af02c6 0x52400482170086 0x74c3bb89c51972) (w 0x10c15184af02c6 0x16b410b82f9039a 0x73410b84af03a6 0x10c151830707c2)) (q (w 0x262420c8634839b 0xa8c7b785f504c6 0x2b4c4d585a9039a 0x2f7a0e9c0430b8a) (w 0xa8c01089451a26 0x16a40e984c70b8a 0x29400480431356 0x10c1518ad30512))) (q (q (w 0x10c1518af283a7 0x100c2c08644842f 0x51410b8008848f 0x26ac2d4852103a6) (w 0x85c1da8d72842f 0x10c2d482a3039a 0x74e4d581d3028a 0x1f4210bcd911ae1)) (q (w 0x11c1dac7e90f02 0xf840e68a2b0fae 0xc5a20cc119060e 0xc409e82cd0676) (w 0x12bc0e68959031e 0x74c07680430546 0xc1c1f084190b5a 0x16a44d540318236)))) (q (q (q (w 0xa842e540318062 0xd1468c85a10b3e 0x10c01880450546 0x74e14e8042839b) (w 0x73423980c90955 0x74c46a8c390c6a 0x173c012838b050e 0x10c02282a3095e)) (q (w 0x46c3e741cd8062 0x15bc01841d380da 0x1b5214ec0430546 0x4644f3829d043a) (w 0x20f45ef82d90372 0x11415181d3039a 0xa7618380430062 0xa74166c6690099))) (q (q (w 0x1684150429d8256 0xa8601880430546 0xa0c2a28dc912f5 0xa841408b9d0aaa) (w 0x1acc3a681b90b5e 0x4a416681d3038e 0xc40228209041a 0x197c09581df0086)) (q (w 0x13614e8307009a 0x324386850310cd 0x251c43c87cf0d6e 0xcfc4ce81d30422) (w 0xc1c2d78f2507e2 0xb3441e82a30512 0x8460218031008a 0xc4104820d1739))))))))) (q (q (q (q (q (q (q (q (w 0x219c6f283e88413 0x46c0648dd10b42 0x74c71686d90e16 0x8441048bdf05b2) (w 0x1141f082cd107a 0x87418381cd0062 0xa8c026828915a6 0xc601887550086)) (q (w 0xe544e9805d130d 0x13601887d88087 0x247a02ecd0107b5 0xc0c19241cd8c0a) (w 0x1f3c0cf87c483a7 0x4a2104c7bd0f7e 0x9142f5420d8eba 0x58c5764211889a))) (q (q (w 0xa0e1d1887082c7 0xa7642d887f11ba 0x29f2150c09b0879 0x2062151ce21155a) (w 0xa4c43e42cd8f5e 0x21f2183c825108e 0x6d453e43178efa 0x28ac10441b59c42)) (q (w 0xc961d187de8413 0x216a19dc1f5104d 0x182c187438b89b6 0xe2e1c58850861f) (w 0x1f4a1f8c35301c9 0x27f426944198b56 0x236c241443d899e 0x3be442a448d8e4a)))) (q (q (q (w 0x211c201883e8957 0x14ee2018836898f 0x37f22aac8e9104d 0x158615c817507fe) (w 0x3f22b1c28d0e95 0x22fc1a540fd8706 0x764169456f9706 0x11341b48d9a8b3f)) (q (w 0xa3431b43698486 0x171601887d4889b 0x173e03681ed1141 0x211c4228c711095) (w 0x26c43f245f58096 0xf9e1d183e68c8b 0x1ace1a9851d15d5 0x2a5235bc5811a0d))) (q (q (w 0xb7c41f46d58c06 0x22e42f846d98fe6 0x60c45145f18096 0xcc43fe83068e97) (w 0x8bc43947778096 0x1ebe430887b10d6 0x10cc4fd8b7b0729 0x5e00b852c90f7)) (q (w 0x228a18bc31710b1 0x355a451c0d105be 0x137414b48b9800a 0xa5e45d86631ba6) (w 0x22fe3ff81170f99 0x2fba1bfc37f0df5 0x5ec33f48d58b9a 0x5ee14782911926))))) (q (q (q (q (w 0x6060c0806f0ce1 0x15da46ec0b914dd 0x14ba1dfc3bf078e 0x1a9a0acc16102b2) (w 0x38c21e3ce21126e 0x3b1431b44f389e6 0x388467783128a5f 0x20d2189ce49036a)) (q (w 0x127c33145778a3a 0x24de0c18848923f 0xf1a4a3c70d07d5 0xd5c37843c7836a) (w 0x10e42178067007e 0x36041f583bf06fa 0xe8c1f38aa90a3a 0x1ccc2958a130e16))) (q (q (w 0xbd475d43578a2e 0xbd617a8cac885f 0x28fa21cc6031cdd 0x2ca4bdc84718fe) (w 0x1a741d5497f818a 0x25fa34ec3c30346 0x8d4159498581e2 0xac145828902e2)) (q (w 0xc8c0d449878062 0xc8e52382888353 0x1f4c0d48ac11159 0x21e417787f89313) (w 0xfdc0138322932b 0x4042d588e8933b 0x12c2d183e10856 0x2686146804d0062)))) (q (q (q (w 0xc1a2839306c5 0x15943ae856886c7 0x21b1c02106c6 0xd8a000c255012a) (w 0x26144d085a70b46 0x21c425d87f684ab 0x31fc08043639402 0x134018804b0856)) (q (w 0xe4e20c828d07c2 0x2672021c0430a29 0xb6432c8d350896 0x21c4bf80df115a) (w 0x267400f83228897 0x190431a8884803f 0x7c1fc85bb0cda 0x22b41b18995073e))) (q (q (w 0x112c4bf80df019e 0x9543ee80430bda 0x13447487d30726 0x13dc3b785170e66) (w 0x16ac28a89d30f5e 0x169c018804b0856 0x1f941f080a3130a 0x2c6a12ac3e10146)) (q (w 0x168c1c98255043a 0xc8e474810084ab 0xf840514363851a 0x249420587208727) (w 0x1f8c26b88ad1af2 0x22ec1e287df0fce 0x13dc3b7804d0cc6 0xc402583e10856)))))) (q (q (q (q (q (w 0x1f4c3f088db130a 0xf1426b87128897 0x31bc33188bb06a2 0x1f9402c872511b6) (w 0x10ac3ef87dd0fc2 0x234018804b07c2 0x112c2d7898504aa 0x261a046c3930fa6)) (q (w 0x2340a4836d018a 0x2362d5825500fa 0x26241dc89e51271 0x18343d788c107ee) (w 0x38f46b889d30602 0xf8421585a30a2a 0xc02680310096 0x26142f4825500fa))) (q (q (w 0x12bc012801b1762 0x2343ae8ae1043a 0xa342d1826a8037 0x134018804b0036) (w 0x169c1f0842b0fa6 0x12c135401b8b56 0x23614687d30062 0x1f5a12ac8070fd1)) (q (w 0x8742fd426b8036 0x3144bf8287019e 0xc402585ab0fa6 0x16ac026808d04d6) (w 0x2052046c3e10856 0x146e0417382e6 0x2bec6c8863484d7 0x169c00189f7050e)))) (q (q (q (w 0x9ec50a436d8b46 0x21c1b68cdf0c5e 0x293c1b583930b4e 0x2344c584a90196) (w 0x2924311436d8b46 0x336c1fc801f06da 0x2344c584a90196 0xf8421586630b46)) (q (w 0x262c24c80310096 0x10ac1b185a3011a 0x6e4018804b07c2 0x2304344401f8b46) (w 0xdac66d862317d6 0x7c03e898b0196 0x23203ec5a3011a 0x77c75643638b46))) (q (q (w 0x34ea1b5c3350662 0x241415c836d822e 0xf440da836b0dd6 0x230402f8cbd14a6) (w 0x11240cb812917d6 0x336c05184990952 0xd8c4c580cb149e 0xa3414f82a500fa)) (q (w 0x12c00183e10856 0x7e00f81b90062 0x293c1448217050d 0x2342d185a70196) (w 0xc04276865a80bf 0x9471e8beb0b2e 0x2b844c580cb0c46 0x6c3ae8bb1095e))))) (q (q (q (q (w 0x7c02f85a30b4e 0x16ac3e985a30372 0x32c527401b809a 0x2ac05389e0803f) (w 0x17e1208a9d1c22 0x22dc34685b30cd5 0x23641c8815280fb 0x2b5a046c1eb0652)) (q (w 0x241c2e041538f26 0x129c08e4197919a 0x1c14444411d868e 0x270454d42178e72) (w 0x1242075c44901d6 0x7365f5834b039a 0x15b2120cdb50fb1 0x189c1ed439191b2))) (q (q (w 0x10ac32f84db080a 0xb5c02a81068727 0x197c001818f12ae 0xe4c3da43d181be) (w 0x1a408b81470fba 0x276c1cd80df022a 0x51e1c8839b07a2 0x1f821c9ce0905ad)) (q (w 0x51e1c88241028e 0xe46145814512a9 0x23e416b828113a1 0x314040818f01da) (w 0xf460a3863f13b6 0x25b416b8ddf05a1 0x1f8a225c3d112a6 0x10ac06785a5118a)))) (q (q (q (w 0x4543ec82ef09be 0x1f441e8844b010a 0x9040a383d112b2 0x31520a3cc8d0736) (w 0x1f4c0a383d18062 0x57c1788a9e8897 0x4401d809b01ae 0xf642bd85bb0c96)) (q (w 0x24fc6aa83e71b02 0x1c1448987591336 0x11c39c873f0e76 0x34ec22581b90cbe) (w 0x16bc51584b30232 0x51c31f83e10236 0x35e2c0842b0746 0x46469d85810e81))) (q (q (w 0x51c31f842b0966 0x34ec32f83db01ae 0x16bc51584b30232 0x18fc21583e10236) (w 0x1ac3db40d7828e 0x112c2d287e280d7 0x136c34640d781ae 0x1e2c2fe41478cd2)) (q (w 0x1a1462385d105e3 0x284c2c08bb70af2 0x1464289868f0dde 0xbc21f3c04705c2) (w 0x16e2178c047188e 0x1a141f385d1160a 0x284c4cd8bb70af2 0x11a4289868f0dde))))))) (q (q (q (q (q (q (w 0xf1402382e10a32 0x2d12225c5810cd6 0xa441e2844b070a 0x266c37e87ad0b72) (w 0x11a428986ed0dde 0x19ac02382e10a32 0x169c42c444b8b02 0x12ce38685751112)) (q (w 0x1a0c1f4800d0901 0x12d404d83ab0876 0x21dc25985db0e56 0x1bec1c083870a92) (w 0x284c28b87250e1a 0x199428a89d30dde 0xb8428c84690b5e 0x61c2c0866b008e))) (q (q (w 0x3638d87031076 0xd041e0851d03b5 0x1bbc50985b5001a 0x16041788c470cd6) (w 0x48441d85af0cca 0x742006c1f303de 0x2864006869107fa 0x311c17887d30452)) (q (w 0x1a3c22581eb07ce 0x11a42d786650a26 0x19ac02382e10a32 0x204a006c83b0b02) (w 0x144c376800d051e 0x20ec02385af0cca 0x164c36b85ca801b 0x7dc34d80fc830f)))) (q (q (q (w 0x13a428b89090f02 0xe1c3108dea83a3 0x2e6c32d42f182c2 0xeae20187808683) (w 0x11fc2f386310efd 0xff623f83e887cf 0x2cb428c825b03ed 0x3443f8443b988e)) (q (w 0x89421885da8897 0x1d943b386790de6 0x57c2d8858f0bfe 0xe0401e80110342) (w 0x1ae46e481c902da 0x274c29588b30a26 0x147428883c30a2a 0x8960188364807b))) (q (q (w 0x10c63f480d70fbd 0xf463e983d11919 0x1d4c6aa447f8b52 0x22c62e858c8967) (w 0x1fa225ac8910012 0x2444409454985c2 0x1474280456585c2 0x272c59280e28a03)) (q (w 0x136434045698b56 0x85c21a457589ae 0x10d666887e4842f 0x19cc3f380450fc5) (w 0x19a43f4857b8cde 0x1dbc39c86008b1f 0x1f4443687de8b2f 0x13dc06781191566))))) (q (q (q (q (w 0x3214131859705a2 0x15ec3f181df05f2 0x7fc09482030f6a 0x1f7a101c20503f6) (w 0x1ce40788913036e 0x33c3da87e50a72 0x16946548d58836f 0x80c19f89730642)) (q (w 0x167a101c2f90062 0xd141b84321821e 0x245a6802b0b3a 0xbe4165814d0ec6) (w 0x281455a4371822a 0x1f6c1b880b70d7a 0x46c4cb88db1456 0x5c419081dd031e))) (q (q (w 0x4a42f6860302ca 0xcfc14687dd1ab2 0x27e42d285ab05f2 0x2032190c5a91396) (w 0x28c21b8ce210eea 0xac22cbc7750bbe 0xc840c58a7506e2 0xbe419f80311396)) (q (w 0x4a43058d588563 0xac410281ff03f6 0x1a320fdc20305f2 0x80e78a87e30ce6) (w 0x169c1f7858f0085 0x1f941f0842b022a 0x1a7c08d802f1ab6 0x25244e1821d000a)))) (q (q (q (w 0x17b40c687dd0246 0x49c309862f0c5a 0x2f3c17c81a5067e 0x23bc0d58b4d08ee) (w 0xbe0fd803108ea 0x1f7434681b71021 0x7ec08d857b1456 0x2d3401784d51b7e)) (q (w 0x6de01884750356 0x3c42bd887b0fbd 0xbc0db83e10856 0x13542f687dd0fca) (w 0x11d40d588ef169a 0x372a017c2f90062 0xc447781a50c06 0x8546e541a585f2))) (q (q (w 0xbe40188b4d1c42 0x21b403541b78246 0x22ec2158cc7156e 0x41446d89971a16) (w 0x6c40db89b109aa 0xc46bd8ef3040e 0x29d406781fb056a 0x1ae17c802f034a)) (q (w 0x2429e853f0069 0x3b4087810d12b6 0x32e4091811b1a16 0x20342908a75020a) (w 0x165c03582af1c42 0xbc0d28a75059e 0xbe401881270246 0xbe43018d58805f)))))) (q (q (q (q (q (w 0x9b201ac045005e 0xbe46ac406b854e 0x1c0c94105808a 0x183c4d386e51442) (w 0x7ec17c8031020a 0x64a01ac035005e 0x1ed2082cd0b0cf6 0x1f8c19c87e707ae)) (q (w 0xd40fd87d3132e 0xc9c41141a58236 0x140c3e941b1901e 0x1ce466387050362) (w 0x10ac40885c10236 0x7ec01887dd034a 0x1f4a0d2c03511b6 0xd4c66388a700da))) (q (q (w 0xc421581b10236 0x6c42bd86628363 0x7ec3ee803511b6 0x1f7c26e88ba836f) (w 0x6dc20287db020a 0xbc3da87d10af6 0x1f7401a88db0362 0xbe408c80b703f6)) (q (w 0x140c3da41b18236 0xd4c24087230e16 0x1f840d8811b049e 0xd446d81a50fa6) (w 0x5d20d2c1fb0fba 0x16840d241b18cde 0x13040f282b8836f 0x3c41bc8d0a83cb)))) (q (q (q (w 0xc41bc8bb8840b 0x1faa103c02f03f6 0x331c1938ab710da 0x169c10380cf052e) (w 0x7ec17c82050232 0x17140d28031005e 0xd44cb88db0236 0x2d408a402f836e)) (q (w 0x12e2c7804a806b 0x1f9205ac8e70fc9 0xc43b041a58bd6 0xbe437241b7808a) (w 0x8166df86e483f7 0x10a428d85d30349 0x8563058edc840f 0x29f2136c8f50fc9))) (q (q (w 0x101c2e742a781c6 0x2c942008874855f 0xc8603f81148563 0xc9e4d680ad1a29) (w 0x145a19cc8b90fc9 0x12c4ec43718096 0x12c05b84fc86f3 0x237c0368de687af)) (q (w 0x10064c7885487df 0x1f92203cbff0c75 0x173412644498892 0x8e611c87e4849b) (w 0x1f9223ac60b0fc9 0x178c3f245038bca 0x14f647087e48a2f 0x1f92291c5cd0a45))))) (q (q (q (q (w 0x12c19a457b8bc2 0xcbe025832e866b 0x115a125c5cd0495 0x12c0ba44578b9a) (w 0xae602582b882eb 0x18922c7c6030fc9 0x110c3f245978096 0x111e22387e48887)) (q (w 0x116222ac5cd08a9 0x113c3f244598b9a 0x16762ef87e4889f 0x16e22cfc04b0b75) (w 0x12c1ed45b38096 0x16e6025864887b7 0x1f922ddc6050fc9 0x90c3f24245848a))) (q (q (w 0xcc602583308487 0x240a2dec04b0b79 0x28f43f245c58096 0x17462e68a1e8b9f) (w 0x22ea2e9c5cd1419 0x2a443f245df8096 0x178e58087e48bc3 0x1f9227ec04b09f9)) (q (w 0x29c43f245e594fa 0x17a60258ab88bcf 0x13da2f5cb930fc9 0x12c28744f78096) (w 0x144e02585128a1f 0x145225bc04b096d 0x12c29545158096 0x17f65a387e48a57)))) (q (q (q (w 0x1f92300ca8f0fc9 0x313c3f24603964e 0x182e0258c4a8c0b 0x1f92307c5cd17cd) (w 0x17345e24625983a 0x18b602587b08c4f 0x3182320c04b1139 0x32843f246498b9a)) (q (w 0xd862e683608c97 0x1f9232fccd50fc9 0x17345f2466599a6 0x19ae67787e48cd3) (w 0x2952331c04b0cc5 0x32cc3f2466f8b9a 0x1a062e68cdc8ce7 0x1f92341c5cd19b1))) (q (q (w 0x1734601468999d6 0x1b5e2e687188d7b 0x1a8210dc21b0fc9 0x17346b946a18096) (w 0x1bce57287e48ddf 0x1f92356c04b0d59 0x28ec3f246fd92d2 0x1c4e59287e48e07)) (q (w 0x25da346c04b0d19 0x2ec43f247198b9a 0x1c8655e87e48e37 0x3782391cbd50fc9) (w 0x2e543f247418b9a 0x185e2e686168ea7 0x3102309c5cd0c25 0x104c3f247598b9a)))))))) (q (q (q (q (q (q (q (w 0x1d8e66487e48827 0x1b1a3b2cda50fc9 0x20143f246c78096 0x1dd63c187e48ecf) (w 0x1f92383c7070fc9 0x376c3f2478393f2 0xe361c687e48f27 0x1e923d0c04b0f41)) (q (w 0x12c41347a58096 0x1ec671087e48f5f 0x1f92353c6a70fc9 0x39243f247eb9c86) (w 0x203e57a87e4900b 0x1192408ce110fc9 0x12c44544658096 0x5b6025816c904f))) (q (q (w 0x227a436c04b1345 0x12c73048758096 0x142e025850a90f7 0x2502444c04b1149) (w 0x1734795488b8096 0x22760258b089123 0x234244fc04b1169 0x17346f148a58096)) (q (w 0x2262e68088914f 0x36fa45ac5cd1c75 0x12c48648b98b9a 0x19862e686609177) (w 0x2452462cf310fc9 0x12c12c48d18096 0x72e2e681ca84b3 0x162a047c5cd011d)))) (q (q (q (w 0x34c3f2458b8096 0x4e6025813881a7 0x1052293c04b0a4d 0x173419544158096) (w 0x188e2e686228657 0x41a30ac5cd0c29 0x173421f41078096 0x1e563ca87e4887f)) (q (w 0x232a0a6c14d0fc9 0x38c3f248cb8096 0x19c6025867081c7 0x1f92470c04b124d) (w 0x14c3f248e792a2 0x23a62e689ee80a7 0xc7a401c8030fc9 0x19f43f2431f8096))) (q (q (w 0x9262e682488cfb 0x27ea47ac04b1321 0x173471a49038096 0x243653987e4920f) (w 0xaa204cc5cd0131 0x17344d342a98b9a 0x40602581009223 0x1f9233ac04b0ce9)) (q (w 0x20343f249159cf6 0x249e4c087e4901b 0x27c249cc9e90fc9 0x12c3d949418b9a) (w 0x246e025891a8f67 0x14423c2c04b0f09 0x8f43f245118096 0x18f62e6863c847b))))) (q (q (q (q (w 0x1aba3a1c04b0e85 0x12c4b146af8096 0x176025805c92a3 0x1f92051c0a30fc9) (w 0x1734160441b8836 0x254e2e68d988583 0x215a100c5cd0401 0x27843f248578b9a)) (q (w 0xe5e1cb87e492c7 0x2ef2162c04b0589 0x173462d49698b9a 0xe56025839492e7) (w 0x44241cc04b1071 0xb943f241118b9a 0x181e30387e485cb 0x1f9221ec5cd0879))) (q (q (w 0x12c14b41b5836a 0x17c62e685f0852f 0x1f920e9c1d30fc9 0xa8c3f2430f861e) (w 0x155602585548547 0xcea451c04b1145 0x12c0fb433b8096 0x25de0258b1e83ef)) (q (w 0x2e322fdc04b0bf5 0x1b543f2497f8096 0x158602585608dab 0x1f921b4c3690fc9) (w 0x12c0c042118422 0xdce02583728303 0x1f92279c4f30fc9 0x10bc3f244398872)))) (q (q (q (w 0xbd617a87e4885f 0xf323a5c04b0e95 0x12c19143cd8096 0xd5e02583568647) (w 0x1f9203ec04b00f9 0x12c04641cd839a 0x17340258042811b 0x9ae2e6826a8087)) (q (w 0x1f921e3c3c70fc9 0x12c1b54981951a 0x14de2e6853686d7 0x1f92297c52f0fc9) (w 0xc4c3f2415382a6 0x74602581d08627 0x1f9208ec11d0fc9 0x17c3f240eb81d6))) (q (q (w 0x261602589e280bf 0x10ea02dc04b00b5 0x12c48f443b8096 0xf6025803c923f) (w 0x1592259c04b0965 0x15a43f245658096 0x85e02582168ad3 0x812025c04b03c9)) (q (w 0x8543f241e58b9a 0x85615387e4840b 0x20da153c2b10fc9 0xb7c0fb42b191a6) (w 0x1f964f681288b9b 0x24143f280af06e1 0x46c17a8a2b02ea 0x4a418082ce85eb)))))) (q (q (q (q (q (w 0x272c3c186890b3a 0x177a221c44303ae 0x110c69d85e91ad2 0x1694067813b05ea) (w 0x75c09f81450b56 0x290c4b984290932 0x26e468780f1000a 0x35aa09fc0030052)) (q (w 0x399a0ebcd6901ae 0x19cc1ef812917d6 0x804030859b0c0a 0x16944e5800513da) (w 0x18600185ab0776 0x47c03080af0d19 0x3c409d8d3b09f6 0x169451584231a1e))) (q (q (w 0x62c0ee40618b56 0x154457189450252 0x4ec08f82f585f2 0x18409f85a5010a) (w 0xcfc0e7875e80c3 0x129c31786170d7a 0x2142d2813f05ea 0xcf44cc863485eb)) (q (w 0x7fe2d485a503fe 0xb2c164806b05c5 0xbd40ff81dd0316 0x1425380b1018e) (w 0x4ec6878085027e 0x86c4a2859880d7 0x47c0358673034a 0x4ec687806115ae)))) (q (q (q (w 0xaa030c9cb018e 0x2ea425884890732 0x224406b82828057 0x1a3421588bb042e) (w 0xd9424b8d3b069a 0xac239846b0c96 0xae0188a2b0932 0x1ce448983050fbd)) (q (w 0x11d44a2406b9116 0x34ec1b28d7b0222 0x10a400280af00d6 0x184018802b0926) (w 0x272c2d285ab027e 0x214063813b019e 0x1f7a035cd0f01e2 0xdc438687db1aaa))) (q (q (w 0xac24a834d00d6 0x272c04280c70276 0x28ac09f8d0f01e2 0x47c03085ab0b4a) (w 0x1974144402b8276 0x4046ac81d680c3 0x1ec0ef81fd176a 0x1ae16382cb03ba)) (q (w 0x7f40808a0303ad 0x774167807b03be 0x1e0c0888ba88163 0x75c0948d591a66) (w 0x2ea422b878283ff 0x140018d330252 0x85c69d8202842f 0x7fe002800303fe))))) (q (q (q (q (w 0xb240ff802d02ed 0x1ac05881cf0316 0x18415681550fb2 0x16944e5813b102e) (w 0x343c07885ab0b52 0x31c015811b027e 0x56c2494061810a 0x18bc56b406b8c56)) (q (w 0x1bf4035811102ee 0xc7a035c0051ab2 0x126418484930852 0x34ec0eb85df0d1a) (w 0x1aa058c5ab0b4a 0x4a424b802d06ce 0x356437e864d0222 0x73c0c582c90162))) (q (q (w 0x16944e580cf000a 0x4a2035c5ab0b52 0x1ec0fe899904ca 0x4ec03581dd059e) (w 0x16a42d28d0f01e2 0x184042811b027e 0x18d2035c0c70056 0x26645da81291a86)) (q (w 0xb2c0ee807b03fa 0x16a42d28d0f00d6 0x214063802b027e 0x358c0ee406b80c2) (w 0x35943ae829f0596 0xac030806b0512 0x2140638d0f027e 0x1860c48d808057)))) (q (q (q (w 0x25240c7863d0a79 0x16940158bb905f2 0x1bcc47b82d280d7 0x34ec218820280f7) (w 0x148438182a70163 0x10bc03d85ab0b52 0x1ac2d280310056 0x1a0c193413b8232)) (q (w 0x4fe01889af0d02 0x1ac2d285ab0162 0x1a3209dc13b0232 0xe046aa415b9a76) (w 0x4fc218815a82ef 0x1ac08d8a2b0232 0x1ac218413f8b4a 0x231c1d88694839f))) (q (q (w 0xbfc38385cf0892 0x16a408e80af039e 0x109a0e7c13f0276 0x173c22480090762) (w 0x13dc3cf41fd8056 0x8440fe815a83ff 0x73c08c811d0a42 0x46c515813f0b52)) (q (w 0x16ac03585a50276 0x137c544837080d7 0xac597413b81ae 0x1ae035813f81d2) (w 0x26b20adc02b0011 0x242c3e741cf8892 0x352a0fec85b0506 0x30408a81d911fe))))))) (q (q (q (q (q (w 0x56e015813f02b6 0x4240a886510ad1 0x1ac015844913d6 0xb5c22e86830102) (w 0x4fc0ad818f05a6 0x77c3d787d883b3 0xcec412421783ae 0x243c13c881b0f76)) (q (w 0x85c0ee812b096e 0x75c0a881170b4a 0x256405b808100d6 0xb6416b821d03b2) (w 0x56c22e818f05a6 0x7da015c02b027e 0x24e40aa87d91b6a 0x1ac4e581291a72))) (q (q (w 0x20416c8c9b0d06 0xac180845d12b2 0x4fc0ad818f05a6 0xb9c3d082be8057) (w 0x1a3209fc0d109be 0x255a0a8c83f080a 0x343c1e7415b81ba 0x14ac28e8cb483af)) (q (w 0x85e24f886e83b3 0x99620d852105c9 0x20d2153c6a10ff1 0x9741ca42ad8d42) (w 0x144c34782231c5a 0xb8e5d987fe8593 0x16ca172c5471b91 0x1ad217ac59f07ea)))) (q (q (q (w 0x3b3c40c42ff824a 0x3b3c40d4327906a 0xcf646185de8677 0x38721b2c4dd0fa1) (w 0xcec42243998f0e 0xec611485fa8677 0x1ccc4828505097d 0x11ac31343bb86e2)) (q (w 0x24d425b43cf8996 0x1b436043df98da 0xccc43d8e9087eb 0x1ffc42587cd0efe) (w 0x13dc2ef86e3093e 0x161c24f85de8837 0x108c13787608847 0x108e26a87dd0fce))) (q (q (w 0x172c5198a990ec5 0x1dd43898435014a 0x108c2248a45071a 0x49c137893b14ee) (w 0xe3627685930246 0x108e3b1814d0999 0x143c149835901c9 0x161c25b89350fba)) (q (w 0x11243f387dd093e 0x168c53b84230852 0x257c60c85ed0616 0x164c1c6865b04de) (w 0x1b0c2e5430b8b42 0x13b40d68b750abe 0xc2c0da858f0c8a 0xa341b5430b8b26))))) (q (q (w 0x27140d7863b0f7e 0xfe420285cb0416 0x157c09181270d1a 0x93c0d7c5130dda) (w 0x161c2c984d51276 0xae21b5c30b1172 0x1ce426a836b0932 0xc2c45c858709ee)) (q (w 0xe3620f8c1686d7 0x17640678429197d 0x1f4c1938229113e 0x9bc2a2855f0b4a) (w 0x12dc4d4874d0bda 0x30642d088b90b0e 0x257c2c9865b05b2 0x20fc30b06d6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,35363220289262872636243974),(6,74960263567918360487796791),(9,10847144907794660253719),(11,7261360160768925175141195976376392),(13,136903090692231),(15,968389382498607239),(16,101167351849095),(18,6899911046515666509959),(21,14429937839),(23,139102583791803),(24,1581239),(26,8486470663288825004182),(27,126456119214201),(30,2515303550008871703600176694640678),(33,69521277930738099442663474),(34,139104932995265),(35,516155),(37,12987489698381862674520),(38,1499200),(41,846779546564911218),(42,1121499123834839191),(44,28724166703),(45,50033148280861),(46,193530959708240),(47,8338910223695779127410),(48,856720400726904483399634255898),(49,837769589873303595),(51,1630356947285434410),(53,118210453528751),(57,2877773149089082458118),(61,6936818041062712983666),(62,4612194975767178231867),(68,9150688560678224183411),(70,544997682688041007),(71,8080637777418975797363),(76,8080637770274096636019),(80,116562393989269),(81,102816619053134),(87,14429921343),(88,1135039062124118172),(89,113809789468807),(90,9298276030114432434290),(94,13355960679953819361322),(105,8486520188039171563634),(106,1824007880823758854),(107,8389353535),(113,995415378846400626),(114,1540279456911474758),(115,8080516178031825715357),(117,1040451924875911282),(121,9335038892432046801043),(123,1139543211641249949),(126,5760432135305891039584357900853274),(127,66196621656182437750923407),(128,35738289111088),(129,105563519320203),(130,66196326422727009030733974),(131,136354878382214),(136,1103501769634365555),(142,9187514494833447780466),(144,222104838832168),(151,13208413748962376736809),(156,1117024664419754118),(157,562999986502213658),(159,114860719424487787185266717),(163,68725584298046),(165,616564265785070719723181252782),(166,124255217016946),(168,7600923300078620753937),(169,76171477238713925323776114),(170,136352328237113),(172,1612345298024603689),(173,96217804750987),(177,100617193595030),(179,13423141001),(182,279249568330498086),(183,9298239982621621100591),(185,72544146400066922349740170),(186,23623041104),(187,12322897969232002801737),(189,7870322661647908724924154431004710),(192,3800385095994014294027),(195,626472924402940925382088851629),(196,981890282352779328),(200,1139513522344231051),(203,4169360520860639100975),(207,4612095889978306289712),(210,124258908258418),(212,62870562857093628412641416),(215,41377110013892974550117749640231772222),(216,193522167382096),(217,6937153602761000305435512970862614),(218,1139547609687761010),(219,139104395731117),(223,7932942225992777425031),(224,103367400792108542871592982),(225,11142342363015744405542),(229,6863017558368448749683),(230,75264155635162102235725938),(231,8080642291464701821042),(232,37781330218942909485654042),(233,9334894770645156020338),(235,968370137488081042),(236,517973337688227882),(237,36271648864101102147436584),(242,626470504780324192504849481843),(248,11806461178467313852433),(251,35738289143864),(252,33851841631294956146851856),(253,9334921798841399623852),(254,100954604078732663831101454),(255,3121214),(256,9187460449436949430387),(257,131955220512830),(258,1139542660073562226),(259,97863179329587),(260,5111761497233136021715709961043984),(262,9187320822455069933703),(264,1017931725836279922),(265,1080969475833340078),(266,76473745632143375913828466),(267,1117012560395837527),(268,1441283826516426799),(269,75263971167721363864731762),(274,9335169528161147297979),(279,13651108585133172252722),(280,1080949682140225564),(281,34456525915544702910005271),(283,968375087236817043),(284,100617462112370),(286,132503701987442),(288,12886392895),(289,100617327632498),(290,102816350888050),(291,563012081130364957),(292,837770147146031219),(293,819754100241612915),(294,837768498751094899),(295,1974350),(296,508956790034489373),(298,1134969232866893871),(300,14020088505352482938909),(306,9187564036076602826866),(307,8486470663288824971398),(309,6863013050369096867955),(310,1139547609016713330),(321,1135026961186938955),(331,8043708243432174190654),(332,828762948495360138),(334,100954604177818456863768590),(336,34457669766817254566592539),(337,9335174018562608398450),(339,69518990529944619141349404),(340,66196584758190690435940467),(342,69520097334589041714610214),(343,34155954825249060334985233),(344,8855301948774091194429),(348,23623073880),(349,1414163272303001642),(350,1414163272303001626),(351,1414163272302936090),(352,916145150349553536621353631794),(353,1414162721943142426),(354,13577938677304702541871),(356,4243120466211461570607),(358,9150449853955188408377),(369,104581233684353502224728123),(370,13208413755560453529638),(376,4132543599405718667321),(377,37478951172067865624117276),(378,7464223873909382567510261274902572),(379,4169432579004432842799),(381,103916399558813),(383,9335174029561080242357),(386,1558296054712647706),(387,9150666030035837517881),(388,1080983771161509969),(389,9335137989215363416119),(391,1139531664151781490),(393,626472923849592648565219623026),(394,75264635363083714307678358),(395,9150666037728257966142),(396,1121523315305283751),(398,15637487750),(399,414381199000584218),(400,96217603424401),(401,8855220860884947025976),(402,14630379595),(403,886434588225968631786351575087),(405,7785363769252576936051),(407,11806208975238779568176),(408,1441187619047702584),(409,1441187619047702576),(410,1441187619047669808),(411,465521978879489530049099808910),(412,8486470661086043594866),(413,886434588447329560670866243631),(414,8043618171435868471354),(416,9335043406478376927403),(417,216059672625224),(426,103375480398456633684475911),(427,34760417757580971739693070),(428,8486466157489234174016),(429,11437499272096421175334),(430,846849518089030855946956030024),(431,827042477460455760500823244872),(432,9187460451637516640371),(433,117661637206151),(434,10469744731),(436,968387731620257906),(437,76473745654663023586287671),(438,138553096020061),(440,3506238),(441,97311141642296),(443,1035947225669755014),(444,508963937866727472),(447,1837517581872365639),(452,9150512907648506642489),(453,1135026966689980494),(454,8892393620596902437009),(455,508956790974013469),(456,6899906540167461298326),(457,56523849896095908864639110),(458,522480784197009458),(459,6936818045460558168178),(460,990463861641951598581708652594),(461,1523775),(464,27506161805062804009533446),(466,990912328639299788),(469,563012081130389533),(472,517946396431999002),(474,138548934737982),(475,1932092074401251350),(477,299616249518986727677879336966),(479,199018181959757),(480,199018182058061),(483,1139547609688113266),(484,4612194969170108440593),(486,508942496181977135),(487,8117553800061971415155),(488,1425471),(491,680077632351952946),(492,1558296054712647754),(493,23623073872),(495,4243161012903638188054),(498,824256598410469415),(499,826972057051852366034575220754),(500,1504246261309030414),(501,1504245711217672206),(503,69520835506133846053937167),(504,12618036865563303231567),(506,27506014231101416629723153),(510,100948589850123809736286222),(512,8855364976076176875535),(515,108208048306936699987476518),(518,9298140883638609731611),(520,76472675203001665288912952),(521,1139547610493157490),(522,2398346971951317467174),(523,8855473083357954695207),(524,1695790),(525,337592012621882246446096004509659654651948),(527,76473745654669620656054327),(528,75264635318065312367788238),(530,75264635367604908268863694),(533,639039),(535,869297544567668850),(536,16913219647),(538,1017933926738837618),(540,9335174019114646044786),(541,123617277250556756683530280),(542,8080637785666051260531),(543,66195625441946407068024947),(546,972895731307700371),(547,120410819158130),(548,120410953375858),(549,7084252335878412132379),(550,136905573990457),(551,120410684416114),(552,102816619389079),(554,963886882650996851),(555,981901281160478835),(556,981902380672106611),(557,193522435842136),(558,968374536943911051),(562,931043344219167655751412285492),(563,1823996883291488266),(572,126458401448087),(575,1892415),(576,1540279456911376406),(577,1540279456911474710),(578,1540278906820018198),(579,1558295504352829466),(582,15828423425603966484502),(594,4427619445341766123592),(597,8855473096552094556231),(598,1139531116342124698),(599,1121499123901980838),(601,409871551857999934),(602,534855083633995103040919691402),(603,3440702),(605,562985691710357533),(606,3394597262068055244848),(608,193521630511121),(611,1080977173152145472),(616,990912328102002771),(633,1139527816330846322),(634,9187523502581048852648),(635,3383358),(638,279253966913945622),(640,109412398879118454166347855),(641,134155586650226),(643,100949475365900790123339790),(644,8486484144393913065499),(645,4243215055548873891887),(647,544999332492329016),(648,53881036324906),(649,3539006),(650,3407934),(651,134155586912370),(652,563013732679532604),(657,1859699),(659,129361814882671981649944602),(661,3473470),(663,75264635300050911911919730),(667,950359589014364275),(668,193521630543889),(669,1080966170586767418),(670,842271545871089778),(673,226506979254320),(676,138542827675707),(679,6368958884011645846577117779017768),(682,8855220860884947025980),(688,1837662170402979919),(689,118209782366265),(690,940931153109909574209830920251),(691,76473561092630749182853276),(694,1892398),(695,9335137985368885264541),(696,864787346192810134),(697,76473450488742895968469198),(698,213311497658440),(699,1035930176594927674),(701,124808731189362),(705,9334894775043940892811),(707,12885418039),(709,35737886384145),(710,8486470650642897944723),(711,139104933027954),(714,1085495067303846033),(715,1693419988130267192),(718,134704335839346),(719,1657386792527724592),(731,136904835883177),(732,1711436585662906428),(733,136905641074802),(734,1657386792259289136),(736,193521630511183),(738,1441187618913476656),(740,1117010367815032890),(742,292768064599425053),(743,986406529451376754),(744,1103499570611110003),(745,1117027412326383731),(750,1414228693312036911),(751,6174736446),(752,1017933926604423282),(753,9298276030116244635762),(754,1139547610761887858),(755,842273746773524594),(757,1139534964968824946),(760,539804123892203639353182240794),(762,911198831170329078187952701488),(764,85766269542459),(765,32438948847642),(766,101167351881842),(767,37480832969660159670714408),(768,124259646742642),(769,124259109585010),(770,1121520566459342962),(771,896319142465953906),(772,846853145309220565352855535686),(773,7707625170669437038695704552898632),(775,1040433780785995891),(776,1121515068766822581),(777,9335169523759611019379),(778,569518312461471699435135221875),(782,1085495068377850032),(785,8043748803866770071667),(786,9335174018015335997554),(787,8117553798412569755763),(788,12322888955985366491143),(790,34760417753075723381891134),(792,1504253408134668358),(796,1121530463204868153),(800,3383355),(802,1139547610761625714),(803,4169450592853186543663),(804,9335169526510537777267),(805,124259378307186),(806,1139547611030061237),(807,121508921319568),(815,68312389450507019835555954),(816,916151800548483175985420566578),(817,5906235454),(818,1017933926738862194),(819,563013732679778366),(820,6863013045421294633075),(821,9335174021861613166706),(822,4464621029225822404656),(823,623997044287575771271648575603),(824,463901001343385614),(826,130872972157190267312922638),(827,277330306866150151540777033775),(828,213856219643910),(829,120410416005259),(830,6899865994574192230514),(831,213308745809960),(832,58337570698438026057629811),(833,6899902034917157068915),(834,562985691509047338),(835,224853617901608),(837,986401580642582675),(838,6174670910),(839,3547451),(840,563012082808258622),(841,128107534688406),(843,3186971),(844,131955221340241),(845,3514653),(846,269898132273184108093777444874),(847,103366643605651),(848,517970586694565926),(849,120960977592459),(850,3187015),(851,1139547609419415666),(852,162181455118376),(853,84672462856331),(854,522480785270915134),(855,193522167414871),(856,1657393389932912657),(857,108203325485551235315195983),(859,1657393389933232208),(860,3547439),(861,9335174029561080512725),(863,118209782169742),(866,4612231017210392854588),(867,32989308665882),(868,1139540460647653546),(869,66524816007216),(870,3547447),(871,569508639874179046496250413171),(872,3350841),(873,9298086840439994327101),(874,1139547609419292786),(875,569508639874179046496250486899),(876,7600923335263932358715),(877,9334894775044343546003),(878,14020088512500852293692),(879,896345061118120063517495615535),(880,100617059254407),(882,846779546229653676),(886,3547457),(887,623997044287575753677314777203),(888,3099395317538511470598),(890,120960977617035),(891,8855473062466562695215),(892,222656742391880),(893,224306009833544),(894,1139547610090455154),(896,9150620988537844391975),(898,3383631),(899,986406526230118514),(900,100615649910926),(901,3481935),(902,3514703),(904,9150454358104572575917),(905,1099002568590942322),(906,66499000721098818089771142),(907,986391135013691527),(908,9335169526508390031475),(909,842274297670066290),(910,3383639),(912,1099002566443196530),(913,842274297670320242),(914,3514711),(916,1657386792527913033),(917,1630371792168960074),(918,3416411),(921,3514715),(922,69521352181640139468365958),(923,68725584363582),(928,74053569468954403721560179),(929,3800439154584383512638),(932,3023207),(933,32989308641306),(934,3449191),(935,59822521210098784730594229708680224808),(936,13245744092869982470166),(937,1139534962686836850),(938,1974318),(940,76473708626048742719709299),(941,3416427),(942,1121499123834757255),(944,9335169526508725649581),(946,986406527370879090),(947,1049459124130234482),(948,200666509836360),(950,120960977576075),(952,101167351947411),(953,8486488680436113793171),(955,6490985163970653630572395797905455),(957,1117024663345430617),(958,62128313196606),(959,224306345467980),(960,68724845953053),(962,3800425643785434152982),(966,76171219011314642461261996),(968,1117012562409136157),(969,1098981125093744754),(970,968376736503914610),(971,846779544618819726),(972,9187523502581048852617),(973,563012082405433386),(974,968376736504135827),(977,9335174025712856965339),(978,32989308665903),(979,508957341333971006),(980,93696215650149293718151206),(981,1585329197348937757),(982,563012081197498416),(983,35738289143856),(984,1139547609687883890),(985,1441187618846343197),(988,963870386151342219),(997,1859791),(1013,9335174000970690699378),(1022,1441214007528095791),(1025,69823546729544850863652978),(1026,1139534962821079154),(1027,563012080190840879),(1028,118761685901447),(1029,8855274860648692310059),(1030,1139547610090717298),(1031,1121520564311597170),(1032,8338910223695174844530),(1033,1441220604597854264),(1034,1040432681274458250),(1039,1117010367546597430),(1043,517970586963001386),(1048,1135009371148263485),(1052,96723363809133160428929071),(1060,11142297321521979711530),(1067,916145150349553544317935140914),(1073,118211392782471),(1078,1441187618644942865),(1082,463901001410535438),(1085,1441187618577784849),(1088,9334894775044209459368),(1089,139100771664029),(1091,864786795631353905),(1092,193527872094300),(1093,193530154303580),(1094,139100771729565),(1095,104581381537576550012780570),(1097,131945757810735),(1098,68725651472446),(1099,3449209),(1100,136354006204625),(1101,3383599),(1102,931005871798895159290219675704),(1103,517946946456313882),(1104,255041945181199821217651351566),(1105,409863304178384925),(1106,37481165033591828967522366),(1107,569508639911113083534869594227),(1108,35738087718941),(1109,544997681681326127),(1110,62126769537071),(1111,120410684416142),(1112,1080990364070625361),(1113,3481959),(1114,569516196250901509626647462003),(1115,68723839295536),(1116,1139543209829310579),(1117,1585405621930934416),(1118,1040450275608158358),(1119,136347495137296),(1120,116562259992721),(1122,76473745587105178536190066),(1124,11806479219254303776797),(1125,414374601393823761),(1126,1441214007528063023),(1127,1080983767806247005),(1128,544992735422562360),(1130,9298280541962477576307),(1131,1360119526280519694),(1132,12885418031),(1133,16644751449),(1134,93694961032858202682998803),(1135,8486322008206566809616),(1136,11807033199941621628976),(1137,11437526296992653131814),(1138,299616854461565931802300153900),(1139,68312278770055771986509938),(1140,851280397144834163),(1141,118211527385238),(1142,563012081130389552),(1143,139104596893867),(1144,2629947),(1145,220455571390504),(1146,193520154042445),(1147,842269349062525062),(1148,6936818045462168944774),(1149,100954604024655382099607599),(1150,986401580642394259),(1152,13892731023),(1153,4243165518152533000218),(1154,3514721),(1155,1044962120431878259),(1156,68725382823965),(1157,1504245711217238030),(1158,842273747041992818),(1159,3449143),(1160,6936818044912748806259),(1161,3383643),(1162,76473745587107379573063794),(1163,1121528812863414441),(1164,34155991687204314250936368),(1165,96723215973965195295293487),(1166,1121530461929758904),(1167,66526292607038),(1168,8486470661088258408595),(1169,3099395317540793450536),(1170,4464621020978478563384),(1171,1139547610493419634),(1172,126449676312647),(1173,3481903),(1174,113809252540550),(1175,120960977551547),(1176,968374537145081902),(1177,14698111110),(1178,3449175),(1179,11142297323721472737327),(1180,76473745587105728291856498),(1181,139103053766856),(1182,2892119),(1183,3416445),(1184,1135041810433212531),(1185,4427475312559356477480),(1187,1932087675817869326),(1188,1139516821147631770),(1189,104580127104908851625443387),(1190,777502514082242013876017578031),(1191,120409073827982),(1192,8080367507011749265430),(1193,9298280537012527595635),(1194,12550627462),(1196,102816082477195),(1197,121510666248348),(1198,113811198787734),(1199,1139543211641364653),(1200,102816619585650),(1201,842273745968218226),(1202,12618554794363857715222),(1203,15435980899),(1204,6899902032168378056819),(1205,139102919409821),(1206,842273747645841542),(1207,100953792421997814362005518),(1208,8080624277619236593798),(1209,981904029939548275),(1210,12618608822715979284559),(1211,34156139261156903927382064),(1212,13577366650331427512367),(1213,911196411547415071451892940847),(1214,100616656707630),(1215,1711436585663078492),(1216,986407080079573106),(1217,2941271),(1218,19647332235251280530194458),(1221,972895730905047175),(1222,8486340029205837258813),(1225,117659959222411),(1228,8855486620552029077654),(1229,3481969),(1231,9334894772295564476554),(1236,3449203),(1238,986403780940742794),(1241,118210855911559),(1243,8486484158686758821927),(1244,972895730300936330),(1245,100615649869962),(1251,6899911046515867697290),(1252,842270998531358858),(1254,1918659564040838266886),(1255,1918673076490464280582),(1258,1121496924475957398),(1259,11142112676136213594126),(1261,12282159242),(1266,8154397743114857177230),(1269,120960977617083),(1273,13208332681418425950255),(1274,1072111691360620170398830813226),(1275,101167352037514),(1280,12765664862997775466522),(1283,11745247375),(1285,109411541598346),(1288,139100906021032),(1289,3481963),(1297,1558330689396105298),(1301,131955220938833),(1302,186372858675272),(1303,5111736710019457214804648511569964),(1305,136355885326525),(1306,1080943079768596527),(1307,1711436585461579836),(1311,1657393389933035568),(1312,7084252354570109820987),(1313,118211594215559),(1315,936862535503896711),(1320,136352328261805),(1323,1035933475129811008),(1325,874060931337305936670510252112),(1327,9187577558973267247304),(1328,1139544862251253964),(1331,8486326530506415587462),(1332,17833685210871661313736710),(1338,869297544030929050),(1339,1974499),(1340,139104060407869),(1343,1558314196654440474),(1344,126447528566823),(1345,9039899997201130422428),(1346,963886330949066886),(1355,118211594494102),(1357,120410617782426),(1365,562999986703908926),(1367,11806479192865823457309),(1368,1035943925054292115),(1369,120409141239986),(1375,116011027513491),(1379,193522167308361),(1387,118761685926023),(1389,8486475169637500305608),(1390,13577312604387052888111),(1392,8486331036855090659496),(1395,75264487744112722557165768),(1407,1035927977571672118),(1417,12322934004626561294410),(1418,98416425255046),(1419,1040450275608510671),(1430,1842040971433844776),(1433,1022417731935420554),(1435,119861331779735),(1438,95669055742095),(1439,4169450600000951689263),(1440,981886983818403975),(1445,100615380738099),(1446,1139540462862344379),(1452,1040449725516931207),(1455,108202698242195238399959087),(1460,9799082127),(1464,1657393389933232207),(1465,9335174029560409325768),(1473,139103053611165),(1474,16644776141),(1475,13429788193594314154028),(1489,116008611299462),(1492,1117010919316668566),(1494,198465338834984),(1497,1558295504352665629),(1498,134702188298408),(1500,1139516821147566234),(1515,127008090284167),(1521,1139544862318362829),(1524,136901546647641),(1525,136903762043084),(1526,1040450275608289415),(1531,1139547610493149365),(1534,842273746773524627),(1539,1121523865061089449),(1542,1121523315305357481),(1543,15975159617400802197518),(1544,842273747646120104),(1548,139104597278893),(1549,130306826453197),(1551,14564376781),(1564,9187564044322335940742),(1566,1121523865060548665),(1571,1842034374364004401),(1572,121510599155912),(1576,1049465171377447046),(1577,205064556347464),(1580,1630356946144419851),(1585,1121530463137489065),(1591,12618090910408166268998),(1599,1080969473349263407),(1606,12886327359),(1608,11806479223652350410805),(1609,1747432393037717551),(1610,13429788193594314203180),(1611,1819489987075645487),(1612,120410617757883),(1613,102816485294234),(1614,1139531114798727325),(1619,981904030141407378),(1631,1139531116342476954),(1634,6899906535768877908119),(1650,31131758528153741401669642),(1652,9335151499467107565724),(1654,1666395641519857714),(1660,13577312602188029632529),(1666,9664602193),(1669,120409141239978),(1671,118209245298823),(1674,120409074057386),(1681,806229005225246854),(1686,995415378779332754),(1691,12215238719),(1692,833262149740863630),(1693,138553096110173),(1702,62266099870727869073277062),(1704,120410617364555),(1705,36271648864101102483046444),(1708,1139544862250991788),(1712,1581072),(1718,1139540462124204220),(1720,9187577558973266985127),(1722,193521630543951),(1725,1139516821147680944),(1726,74962293209714411527602344),(1728,1558296054712623130),(1729,132505379938449),(1730,9187460452737296728210),(1731,1630362445313171503),(1743,11437499272096421175318),(1744,102816686727315),(1752,1135022565288525917),(1753,1080977172481056822),(1762,1859630),(1764,1612351895497400358),(1766,132500815487022),(1768,1135020365459718225),(1774,846779546028318867),(1778,9298194954321929101383),(1789,98967926202513),(1790,224308761436232),(1791,297140974715081595626671513649),(1792,6863017558368784269427),(1793,1585335795895197713),(1803,4612104892778641981480),(1806,921139219441970303187357696050),(1814,1414163272303001647),(1815,950361788171845811),(1817,113809789468811),(1819,37782363281649782474809391),(1820,4169378535259148582959),(1830,7261399777570449922909246547361830),(1831,103916131229862),(1835,1135043460169924701),(1837,66497856833793073716871316),(1838,1035907085978181711),(1839,76169411027718040785748122),(1842,108202661326189092844003375),(1847,1121530462466654392),(1851,981863889644429391),(1856,7600923328665922953231),(1859,1558314196654481434),(1860,1135026962529230864),(1863,224306613780509),(1866,15089999668772650590265),(1867,12322888959833657188366),(1868,8043708243427744768027),(1877,4612104892779514535976),(1884,13872496536164938293303),(1888,1139540462795194525),(1895,13208386727914703872047),(1901,1116994970222714923),(1902,1139544862251032757),(1905,1080966172666880043),(1907,8855364976073895190575),(1914,9335174031759029797048),(1915,9150512881256066572303),(1917,9664340047),(1918,13825605713),(1922,16912711773),(1924,1135020366264770638),(1930,16107814993),(1935,1135039061318017102),(1947,69521167673662056447795350),(1950,1040449725516800150),(1956,1135009369000632363),(1961,1040450275608486038),(1976,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba211c2290f49 0x108c41687bd03d2 0x172c6c185a50fa6 0xb640d6860d083e) (w 0xdac32d895f1832 0xc2c45c85870b26 0xdae16681f6835b 0x16943e98423105a)) (q (w 0xb6445c858704de 0xc2c0d687190602 0x49c1808612835b 0x256c20e8d7c8617) (w 0x164c0d7441d89f2 0x161c5c1824f008a 0x6be07b84d5008a 0x177a20fc4d50d19))) (q (q (w 0x3dc26a81af0932 0x21da0d7c0450b0e 0x1c62211c83b126e 0xf6a213c1af0622) (w 0xdcc2a285cb07f2 0x1ce43ec82930b2e 0x135425b84f7112e 0xc4432b85ed0cb6)) (q (w 0x1f721b9c5870b26 0x2164071854516be 0xbca1c6c5a3071a 0x7a443d828f126e) (w 0xe3448d87cd10da 0x12dc37686b90e9a 0x212c43b856f0a26 0x18fc2d287d306e6)))) (q (q (q (w 0x3e40d6819904de 0x109c32d84f3035e 0x16842c383110b26 0x1143b041af836e) (w 0xb8c43741b784de 0x247c3c887fe85c7 0x173441743118d1a 0x1f421b9c83f0fe6)) (q (w 0x1d3c70e438d8f66 0x23cc34387870eae 0xd5a213c28f0522 0x20bc3e98067037a) (w 0x196c26a85a30b4a 0x109c08081f705b2 0x66431f85af1066 0x12dc4d4874d0b26))) (q (q (w 0x6dc2c3852b1426 0x78c7264357835a 0x4042d287d30266 0x12dc3a681990b5e) (w 0x175c11084270b0e 0xd5c18086570bda 0x164c0cc863f0b5e 0x161c25b89a90e9a)) (q (w 0xd5e30d851d036e 0x93c03381791221 0x210c41683010a3a 0x284c093826f06ae) (w 0x6b40db85870a56 0xb640fb882c849f 0x164c38c830b059a 0xb3412787e0859b))))) (q (q (q (q (w 0x93e0db858704de 0x1fe442282df113d 0x147421342cd8a12 0x16bc3d9830b8526) (w 0x144c37681990c7e 0x161c25b89a90e9a 0x6bc0db824f059a 0xd5e0db87d9035a)) (q (w 0x164c32b85ed19d9 0xb6418581f68887 0xb341ab87f10886 0x8a425b874d1352) (w 0x66431f85af049e 0x6b40db8587035e 0xb362258842849f 0x93a185c0d110dd))) (q (q (w 0xc2c3ff424f8b42 0x177c24c852e8617 0x6d426a858f14ee 0xc2c14981f686af) (w 0x6b413782cd06ae 0x93c0db8587035e 0x1d2c3e942cd856a 0x1072166c2cd0b4a)) (q (w 0x196c3df86010416 0x20b40c481510602 0x29dc2d185930246 0x18740ef87ae82a3) (w 0x256c300856b09f2 0x257c1b5430b8b0e 0x168453b81510616 0x6bc0d6812304de)))) (q (q (q (w 0xb3412781b70b0e 0xb3620d87dc82a3 0x544322830106ad 0x6dc2c3859304de) (w 0x38c1664151849e 0x13542c381990b46 0x6dc10581df077a 0x11dc27c83d31afa)) (q (w 0x6b44ad81230cae 0xb6432281af0cb6 0x546127859302a2 0x9ca035c06b005d) (w 0x1c1a009c2750026 0x197c21a814d014a 0x10b423486ac814b 0xe141a8852c829b))) (q (q (w 0x1a94219835c8333 0x18bc2e941ad8aea 0x6de0768682835f 0xcc2127c1e91151) (w 0x264c4ac42758526 0x1f8c33387e8859b 0x97c19f430b8bda 0x20c4520884c867f)) (q (w 0x7fe0ff8a3686a3 0x24921abc58103b1 0x9aa1aec293093e 0x13546ba426b8196) (w 0x32e065862286d7 0xe1626d8581167d 0x1484353827d0df9 0x23041fb43bd8272)))))) (q (q (q (q (q (w 0xf34416407780ee 0xedc1b8441b906e 0xd44418882c876f 0x107624f870086a3) (w 0x13a424f879f0c15 0x1f3c48484f70b02 0x8c61188409081e 0x120c40f841d04f1)) (q (w 0x144c10e87250d9a 0x1f4c290860306e2 0x10ac2d585a714be 0x10761a387dd07c2) (w 0xf84215841f0d45 0x297c09c441f87f2 0x2cdc229834708de 0x31405385a7083e))) (q (q (w 0x2b9a20fc9db0192 0x2cdc229842d868e 0xc2c3194435814e 0x135423c8c51077a) (w 0x3bc351843d07ee 0x169c09c84350766 0x20c1f0842b018a 0x276c20f80a70192)) (q (w 0x130c696430b8b46 0x107e0638ba2877b 0x80605382011271 0xa340aa8aab0fd2) (w 0x10a405b82770fbe 0x80441544359502 0xf34555828d02aa 0x10d440d8821104a)))) (q (q (q (w 0x106425b890f0852 0xc2c1f0842b0a42 0xe7c20f83b30b4e 0xb143ec42018b46) (w 0xe742a284f70ede 0x10b422a834b078e 0xb1424c8950858b 0x236c4a842c58fba)) (q (w 0x16ac1f687d3058a 0x1f7405b83e10856 0x33400c8027077a 0x13242d185a7014e) (w 0xc2c10089930772 0xd241d68452858b 0x29c10082c5075b 0xdc452f848c8403))) (q (q (w 0x11ac23785a30b4e 0x2dc1f0842b068e 0xdc2162c7dd0852 0x120c39283e10856) (w 0x1f7421480b711b6 0x151411883788773 0x1ed41e3839d03da 0x1c9424184990fc6)) (q (w 0x16ac1f687d306e2 0x168c1a5837b0772 0x46408d82c508aa 0xef41d680270032) (w 0xf8421587dd019a 0xc2c0538429016e 0x31c4b840198402 0xb16171883a8463))))) (q (q (q (q (w 0x20843f684dd0a71 0x1f7a171c8250f76 0xd943ef439d87b2 0xdc4399839d06cb) (w 0x8c408c83e10856 0x64100839f0852 0xfdc1fc868c8033 0x13545d180270403)) (q (w 0x641f0842b099e 0xc1858a848463 0x123c10042318462 0x10ac26784d50462) (w 0x29c480801907c2 0x8040778ba28403 0x236c1e383b48463 0xdc439284830932))) (q (q (w 0xfe421483e10856 0x17441a38a5e873b 0x126446d839d08aa 0x1f741b887250906) (w 0xfdc2d38231018e 0x2dc1f0842b0b46 0x44c00c80a70852 0x282c10080e1098a)) (q (w 0x44e053820101de 0xc2c013848f1509 0x80652d83da804f 0x1fa426d87ad10d5) (w 0x34ec08b811918fe 0x1f4c1f0842b0d1a 0xe760f68d608463 0x188444e85090e95)))) (q (q (q (w 0x17b416c830d0cda 0x195432d8b4d0846 0xe742cf83790afe 0x1dbc25b889707f2) (w 0x10ac28986b909ee 0x29e4456430d87c2 0xe762cf85f50afe 0x7ac44381170311)) (q (w 0x1dbc3e9830d073a 0x1a3426a866309ee 0x1f8c1f0842b07f2 0x1a3426a83c70faa) (w 0x8c459b83e10856 0x20c2d183f707f2 0x6401385ab0b4e 0x1072041c30b0226))) (q (q (w 0x31c2d1845308de 0x10a405b80831746 0x44c59b830b014e 0x29842d582308107) (w 0x11b41a481110b46 0x29c089808308ae 0xfe449683f68223 0x31c00c80270222)) (q (w 0x29c089808308b2 0x144c1f78c0e8033 0x11a46ff402782da 0x14640ff81f70f5e) (w 0xa7c01284ae8107 0xebc6c24025824e 0x12241bb41118766 0x2c5c00c8f528227))))))) (q (q (q (q (q (q (w 0x8c62758b7283ff 0x163c1e38be317d5 0xc3624c85648617 0xe92012c0250419) (w 0x38c185420d89fe 0xdde2f888408617 0x4521cec3fb07b5 0xebe06383ad80f2)) (q (w 0x11c45d443b981e2 0x16dc20943bd8926 0x78c2ff43ed918a 0x35321f7c1a103d6) (w 0x36c0038005022e 0x137418440db817e 0x1dda20ec5df0cc6 0x107e46c84f70dc6))) (q (q (w 0xe2642a83890799 0x10b619481550799 0x10d6038806f0cf1 0x5e415b82cf106d) (w 0x94c64984350392 0x9cc365821d012a 0x105c43e830704ee 0x243c1c4842d104a)) (q (w 0xb64295892b096e 0x34da194c329083e 0x25d21c4c0310b4a 0x10b62158175127a) (w 0x1fa427485810401 0x126446d87e30fa2 0xb344d68429085a 0x1ac08c843101e2)))) (q (q (q (w 0xe2421583e11456 0xc401587dd0236 0xe6c0188d370b52 0xb3601587d28403) (w 0xe6c100802b1919 0xf444ac89c68057 0x260c0e043898736 0x276c1c4442d8a66)) (q (w 0x21e428e842c8863 0xf8406b88671bca 0x1d4429940d78856 0x21a442e851d06a6) (w 0x64468a890d01ae 0xe6c2158431031e 0x4ac05b802b08fe 0xe2414083d1027a))) (q (q (w 0xe24062839b12aa 0x33e43a486b281af 0x1f6421585470f6a 0x1f8c3ee87e10402) (w 0x7742d287e71bf6 0x8d4218818f0102 0x35c2578723050a 0xf44015847f0736)) (q (w 0x35e228839a8057 0x20eec9550735 0x8bc1f585d50076 0x11c1d1851d00ce) (w 0x10ac1a982010b0e 0x1c2c50989a90866 0xe8c50087310e5e 0x77400580cf0856))))) (q (q (q (q (w 0x1c7c39684868003 0x33c21980010382 0xe6c07887df0856 0x44b083908003) (w 0x23643e9839b01ae 0x16a43f040018402 0x2bc3ee800107a2 0xee37080018056)) (q (w 0x241cd80bf17f9 0xf441cd818f0076 0x9f44ac896c808f 0xe6c023802b05ae) (w 0x11e1e8803b0002 0x9fc13d803b0725 0x41cd802b008e 0x804120400187a2))) (q (q (w 0x3bec1da40018002 0x127c0d8402b8002 0x11e00083708077 0xe82033c0010a25) (w 0xac40fb40af8936 0x153a06bc001108e 0x1a3c2e2833102ba 0x154a0aec0010dda)) (q (w 0x1d4c15941b18eae 0x40e341c18dfa 0x71600081c4838f 0xcd20e4c0010391) (w 0x419941dd8002 0x906000832e8403 0xcc213bc00104ed 0x4139427b8002)))) (q (q (q (w 0x9e6000827884e7 0x177a13fc0010975 0x425e42858002 0xcbe0008aaa8563) (w 0x1cda198c001155d 0x427e43338002 0xdc600084f6866b 0x1e9a1c4c0010a1d)) (q (w 0x425b43918002 0xe6e00085148727 0x18b21d0c0010a55 0x464843d18002) (w 0x10ae000866287d7 0x1a82216c0010d21 0x434644318002 0x112e00086c48887))) (q (q (w 0x1eba228c0010f59 0x441344538002 0x115e000889488ab 0x22920b6c00102d9) (w 0x433344598002 0x11b600088d088d7 0x2462237c0011211 0x43be44718002)) (q (w 0x1046000841088e7 0xc7a23ac00111c1 0x4481431f8002 0x406000810088ef) (w 0x1e120f8c00103e1 0x428c44798002 0x121e000851088ff 0x1d0a244c0010f01)))))) (q (q (q (q (q (w 0x44a8448d8002 0xed600083b4891f 0xa5a1cac0010729 0x418b42978002) (w 0x12de00085f0862f 0x1552101c0010405 0x40fb44bb8002 0x12f6000897683ef)) (q (w 0x5ea25fc00111b9 0x41e6417b8002 0xc8e0008322879b 0x10a03ec00100f9) (w 0x41bc40438002 0x74600081d086f3 0x16a1d5c0010755 0x4476405b8002))) (q (q (w 0x137e00089848987 0x10ea01ec0010079 0x41eb443b8002 0x12ce00084b287af) (w 0xa9a275c001123d 0x418842a78002 0x9e00080268623 0xd721b9c00106e5)) (q (w 0x413a435d8002 0xd5e000835684eb 0xf7a1dbc001076d 0x419e43df8002) (w 0x51e0008146867b 0x7621ddc0010775 0x44eb41d98002 0xab600082ac89db)))) (q (q (q (w 0x4a164c0010591 0x40a640138002 0x106e000841a829b 0xdda041c0010105) (w 0x420e43778002 0x60008328883b 0x1a020d7c269035d 0xc418942698062)) (q (w 0x14e21f80528627 0x792194c0310e21 0x8b42fd41e585f2 0x19ec00c84d2845b) (w 0x1eea21fc3b301de 0x206c40c882b0792 0x14e43dd43c9904a 0x112426644f3904a))) (q (q (w 0x13e610880a489ef 0x13ee290857b16b1 0x13f60f4806d0389 0x14166e488b30741) (w 0xa1a284c2d903ed 0x143e4b0871b072e 0xd4205cc0b907cd 0xce21f3c0ed01ba)) (q (w 0x1f3a19cc0bf06d2 0x22dc3f443699026 0xe9e1d38c588a23 0xb7445989a9084d) (w 0xe841c981010a3a 0x144e36588b708a6 0x145649386d51331 0x76228cc0b704f1))))) (q (q (q (q (w 0x744229452b807a 0x251c02341d185de 0xe1c6a9452f86a6 0x7742e082570a9f) (w 0x154637187390402 0x1042294c5290bad 0x68c2a8441189aa 0x71a0d1c5bd0b3e)) (q (w 0x4cc13b45538256 0x157e09986f68aab 0x159624a8973092d 0xd2a2b4c351113d) (w 0x34442456b952e 0x12641a68494801b 0x20fc263847307d2 0x1e622b7c0470e1a))) (q (q (w 0xd34203431d863a 0x6413b8491051a 0x442184407816e 0x104243400f801e) (w 0x62c3e9403f807e 0x3d607a85828083 0x249a0c5c28d03ed 0x81a248c3c70f46)) (q (w 0x4cc7328279043a 0x10462088284840f 0x1f822bac2dd0b89 0xd743f1447988f2) (w 0x31bc1be81ac8af7 0x11c142842b0e4a 0xffc5168608835b 0x24d4385863109c2)))) (q (q (q (w 0xe4c1d082850856 0x6ce1ef81b286fb 0x39da1efc35d10d5 0x11cc43944e187a2) (w 0xe8c589458390a6 0x127c3bd821710b2 0x161e205842a842f 0x1232041c2e10105)) (q (w 0x21bc43e88770806 0x91c412459990b2 0x91e40e88190fda 0x166e6ba86af10b1) (w 0x572009c6a90025 0x60c03385b383c2 0x71a2dbc2e1116e 0x4a2e2c1c91016))) (q (q (w 0x16cc45b45cd82ae 0x15442de45d180ce 0x13941ed45518806 0x1dbc2a843fb87f6) (w 0xb6c0f9801289cb 0x15d4272401385ba 0x33c26f45518dc6 0x16f614681008aeb)) (q (w 0x166e357859b10f9 0x1582009c01304e9 0xfec56386fb0942 0x176616c874a8ba7) (w 0x16ca2efc51b0a05 0x21fc77188b705c2 0x322d9c067106e 0xe722f4c3070526)))))))) (q (q (q (q (q (q (q (w 0x48434386f91d1e 0x9ac09c42e985d2 0xa4c4558012873b 0x21cc41182290d96) (w 0xe4c48783710dc6 0x17c621f80088027 0x16260bf85890af1 0xadc2bc8b87090d)) (q (w 0x1a1c3b5878b1c3a 0xe4c4d482db05ba 0x5fc0d085788beb 0x57c0ab850482ff) (w 0x14740fb81010bea 0x3254250876882af 0x110c14283bf0706 0x1a1c3c584648343))) (q (q (w 0x14161d1852e88cb 0x20ba0eec1f303b9 0xc3c094453b8a76 0x17fe24c842a8af3) (w 0x8da0eec29103b9 0x151461e4237853e 0xb84216847f1026 0x4f42458288885b)) (q (w 0xf1c151880d054a 0x52e254814a827b 0x200a301c6250921 0x18261a283470952) (w 0x129e22084a715b5 0x72a254c4a911a9 0x148440641cb854a 0x163c31284248c27)))) (q (q (q (w 0x5fc21344258892 0x21e2213c51d02ae 0x68c22946178d0a 0x144a0d1c3710ede) (w 0x306c32a4427884e 0x176c2f6842914c2 0x116c184461d8bae 0x17b41ca462182ea)) (q (w 0x18ae1a689068c4b 0x2094031879b1055 0x1024305462d95fe 0x1aec4a08a5e8c6b) (w 0x18461a386110926 0x18422c3c4a30b0d 0xf44f94407880e 0x105c7018878807b))) (q (q (w 0x20da20bc13311be 0x20cc3de883d1c06 0xb2425c82c28c23 0xb0e033868f0446) (w 0x48467280d50459 0x15f42c283a90586 0xe6c3ad8aff03b2 0x4b64118135025a)) (q (w 0x1f6c09ac8db08e5 0xb2624f8472845b 0x127c310847310fd 0xe2e2cd838b1cae) (w 0x136426b8587002d 0x215442c851d0a8e 0xe4c3a6885310a2 0xf601e8d86802f))))) (q (q (q (q (w 0x3ac1d284d51115 0x3ae05284490a42 0x28aa013c1df004d 0x12e60a383a9822e) (w 0xc2443f813f0ff5 0x34ec2218d750a76 0x1a3c02389050e66 0x4fe1b8879f00ce)) (q (w 0x1f8a184c33306f9 0x7fc3f0404b8096 0x13a412c41ff8932 0x3b3c2d8893684b3) (w 0x14742d587d31b0e 0xe4c3a680670d72 0x1f843f1839b0eb6 0x9621bec7d70b4e))) (q (q (w 0x103c24442598b02 0x20dc41e87bd0fde 0x161e40480088b0b 0x16ae20782590f9d) (w 0x1f4c1d880fb0f49 0x14743f085a901f7 0x8a41c787df0c3a 0x1f5c3e887db0fc6)) (q (w 0x13541c989a90232 0xdf408d8a2b0886 0x122624487e88b53 0x28ac08c85a90769) (w 0x12221bec37d0236 0xed63f187d11a0a 0xb9c2378be90b71 0xb9e1b8879f09d2)))) (q (q (q (w 0x239c3ef84291765 0x13a624c88db014a 0x130445884590f99 0x1ccc48284e90856) (w 0xc43eb87d1008e 0x18fc08c811b0a42 0x4641da87e306fa 0x3ac3ef43b58236)) (q (w 0x236c3f187d1071e 0x10ac48287db0fae 0x4642d38a2b008e 0xed41be80310236) (w 0x1e7c2d5848881d7 0x16143e887e306e2 0x20321c7c11b0232 0x249a1dac6fd1c5e))) (q (q (w 0x46c51585350bfe 0x8141da85210b4e 0xe3c1be80eb0062 0x816782888881d7) (w 0x121a015c02b0fb5 0x26a42ed84291aa2 0x168c075437d8726 0x8a42d280fa871f)) (q (w 0x1f5c02389051112 0x46c08c80eb0fa2 0x25d43ed40fb871e 0x33c2ec8dcc88b3) (w 0x10a42b984cd0cb6 0xa5c05287dd08b2 0x1f4407d84e90856 0x241444484d50fae)))))) (q (q (q (q (q (w 0xc402387250e66 0x46408d838f0a42 0x46401580eb008a 0x3ac2d0838f0236) (w 0xd6c2948596808b 0x1f4a075c2290bde 0x2143e940fb828a 0x22e0dc808a810b)) (q (w 0x1f4a0a2c1b90325 0x2043e9418f831e 0x1fe03f87d28103 0x16b20c9c1d50fa5) (w 0x6e40a741d58372 0xe3e0dc8abe829f 0x1b3a244c1b91561 0x6e453344e98372))) (q (q (w 0x14d634187d28a53 0x1b5a2b9c1b9133d 0x281c3e945858372 0x16a669c87d28b4b) (w 0x1f4a2d5c95d0fa5 0x6e461c42998532 0xc5618a87d28b5b 0x1f4a2dcc1b915c1)) (q (w 0x6e43c945d99bba 0x18860dc88a68bff 0x1f4a31ec1b91169 0x6e459e4337866e) (w 0x34e0dc80d28ca3 0x1f4a2c6c1b90b19 0x23e43e9445d88ba 0x197e4ac87d28cbb)))) (q (q (q (w 0x27222b8c5710fa5 0x6e433e46638372 0x19b60dc8f708ccf 0x248204cc1b90131) (w 0x6e436d46738372 0x19f60dc86e48cf7 0x84a340c1b90d15 0x1c5c3e942138372)) (q (w 0x3ce0dc80f28d07 0xc8a25dc1b90975 0x6e40d443238372 0x7960dc81e48353) (w 0x1f4a344cd0f0fa5 0x74c3e943218642 0x4160dc810483a7 0x12d20fdc1b903f5))) (q (q (w 0x23dc3e944b58372 0x75e0eb87d28d17 0x1f4a03dc07b0fa5 0x56c3e941b7836e) (w 0x1ae03587d282b7 0x1f4a06dc1b901b5 0x6e40a5439d873a 0x6e60e587d28297)) (q (w 0x1f4a09ec13d0fa5 0x1143ea41cb84d6 0x9ae3ec80458062 0x7cc0f782db08c9) (w 0xdc436581f70f1e 0x45c06b44658526 0xa4c02288ab0646 0x135416c87b08d1b))))) (q (q (q (q (w 0x2fac35d834a8d23 0x1fac674469586c2 0x22b41e682d9051a 0x9543f146a18b1e) (w 0x132a351c0450fb2 0x2a0413c44cb8852 0x131c0a3884284f3 0xb9c06c46a5909a)) (q (w 0x136c186833281b3 0xb9e1b8879f0dc6 0x129c1a540d981b2 0xda2186cbeb11aa) (w 0x127c0d643698b16 0xf7e1ef886e835b 0x212c42382c9107d 0xb7416d85cc8593))) (q (q (w 0x1b340fb810106b6 0x22ea253c22900ce 0x7ac0d145cd920a 0x20b441b882f0a76) (w 0x18ae095862a8d4f 0x8c2353c0450d4d 0x1ca470b4231868e 0x3842fc889e868f)) (q (w 0x135430e46a9819e 0x26a42638a570886 0x1aa4266461d8726 0xe4c4d485db0852) (w 0x4c43b46a98452 0x1aa426a82028d5b 0x187413786ad0a3a 0x1143eb82290832)))) (q (q (q (w 0x11f412d8d9e8d67 0x10843c487dd1c3a 0xefc1c184990df2 0x17b426a8443050a) (w 0x175c354842908c2 0x1d6c03386cd0bb6 0xe4c4d482290736 0x1acc4b3861b0c7e)) (q (w 0x106411480450c3a 0xb6c4e6425b8fae 0x7dc09b809703de 0x1b341ad8d9f0202) (w 0xdc437181dd00ce 0x12941a784b2812f 0x25c30f886f026f 0x5c2e08403074e))) (q (q (w 0x176c23083710e72 0x8a41c989a90bae 0x14741cd875b0782 0x166200bc26f0d5a) (w 0x248a00bc01706ba 0x4bc2f98ac702fe 0x5c43e851310aa 0xdc439c82030782)) (q (w 0x11841cd875b0e9a 0x1ab428e85d70bb6 0x8a41c989a904de 0x1fcc1d4842a802f) (w 0x214421082510932 0x4be1c989a910ae 0x1f7470e849d18a5 0xf0404b8421051e))))))) (q (q (q (q (q (q (w 0x17046ba83a70932 0x10a423085ed025e 0x1ce428e85db0bae 0x8a41cd875b06e2) (w 0x4be30d83931352 0x23d425984d706fd 0xa3c2018d75188e 0x160c429855110d2)) (q (w 0xdc439c812f094e 0x109c439412f8c36 0x26a41cd875b0e9a 0x5c30d812f0726) (w 0x18fc20c825b0fb2 0x15a200bc7d7008a 0x4be02280cf01c2 0x176c1cf84d509a1))) (q (q (w 0x20fc52b872b1aea 0xdc439c884d108e 0xe6c3ad83931352 0x1ab4075800c84a3) (w 0x11433085e90fd2 0x1b341b8878f04de 0x8a41c989a900ce 0x12642268096801b)) (q (w 0xdc439c85c1074e 0x17b42ed839b0eb6 0xe4c4d4851d0bae 0x17dc1a340978452) (w 0x216c2c4858100fa 0x1dbc28e85d7012e 0x26a4114839b0eb6 0xdc437181dd0726)))) (q (q (q (w 0x2dc40f7854e812f 0x214c43c8551051e 0x1dbc04b84a70b06 0x18a204bc61b06e2) (w 0x7e433c85610706 0x1a1c230809b1246 0x227c14782910cfe 0xfec2ed85d7074e)) (q (w 0x1474170881302fe 0x21cc43f851310aa 0x1ce4371800d012e 0x1d6c023870d06e2) (w 0x9441c989a90736 0x114114812f0832 0x3a22006c7d7002e 0x1fa4358807d06da))) (q (q (w 0x106435283710ede 0x1f5c00b8045001a 0x21ac25c813e812f 0x106404b887f10aa) (w 0x21ca006c017001a 0x9d43f340178a3a 0x210a04bc3710dc6 0x2134423883f0a02)) (q (w 0x8ac1cc40eb908a 0x3c097c9cf11e6 0xa3c2e281c30336 0x4cc2a3854b0ffa) (w 0xc9c41688370836 0x9bc02288350aee 0x19c35c83710dc6 0x341c989a90e9a))))) (q (q (q (q (w 0x24dc2d88d86827f 0x21144238a570676 0xcb41ad417f84de 0x8a43d28133126e) (w 0x35476089b683df 0xbd409081310afe 0x7ac1e681dd0386 0x7bc4398013131a)) (q (w 0x1e9416c82db05ba 0x8a40bf81830762 0x1b8c1378045027e 0x1b3435c83710ede) (w 0x1d6c1c9874d00ce 0x4e31f800d0736 0x1ae4022817f1059 0x1d6c1c9874d00ce))) (q (q (w 0x20ba09fc00d0736 0xf8c1fc806907ee 0x25e42e2834d073e 0x20f409989f30e56) (w 0x1dbc41a8577106e 0x1d3403386b906e2 0x341cd875b0726 0x185a0bfc013027e)) (q (w 0x7e6114818303de 0x3409f801302fe 0x3603386b90d9a 0xbb417a40138ada) (w 0x7ac23a413f8b02 0x9bc0bfc3710dc6 0x1b2c08b8a3484a3 0xb7c12887fb10fa)))) (q (q (q (w 0x195a128c26f083e 0x15fc33c809b0c4a 0x19fc17a81310072 0x77446681c311ae) (w 0xdc43b786e303d6 0xec40c180670d72 0x1e9416e82db05b2 0x94430d87e30452)) (q (w 0x34022826b0a4a 0x25ea006c7d70026 0x26e42387bf081e 0x25341b8876f022e) (w 0x213411480670d1e 0x4c3eb8045001a 0x1a140b7851084a3 0x94402282290306))) (q (q (w 0x3600987d7001a 0x1bf41da82610c99 0x5be006826f0027 0x15fc482836b0bc9) (w 0x8a63fe86470dd6 0x191426a857f167d 0x8a611482d90f62 0x1e7c755860b08ad)) (q (w 0xdc420584090522 0x7ac22883cd115a 0x1192128c5811156 0x1b2c0fa87c70a8e) (w 0xa4608b87d084b7 0x1b8c14987b304b6 0x135c09b425b86e2 0x2164101840311ea)))))) (q (q (q (q (q (w 0x96c43b831710de 0x1ce43ee80a50832 0x9bc290826b06e2 0x4de00687d70c7e) (w 0x2e41cf84cb076d 0x100c1a98b1309aa 0xc5c42c82170406 0x11ec20c835d10ee)) (q (w 0x11c386826b026e 0x2b1c0f889228173 0x215426c84d70f92 0x1064101811710d6) (w 0x1ce4290800d014a 0x674137830701ae 0x21f413a82db0d96 0x211c3eb83710dc6))) (q (q (w 0xe2206bc0450172 0x1abc01d8eb911ca 0xb6c06b87dd0ef6 0xc1c3658275033a) (w 0x2e4439884710fa 0x1ce437187d704de 0xee02283710f1e 0x1f6445581eb0845)) (q (w 0x11401d80670d72 0x211c346887c8173 0xee022803b0172 0xea05cc1170f69) (w 0x35434e40d78ada 0x147c2fd8487007e 0x4843a3813104e2 0x1a1c2a881c305ea)))) (q (q (q (w 0x77476d828f05ba 0x7ac45583cd115a 0x1b8c3b786b904d6 0x3406b837100ce) (w 0x1f8c01d85250fae 0xec6e2816e8077 0x3560da8578807f 0x35e01d87cb02dd)) (q (w 0xe8c24c84911085 0x486423883f0722 0xfbc120827102d9 0x38b410f80d70242) (w 0x179432284d505b2 0x1d6c6c3857f0786 0xe6c24386e30d1e 0xfc0c1837100ce))) (q (q (w 0xec0b7851b0a42 0x1f5c00680450c7e 0x7d405c83508077 0x1f642f4810103ee) (w 0x11401d826f0fc6 0xee01d87e8807f 0x343f1861b0105 0x9ac3eb803b007e)) (q (w 0x1ea201dc755001b 0xfe41a82f30266 0xfc1ad811711bd 0x7dc2c5863f04de) (w 0x78403386cd0526 0x9ac01d86cb03c6 0xfe00685a101f2 0x3a3c4e781a103b1))))) (q (q (q (q (w 0x884343854d002a 0x1fbc19382ad012a 0xd6c13b88e30aee 0x16bc137898d0266) (w 0x1b3414981f7001a 0x1d6c1c9874d00ce 0x1b2c0f181e10736 0x20e17487ee802b)) (q (w 0x18fc01f85a10029 0x56135803b001a 0x3201fc1170f79 0x1b7c3e240b98b46) (w 0x45c05280e30f82 0x104206bc03b04de 0x35c3ee8121893e 0xe6c3ad85210172))) (q (q (w 0x162c00a803f05b2 0x9ac14981f70076 0x13b200ac00d0b42 0x2541298c93086a) (w 0xdcc13b88e30106 0x7dc4c680b90266 0x1b3435c8059120a 0x1b2c0f181e100ce)) (q (w 0x104425184a10076 0x9ac1498045002a 0x563f3800d0b42 0x1e946c3821d0bbd) (w 0x196432a82d90afe 0x20e5d6855680b3 0x2560be81e11091 0xf205cc4250615)))) (q (q (q (w 0x211452b81830266 0xe4c1cd875b0e9a 0x1b3435c81ee807b 0x11401e87e100ce) (w 0xf601d87d70c7e 0x97c32285bf0825 0xf437e83b504c2 0x54006826f0a42)) (q (w 0x25a00ac00d0b42 0x1143eb87d90a92 0x7e43ec403d802a 0x1b3435c80450fae) (w 0x25e01d801500ce 0x9dc17581e30465 0x1b8c13d810104e6 0x35e03386cd06e2))) (q (q (w 0x10d4534817b04e5 0x12fc42d818100e2 0x9bc05287dd0b46 0x3436680970a42) (w 0x24dc0f180950266 0x9ac03386b90fae 0x547a488790ce2 0x45c40040718076)) (q (w 0x1f3c03888711146 0x3d2443c893703d2 0x1f5c00a80670d72 0x36200ac26b0076) (w 0x324c27686970072 0x1d2c3d2822704e2 0x22dc17080670d72 0x1b8c409828f051a))))))))) (q (q (q (q (q (q (q (q (w 0xb9c428403986e2 0xf401c801480e3 0x56135803b0fae 0x3201ccb2d0361) (w 0x1f54006c0150b42 0xccc3948634802b 0x20cc2c084db028e 0x1dbc41b8835107a)) (q (w 0x1f1201dc3710f3e 0xd24118403d8d62 0x1eec20783c8812f 0x2960068825008a) (w 0x12a45f584450695 0xeb408b8b4081b3 0x2a42744131818a 0x4de06486bf0a52))) (q (q (w 0x10aa0b7c1390029 0x12642648a4707f2 0x32c4c5801f0492 0x70a00fc0c50166) (w 0x32520bdc3cd07ca 0x7640a681990ed2 0x8740bd8873002e 0xafc2fd82e105ba)) (q (w 0x13ac1e287d70306 0x241400f87dd0d5e 0x19c34786b9008e 0x33c20c83930e9a) (w 0x9ac00a80c50166 0x8740bd401f82de 0x20ec43e8edb0bf6 0x2cc067826b003e)))) (q (q (q (w 0x19c35c816f018a 0xaca00fc0150832 0xa1c2d98141100a 0x17ec10e817b0516) (w 0x19c35c87d70306 0x314290800d008a 0x5bc06280b3019e 0x5420c801f04d6)) (q (w 0x16c07e82b8803f 0x22a43d984dd01a2 0x11c482869b05be 0x7a02dc3710dc6) (w 0x7a40e2401f8b46 0x7a068cedb0f9a 0x2474350401f8b4e 0xf342c7880d051a))) (q (q (w 0x186c20c88370076 0x1aea01dc521003e 0x44403b40fd8c96 0x3f400c85150226) (w 0x352088c01b101a 0x4fa06ac58f18c6 0x34b41e3411384ae 0x113c136413f994e)) (q (w 0x6c21f80090486 0x53407e8914829b 0x53617085d081fb 0x175c260809d00e5) (w 0x12640c280110baa 0x70c2e285330bda 0x4ac0b48d71180e 0xf8417f8e010c42))))) (q (q (q (q (w 0x19c35c8047120a 0x7c1c989a90e9a 0x1ac401f40118832 0x15dc008883d06a2) (w 0xa341b884530ede 0x20dc41a841b03d6 0x340228819105a 0x25ac41040118832)) (q (w 0x121c3f6812d073e 0x18c0f588a902da 0x206c4128aff0c5a 0xfe20c800d008a) (w 0x1a400480bf0e81 0x38040958d710b8a 0x10fc3f183cd051a 0x1ae401f82ff0036))) (q (q (w 0x1ce00f841900ce 0x1a402181370fb9 0x70c2e285ed056e 0xa34700812b1ae2) (w 0xbfc00d83cd115a 0x106403386b9007e 0x27d204ec073003e 0xb0c14685f507de)) (q (w 0x121c0ab81590786 0x21ac771801703b2 0x9ac039809d10e6 0xe4c1cd874d0eb6) (w 0xfc20c861b00ce 0x5e31f801f0022 0x5c00886a30831 0x5e08b87f08023)))) (q (q (q (w 0x209440380131055 0x34022881b1032 0x1484008801f0832 0x38cc08881028027) (w 0x3f406980c90012 0x7c00d8419008a 0x96400b809a807f 0x1144168847109a)) (q (w 0x17c401d40178832 0x1dbc3cf80170036 0x148401f801f06e2 0x16cc12a80130022) (w 0x1dbc3cf8017001a 0x4c01f841906e2 0xa342fe80110a42 0x1e7c00b85b3079a))) (q (q (w 0x106400683710ede 0x442908013007e 0x1a43b887088023 0x4e1e68675051a) (w 0x11da008c5a70021 0x4c03340178312 0x42009c1eb017e 0x7a433a40118b46)) (q (w 0x71c31583e8803f 0xfe2ad814a8077 0x1f6a039c56d0739 0x1cc09a809d8022) (w 0x91a039c7e3002a 0x3441580a5022e 0xe7c31340a58022 0x1f408b8f0881a7)))))) (q (q (q (q (q (w 0x100c29d8a2b10b6 0x18c43e0407d8022 0x311c15386fb022e 0xdec11182df03ea) (w 0xe540fb8101055a 0x17b4146834d06ea 0x118c319863b092a 0x10ac221870d0932)) (q (w 0x441338429008e 0x24cc0eb40fd8192 0x3f2081c0c90ee6 0x2ac35f807f1456) (w 0xcac09581030c2a 0x6e413582671332 0x3240e5801100e6 0x1f7a055c56d002a))) (q (q (w 0x1f842468b1301a6 0x11c386856d0d76 0x34e24c84030fba 0x130c6fe81f30875) (w 0x127426a80d30fd2 0x1ce404e84731aea 0x9ac05587dd06e2 0x160a039c7e300e6)) (q (w 0x125424c831705ca 0x4ac1c9874d0cda 0x3241e6828d0512 0x24cc2a085648157) (w 0x93409280ab0c1e 0xa2403486bf0ee2 0x19c14685630cea 0x540648011079a)))) (q (q (q (w 0x2ae039826b03d6 0x124c19588bd0c79 0x20fc2398499092a 0x1cc02280150192) (w 0x3841a840d38022 0x11433682ff0aca 0x1b6207ec1250192 0x205435384e501ba)) (q (w 0x9340cd80fd0a4a 0x1afc09580a90386 0xa340348289050e 0x7ac1e688ad0cea) (w 0xdc403386b901a6 0x3240088073008a 0x2ae055861b002a 0x34e49d8715197d))) (q (q (w 0x3760088183105d 0x3a6406e86d909bd 0x3f60088045105e 0x35d4214894b105d) (w 0x126448989050926 0x1ff415886e30dd6 0x440228d3b06a2 0xb744a1410383d6)) (q (w 0xde40b082570b92 0xf344568473011a 0x446006809d0806 0x1cc13581eb0156) (w 0x7ac04681a2825b 0x1b4414d41358806 0xde40d1877f0a96 0x95c2a1840308e6))))) (q (q (q (q (w 0x7ac1b883cd115a 0x4b430d809d026f 0x3405587dd04d6 0x248a039c7e300e6) (w 0x16a2055c4e709c6 0x8e452882b3032a 0xc04289310532 0x15b402283390272)) (q (w 0xbfc290813c825b 0x86c27d8930827b 0x52e2248f3704ce 0x242148a2308b9) (w 0x3a1a0acc0c904ce 0x244c0ac8689019e 0x20cc26d8d750e72 0xce4008882f107a))) (q (q (w 0x5646ba885082d3 0x34ec2938733120a 0x11740ad83e7019e 0x32400880450012) (w 0xaf4478827a82b3 0x33c10e82e1051a 0x1a2449887e90532 0x4f40b481590006)) (q (w 0x4419c814b01c6 0x5409680c904d6 0x8b4096c56d00e6 0x13142b8413d8022) (w 0xc5415282a309e2 0x39bc151414b8b1e 0x52c13e815987da 0x148428180ad027e)))) (q (q (q (w 0x2b62c782ff0c26 0x12643f4842d0fad 0xdc403e86e30856 0x5409e80ad04d6) (w 0x15b40228073025a 0x2b60cb87da80fb 0x4b603e801103a9 0x24ca09bc00d026d)) (q (w 0x4f6224870716b2 0x3f436c85750e0d 0x3740468a2b022e 0x44022882f10b2) (w 0x9ac00a80c903d6 0x9ac09a807300fa 0x236096852500fa 0x29209ec0c90279))) (q (q (w 0x44006881d0452 0x1cc03e826b011a 0x201c06a885a814b 0x7ac008882f01fa) (w 0x18440cf803c81ab 0x1c3c3a28779053a 0x45c104806d0cea 0x35420182290206)) (q (w 0x294064813d01c6 0x114046826b03d6 0x1cc096801100fa 0x9ac0f58111007b) (w 0x186c09b407380fa 0x1f741358073013a 0xf63f1807d007a 0x1f6a039c0ef0d55))))))) (q (q (q (q (q (q (w 0x2364b2807d9252 0x21400440a5816e 0x3be0b281c081ab 0x159430a80290cd1) (w 0x3f600880c90ce6 0xfac1708e370db9 0x1d5401e4103916e 0x4b623b87de8223)) (q (w 0xdc42c8405117d 0x123c05b8115010a 0x1ce407080f902ea 0x1ce445d40f986e2) (w 0x4f61b881378022 0x1ecc454829507dd 0xe7c410896b0fda 0x361c2be80bd0786))) (q (q (w 0x40c4158aff00c6 0x1ce43cf8a13158e 0x20a432083a10dc6 0x206c40c881d1046) (w 0x18e008800d008a 0x1d2a081c5850229 0x33c13587d70bf2 0xdc0628117075a)) (q (w 0x93c3f9414b8fce 0x2d2c15d415b8f82 0x13f43db82df0f66 0xdc4371818302b6) (w 0x44033868f0d72 0x212c77b80d082b7 0x40a068c011008a 0x9ac3eb815b01c2)))) (q (q (q (w 0x34401b8005018a 0x18c03386b90296 0x4c408341038222 0x39720adc0630297) (w 0x127c27587db09c2 0x19c35c815b01a2 0x18c08180fd0fba 0xf42d080110222)) (q (w 0x40e2d0803c80c7 0x56e1b886e306d1 0x20cc41a806d0a09 0x596008882f0f7a) (w 0x1f6c3da8e970fc1 0x6ca0b7c06902d3 0x13a20bac0470e4a 0x36c01e80c90b42))) (q (q (w 0x1b40b441818022 0x1c2c08b809d0f6a 0x6043ee80110742 0x44400a803d0b42) (w 0x1ed4036801e8303 0x19c135809d003f 0x540c080c5022e 0x16c428409d8222)) (q (w 0x16e008882f0fe6 0x18dc2dc82630c41 0x10f20c0c03d122e 0x1d020cac4d30912) (w 0x15dc2ed4197835e 0xa34143821d0d8e 0x65c5f1835103ee 0x125421484c517d6))))) (q (q (q (q (w 0x1afc0148a43019e 0x19cc2c284e90cd2 0x27401e80450192 0x18c1c989a9002a) (w 0xfba0cbc0110222 0x1e9422a83c30446 0x374454851d1b0e 0x20bc42987f30db2)) (q (w 0x441d08a13008a 0x4040dd845481bb 0x38040ca828d073e 0x15141248bf71266) (w 0xd4c156852d0256 0xe8445988350aee 0x55c3fc41958fba 0x284c1b886e30f66))) (q (q (w 0x1bc37841578742 0xfc4297843708be 0x784111868680df 0x3a3c22987a503c6) (w 0xd54037898d0ff2 0xf141ff83cf073e 0x1c2c142842b09aa 0x1f741d080470e4a)) (q (w 0x55c14681810932 0x16bc31f80dd032a 0x1be01e826b0c36 0x3763f9846f10b5) (w 0xa3414480b708f1 0x21e46f28430832b 0x1fe41a982a68333 0x4ac0cc846f0337)))) (q (q (q (w 0x60424c80dd032a 0x1bc1a881f7051a 0x4402281970fba 0x274088801504d6) (w 0x2dc0ba406f80c6 0x440c082890932 0xa340ab87d681bb 0x55e30d803d0b5e)) (q (w 0x2dc16f85dd050d 0x4ac19e81750336 0x1a3c0c080dd0932 0xd4206ec01100ce) (w 0xa340ab81f70c7e 0x3f43ee805b01ba 0x274022826b00de 0x168400a80630222))) (q (q (w 0xa54055405b807a 0x7dc14281e303c2 0x1f1a031c2df1152 0x45c03483f11216) (w 0x120c05b81150fb6 0xe84023870b0e4a 0x10a446d87dd0022 0x13c4256839f09ee)) (q (w 0x1be070805b12d6 0x3e204ec0c90e0d 0xa3401040ab8022 0x1443eb815b0012) (w 0x2dc2678115022e 0x1f74142848f09aa 0x36c02d80e1013a 0x1f74055826b0022)))))) (q (q (q (q (q (w 0x38402d809d11b6 0xe92037c06f002a 0x260422483bd170a 0x16c00880150192) (w 0x1f5c03187d0813b 0x10ac3ed83ff0fce 0xf43aa826b11b6 0x18e008806f013a)) (q (w 0x2ea4145859d00b1 0x17ac01b81290282 0x3dc53b80d10fae 0x1ae401e830f0eaa) (w 0x38c1d08a1300ce 0x324008805b00c6 0x4f2037c117002a 0x1be031806f022e))) (q (q (w 0xb1401b8b411365 0x126424984950852 0x1ccc008814b052e 0x18c03780c9008e) (w 0x5045da406f802a 0x59407b89f700b2 0xc09884d5051a 0x1ce401b86af0242)) (q (w 0x1f741d08a1306e2 0x36c53b881104d6 0x18c008803d0eaa 0x166037805b002a) (w 0x1d5402c814b01a1 0x19c35c8063007a 0x4c409b4059802a 0xdc40318059020e)))) (q (q (q (w 0x3443aa4059802a 0x1640a58297093e 0x19c35c8063007a 0x1bc3ee8011002a) (w 0x18e0f483f480b3 0x162037c8db091d 0x136c46540598206 0x20cc41e87bd0746)) (q (w 0x1f3c6e88062813b 0x3d2415f406390e2 0x2ae0228351081a 0x34613d86910571) (w 0x324224821b1e6d 0xa8c15288c481bb 0x1fa2070c80f09e2 0x1f5c3aa800d0b6e))) (q (q (w 0x168406e80e104d6 0x5401e8a770022 0xe32070c05b00b2 0x9ac1898439051a) (w 0x442d08a7701ba 0x16c00a83710dc6 0x1f5c0708059007a 0x347a4815c81bb)) (q (w 0x7842db826b00b6 0x1f5c06e835108a6 0x34022806701c2 0xf402d875504d6) (w 0x1c6038885a81bb 0x37405c81170139 0x20bc02d803d00b2 0x45c0b2409d8022))))) (q (q (q (q (w 0x27606e809d0fba 0x13f43e282e70f9d 0x2e408b80710306 0x19c35c80dd04d6) (w 0x16c008803d0222 0x4fc40640e180b2 0x9ac08b806281ef 0x60c0a6801101ba)) (q (w 0x27407080f700e2 0x374135800d0a42 0x44406d805b00b2 0xf42d080150022) (w 0x29dc300891480c7 0x11405c858f0ace 0x16402d82650022 0x2aa008c015007a))) (q (q (w 0x1a3c3eb80110b6e 0x34031811100ce 0x3606e826b00b6 0x14dc4d64011856a) (w 0x3464d82d70a6a 0xf611a800c802b 0x32022c23b0019 0x14f4006405985fa)) (q (w 0x18e078800c80b7 0x32038c0ed0019 0xb1c006409d8596 0x37606f800c8157) (w 0x3206fc0e90019 0xb4c00640e1859e 0x3b616a800c81d3 0x32078c2d10019)))) (q (q (q (w 0xb5c00640f98606 0x40e4b0800c81fb 0x32020c0410019 0xbe40064111831e) (w 0x4de122800c8263 0x3209ec23f0019 0xc04006413f831a 0x52e4aa800c8283)) (q (w 0x320a6c5e70019 0x19ac0064157871e 0x5765a6800c82b7 0x320b2c2690019) (w 0x15cc00641819772 0x636685800c8307 0x320c7cd7b0019 0x3274006419594ea))) (q (q (w 0x666608800c832f 0x320cdc69f0019 0x1c8c006419f8e42 0x6be2ec800c8343) (w 0x320d8c5ff0019 0xbec00641b39422 0x6ee19b800c8373 0x32047c08f0019)) (q (w 0x197400641c18b1a 0x75e32f800c8397 0x320eccda10019 0x397c00641dd844a) (w 0x7c6331800c83df 0x320f9c6670019 0x244400641f58f3a 0x80e4f5800c83f3)))))))) (q (q (q (q (q (q (w 0x32104c8fd0019 0x24bc00640e781ce 0x6fe0df800c842f 0x3210dc67b0019) (w 0x1b2400641918322 0x88e441800c843f 0x32112c67d0019 0x8f400642278d02)) (q (w 0x8b664c800c8453 0x32051c0a30019 0x1d7400642318652 0x8d6341800c8467) (w 0x3211cc4af0019 0x1e5c006405580aa 0x8f64b1800c8477 0x3211fc3970019))) (q (q (w 0x2234006424192d2 0x916559800c8487 0x32079c0f30019 0x84400642478c0e) (w 0x926217800c8423 0x32126c9490019 0x17c006424f92be 0xbe017800c80bf)) (q (w 0x320f2c1e50019 0x345400642538f2a 0x14e029800c84ab 0x320e9c1d30019) (w 0x7ec0064105820a 0x95e25a800c83f7 0x3212cc68b0019 0xb34006407b80f6)))) (q (q (q (w 0x6de0db800c84b7 0x32035c06b0019 0x94006425f92da 0x986662800c804b) (w 0x32132c3b90019 0x22040064267929e 0x9ae287800c84d3 0x35a006c0f50019)) (q (w 0x13c41a040118022 0x1fea06bc0f912d6 0x3d6423887f03a2 0x112427c81530011) (w 0x186430086f482a7 0x1994389844902a6 0x9b60a0826882a7 0x9be152897d0471))) (q (q (w 0x9f641183571055 0x36cc41081471055 0x107423987f28513 0x4a414f8238852b) (w 0x64e13780410326 0xa6e020802504b1 0x6be0948141035d 0x16ac05b806300dd)) (q (w 0x1be12d80630fba 0x24d43f3849f08b1 0x1bc4d683930852 0x96c0db80630fba) (w 0xa7626e847680df 0xf7c2c183d110a9 0x1f54164849f06ba 0x1f7403587550b32))))) (q (q (q (q (w 0x1d541c542a384b6 0x1ce43ee82a3054f 0x1bc20c825b06e2 0xa8e12d88da80df) (w 0x12aa156c1d701a9 0x10a418b80e506ba 0x166c26a84cd0546 0x1ac3aa87d50592)) (q (w 0x396031825b0fba 0x123c05b82ad04cd 0x3942f1844f0546 0xe4c1b889350e72) (w 0x96c3ee84190bc2 0x39603780630a42 0x8741ac850901e1 0x55405b83d70902))) (q (q (w 0x1f74042811511b6 0xa8e12d80470e4a 0xb6435782750311 0xa8c03d81d30fce) (w 0x1ac072806f0fba 0x1f541b887390dc6 0x15ea037c25b0832 0x1ce435781890eaa)) (q (w 0x13746c041d386e2 0x21bc42c87ff04eb 0x1bc06780dd03a6 0x1f7402387330faa) (w 0x1ac20c80e504b6 0x1ce415387dc80d7 0x106412d806b06e2 0x1d5409c406b81ca)))) (q (q (q (w 0x452037c06b046a 0x39608380c5010a 0x217442782750fe9 0x214414e87f283a7) (w 0x100c3aa87e2853b 0x1ccc0e98311053a 0x31407d814d008e 0x37403880df0012)) (q (w 0x106412d80e5019e 0x5ba035c06b00de 0x26b410488af0642 0x1f7400a81b704b2) (w 0x96c023870d00c6 0x82406640158832 0x952037c25b04ce 0x26b402d844f04b2))) (q (q (w 0x18c00a806f0102 0x1f41db40158832 0x35c0cb406f8fba 0x10a405b806e80fb) (w 0xc04289ad04ce 0x18c12d8419002a 0x1a403f8168802b 0x1064023870d022a)) (q (w 0x1c94052825b0fba 0x1f7400a8419008e 0x17b423f406f84b6 0x1bf428181fd0fc6) (w 0x45402d806900fe 0x1ec16c875503ae 0x4dc05381a480b7 0x1c34037805b019a)))))) (q (q (q (q (q (w 0x148412d806b008e 0x17202dc0150832 0x1d5407b806f9e2a 0x21408a80b7011a) (w 0x16c39c8725000a 0x10642908371008e 0x5412d87dd00d6 0x1ee13f87e880b7)) (q (w 0x1f8c3e887ab0fbd 0x1d541b8873901ba 0x1f7406e80cf053a 0x5402d841904b6) (w 0x20669d812c80ff 0x1fc3aa80f70161 0x5412d806b0a42 0x106402d80df01ba))) (q (q (w 0x64c4ed8266802b 0x75c12f405b8222 0x8d402d825500aa 0xa6c13680e880b7) (w 0x9bc3aa82ff035e 0x45203fc06b002a 0x8e42d2829b04c2 0x2160fb828d03b2)) (q (w 0x3a40e580410049 0x1d54075808505b2 0x10641d08a130062 0x16c12d852100be) (w 0x10603f801500d6 0x6ea03fc1d90531 0x40416c81df01aa 0x96c20c837703ee)))) (q (q (q (w 0x37c03880cf0062 0x371402f4085851a 0x37c03f829b010a 0x16c12d804100e2) (w 0x92a00ac06b002a 0x2092020c8e9067e 0x5e4074405b84fa 0x141c3df406b85b2)) (q (w 0x213203fc845107e 0x20fc42187f10276 0x562b68014810b 0x26da052c3650885) (w 0x2a0413940a7882e 0x88414782728163 0x92c0038144819b 0x3560c0824d1172))) (q (q (w 0x20a06bc52b0861 0x21d4338815f02fa 0x7ec1318edc8107 0x4cc0b640e5824e) (w 0xe8449581c481d7 0x3ae07587e081f7 0x3ea088c2070909 0x170c10f413780d2)) (q (w 0x2a404e824b0082 0x584097409d83ca 0x3c0de86cb0202 0xe4c3a68ecf1352) (w 0x4cc06680d702fa 0x119a007c0670d9a 0xa4c47182770456 0x71c0f58c970106))))) (q (q (q (q (w 0x1b3435c80cd001e 0xe0406b818500ce 0x10c41c9874d1d9e 0x1c1401d400f8266) (w 0xbdc37185451136 0x8e201dc1eb119a 0x8e2041c2a50286 0xec24c828d0632)) (q (w 0x7d2054c4030b82 0x30e06181571e7a 0xf34456876f0225 0xdbc48340cd86e2) (w 0x154c11c41138292 0xec3a2828d0d72 0x193201dc1eb0152 0x38dc225405980b2))) (q (q (w 0x2b1c33b8597065a 0xdc43c78047120a 0x17bc03386ed07d6 0x114c74a81008153) (w 0x11c48285d30152 0x134c02b80fc8153 0x494377412f935a 0xf341468239029e)) (q (w 0x4944a9413b802a 0x52611c85ad029e 0x5e4004819b02f5 0x5445682d901c2) (w 0x116c44240e184be 0x15c10b414f90de 0x99449d82410012 0x57e00a8063044e)))) (q (q (q (w 0x14dc24984990529 0x58600a8183162a 0x5a641f81891ae9 0x92c07882d9115a) (w 0x11c4828161000e 0xebc0b0c059002a 0x148c01f815f0fc6 0xdbc0a5416f802a)) (q (w 0x43608680df0aca 0x1f7401f815f02de 0x220afc523002a 0x18c07982a904ca) (w 0xdbc2b240f3802a 0x5ee061800902df 0xa344dd87711029 0x137401d8e3900d2))) (q (w 0x210442e87f50806 0x3cc0bd884f10c2 0x54041819113b6 0x75400a415f82be) (w 0x57e08b815f02f7 0x24ec004876d0695 0x25e00a8227012e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962256289203565623779375),(6,1139531114530275467),(7,37480943623115099664212015),(8,309519466605533047057358880806),(9,824239553497276463),(10,46),(11,539799891323669417044549828634),(12,14161666199),(13,136903090692231),(15,130872972157233700102742063),(16,101167351849095),(18,136901479989383),(19,69520835506151994505420842),(21,138552290803856),(23,16980295873),(24,1581239),(26,8486470663288825004182),(27,126456119214201),(28,309518863618569940569451634728),(29,41376907058544765245086519831745126414),(30,12282405043),(31,9187519004480523280431),(32,7121262966002171396211),(33,8486484122404553154610),(34,12148170899),(35,428),(37,12987588811659330846808),(38,1499200),(41,986391684769210502),(42,136901480046743),(44,139104932987061),(45,76171182108804996162568234),(46,193530959708240),(47,1017933376915955826),(48,856720400726904483399634255898),(49,1794203),(51,432),(53,10335264811),(55,1585405623407427790),(56,1269899),(57,120406590759051),(59,7822351843439678726283),(61,138542827569181),(62,139102919442589),(63,6774894322304493104983017079177230),(64,9298140883638005981210),(65,136904701305001),(66,76170370343984862195089434),(68,9150688560678224183411),(69,7600707155339020124207),(70,103371644061222677013782550),(71,986405975736017011),(74,11142297327020007612461),(75,76473745650158323575095430),(76,8080637769174517440559),(77,111230030706471566339211311),(78,76473450290563617347493935),(80,116562393989269),(81,12281856078),(82,14631010384),(83,58491143576037158763924868926858977319),(84,309521584070644007449173434415),(85,12685041819),(86,7600567513509102288943),(87,225331988959514929963320098822),(88,11438017184404234190895),(89,113809789468807),(90,9298276030114432434290),(92,9335174030109829611634),(94,13355960679953819361322),(97,1040449723704696879),(101,8043748803868984664179),(102,37783359590497689350307887),(104,871606511057650844145277214776),(105,76472638732913461467144326),(106,626470504780297167057183465519),(107,4575310500865119698982),(108,623997044324401698825640763507),(109,927842139089559599),(110,1286299),(111,1269907),(112,11142657655127673806913),(113,995415378846400626),(114,1139542660073562159),(115,986388935117963421),(116,12617859226),(117,1035858154086588458),(118,103366039781530),(119,76472896883739457244946546),(120,12617924762),(121,76472638692371718367953011),(122,9298239982623769100314),(123,76473745587107379572523122),(124,16980091037),(125,26391433527310),(126,11946770586),(127,66196621656182437750923407),(128,4362534960),(129,12282388594),(130,8080606252773286264879),(131,136354878382214),(134,1040451375119687795),(136,59489890163013391590610494728813535254),(137,8560329699924936548467),(142,9187514494833447780466),(144,1139477232017219640),(150,981847946860093466),(151,986403780940939418),(152,16980123837),(154,508962838288015407),(155,78618302996522),(156,1117024664419754118),(157,5111783786803820569595670770360385),(158,12282388627),(159,11611234443),(160,16980091053),(162,94569476735023),(163,8389353552),(164,5111783787106052029029867001372719),(165,1269894),(166,100616455241842),(167,12987642871351694262360),(168,139104395567159),(169,76171477238716124682961010),(170,136352328237113),(171,14161174575),(172,76473745668169971828949106),(173,1139547610090496114),(174,139104060408001),(175,626472924366038432231753408598),(176,23112771409779417524891105613076798659368437309553),(177,100617193595030),(178,869288196906827891),(179,13423141001),(180,106393515834350591563145280),(182,26391433527334),(183,69823509831517365259526259),(185,72544146400066922349740170),(186,69521278336062065973321750),(187,12322897969232002801737),(189,16108011726),(191,1116992770729844783),(192,139101174317210),(193,1139508572595503151),(195,626472924402940925382088851629),(196,981890282352779328),(197,12415672380),(198,14698381482),(199,139101174431920),(200,139100503212171),(202,106114483306650),(204,100617327837352),(207,134155586691186),(208,101167352037490),(209,36271944012010681358884912),(212,62870452059533946307805231),(214,4464630035876059734094),(216,134150284525615),(217,16980091048),(218,1139547609687761010),(220,12684951709),(223,968375087236604039),(224,1035946124077326383),(225,11142342363015744405542),(226,1360113478899417102),(227,1360113478899384334),(228,1360112928808026126),(230,75264155635162102235725938),(231,8080642291464701821042),(232,68723839049754),(233,104580127140965141401223194),(234,131956832059439),(237,36271648864101102147436584),(238,1139547061543108801),(242,9335137974922047807535),(247,9298023803246062305434),(248,97866870767663),(249,693630217910894639),(251,4362567736),(252,846776797584769139),(253,1139516820543602735),(254,100954604078732663831101454),(255,118211392356441),(256,175926223011888),(257,14765744338),(258,1585405621125218448),(262,76170407264504506339655836),(264,124259243548786),(265,1080969475833339951),(266,76473745632143375913828466),(267,14765744330),(268,1441283826516426799),(269,1139511321374646319),(273,16979935389),(274,103366039797807),(275,120410348871727),(276,16174719090),(278,14698561738),(279,13651108585133172252722),(280,136352395313325),(281,136901479964807),(283,1121514516997644435),(284,136901547188390),(285,103364428980366),(286,100615649935474),(287,846777345394131058),(288,819748601005752435),(289,16980000925),(290,14698381490),(291,109413688991858),(292,106115020046450),(293,819754100241612915),(294,139101174382746),(295,139104395952301),(296,4612199490911677636655),(297,118209782046834),(298,14698299562),(299,65289927183379576785027119),(303,100617327558790),(304,824252201505603735),(307,14698070158),(308,1139511322582794408),(309,103366442541170),(314,1558295504151093274),(316,11438017183854142808086),(317,175926223011896),(321,1135026961186938955),(322,753752),(324,9298239996920776278070),(328,1187868),(330,8855419053359519113304),(331,981897978934591576),(334,65894057930180427984257050),(336,34457669766817254566592539),(340,66196584758190690435940467),(343,34155954825249060334985233),(348,23623073880),(352,916145150349553536621353631794),(369,106394327545127532753977398),(370,13208413755560453529638),(376,4132543599405718667321),(386,1558296054712647706),(388,4612199477169258881094),(390,5111783787106052186673450977951859),(392,1117012564825006160),(398,9187451431792199934086),(399,50583642456090),(401,1080943079768653871),(402,14630379595),(407,68725584314442),(408,1441220604597829661),(410,30790016974870),(417,216059672625224),(431,827042477460455760500823244872),(432,9187460451637516640371),(433,117661637206151),(440,413),(446,8080367521855894339626),(450,4612194975218361966639),(452,66528238829624),(457,420),(461,416),(469,68727060684829),(470,84672462856327),(477,36574249208860684530696198),(478,1117014218052878486),(486,62126769504303),(488,4243215057748501389391),(492,1558296054712647754),(493,23623073872),(509,193522435743821),(510,100948589850123809736286222),(512,8855364976076176875535),(515,267915723487197954048095905206639392147542422250250278),(521,1139547610493157490),(522,2398346971951317467174),(542,8080637785666051260531),(543,14698537099),(545,753744),(547,120410819158130),(548,120410953375858),(556,12618608887587232473170),(557,193522435842136),(565,68727262290012),(566,66527433523256),(568,4169432579004432842800),(571,517964540790104090),(583,986372986695770134),(603,65894058092310014569480218),(605,1080943079768686639),(606,4169450593402942357552),(611,1080977173152145472),(629,8120885328),(633,12987588791867315814454),(634,9187523502581048852648),(635,990912328974418034),(645,4243215055548873891887),(651,134155586912370),(652,1396198901304148006),(657,1859699),(660,8486326530504804843567),(668,193521630543889),(682,11437445227251558113302),(687,72544035327700243075948583),(690,8043748798918967836787),(693,968390482211733654),(695,594276206220710150237466394638),(707,972895730904744074),(711,139104933027954),(714,1085495067303846033),(718,134704335839346),(719,1657386792527724592),(733,136905641074802),(734,12415672368),(736,193521630511183),(742,1932182793238462608),(743,986406529451376754),(757,1139534964968824946),(769,9335174024612539981938),(770,1121520566459342962),(772,9187519000632232583282),(778,569518312461471699435135221875),(785,8043748803866770071667),(796,1121530463204868153),(804,9335169526510537777267),(807,121508921319568),(808,94569476775983),(823,623997044287575771271648575603),(826,130872972157190267312922638),(841,128107534688406),(842,5132066196407472397690141375299699),(844,131955221340241),(848,626472923554408671703195983919),(850,9298239996920776360000),(855,193522167414871),(859,1657393389933232208),(860,3547439),(863,118209782169742),(870,3547447),(873,9298086840439994327101),(874,1139547609419292786),(886,3547457),(891,8855473062466562695215),(898,3383631),(902,3514703),(905,1099002568590942322),(910,3383639),(914,3514711),(921,3514715),(922,69521352181640139468365958),(934,3449191),(940,76473708626048742719709299),(941,3416427),(946,986406527370879090),(947,1049459124130234482),(966,76171219011314642461261996),(984,1139547609687883890),(988,963870386151342219),(1022,1441214007528095791),(1030,1139547610090717298),(1034,1040432681274458250),(1052,96723363809133160428929071),(1067,916145150349553544317935140914),(1073,118211392782471),(1092,193527872094300),(1093,193530154303580),(1095,104581381537576550012780570),(1097,131945757810735),(1100,136354006204625),(1104,255041945181199821217651351566),(1110,62126769537071),(1112,1080990364070625361),(1116,1139543209829310579),(1120,116562259992721),(1124,11806479219254303776797),(1126,1441214007528063023),(1127,1080983767806247005),(1133,16644751449),(1141,118211527385238),(1143,139104596893867),(1149,100954604024655382099607599),(1154,3514721),(1159,3449143),(1161,3383643),(1163,1121528812863414441),(1178,3449175),(1183,3416445),(1207,100953792421997814362005518),(1210,12618608822715979284559),(1215,1711436585663078492),(1225,117659959222411),(1229,3481969),(1236,3449203),(1238,986403780940742794),(1244,972895730300936330),(1258,1121496924475957398),(1261,12282159242),(1266,8154397743114857177230),(1273,13208332681418425950255),(1301,131955220938833),(1303,5111736710019457214804648511569964),(1305,136355885326525),(1307,1711436585461579836),(1311,1657393389933035568),(1320,136352328261805),(1323,1035933475129811008),(1328,1139544862251253964),(1339,1974499),(1343,1558314196654440474),(1345,9039899997201130422428),(1357,120410617782426),(1379,193522167308361),(1387,118761685926023),(1390,13577312604387052888111),(1418,98416425255046),(1433,1022417731935420554),(1460,9799082127),(1465,9335174029560409325768),(1473,139103053611165),(1474,16644776141),(1492,1117010919316668566),(1515,127008090284167),(1526,1040450275608289415),(1542,1121523315305357481),(1551,14564376781),(1572,121510599155912),(1599,1080969473349263407),(1652,9335151499467107565724),(1681,806229005225246854),(1693,138553096110173),(1708,1139544862250991788),(1718,1139540462124204220),(1722,193521630543951),(1728,1558296054712623130),(1729,132505379938449),(1752,1135022565288525917),(1793,1585335795895197713),(1817,113809789468811),(1820,4169378535259148582959),(1831,103916131229862),(1837,66497856833793073716871316),(1856,7600923328665922953231),(1895,13208386727914703872047),(1907,8855364976073895190575),(1914,9335174031759029797048),(1918,13825605713),(1935,1135039061318017102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2545692 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfc04b81610fc5 0x25e3ee80150a46 0xc002824b0305 0x16400a809702c3) (w 0x436031810c812f 0x42c5b983dd0cb5 0x3e45c1824b013e 0xfc08680970486)) (q (w 0x16429180150fba 0x1f0c036803a807f 0x28ac42788611082 0x44c0b98bec8077) (w 0x64401d80c30012 0x57c00a803f0106 0x1d43dc403b82f6 0x5e40fc403f8012))) (q (q (w 0x7ac45680fb05b2 0x2c5408a806902d2 0x1c3f182270306 0x11c4828015007e) (w 0x1b600a8161022e 0x1f7c3ed82750fa1 0x45c03680cf00c6 0x1b6023873308f6)) (q (w 0xb6407d84bb1d01 0x92c12080f102f2 0x22c691409798fe 0x60c002809f802a) (w 0x30e00a8097000e 0x3ec20081a30539 0x12ec16c81f902f2 0x33c03180dd096e)))) (q (q (q (w 0x1b463f8a2b0186 0x1541d6406d802a 0x5410d81830012 0x205414682188187) (w 0x30c06780df096e 0x20c0c8801501e6 0x5e409b81148187 0x47c0c1822300aa)) (q (w 0x3ce0418191002a 0x37c25b85bd1029 0x31fc07980cf00c6 0x1b404181910186) (w 0x149402c80670dda 0xee01d861b002a 0x3a411d8179026d 0x752061c2d900db))) (q (q (w 0x213201dc0150076 0x1ea079c83f0756 0x1f8c14880f303d6 0x51203dc03b002a) (w 0x90412580f9824e 0x436002810b83e2 0x3a042cf81a31e3d 0xdc407d876f0802)) (q (w 0x9040bc8a2b18fe 0x5404f81f081f7 0x27c00380fa813f 0x1ec292803b0c36) (w 0x3e404b409f802a 0x27c00180050482 0x22b203dc01500f6 0x25e3ec81eb0186))))) (q (q (q (q (w 0x1ba03dc07b02f5 0x35d4369406f920a 0x11c07a8905115a 0x27e06e8d3b0d4a) (w 0x1ec061c0cf00c6 0x19d203dc03b002a 0x3e603480c91126 0x1a407c856f108d)) (q (w 0x3e603380c90d7e 0x4ac35281c30fc5 0x5e402b8e4f087a 0x15407e80f103de) (w 0x3ee08b8075022a 0xdc43b7809b1099 0x3c409f81988137 0x26c10082d901d2))) (q (q (w 0x1ae437680fb18fe 0x24074c0f900ce 0x5403d803b0106 0x20e407987f08107) (w 0x2fc06d8287051a 0x1f6205fc13d0fc6 0x45463f80690cea 0x2fc04180c5075a)) (q (w 0xec00a80670dda 0x10040e3408380f6 0x26c11c813b0256 0x3a407d82a518fe) (w 0x2fc35c80f90012 0x1ec04180670dda 0x211a04dc0150076 0x31fc33a884100fe)))) (q (q (q (w 0x31408a83ad00d2 0x19c07c870d0136 0x1ec00a8083008e 0xee00a803b0186) (w 0xea03dc9931c65 0x295c4f9407f8b4e 0x22b41a688451036 0xd2408f87e300ee)) (q (w 0xec21f80150d2a 0x1de03f83930e9a 0x1efc42381890a71 0xb6403b803f0976) (w 0x92c482824301e2 0x16421f8057008e 0xec00a80090482 0x1f8c46487d0807f))) (q (q (w 0x29c0b640778fd2 0x16c03b811718fe 0x24120843f02f2 0x1bb40238905002a) (w 0x1fc01d87d900ce 0x25c00a403f807e 0x92a01fc03f0fc6 0x3aa02dc1f100b2)) (q (w 0x1f5403b811718fe 0x1bb412081790fb2 0xc002805b00ce 0xfe00a807f007e) (w 0x210a02dc0c70c45 0x744f24017802e 0x6ac460865b0352 0x3bd411281f90c1a)))))) (q (q (q (q (q (w 0x22b41e682d9051a 0x21c03880150fc6 0x164125806300b6 0x9c4279401d81be) (w 0x17b40b684d50086 0x6ac47781790cb6 0xc8c16c822503f2 0x5c00e8c7f0976)) (q (w 0x169c1258047120a 0x37c06e80cf00b2 0x540a5805b0fba 0x7601d803f00c6) (w 0x22b443882ef0fed 0x34ec07a801708ee 0xec02d87dd003a 0x52c03180dd019e))) (q (q (w 0x3b200bc015007e 0x4ac14081c302f2 0xa3400482391c66 0x22b41e6801305b2) (w 0x19c35c801b002a 0x5c01d87d90fc6 0xec00b801b0296 0x1f640bf87e28027)) (q (w 0x13400bc013002a 0xb6402980e08037 0x5403388ad0d72 0x763f180170036) (w 0x216442881ad109d 0x3e409c8525026a 0x6c00b8013002a 0x4e200dc7e3003a)))) (q (q (q (w 0x5c00d80130b4e 0xb640bc818c8037 0x1bb435c87fd038a 0x1a433a8066803b) (w 0x4543ec83ad18fe 0x5c00a801b018a 0x131c0c484428037 0xfe2de81be8077)) (q (w 0x7ac01f88db0529 0x1c406f8009002a 0x18c06e803b002e 0xeea01dc0130036) (w 0x215443e886b119e 0x37403180cf0076 0x1c406f80090016 0xd8a005c0130036))) (q (q (w 0x37c004800b0196 0x5c00d807100c6 0x83c2e384f48017 0x13bc18640138122) (w 0x4a00bc5a100fa 0xc7400b811f1b06 0x85c08a848b0882 0x124027843d09a6)) (q (w 0x2c120800900ae 0x1f8405e87de8027 0x6e1cd875b0fb6 0x168400d81790481) (w 0x11a009c0130016 0x55c01a401b8b9a 0x4a01ac0c10b42 0xf6201dc015044e))))) (q (q (q (q (w 0xf4421984db015e 0x1f7c3f480bb07fe 0x1743ea87db0fc2 0x24143998725011a) (w 0x142c3f0403f808e 0x26a442b80438faa 0xfa03fc7dd0726 0x168403f821d0306)) (q (w 0x24c01a87dd0076 0x2c00a8013000e 0x1f542aa87e08027 0x168403386cd016e) (w 0x24027811502aa 0xee00580150482 0xea03fc5a10015 0x10a410140138026))) (q (q (w 0x1f6a01dc4d508b2 0xd43ee807f0086 0x4e00a80130016 0x14001810b0029) (w 0x1a4c2e540058026 0x34c0b1865311d6 0x168406486bf0e6a 0xdc24788648027)) (q (w 0x95405b805511b6 0x4c0478099022a 0x24029800d0282 0x362d08015044e) (w 0x3406283ad023d 0x36002800b00fa 0x144029864f042d 0x32435f800900e6)))) (q (q (q (w 0x123c3ee4013844e 0x95405b805511b6 0x10f40478057022a 0x4e11380130552) (w 0x5c0dc8e5b01cd 0x1e3200bc233004a 0xacc528869302c6 0x5c5c288990962)) (q (w 0xf4010811f0142 0x7c408a82570882 0x3141d689ad0552 0x89c00680130006) (w 0x36002800b002a 0x217a009c0c90c29 0x9840ba817901ae 0xa5a00bc12b016e))) (q (q (w 0x45403a804f0446 0xa9424c8239002e 0x16840c8863f122e 0x86c0048013020e) (w 0x1f0a009c5a1002a 0x10143e387c5045e 0x25bc1c989a910ae 0xe4c38689a910ae)) (q (w 0x1a40118565008e 0xeb40f88115043a 0x16840098003018a 0x1852009c0150436) (w 0x4a200bc0c90b42 0x22c4ea85590b2a 0x4f40e0823701b2 0x2c00a8017000e))))))) (q (q (q (q (q (q (w 0x1f0200bc6bf0192 0x7f40f487cd0152 0x11c033870d0cea 0x32430a8b690a4a) (w 0x702010c069009a 0x1afc00b80210b42 0x3400985af002a 0x3f200bc00b000a)) (q (w 0x1544ed8129027e 0xb0400f88568043 0x45410e825f00ea 0xe4c4d480210a52) (w 0x52414f82a500ce 0x3400980150b42 0x5e00b800b000a 0x1400b85a1020d))) (q (q (w 0xeb400d40178016 0x340098017018a 0x2a002c00b000a 0x16002800d8b46) (w 0x5421f8b1503e1 0x5e1a981108027 0x7e06f806302dd 0x7a010c1d10fed)) (q (w 0x184421401f818e 0x14740074023907e 0x2082007c63f0fc2 0xd640e87ed04ea) (w 0x1ccc01a800f0045 0x33c03180dd008e 0x8618f8020801f 0x1264010842915ad)))) (q (q (q (w 0x3c69d888f050a 0x11c39980230296 0x3e067806301ba 0x3c3ee80430539) (w 0x374067801500fe 0x61a007c00500c6 0x8601285931ada 0x2243ac83bd0cb1)) (q (w 0xa4145803d0156 0x1c400480630aca 0x47a011c0c901be 0x8c01280210416) (w 0xd9c0df80dd0016 0x1594014828b0156 0x37c038800900c6 0xcc43fb40218192))) (q (q (w 0x1bb4369888f1b02 0x11c03381f70e66 0xa340108d3b010a 0x1c40678009037e) (w 0x1403180df01ba 0x4b40e94021801e 0x242011c0470e66 0xa5c03c802d041e)) (q (w 0x74c18883f90a1a 0x192403280470e66 0x93c012814504d2 0x52c01184d51a76) (w 0x2c00a800f0042 0x18c06e8071019e 0x932002c00d000a 0x2e01880e50496))))) (q (q (q (q (w 0x135408d8a2b0885 0x5940048057042e 0x46c00d400d800a 0x1400a800b001a) (w 0x9a007c5a1001b 0x60402081790236 0x6e018801503ca 0x11c48281190409)) (q (w 0x3400d811b000a 0x22a006c005001e 0x1c06081150236 0x1e0028015001a) (w 0x89c03785a1007d 0x1f74023800d0126 0xc400a8007005e 0xc0864007800a))) (q (q (w 0x140188015000e 0x752006c14b000f 0x2222007c031013a 0x241408d800f1a76) (w 0x1400a801f008e 0x34003806301ba 0xbc04087dc801b 0x33c03180dd001a)) (q (w 0x1bda003c005000e 0xdf403688b90a3a 0x10fc0098009020a 0x8740c08179002a) (w 0x36098811b049a 0xb8a005c5a30015 0x1a406a81c90abe 0x2c11d806d008a)))) (q (q (q (w 0x9340bc811b001a 0x1c08c81310302 0x19c35c8047120a 0x2e0028031002a) (w 0x4c00480ff0229 0x19ba006c863087e 0x110c24c88b1080e 0x1b3402389050096)) (q (w 0xd841c9874d00ce 0x241417180a71a76 0x1f32007c031008e 0x7fc3f1853905ca) (w 0xb8c053800f0096 0x1d3402389051a76 0x2c00680310726 0x46408d80150b4e))) (q (q (w 0x168c002800710c6 0x16d4767400b800e 0x29c0e386f70886 0x11c48287e305c6) (w 0xe4c3a680670d72 0x45403485a31a76 0x18c02d814a801f 0x1ea005c0070016)) (q (w 0x2c004801b8062 0x8b200fc005000e 0x4c0ab811507e6 0x4e00f8007002a) (w 0x3a00fc5a7000d 0xbc08c81f1162a 0x4c003801b0236 0x14018800b002a)))))) (q (q (q (q (q (w 0x5400d810d003e 0x2c00380050062 0x18c06e8080800f 0xbc3ee8007019e) (w 0x1f8a002c0050016 0x5c3f04007879a 0x1d3449a890f002a 0x3e2c781588017)) (q (w 0x8f2009c0050c05 0x5e002806313b6 0x1da00dc0cf013d 0x1ed408b800b0dce) (w 0x543ea87e1055e 0x2dc3ec801f8fba 0xff42e040218fc6 0x1c3c3ee8403003e))) (q (q (w 0x540f5801d0e8a 0x843f1826700d2 0x2c39e401d8fb2 0x2e201828900ba) (w 0x100c14488a10fc1 0x2c05b811500d2 0x1f8c3ec801503d6 0x2b43f1400b8036)) (q (w 0x1e40f9401b91b6 0x5ac048810f00ea 0x1574515841302e2 0x4a41ee83d5097a) (w 0x19640da8a6105b2 0x4c10a80e30afe 0x1f8c0f5858f00b2 0x38e200fc015000a)))) (q (q (q (w 0x135462485bb0c72 0x13dc3b38a9b0696 0x18c22485cf0c12 0x1f7a010c005002a) (w 0x5401087e9070a 0x1f6c3ec801f0fc6 0x834084818c803f 0x13dc0e78a9b00ae)) (q (w 0x8603184490b9e 0x7e00a801f03a9 0x1f6c4828d750fc5 0x298413d84d50dd6) (w 0x1b546ac8c1f05b2 0x3c14682ab0246 0x143ec858f00b2 0x100c0d14023803e))) (q (q (w 0x33442d402583d6 0x2a012c1eb004a 0x1f8c0128525003a 0x543ec861b0046) (w 0x216a005c01f0fba 0x1f8c3ea800b04a2 0x543ec80050046 0xe7c10b83248017)) (q (w 0xe1c1a186ff06be 0x11c426a83cb08c6 0x100c71c8add0b82 0x1b8c38281eb08f6) (w 0x1ba44cd86eb120a 0x1f6429287db119a 0x1f8c0058155002a 0x2c00a87d90002))))) (q (q (q (q (w 0x5400581550036 0xffc15040018fb2 0x51c22d832f14fe 0x1fa43ef83fb0746) (w 0xdc402387390e66 0x84005c47b000a 0x1405c85a1023a 0x1ce4068401b8fb6)) (q (w 0x25d4393871d0dda 0xaac21486d50932 0x1f74007880d051a 0x126c1788010801f) (w 0xc2429883fb012a 0x4cc48286b90e9a 0x11c033839306a6 0x5400287e90fc2))) (q (q (w 0x29dc2d7800f0faa 0x1f6400d87dd0452 0x1f6c00080050b42 0xbb40998010801f) (w 0x460fb87e90fc2 0x18c0c68765039d 0x762d080008037 0x167419a80b70ad5)) (q (w 0x19641128591043a 0x540a885eb0cb6 0x2c3ed401f800a 0x6c0718521003e) (w 0x1f5400281f705b2 0x55400087d9003a 0xec15c400b801e 0xdc439c88db0fba)))) (q (q (q (w 0x2c2d080470e4a 0x28ba00ec001001e 0xf14234864304ba 0xe2423686af03c2) (w 0x53c0fb810109d6 0x8e00a83710e72 0xe2012c1210fcd 0x11b43ed87e9158e)) (q (w 0x1ce40f18525029e 0xdc40fb81010046 0x7400a85af004a 0x55400587dd11b6) (w 0x63ec8001001e 0x2c2005c0070029 0x540a88225043a 0x682007c0670d9a))) (q (q (w 0x6440a1801d8316 0xcc0484023800a 0xd141e981250426 0x148401184ff0636) (w 0x42408f8a83033e 0xb640978217088e 0x69c02b86510092 0x5c12a82450006)) (q (w 0x40c3ec801500c6 0x3ba001c0050002 0x53414380df1666 0x5412980c903e2) (w 0x8e00280010206 0x68413581430365 0x17c2908007051a 0x43ec80150046)))))))) (q (q (q (q (q (q (w 0x38e2003c003000a 0xa1c06e828d1a76 0x324012c7e3047a 0x140518103002a) (w 0x40c0128014804f 0xc00380050146 0x72012c7d90002 0x8fc16c85210a7e)) (q (w 0x9c02f8025018a 0x1400087d9000e 0x28cc26740038006 0x5c12a824500ae) (w 0x67c02f815b00c6 0x40c2d080230a42 0x26e2003c0050002 0x91c0cf80b50c5e))) (q (q (w 0xa1c06f80091666 0x94c06481f1029a 0x760028103002a 0x24409581df0829) (w 0xd141e98e4f02ce 0x42427f811f03de 0x12416c8447042e 0x5e40d380570ca2)) (q (w 0x5c12a8245025e 0x54002810300c6 0x1f640008003000e 0x5c53b805e802f) (w 0x40018007003a 0xe2d38001800a 0x18c21f80b30011 0x1f8c30286a0800f)))) (q (q (q (w 0x6c400c800701ee 0x148400a858f101a 0x2092003c0050b46 0x1b3413c882b08d6) (w 0x80c2f684d500ce 0x87405b80190a2e 0x10fc0f981f10166 0x541f080a300c6)) (q (w 0x1c00285a30a42 0x5e00080030fb2 0x31fc25d806b02d9 0x1dc06e8117014e) (w 0x142d183e10146 0x5c1b887390dc6 0x5400087d9000e 0xf8405187d50006))) (q (q (w 0x2a003c001000a 0xf84051800702aa 0x2e3ec80050002 0x2c0fb82d9001d) (w 0xf84051800702aa 0xc3ec80050002 0x41f080a30faa 0x4400a400b800a)) (q (w 0x28c001800702aa 0x1f64002800107c2 0xf8405187d50016 0x38a000c0050002) (w 0xe00287b10026 0x400a823103f5 0x112454d81cc800f 0xaa005c0050c12))))) (q (q (q (q (w 0xbc08c800f8236 0xa009c0010023 0x2a001c5a70262 0x4fc0ca400b80c6) (w 0x30345eb81f30252 0x5e0028249002a 0x7642d828311f5 0x7b40ed81770f89)) (q (w 0x9740ce81e71dce 0x28dc4bf8a3f0d6e 0x24fc08d8a2b003a 0x1cfc39d87051336) (w 0x5c24c82b90e72 0x169c292861b002a 0x2c69d85a10fc6 0xf6a00bc0030232))) (q (q (w 0xc143e2401d8d32 0x125c51f842903da 0x46c063836f1456 0x244c4cd888f0012) (w 0x37c00e87390e7e 0x5400b80cf00e2 0x34ec2d087e30b4e 0xe00181190016)) (q (w 0x400185a70021 0x163c3898ce88007 0x82004c6050262 0x2e0028063001a) (w 0x34ec221811b1df9 0x148400486050016 0xc00280010232 0x11ac20787ce801b)))) (q (q (q (w 0x6428b85ed0886 0x218c08d81f31c66 0x46469d8521002a 0x161a00bc0050fc6) (w 0x1410882850932 0x34ec290801700e2 0x342d180178232 0x46430280090016)) (q (w 0xc2908001000a 0x2e00080110013 0x2cc10e80b704f1 0x18c21f81f303e2) (w 0x540018393121e 0x1ed2001c0050016 0x46c3f487df1c06 0x2c2d180030fc6))) (q (q (w 0x2401783710e72 0x36c444540038002 0x18c00d84490262 0x46c51580a48013) (w 0xdc439c81190012 0x169c004c0050002 0x4c40a9400b8b42 0x3601880050036)) (q (w 0x7c2e1828d031d 0x38c007813102ba 0x408c8009001a 0x14001800b0a42) (w 0x2ea409985188013 0x17ac3f0821d0b3a 0xe4c487800703ba 0xc0058521002a)))))) (q (q (w 0x1400080090b46 0x1c0a98016800f 0x2c29080090b46 0x40018031000a) (w 0xecc05981f2800f 0x85c03180130032 0xa1426a8d3b0406 0xc003802f11b6)) (w 0x40028119002a 0x80310faa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h79 h80 h95 h111 h112 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3960,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1214,Z2017,(R Z2991 u50 50)⟩,⟨⟨(R u79 Z340 79),Z4165,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1381,(R Z2191 u59 59),Z3324⟩,⟨(R u80 Z699 80),Z1535,(R u63 (R u48 Z2385 48) 63),Z3665⟩,⟨Z1037,(R u34 Z1802 34),(R u53 Z2755 53),Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R Z2059 u112 112),Z3091⟩,⟨(R u65 Z441 65),Z1425,(R u48 Z2235 48),Z3491⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z1562 63),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3719⟩,⟨(R u18 Z1089 18),Z1854,(R u127 (R u119 Z2837 119) 127),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1274,Z2091,Z3195⟩,⟨(R u79 Z551 79),(R Z1472 u61 61),(R Z2302 u61 61),Z3559⟩,⟨Z951,(R u34 Z1719 34),(R u119 Z2639 119),Z3762⟩,⟨Z1146,(R u34 Z1910 34),(R u119 Z2888 119),Z3906⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4120,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1319 82),(R u34 Z2125 34),(R u63 Z3246 63)⟩,⟨(R u79 Z648 79),Z1504,(R u48 Z2341 48),Z3613⟩,⟨(R u18 Z985 18),Z1777,Z2691,Z3808⟩,⟨Z1184,Z1958,Z2958,(R (R Z3934 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4022,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1223,(R u48 Z2025 48),Z2997⟩,⟨(R u79 Z346 79),(R (R Z1392 u95 95) u123 123),Z2198,Z3333⟩,⟨(R u80 Z713 80),Z1540,(R u63 Z2396 63),Z3683⟩,⟨(R Z1044 u17 17),(R u98 Z1826 98),(R u53 Z2762 53),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,Z2064,(R Z3096 u59 59)⟩,⟨(R u65 Z449 65),Z1438,Z2257,Z3498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1606,Z2598,Z3726⟩,⟨(R u82 Z1108 82),(R u53 Z1872 53),(R u127 (R u119 Z2850 119) 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1283 u81 81),Z2102,(R Z3200 u61 61)⟩,⟨(R u79 Z557 79),Z1481,Z2320,Z3575⟩,⟨Z963,(R u98 Z1739 98),Z2653,Z3784⟩,⟨(R Z1155 u55 55),(R u34 Z1918 34),Z2898,Z3914⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R u82 Z1329 82),(R u34 Z2134 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u79 Z656 79),Z1512,(R u48 Z2345 48),Z3617⟩,⟨(R u82 Z1000 82),Z1789,(R Z2696 u114 114),Z3816⟩,⟨Z1190,(R Z1983 u55 55),(R Z2962 u123 123),(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1228,Z2034,Z3007⟩,⟨Z402,Z1399,(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨(R u80 (R u79 Z755 79) 80),Z1546,(R u48 (R Z2457 u16 16) 48),Z3690⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1836 98),Z2793,Z3859⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4054,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R Z1259 u17 17),Z2074,Z3117⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1445 u76 76),(R (R Z2275 u76 76) u112 112),Z3538⟩,⟨Z934,(R Z1629 u16 16),(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R u82 Z1115 82),Z1887,Z2872,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),(R Z2111 u97 97),Z3222⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R Z2327 u125 125),Z3587⟩,⟨(R Z967 u81 81),Z1754,Z2665,Z3791⟩,⟨Z1161,(R u98 Z1937 98),Z2921,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z319,Z4132,Z319,Z319⟩,Z1343,(R u98 Z2154 98),(R u63 Z3271 63)⟩,⟨(R u79 Z660 79),Z1519,Z2365,Z3632⟩,⟨(R u82 Z1010 82),(R Z1793 u97 97),(R u53 Z2707 53),Z3828⟩,⟨Z1199,Z1997,Z2968,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1233,Z2044,(R Z3017 u114 114)⟩,⟨(R u1 Z423 1),(R Z1415 u12 12),Z2223,Z3445⟩,⟨(R u80 (R u79 Z806 79) 80),Z1551,(R u48 (R Z2461 u16 16) 48),Z3704⟩,⟨Z1076,(R u98 Z1840 98),(R (R Z2800 u114 114) u117 117),Z3863⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1265,Z2083,(R Z3121 u123 123)⟩,⟨Z528,Z1455,Z2294,Z3543⟩,⟨(R Z938 u17 17),(R u80 Z1644 80),(R u119 Z2626 119),Z3758⟩,⟨Z1129,(R (R Z1903 u97 97) u117 117),(R Z2881 u55 55),Z3900⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,(R u18 Z1302 18),(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z640 u15 15),Z1500,(R u48 Z2331 48),Z3594⟩,⟨(R u18 Z972 18),Z1766,Z2678,Z3801⟩,⟨(R u119 Z1171 119),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4157,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1367 u59 59),(R u98 Z2163 98),Z3317⟩,⟨Z671,Z1530,(R Z2377 u112 112),Z3639⟩,⟨Z1023,(R Z1798 u97 97),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3832⟩,⟨Z1205,Z2011,Z2977,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4017,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1216,(R u48 Z2019 48),Z2992⟩,⟨⟨(R u79 Z341 79),Z4166,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1388 u95 95),(R Z2193 u59 59),Z3325⟩,⟨(R u80 Z700 80),Z1536,(R u63 (R u48 Z2388 48) 63),Z3670⟩,⟨(R u53 Z1038 53),(R u34 Z1810 34),(R u53 Z2756 53),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R Z2061 u112 112),(R Z3092 u59 59)⟩,⟨(R u65 Z443 65),Z1427,(R u48 Z2240 48),Z3493⟩,⟨(R u82 Z906 82),(R u63 Z1566 63),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3721⟩,⟨(R u18 Z1094 18),(R u53 Z1866 53),(R u127 (R u119 Z2840 119) 127),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1277,Z2093,Z3196⟩,⟨Z554,(R Z1473 u61 61),Z2307,Z3561⟩,⟨Z952,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2644 u123 123),Z3763⟩,⟨(R Z1151 u55 55),(R u34 Z1911 34),(R u119 Z2889 119),Z3907⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4121,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1323 82),(R u34 Z2128 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z650,Z1507,(R u48 Z2342 48),Z3614⟩,⟨(R u82 Z997 82),Z1779,Z2693,Z3809⟩,⟨Z1187,Z1971,(R (R Z2959 u123 123) u125 125),(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,Z1224,(R u48 Z2028 48),Z2998⟩,⟨Z349,(R (R Z1393 u95 95) u123 123),Z2200,Z3335⟩,⟨Z722,Z1541,(R u63 Z2399 63),Z3684⟩,⟨Z1051,(R u98 Z1827 98),Z2767,Z3849⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z1251,Z2065,Z3111⟩,⟨(R u65 Z450 65),(R Z1441 u76 76),(R (R Z2271 u76 76) u112 112),Z3505⟩,⟨Z917,Z1607,Z2610,Z3733⟩,⟨(R u82 Z1109 82),(R Z1874 u33 33),(R u127 (R u119 Z2852 119) 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4077,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1285 u81 81),Z2103,(R Z3201 u61 61)⟩,⟨Z558,Z1490,(R (R Z2323 u111 111) u125 125),Z3577⟩,⟨(R Z964 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3786⟩,⟨Z1156,(R u34 Z1922 34),(R Z2911 u128 128),Z3915⟩⟩,⟨⟨⟨Z307,Z4129,Z307,Z307⟩,(R u82 Z1332 82),(R u98 Z2145 98),(R u63 Z3268 63)⟩,⟨(R u79 Z657 79),Z1513,Z2361,Z3618⟩,⟨(R u82 Z1007 82),Z1790,(R Z2697 u114 114),Z3817⟩,⟨Z1191,(R Z1984 u55 55),(R (R Z2964 u123 123) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1230,Z2040,(R Z3013 u114 114)⟩,⟨Z406,Z1401,(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨(R u79 Z761 79),Z1547,(R u48 (R Z2458 u16 16) 48),Z3691⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z1837 98),Z2794,Z3860⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4055,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1260 u17 17),Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1446 u76 76),Z2276,Z3539⟩,⟨Z935,(R Z1630 u16 16),(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u82 Z1119 82),Z1893,Z2875,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),(R Z2112 u97 97),Z3223⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨(R Z969 u81 81),Z1763,(R Z2670 u50 50),Z3794⟩,⟨(R u119 Z1162 119),(R u98 Z1942 98),Z2932,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4154,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1363 u59 59),(R u98 Z2157 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z663,Z1525,Z2374,Z3633⟩,⟨(R u82 Z1011 82),(R Z1794 u97 97),(R u53 Z2710 53),Z3829⟩,⟨Z1200,(R u119 Z2000 119),Z2969,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1234,Z2047,Z3071⟩,⟨(R u1 Z424 1),(R Z1418 u12 12),(R u48 Z2224 48),Z3456⟩,⟨(R u80 (R u79 Z811 79) 80),Z1552,Z2488,Z3706⟩,⟨(R u18 Z1081 18),(R u98 Z1841 98),(R (R Z2801 u114 114) u117 117),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1267,(R Z2086 u33 33),(R (R Z3122 u123 123) u128 128)⟩,⟨Z532,(R Z1469 u61 61),(R Z2297 u61 61),Z3546⟩,⟨(R Z940 u17 17),(R u80 Z1646 80),(R u119 Z2627 119),Z3759⟩,⟨Z1130,(R (R Z1904 u97 97) u117 117),(R Z2883 u55 55),Z3901⟩⟩,⟨⟨⟨Z276,Z4113,Z276,Z276⟩,(R u18 Z1303 18),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z645 79),Z1501,(R u48 Z2332 48),Z3595⟩,⟨(R u18 Z974 18),(R Z1768 u33 33),Z2681,Z3803⟩,⟨(R u119 Z1174 119),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z332,Z4162,Z332,Z332⟩,Z1369,Z2170,Z3318⟩,⟨Z681,Z1532,(R Z2378 u112 112),Z3641⟩,⟨Z1025,Z1799,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3833⟩,⟨Z1210,(R u48 Z2013 48),Z2978,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1217,(R u48 Z2020 48),Z2994⟩,⟨⟨(R u79 Z343 79),Z4167,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1389 u95 95) u123 123),(R Z2195 u59 59),Z3327⟩,⟨(R u80 Z701 80),Z1538,(R u63 (R u48 Z2390 48) 63),Z3680⟩,⟨(R u53 Z1039 53),(R u34 Z1811 34),(R u53 Z2757 53),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1245,(R Z2062 u112 112),(R Z3093 u59 59)⟩,⟨(R u65 Z446 65),Z1429,(R Z2247 u12 12),Z3495⟩,⟨(R u82 Z907 82),(R u63 Z1568 63),Z2594,Z3722⟩,⟨(R u82 Z1103 82),Z1867,(R u127 (R u119 Z2841 119) 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1280,Z2094,(R Z3198 u61 61)⟩,⟨(R u79 Z555 79),Z1478,Z2309,Z3572⟩,⟨Z960,(R u98 Z1735 98),Z2647,Z3764⟩,⟨(R Z1153 u55 55),(R u34 Z1916 34),(R u119 Z2891 119),Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1325 82),(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨Z652,Z1509,(R u48 Z2343 48),Z3615⟩,⟨(R u82 Z998 82),Z1780,(R Z2694 u114 114),Z3810⟩,⟨Z1188,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1226,(R u48 Z2029 48),Z3003⟩,⟨Z353,Z1394,Z2205,Z3337⟩,⟨(R u80 (R u79 Z751 79) 80),Z1542,(R u48 Z2446 48),Z3686⟩,⟨Z1057,(R u98 Z1828 98),Z2768,Z3854⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z1254,Z2067,Z3112⟩,⟨(R u65 Z452 65),(R Z1443 u76 76),(R (R Z2272 u76 76) u112 112),Z3517⟩,⟨Z924,Z1617,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u82 Z1113 82),Z1880,(R u119 (R Z2855 u117 117) 119),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4078,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1286 u81 81),Z2106,Z3220⟩,⟨(R Z562 u76 76),(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R Z965 u81 81),Z1746,Z2655,Z3787⟩,⟨Z1158,(R u98 Z1932 98),Z2912,Z3916⟩⟩,⟨⟨⟨Z310,Z4130,Z310,Z310⟩,Z1337,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨(R u79 Z658 79),Z1515,Z2363,Z3619⟩,⟨(R u82 Z1008 82),Z1791,(R Z2699 u114 114),Z3823⟩,⟨Z1192,(R u119 Z1987 119),Z2965,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1231,Z2041,(R Z3015 u114 114)⟩,⟨(R u1 Z420 1),Z1407,(R (R Z2221 u111 111) u123 123),Z3422⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1549,(R u48 (R Z2459 u16 16) 48),Z3697⟩,⟨(R (R Z1074 u81 81) u117 117),(R u98 Z1838 98),Z2795,Z3861⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4059,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1262,Z2077,(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z511 u66 66) u76 76),Z1447,Z2281,Z3540⟩,⟨Z936,(R Z1631 u16 16),(R u119 Z2621 119),Z3741⟩,⟨(R u82 Z1120 82),(R (R Z1899 u97 97) u117 117),Z2878,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨Z638,(R Z1498 u125 125),Z2329,Z3591⟩,⟨Z970,Z1764,(R Z2671 u50 50),Z3799⟩,⟨Z1167,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1364 u59 59),(R u98 Z2158 98),(R u63 Z3273 63)⟩,⟨Z664,Z1527,Z2375,Z3635⟩,⟨(R u82 Z1012 82),(R Z1795 u97 97),(R u53 Z2719 53),Z3830⟩,⟨Z1202,(R u119 Z2003 119),Z2971,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2053,Z3085⟩,⟨(R u1 Z426 1),Z1421,(R u48 Z2228 48),Z3488⟩,⟨(R u80 Z817 80),(R u63 Z1557 63),(R u53 Z2499 53),Z3716⟩,⟨(R u18 Z1087 18),Z1850,(R (R Z2802 u114 114) u117 117),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1268,(R Z2088 u33 33),(R Z3123 u128 128)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1470 u61 61),(R Z2299 u61 61),Z3550⟩,⟨Z948,(R u80 Z1649 80),(R u119 Z2632 119),Z3760⟩,⟨Z1132,Z1905,(R Z2884 u55 55),Z3902⟩⟩,⟨⟨⟨Z281,Z4114,Z281,Z281⟩,(R u18 Z1306 18),(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨(R u79 Z646 79),Z1502,(R u48 Z2333 48),Z3596⟩,⟨(R u18 Z981 18),(R Z1769 u33 33),Z2682,Z3805⟩,⟨(R Z1176 u95 95),(R u98 Z1950 98),Z2947,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨Z333,Z4163,Z333,Z333⟩,Z1370,Z2174,Z3321⟩,⟨(R Z694 u16 16),Z1533,(R Z2379 u112 112),Z3642⟩,⟨(R u53 Z1027 53),(R u34 Z1800 34),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3835⟩,⟨Z1211,Z2014,(R Z2989 u50 50),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1222,Z2021,Z2995⟩,⟨(R u79 Z344 79),(R (R Z1390 u95 95) u123 123),(R Z2196 u59 59),Z3328⟩,⟨(R u80 Z712 80),Z1539,(R u63 Z2394 63),Z3682⟩,⟨(R u53 Z1043 53),(R u34 Z1813 34),(R u53 Z2761 53),Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R Z2063 u112 112),(R Z3094 u59 59)⟩,⟨(R u65 Z447 65),Z1433,Z2252,Z3496⟩,⟨(R u82 Z910 82),(R u63 Z1571 63),Z2597,Z3724⟩,⟨(R u82 Z1107 82),(R u53 Z1868 53),(R u127 (R u119 Z2849 119) 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1282 u81 81),Z2096,(R Z3199 u61 61)⟩,⟨(R u79 Z556 79),Z1479,Z2311,Z3574⟩,⟨Z961,(R u98 Z1736 98),Z2652,Z3774⟩,⟨(R Z1154 u55 55),(R u34 Z1917 34),(R u119 Z2892 119),Z3912⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4123,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1328 82),(R u34 Z2132 34),(R u63 Z3266 63)⟩,⟨Z654,Z1510,(R u48 Z2344 48),Z3616⟩,⟨(R u82 Z999 82),Z1781,(R Z2695 u114 114),Z3813⟩,⟨Z1189,(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,(R u48 Z2031 48),Z3004⟩,⟨(R u80 Z393 80),Z1395,Z2211,Z3339⟩,⟨(R u80 (R u79 Z752 79) 80),Z1545,(R u48 Z2456 48),Z3688⟩,⟨Z1063,(R u98 Z1829 98),(R Z2779 u50 50),Z3858⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4053,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1256 u17 17),Z2070,Z3113⟩,⟨Z455,(R Z1444 u76 76),(R (R Z2274 u76 76) u112 112),Z3536⟩,⟨Z926,Z1628,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u82 Z1114 82),Z1882,Z2859,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2109,Z3221⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨(R Z966 u81 81),Z1752,Z2656,Z3789⟩,⟨(R u119 Z1159 119),(R u98 Z1936 98),Z2920,Z3917⟩⟩,⟨⟨⟨Z316,Z4131,Z316,Z316⟩,Z1341,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u79 Z659 79),Z1516,Z2364,Z3620⟩,⟨(R u82 Z1009 82),Z1792,(R u53 Z2706 53),Z3826⟩,⟨Z1197,Z1988,Z2966,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1232,Z2043,(R Z3016 u114 114)⟩,⟨(R u1 Z421 1),Z1412,(R (R Z2222 u111 111) u123 123),Z3441⟩,⟨(R u80 (R u79 Z805 79) 80),Z1550,(R u48 (R Z2460 u16 16) 48),Z3703⟩,⟨(R (R Z1075 u81 81) u117 117),(R u98 Z1839 98),Z2799,Z3862⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1264,Z2080,(R (R Z3120 u123 123) u128 128)⟩,⟨Z512,Z1452,Z2285,Z3542⟩,⟨Z937,Z1643,Z2623,Z3756⟩,⟨Z1126,(R (R Z1901 u97 97) u117 117),(R Z2880 u55 55),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z639 u15 15),(R (R Z1499 u95 95) u125 125),(R u48 Z2330 48),Z3593⟩,⟨(R u18 Z971 18),Z1765,(R Z2673 u50 50),Z3800⟩,⟨(R u119 Z1168 119),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z330,Z4156,Z330,Z330⟩,(R Z1366 u59 59),(R u98 Z2160 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z669,Z1528,(R Z2376 u112 112),Z3637⟩,⟨Z1021,(R Z1796 u97 97),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3831⟩,⟨Z1203,(R Z2006 u111 111),Z2972,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,Z2056,Z3087⟩,⟨(R u65 Z440 65),Z1424,(R u48 Z2229 48),Z3489⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u63 Z1560 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3718⟩,⟨(R u18 Z1088 18),Z1852,(R (R Z2804 u114 114) u117 117),Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4067,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1273,(R Z2089 u33 33),Z3177⟩,⟨(R u79 Z550 79),(R Z1471 u61 61),(R Z2300 u61 61),Z3553⟩,⟨Z949,(R (R Z1654 u95 95) u128 128),(R u119 Z2633 119),Z3761⟩,⟨Z1137,(R u34 Z1906 34),(R u119 Z2886 119),Z3903⟩⟩,⟨⟨⟨Z289,Z4118,Z289,Z289⟩,(R u82 Z1316 82),(R u34 Z2122 34),(R u63 Z3236 63)⟩,⟨(R u79 Z647 79),Z1503,Z2339,Z3602⟩,⟨(R u18 Z983 18),(R Z1770 u33 33),Z2690,Z3806⟩,⟨Z1182,Z1955,Z2948,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4164,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1375,Z2179,Z3323⟩,⟨(R Z695 u16 16),Z1534,(R Z2381 u112 112),Z3644⟩,⟨(R u53 Z1032 53),(R u34 Z1801 34),Z2753,Z3837⟩,⟨Z1213,(R u48 Z2016 48),(R Z2990 u50 50),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
