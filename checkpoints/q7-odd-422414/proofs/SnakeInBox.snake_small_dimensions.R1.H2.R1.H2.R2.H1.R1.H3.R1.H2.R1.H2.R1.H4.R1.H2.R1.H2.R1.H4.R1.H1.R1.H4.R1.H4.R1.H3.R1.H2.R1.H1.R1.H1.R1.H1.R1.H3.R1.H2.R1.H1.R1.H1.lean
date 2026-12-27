import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1138823) (lf 103916399648939) (lf 7986896983) (lf 1138823)) (node (lf 10268893331) (lf 13758980237) (lf 102264245534736) (lf 10268893331)) (node (lf 270365) (lf 999917878962077846) (lf 138554706460786) (lf 270365)) (node (lf 131953274978448) (lf 1071986469458493610) (lf 131953274978448) (lf 131953274978448))) (node (node (lf 110511187435657) (lf 103916399599773) (lf 136905574121656) (lf 110511187435657)) (node (lf 7896026202252887867526) (lf 8781650092566125265038) (lf 133051108442136) (lf 7896026202252887867526)) (node (lf 450599) (lf 136903761928345) (lf 450599) (lf 450599)) (node (lf 7852204085) (lf 139104127393965) (lf 7852204085) (lf 7852204085))) (node (node (lf 918820095555379338) (lf 1745101) (lf 139104127525053) (lf 918820095555379338)) (node (lf 102814874558603) (lf 132505178546321) (lf 133053121708086) (lf 102814874558603)) (node (lf 102815948431499) (lf 6376054863) (lf 102815948431499) (lf 102815948431499)) (node (lf 531455546046595094) (lf 1085497268139327664) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 3422740499) (lf 15638077641) (lf 3260709) (lf 3422740499)) (node (lf 10805764239) (lf 16443449557) (lf 138552290541646) (lf 10805764239)) (node (lf 3221569574) (lf 64877763280934) (lf 3221569574) (lf 3221569574)) (node (lf 8120639529) (lf 139104933028083) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 9597689991) (lf 103366643826858) (lf 7986667575) (lf 9597689991)) (node (lf 12282175639) (lf 14832738445) (lf 128652524994576) (lf 12282175639)) (node (lf 270353) (lf 8120901719) (lf 270353) (lf 270353)) (node (lf 133602945179827) (lf 68727060930667) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10403029131) (lf 139100905906333) (lf 8389615723) (lf 10403029131)) (node (lf 101715094462601) (lf 7583965263) (lf 102265050841116) (lf 101715094462601)) (node (lf 12416524455) (lf 1810525) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 16175194319) (lf 16443154611) (lf 16443154611))) (node (node (lf 113809185431691) (lf 5839118407) (lf 139104060407996) (lf 113809185431691)) (node (lf 103914654638235) (lf 1522279351851835410) (lf 117660227125306) (lf 103914654638235)) (node (lf 128654404575370) (lf 6241853473) (lf 128654404575370) (lf 128654404575370)) (node (lf 101167352135846) (lf 134706483716275) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403111059) (lf 15638012041) (lf 3277107) (lf 10403111059)) (node (lf 14966513807) (lf 16443416725) (lf 133055269191766) (lf 14966513807)) (node (lf 1450033) (lf 136905372803273) (lf 1450033) (lf 1450033)) (node (lf 101717107875993) (lf 139104664576181) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11208351879) (lf 1548349) (lf 545000433883349080) (lf 11208351879)) (node (lf 118209782161559) (lf 423382350740111374) (lf 85772107743256) (lf 118209782161559)) (node (lf 88521223381137) (lf 8120901705) (lf 88521223381137) (lf 88521223381137)) (node (lf 133603213631667) (lf 132507057873101) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1135011022027194524) (lf 8255266875) (lf 11476885643)) (node (lf 7969822190145161576596) (lf 7583965257) (lf 136349911810076) (lf 7969822190145161576596)) (node (lf 11879653513) (lf 139103053652125) (lf 11879653513) (lf 11879653513)) (node (lf 12685058197) (lf 62129655578672) (lf 12685058197) (lf 12685058197))) (node (node (lf 13892706443) (lf 118211393151111) (lf 1007711) (lf 13892706443)) (node (lf 121506572181645) (lf 133055135768722) (lf 133053390143546) (lf 121506572181645)) (node (lf 12684992683) (lf 51682952740896) (lf 12684992683) (lf 12684992683)) (node (lf 100617260679318) (lf 134156727894194) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161240211) (lf 129206509461643) (lf 3162443) (lf 14161240211)) (node (lf 122056529363086) (lf 4353854988144777674774) (lf 1982578) (lf 122056529363086)) (node (lf 925745) (lf 136355079848104) (lf 925745) (lf 925745)) (node (lf 136901614182553) (lf 1117027414004367540) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13356032135) (lf 4094009373) (lf 136905641238713) (lf 13356032135)) (node (lf 12282159239) (lf 8781650092566125297862) (lf 117657945423896) (lf 12282159239)) (node (lf 1482921) (lf 136903762043081) (lf 1482921) (lf 1482921)) (node (lf 1089971177462849682) (lf 130307900154029) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 95117487743115) (lf 3758489632) (lf 563017031415988284) (lf 95117487743115)) (node (lf 1269787) (lf 132505178595529) (lf 117659958689846) (lf 1269787)) (node (lf 15637749897) (lf 138553297830044) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 1085498367919587536) (lf 1499191) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 14564270279) (lf 1949918) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 1687630) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 1982691) (lf 12684992653) (lf 12684992653)) (node (lf 3825655833) (lf 68727597867123) (lf 3825655833) (lf 3825655833))) (node (node (lf 954862087250813074) (lf 6241787981) (lf 3187075) (lf 954862087250813074)) (node (lf 2214830105) (lf 119311441649815) (lf 133057014022256) (lf 2214830105)) (node (lf 132503030833297) (lf 130307900334251) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531963) (lf 991351) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 103916399648923) (lf 7986896951) (lf 1204359)) (node (lf 100615582834835) (lf 14832771277) (lf 113259361976336) (lf 100615582834835)) (node (lf 2214797329) (lf 999917328870719638) (lf 138555109113976) (lf 2214797329)) (node (lf 1466419) (lf 1062978719843958954) (lf 1466419) (lf 1466419))) (node (node (lf 900812294652502150) (lf 139100906021037) (lf 136905573990584) (lf 900812294652502150)) (node (lf 101715094462613) (lf 8781650092016033906830) (lf 136349643374616) (lf 101715094462613)) (node (lf 100616656707719) (lf 1117012018962530504) (lf 100616656707719) (lf 100616656707719)) (node (lf 12416622771) (lf 1080994218401956012) (lf 12416622771) (lf 12416622771))) (node (node (lf 1171471) (lf 14228750536) (lf 139104597410012) (lf 1171471)) (node (lf 12550627475) (lf 1080978823360118984) (lf 136351656640566) (lf 12550627475)) (node (lf 129205167038635) (lf 14967038159) (lf 129205167038635) (lf 129205167038635)) (node (lf 531454995955236886) (lf 1990771) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 5570224147) (lf 14027399305) (lf 3326245) (lf 5570224147)) (node (lf 14966595735) (lf 14564368533) (lf 1753174) (lf 14966595735)) (node (lf 3221569550) (lf 1908841) (lf 3221569550) (lf 3221569550)) (node (lf 8120639513) (lf 136905641320661) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 11208302727) (lf 103366643826842) (lf 2039929) (lf 11208302727)) (node (lf 14429659287) (lf 1695823) (lf 131951059927056) (lf 14429659287)) (node (lf 10805813401) (lf 5973401625) (lf 10805813401) (lf 10805813401)) (node (lf 102816485367955) (lf 68727060930637) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403045515) (lf 851282596235411612) (lf 8389615675) (lf 10403045515)) (node (lf 119309428072601) (lf 5436465169) (lf 113260167282716) (lf 119309428072601)) (node (lf 11342766217) (lf 8389369941) (lf 11342766217) (lf 11342766217)) (node (lf 12685090997) (lf 16040943823) (lf 12685090997) (lf 12685090997))) (node (node (lf 9731956871) (lf 118211393167559) (lf 1139544861982818492) (lf 9731956871)) (node (lf 121506840682651) (lf 133605092925651) (lf 1523770) (lf 121506840682651)) (node (lf 128655344099466) (lf 51683221241936) (lf 128655344099466) (lf 128655344099466)) (node (lf 101167352135830) (lf 134706483585203) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013723795) (lf 1486246156249423882) (lf 3178821) (lf 12013723795)) (node (lf 87971266216078) (lf 1761367) (lf 136353804124246) (lf 87971266216078)) (node (lf 401453) (lf 136905372803241) (lf 401453) (lf 401453)) (node (lf 136901614297257) (lf 139104933028053) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 13355835527) (lf 4094124061) (lf 545000433883349048) (lf 13355835527)) (node (lf 12282159251) (lf 122609573945547) (lf 100065759117336) (lf 12282159251)) (node (lf 88521156264080) (lf 8120901657) (lf 88521156264080) (lf 88521156264080)) (node (lf 133602945163411) (lf 132507057873069) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624369291) (lf 4026990640) (lf 68727732084829) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 7583965201) (lf 138548935098396) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 138553297895628) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 62129655382064) (lf 16443220149) (lf 16443220149))) (node (node (lf 13892706439) (lf 113263121064070) (lf 974943) (lf 13892706439)) (node (lf 121508719730837) (lf 133055269986450) (lf 136351925076026) (lf 121508719730837)) (node (lf 15906218155) (lf 1859683) (lf 15906218155) (lf 15906218155)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577))) (node (node (lf 14161436819) (lf 113263389532298) (lf 3162451) (lf 14161436819)) (node (lf 122056529330318) (lf 122610110882003) (lf 2031736) (lf 122056529330318)) (node (lf 7583703057) (lf 1925227) (lf 7583703057) (lf 7583703057)) (node (lf 833265998702641304) (lf 1135041812513849524) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 7305658333200028598407) (lf 8389107741) (lf 136905641107641) (lf 7305658333200028598407)) (node (lf 14429642887) (lf 8191291231262545068174) (lf 1245208) (lf 14429642887)) (node (lf 1482925) (lf 119311441666201) (lf 1482925) (lf 1482925)) (node (lf 1089973376486105234) (lf 139104396091597) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 95118293082253) (lf 178126521466952) (lf 563017030879117372) (lf 95118293082253)) (node (lf 10537361555) (lf 114912858284177) (lf 1490998) (lf 10537361555)) (node (lf 1400875) (lf 1826911) (lf 1400875) (lf 1400875)) (node (lf 65424767508519) (lf 1085498367919587504) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 7674638247921714299016) (lf 15638012103) (lf 3285391) (lf 7674638247921714299016)) (node (lf 10805797015) (lf 16443416787) (lf 128656685744206) (lf 10805797015)) (node (lf 15906349229) (lf 7986815015) (lf 15906349229) (lf 15906349229)) (node (lf 8120639543) (lf 68727597867093) (lf 8120639543) (lf 8120639543))) (node (node (lf 954862087519248530) (lf 14027432139) (lf 83572547584016) (lf 954862087519248530)) (node (lf 2214830105) (lf 118211661586583) (lf 136355548954736) (lf 2214830105)) (node (lf 132503030800529) (lf 131407411962027) (lf 132503030800529) (lf 132503030800529)) (node (lf 549472143847866410) (lf 8121147479) (lf 549472143847866410) (lf 549472143847866410))))) (node (node (node (node (lf 1204363) (lf 103916399583387) (lf 974935) (lf 1204363)) (node (lf 118207768879251) (lf 15906513101) (lf 117657408552976) (lf 118207768879251)) (node (lf 2214797329) (lf 1777753) (lf 2214797329) (lf 2214797329)) (node (lf 11289920815357093109778) (lf 1071985919098699946) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 2885804043) (lf 139100906021021) (lf 136904768684216) (lf 2885804043)) (node (lf 101715631349911) (lf 1712209) (lf 138548666662936) (lf 101715631349911)) (node (lf 11275657350) (lf 977398781112287384) (lf 11275657350) (lf 11275657350)) (node (lf 12685058227) (lf 1135037413930401964) (lf 12685058227) (lf 12685058227))) (node (node (lf 5301739535) (lf 1630279) (lf 139104597409980) (lf 5301739535)) (node (lf 12550627467) (lf 941365585509941392) (lf 138550679928886) (lf 12550627467)) (node (lf 129205167022219) (lf 1827031) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107957911) (lf 67627817787443) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10403094675) (lf 15638143177) (lf 3162411) (lf 10403094675)) (node (lf 10403111055) (lf 16443482325) (lf 128657222615126) (lf 10403111055)) (node (lf 3221536782) (lf 8121098345) (lf 3221536782) (lf 3221536782)) (node (lf 101717107974297) (lf 136905641320629) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 13355786375) (lf 103366643761306) (lf 66528305946681) (lf 13355786375)) (node (lf 100615582834823) (lf 423382350740144198) (lf 136349106503696) (lf 100615582834823)) (node (lf 10805813393) (lf 66526426882073) (lf 10805813393) (lf 10805813393)) (node (lf 133603213615283) (lf 68727060930605) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476787339) (lf 1135011022429913244) (lf 8255332459) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 62127843434513) (lf 1277980) (lf 6789122479188201341064)) (node (lf 15637749927) (lf 8389369885) (lf 15637749927) (lf 15637749927)) (node (lf 12416622741) (lf 131957436268750) (lf 12416622741) (lf 12416622741))) (node (node (lf 113809185431687) (lf 113812943986823) (lf 1139544861982818492) (lf 113809185431687)) (node (lf 121508719730843) (lf 133605092909203) (lf 128655343566906) (lf 121508719730843)) (node (lf 7315365933) (lf 51683221241888) (lf 7315365933) (lf 7315365933)) (node (lf 828762948696850582) (lf 133605898215603) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161207443) (lf 129206509478091) (lf 3293509) (lf 14161207443)) (node (lf 999887088542466190) (lf 4353854988144777773126) (lf 1917034) (lf 999887088542466190)) (node (lf 401449) (lf 136904835670185) (lf 401449) (lf 401449)) (node (lf 136901614297241) (lf 139104933028021) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 11208417415) (lf 8389107771) (lf 545000433883217976) (lf 11208417415)) (node (lf 14429642899) (lf 114912858300559) (lf 102264782405656) (lf 14429642899)) (node (lf 160532187676712) (lf 136903762043093) (lf 160532187676712) (lf 160532187676712)) (node (lf 133603213598867) (lf 139104127639757) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624500363) (lf 4026990624) (lf 68727731888189) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 132505178595533) (lf 102266795671606) (lf 7969822190145161576584)) (node (lf 12416524425) (lf 121510263619740) (lf 12416524425) (lf 12416524425)) (node (lf 16443154581) (lf 62129386946608) (lf 16443154581) (lf 16443154581))) (node (node (lf 927820697673220230) (lf 117661167575174) (lf 8188248158) (lf 927820697673220230)) (node (lf 121508719730829) (lf 7852499029) (lf 138550948364346) (lf 121508719730829)) (node (lf 12685025453) (lf 7718396003) (lf 12685025453) (lf 12685025453)) (node (lf 3825655861) (lf 133605831098546) (lf 3825655861) (lf 3825655861))) (node (node (lf 86321931657363) (lf 128656552321162) (lf 3318163) (lf 86321931657363)) (node (lf 122056126677134) (lf 119311441748167) (lf 2064508) (lf 122056126677134)) (node (lf 7583703085) (lf 131407546245347) (lf 7583703085) (lf 7583703085)) (node (lf 1116994424628740264) (lf 1135043461982617780) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 92919001325703) (lf 103916399665309) (lf 136904835801273) (lf 92919001325703)) (node (lf 14429905047) (lf 8781587041621250719886) (lf 128653061865496) (lf 14429905047)) (node (lf 12081004712) (lf 136903762043033) (lf 12081004712) (lf 12081004712)) (node (lf 1482805) (lf 139104396091565) (lf 1482805) (lf 1482805))) (node (node (lf 112710479126669) (lf 1679561) (lf 139104664527037) (lf 112710479126669)) (node (lf 10537361547) (lf 132505178595473) (lf 128655075131446) (lf 10537361547)) (node (lf 7181131819) (lf 778327) (lf 7181131819) (lf 7181131819)) (node (lf 531455546046693414) (lf 1085498367919390896) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 7674638256168252850316) (lf 13490512009) (lf 3350935) (lf 7674638256168252850316)) (node (lf 10805797007) (lf 14295916693) (lf 131955220676686) (lf 10805797007)) (node (lf 15906218125) (lf 64878166163526) (lf 15906218125) (lf 15906218125)) (node (lf 66524279136281) (lf 68727597867061) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1237015) (lf 14832738507) (lf 85771570872336) (lf 1237015)) (node (lf 2214830097) (lf 999917878962176198) (lf 138554572243056) (lf 2214830097)) (node (lf 131953275011240) (lf 1071986469458690250) (lf 131953275011240) (lf 131953275011240)) (node (lf 549472143847866394) (lf 8121147447) (lf 549472143847866394) (lf 549472143847866394))))) (node (node (node (node (lf 9799024774) (lf 102816351084699) (lf 974903) (lf 9799024774)) (node (lf 10268893319) (lf 15906611405) (lf 1179664) (lf 10268893319)) (node (lf 270361) (lf 5973401685) (lf 270361) (lf 270361)) (node (lf 102816619602099) (lf 1941613) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5033517067) (lf 139100905971869) (lf 8389615731) (lf 5033517067)) (node (lf 119307817394327) (lf 5436465225) (lf 100066027552796) (lf 119307817394327)) (node (lf 11879653543) (lf 1117012018828214424) (lf 11879653543) (lf 11879653543)) (node (lf 12148170901) (lf 16175194347) (lf 12148170901) (lf 12148170901))) (node (node (lf 9731956875) (lf 47834058006599) (lf 139104597278908) (lf 9731956875)) (node (lf 837755303000948874) (lf 1728595) (lf 113262180548666) (lf 837755303000948874)) (node (lf 102266125508746) (lf 1827023) (lf 102266125508746) (lf 102266125508746)) (node (lf 828762948696850582) (lf 134706483716307) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 12013707411) (lf 14564270217) (lf 3162419) (lf 12013707411)) (node (lf 14966546575) (lf 14832803989) (lf 131955757547606) (lf 14966546575)) (node (lf 2818883598) (lf 8121032745) (lf 2818883598) (lf 2818883598)) (node (lf 136901614297269) (lf 139104664576213) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 10134610055) (lf 102816283967642) (lf 66527500640313) (lf 10134610055)) (node (lf 118207768879239) (lf 423382350740144142) (lf 138548129792016) (lf 118207768879239)) (node (lf 10805780625) (lf 8120901717) (lf 10805780625) (lf 10805780625)) (node (lf 102816619585683) (lf 139104396091627) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624270987) (lf 1135011022429847708) (lf 8255332411) (lf 13624270987)) (node (lf 7969714099905612644488) (lf 7583965261) (lf 131951865233436) (lf 7969714099905612644488)) (node (lf 12416589993) (lf 139103053717661) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 62129655578704) (lf 16443187381) (lf 16443187381))) (node (node (lf 13892722831) (lf 118210990497927) (lf 1007735) (lf 13892722831)) (node (lf 121508719763613) (lf 117661972979858) (lf 131953878499386) (lf 121508719763613)) (node (lf 11879686315) (lf 51683221176352) (lf 11879686315) (lf 11879686315)) (node (lf 101167352037526) (lf 134156727894226) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12013756563) (lf 113813212455051) (lf 3342661) (lf 12013756563)) (node (lf 122056529363094) (lf 4353854988144777773078) (lf 1966192) (lf 122056529363094)) (node (lf 401425) (lf 131957033337000) (lf 401425) (lf 401425)) (node (lf 136901614280857) (lf 1135043461982863540) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 13355901063) (lf 8389107765) (lf 545000433077911608) (lf 13355901063)) (node (lf 118209782145171) (lf 131405532684431) (lf 113259898847256) (lf 118209782145171)) (node (lf 1417385) (lf 119311441764505) (lf 1417385) (lf 1417385)) (node (lf 837769598330101906) (lf 139104127639725) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 7453250302387237781643) (lf 4026925088) (lf 563017031416119388) (lf 7453250302387237781643)) (node (lf 7969822190145161560200) (lf 114912858316945) (lf 113261912113206) (lf 7969822190145161560200)) (node (lf 15637881001) (lf 138553297895580) (lf 15637881001) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 132507057856721) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 6493974569610265067656) (lf 14027399367) (lf 1958111) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 14564368595) (lf 117661569302606) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 1917155) (lf 15906250925) (lf 15906250925)) (node (lf 3825655849) (lf 2007157) (lf 3825655849) (lf 3825655849))) (node (node (lf 99516339658901) (lf 6241755211) (lf 3309941) (lf 99516339658901)) (node (lf 1318945) (lf 119311441748119) (lf 138554169589866) (lf 1318945)) (node (lf 7583703081) (lf 130307900334283) (lf 7583703081) (lf 7583703081)) (node (lf 1116994424494424216) (lf 8121147507) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 92919001391241) (lf 139100906021045) (lf 136905574121688) (lf 92919001391241)) (node (lf 118209782145159) (lf 8781650092566125297806) (lf 131951596797976) (lf 118209782145159)) (node (lf 1368103) (lf 136903762026649) (lf 1368103) (lf 1368103)) (node (lf 7852171315) (lf 132507057627309) (lf 7852171315) (lf 7852171315))) (node (node (lf 112711552868493) (lf 1745097) (lf 139104664395965) (lf 112711552868493)) (node (lf 12550643867) (lf 132505178579089) (lf 131953610063926) (lf 12550643867)) (node (lf 10994736881380184383498) (lf 778319) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 531455546046693398) (lf 1085498367650955440) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 7674638256168252833928) (lf 14564335817) (lf 3178789) (lf 7674638256168252833928)) (node (lf 14966595739) (lf 14832836821) (lf 136353267253326) (lf 14966595739)) (node (lf 8707709976289488486540) (lf 64878166163494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120639541) (lf 13724936101522781667380) (lf 8120639541) (lf 8120639541))) (node (node (lf 47832447000599) (lf 15906480331) (lf 100065222246416) (lf 47832447000599)) (node (lf 2214830097) (lf 999917878962176150) (lf 136355683172466) (lf 2214830097)) (node (lf 131953275011216) (lf 1071986469458690218) (lf 131953275011216) (lf 131953275011216)) (node (lf 549472143847800858) (lf 974963) (lf 549472143847800858) (lf 549472143847800858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e2282c25f0485 0x4841b0450782de 0x142e10982368a13 0x143627d8313093d) (w 0xc9a287c2b7053d 0xc6c121451184be 0xd941fc84108637 0x145609481ca8a27)) (q (w 0x76c0de451783a2 0x146e0e981ca8a33 0xa8428ec27b0a09 0xadc15d82428a3f) (w 0xaee0c881ca856f 0x8e2290c1910411 0x4141a8452382e2 0x23c18045258566))) (q (q (w 0x149e21884ca811f 0x13aa294c33d09c5 0x130a295c3f9080a 0x12e2296c3fb0812) (w 0x14b629684eb07fa 0x130a28fc51f0545 0xed2297c3f9080e 0x8e41a8840f881e)) (q (w 0x14ce0ca80068a63 0x3d2233c47908cd 0x8541194535813a 0x14e60d783f48a6f) (w 0x14ee12b825f0601 0xee229ec1a3032d 0xc74212453f871e 0x14a404580ee8a83)))) (q (q (q (w 0x2f400345438676 0x8ec22e846e8a8b 0xc5c18d454788c6 0x1c02884d88637) (w 0x12e418484c28a93 0x15360f681ca8a97 0x3142a7c05101e1 0x154e06280068aa3)) (q (w 0x11840c2845b08d1 0x1186235823a88b7 0x11a626483fb09a5 0x117608a845d08c5) (w 0x30c231c08101dd 0x15561f0842288d7 0x155e10580310411 0x1a2acc02d041d))) (q (q (w 0xf422adc0c50186 0xf8420f455d87c2 0x15861cd83bc8abf 0x6c417380d300f5) (w 0x149e29384ec8363 0x158e10a82130965 0xdc22b2c1a700f5 0x159e1de83bb04c2)) (q (w 0x15a620283ff09d1 0x15ae041818f0395 0x15b612f8265077d 0x15be0a8815b0701) (w 0x3ba2b8c07f0381 0x7d22b9c08b0216 0x8d22bac1170236 0x141c24345778202))))) (q (q (q (q (w 0x15e619f84d9009e 0x82a2bdc1210975 0x5222bec1a30356 0x15fe105820f02a2) (w 0x16062ad804b090d 0x58a2c1c2e300f5 0x95c12a458582de 0x16261c4843a8b0f)) (q (w 0xa7a2c5c0170541 0x8d22c3c2a30b0e 0x163e105858d8422 0x128a2c8c1690471) (w 0x13622c9c1d903b6 0xae41214595867e 0x166602980f28b2f 0x166e016802f0709))) (q (q (w 0xdfa2cec1db0471 0x4840de459f871e 0x168e1c784428b43 0xd942d2c1710769) (w 0x16a602181628b4f 0x5922d5c3870765 0xae415045ad8242 0x16be10882368573)) (q (w 0x165414580530a91 0x16ce17284488b63 0x1052239c47908e5 0x11e423845b587ae) (w 0x5c40b7848a88e3 0x16e619d84588b6f 0xeca2ddc24b0601 0x145409243898712)))) (q (q (q (w 0x16f61b284128a2b 0xc0a2dfc03101e1 0x90a2e0c0150032 0x6418045c385be) (w 0xef409983708b8b 0x94418145c78772 0x172e08b81f68b93 0x104a2e6c2d90485)) (q (w 0x45c0bf45cf87b2 0xd941d8417f8302 0xec60d181f28303 0x107c211813706dd) (w 0x174e28a81d08ba3 0x24c07785d580de 0x17662da83d28baf 0x10fe21f81b307e9))) (q (q (w 0x7422edc04701e1 0x5cc0b245dd8322 0x17860c8820e8bbf 0x10e22a3c5470229) (w 0xb8422145e387ae 0x179e1f084428bcb 0x16dc1d4816f0905 0xcdc12083388bd3)) (q (w 0xce61598350866f 0xf3a047c31b011d 0xc2c1a645eb85ca 0xc6420f45ed88a2) (w 0x4dc21145ef86da 0x116c08a45f1883e 0x16a0cfc19f078a 0xf521e2c2830512)))))) (q (q (q (q (q (w 0xfdc22a445b8322 0x6a41e583f08be7 0x3412e80228beb 0x6cc10445f7826a) (w 0xc4c20b45f98352 0x2401145fb86ca 0x11522fec05f00ba 0x43c07945ff87f2)) (q (w 0x180e0c883d08c03 0xbc2302c2a9075d 0x43c075460780fe 0x5142f04609808e) (w 0x1836196834c8c17 0x183e09181e9039d 0x1152237c46f0475 0xeac22c46118856))) (q (q (w 0x2a605480568c27 0x116230ac05101e9 0x514299461786ea 0xbf400b82fe8c33) (w 0x1876083834c8c37 0xbf230fc1010699 0xeca30dc61b04a6 0x5409246218552)) (q (w 0x18960e481cb0c47 0x7240e581190c45 0x189e1d384588c47 0x72a314c2a90695) (w 0x6241e8462b80da 0x101c22a462d87ca 0x18c620d81ca8c5f 0xf4a319c12d06dd)))) (q (q (q (w 0x8ea31ac3e50312 0x3e411a423b88da 0x11b615f83bc81f3 0x171a31bc24906b9) (w 0xe2c1d74639874e 0xdf401a8272875f 0xd8c1dd463b86fe 0x3bc01580f28c7b)) (q (w 0x3d2320c4570c7f 0x78c11a464380aa 0x191e12282908c8b 0x722324c1d90471) (w 0x1162325c1cb002a 0x19c2b2464d868e 0x10fe172843e8acb 0x183a2e4c3430b91))) (q (q (w 0xcf4178460f811a 0x194619f83508c9f 0x1152303c30b0c0d 0x117c08a46538812) (w 0x117e23c8464822b 0x17d211dc4750475 0xff428c446585b6 0x11e61fc85fa88eb)) (q (w 0x14f228cc4090c0d 0x2c09241c5838a 0xb3c03983d08beb 0xa1c1de45fb879e) (w 0x195601881488c0f 0x195e001806d0ba5 0x196600280710afd 0x171a32dc215046d))))) (q (q (q (q (w 0xb642f5465d8736 0xf4416d83d48bd7 0xa6401782748cbf 0x56c1d146618542) (w 0x2fc1054663888e 0x26404980068ccb 0x19a603682ce8ccf 0x8da335c02d0291)) (q (w 0x16441de466d8436 0x19c600180c68cdf 0x19ce0c980930395 0x15fa28dc1830a35) (w 0xea422c46758322 0x19e602580f28cef 0x8e21ecc3d90a25 0xe2c2a3467b83a6))) (q (q (w 0x40c11c438d871a 0x198e33184428a8f 0xbfa32bc0730cad 0x90a33ec3450116) (w 0x116233fc32f0662 0xb7c2f24681868a 0xbf403682d08bcb 0xd1418046838602)) (q (w 0x96c12b83b88d0b 0xef413083ba84af 0x1a2604583008d0f 0xf7a345c1e50395) (w 0xf3a0d0c4170342 0x10421efc3e70596 0x24418041a18342 0x1a361f483d08823)))) (q (q (q (w 0x9de13c82770519 0xbb417880630591 0xa361d3853e80c7 0x522164c2a906a1) (w 0x188a178c20f0446 0x66229fc3f50a72 0x1a3e1068623834a 0xa32348c25705f9)) (q (w 0x83a349c25f04ca 0x1a4c34846958a66 0xf42348c3a7071e 0x111234bc3e9031a) (w 0x30410643c7878e 0xf1c31d4699828a 0x1a6e03781ca878f 0x8ca32cc0730cb1))) (q (q (w 0xf6c1c681e102ee 0x78621d843907ba 0x7221c6c1430419 0xaa41a743db8322) (w 0x10ee127830087bb 0x66a34ec39b0885 0x1a7e0e881cf0346 0x3d418080430c8d)) (q (w 0x1a861b482428c8f 0x1a8e18c83150485 0xc1e19583070695 0x1a96190831f0485) (w 0x141616f82830a09 0x1a9e1cb82230891 0x1aa6106806f0331 0x108a355c18f03a1))))))) (q (q (q (q (q (q (w 0x7ac21246ad83ce 0x1ac61d084488d5f 0x1ab2318c63107a1 0x50c10446ad87ca) (w 0x5e41e046b38322 0x1ade1d684588d6b 0x82a35cc15b088d 0x6341e946bb8322)) (q (w 0xec02b46bd87ca 0x111411283348d7f 0x1112360c3e10bce 0x64431246c3873a) (w 0x1b1e099836e8d8b 0x90a364c3910485 0xfac2e846cb84da 0x6cc10546cd847e))) (q (q (w 0x1a4c2f283228d9f 0x8fc19a4323871e 0x5d40bb845c8da3 0x5de13e85c282eb) (w 0xbfa22ec25b0531 0x143a369c2cd012e 0xad42cb450f84da 0x165e16682fe856b)) (q (w 0xe3c34985e50485 0x1b5601980f08d27 0x65a330c24b0cc1 0x65410746d7834a) (w 0x173613e85cc8db3 0x68236dc2d705a1 0x11620d0c23b08ee 0x9041d1423b8686)))) (q (q (q (w 0x1a2618d868888ef 0x3ba36ec52b08a9 0x1f40df46df8126 0xfce17083f2837f) (w 0x66a370c1b30841 0x1b8e0e481cf0126 0x3ca372c08901e5 0x1b400346e7809e)) (q (w 0x3d2375c0150dd3 0x94418046ed8136 0x1bc609d81628ddf 0x14c2379c1e30985) (w 0xb5c28f46f58552 0x147e2e482510602 0x162237bc145041d 0x5c411b45898852))) (q (q (w 0x77c10b82348df3 0x85e15f856083bf 0xf3a2b0c3470541 0x83237dc2e105ae) (w 0x5bc32d46fd844a 0xb3a380c1090dff 0x694223470385ae 0x1c1e1a386128e0b)) (q (w 0x1942334c2d70cd1 0x9fc13947098556 0x17f2385c38506fe 0x9a602f813904d2) (w 0x17f60c683e507a1 0x1c3607980130601 0x1c3e106806f0411 0xa6a388c1550779))))) (q (q (q (q (w 0x19da389c251009a 0x6a40cc47158676 0xbf437583008e2f 0x1ac00780068dd7) (w 0x1c6e0ec82348e33 0x1b6c180471d8426 0x1c8603580068e3f 0x94a1aac35506c1)) (q (w 0xc0c17f836184b2 0x26c04a80068e47 0x3b403885448e4b 0x12b4027808b0cfa) (w 0x41c08084870936 0x1c42d845458212 0xc7407982ff0e4f 0x126c279808b0a86))) (q (q (w 0x14a419d81d903b6 0x132c38e84ac8a87 0x1c942ad849b017a 0x15e407980f10116) (w 0xbe437345798676 0x15e40848545090e 0x126a2a2c33b04a2 0x22c2bc871d820e)) (q (w 0x1c9c18145798136 0x15142bc80f301de 0x14a42ca833b0a86 0x16c402985d48a87) (w 0xcec04e80f301de 0x12ea2a2c5290b2a 0x142a2a1c5450a86 0xb5c180454581fa)))) (q (q (q (w 0x16aa16bc2510b92 0x25407742ad855a 0x48422983548af3 0x4a40cd81ca86ab) (w 0x114e34f81250232 0x4f4228821303fd 0x16e405c83ab09da 0x31405e84ad0996)) (q (w 0xcec30941ff800e 0xf54278445189da 0x11441b9835506ae 0x174c18182450976) (w 0x36c0ff806f00e2 0x16220ffc33b0a86 0x132a1aac32d0436 0x12b405f84518cb6))) (q (q (w 0xd560b880f706aa 0xf5c1f0851309e5 0x32406584470b13 0x16ae14383348193) (w 0x80c2dcc447088a 0x31c2c485d587a2 0x13bc1aa84f50192 0x184c1d484ed06ae)) (q (w 0xc00082d10a3e 0xc0418285c905ae 0x150c06d81ff04a2 0x117c08a40c98676) (w 0x7fe0b8864881b7 0x12ea128c36306bd 0x7fc19d80c90a6a 0x22c24d854301ee)))))) (q (q (q (q (q (w 0x326064833b01ea 0x13ba1aac1a90889 0xc02064c0c90e2a 0x16521afc26504b6) (w 0x4f40fd40c98192 0xbfc009836083f7 0x4434f43618606 0x5c40b1445388a6)) (q (w 0x174c2d684ba88bf 0x16c4243807302e6 0x14c027804309de 0x165414b83030752) (w 0x150c06480e10676 0x1982064c33b08b2 0x82a070c23d0a76 0x14050429785e2))) (q (q (w 0x47c0b040a18002 0x150e09d85a885e3 0x73c0e480990e41 0x32606485288b13) (w 0x9361d4824d0571 0xae60408087000d 0x1b22294c16f046d 0x96412a45a98ada)) (q (w 0x16c61f086028b5b 0x65a330c3690771 0x9f40d283830402 0x1b261ca8443088a) (w 0x1cc36486a30bf5 0x1bec1f083d1079e 0xe5c11184448d93 0x17c429e81a3023a)))) (q (q (q (w 0xf3c03986c90846 0xe12364c3e107a2 0x17ea38ac37f04fe 0x1bec22c872185e6) (w 0xaa42414727879e 0x19a2394c3b50566 0x10c07a872b8136 0x117c25f812102ce)) (q (w 0xf3c39580f50086 0x81c30c872708ae 0xdbc08c81970276 0xf441e7807304ca) (w 0x136430284ee82cf 0x1c9e06c82308c0b 0x13ba302c3870c09 0x1cae18284d90592))) (q (q (w 0x9f4140872701ee 0x165403c86050706 0x1b2410685fb063a 0x4640cb811706c6) (w 0xeac1e8807306de 0x1bec13282430e2a 0xeac3954079879e 0x99412181670e2a)) (q (w 0x42424542818df6 0x1c02585b70e52 0x17ec17b80f30056 0xf441e780730df6) (w 0x115c1b1828101ee 0x59c38a80790756 0x32437d82650486 0x59e20385a080f3))))) (q (q (q (q (w 0x1494077858101e5 0xaa41a880f70936 0x59c29e84b7097e 0xc7417b82f30c26) (w 0x10840e980c90bf6 0xf3c039818300f2 0x1e637d830507a2 0x1bec03c87210c4d)) (q (w 0xe4c1bf4079879e 0x10242714167874e 0xd1c13942818976 0x56c1c2820d0066) (w 0x4740a1871506fe 0x108c29e85f10346 0xf3c03c83d100e6 0x22c0f9438588b2))) (q (q (w 0x50c0b385d106be 0x108c0d1811d0a7a 0xf441e780730be2 0xe1422b8079083e) (w 0x59c2e8823f0bf6 0x14f40d1811d0286 0x1cc03c84230be2 0x166203cc3d1079e)) (q (w 0x3141064385868e 0x165616c82d08a4b 0x166622282e507e1 0x197c29c45a18892) (w 0xa141d2453987a2 0x3d21d2c3bb077e 0x173a302c0810186 0xaac1a745cf86ca)))) (q (q (q (w 0x1c8605580f28e2b 0x1a9a393c1ab0411 0x166611183970b32 0xb3a394c10f0cf1) (w 0x111c1e9872b85b2 0x16cc1f8472d868a 0x1ae635c84428b67 0xfba393c1a30e4d)) (q (w 0xacc26e43ef8b66 0x1c8437545b38556 0x1c0e880190022 0xd1401880c3040e) (w 0x2742e9472f8112 0x13cc189849a8e63 0x1cd61c783ba8e67 0x1c8a2bcc0bb0af1))) (q (q (w 0x6438f4723859a 0x12c00345c18b82 0x13d239bc0470e3f 0x83239cc4ad065a) (w 0x1cee06280f1005a 0x82a39ec3a706ad 0x111238cc0f10e32 0x114148473f87c2)) (q (w 0x1c6639d87188e83 0x7405a85830159 0xa1c1d1401d810e 0x160e10f82088747) (w 0x1cee061808101d5 0x111a3a1c07f0c9d 0xb0a1d1c4450746 0xa161428261076e)))))))) (q (q (q (q (q (q (q (w 0xb9433f82830669 0x108c13286328587 0x5c40c043b78842 0x1d161e483588303) (w 0xb0e22282c30891 0x11121b8c3710781 0x18723a3c3ed043e 0xe3c22247498192)) (q (w 0x17b608385ec8e97 0x94a3a6c2c10485 0x1a0e16886830006 0x72a3a7c6a30e05) (w 0x119c08a47518a72 0xa6c22b829c822b 0x8b408d822e8537 0x8be1d4836e845b))) (q (q (w 0x128a14ec1070c91 0x1262233c3090616 0x1cc0cd44998626 0x13aa324c1a90796) (w 0x186a233c4670932 0xf5224cc2fd04b6 0xb842d4475386ae 0x16a621283a50842)) (q (w 0xe923aac55b0a69 0x62c105475786d6 0x92432747598186 0x9ac01381628eb7) (w 0xe2c183846108e2 0xa3c14882470766 0x12da013c2a9067e 0x8da123c4bf0552)))) (q (q (q (w 0xbdc334426b8202 0xbde0388594851f 0x1c4a183c3450a69 0xd0c16b438b8686) (w 0x11c6043872885af 0x166229ac3a70e69 0xcf428c45958236 0x14661a28688867b)) (q (w 0x1832070c34301c1 0x46400e45998202 0x19a608b8756803b 0x191a176c34105d9) (w 0xcfc1ee4647868a 0xb2619f82c887bb 0x1d5200ec0030039 0x109c2f94689868a))) (q (q (w 0xcfe19f84548e27 0x147a394c1070c89 0xfd41e8451f8686 0x433843f58cbe) (w 0x1cd61a386768ce3 0x1d5627082ab091d 0x4923abc27b04e5 0xbb23aec19b0006)) (q (w 0x3c0e742ed8492 0x1d8605d86de8ebf 0x140a3b1c07107a9 0x1a6c36f476586ca) (w 0x17ac2fd47678126 0x1dae04480ee8ed3 0xdfc1be8035028d 0x936029824c8edb))))) (q (q (q (q (w 0x1dbe21081a90395 0x111a3b8c36509fd 0x24c34d47738456 0x413885868d37) (w 0x16d62da84468b0f 0x82a3bac0690415 0x2440e546558caa 0x1de60c885388eef)) (q (w 0x1b0a3bdc39d0891 0x8221f7c39d07de 0x49c1ed477d82a6 0x61c08e477f8d8a) (w 0xb7416d81b68f03 0xdbc130845c836f 0x11761ac838285bb 0x6441ed80150395))) (q (q (w 0x1e0e3c081ca87b7 0xfc200ac0150246 0xfc61d185a108ee 0x109223bc0110ebd) (w 0x83a3afc26104be 0xfcc212478580d2 0x7742b843f38842 0x79c0f5811c8f0f)) (q (w 0x1e2e10f820a8f13 0x108a367c6cf0c05 0x264003478d83e6 0x196632c83d28f1f) (w 0xeec1df839b0589 0x1e4e09084b68f23 0x1e56210843d0775 0x167a3cbc3e10841)))) (q (q (q (w 0x10b4266459f874e 0x3ec23d4799885e 0x48426140fb81fe 0x1e6e064845481ff) (w 0x73a3cec13b02c1 0x4bc0be479f802a 0x164098817c8f43 0x7c408e405980ba)) (q (w 0x1e8e0c883d282fb 0x172a3d2c2490521 0x55c02e45cb8236 0xd2421c47a782ba) (w 0x1c6638c80ee8f53 0xabc1d747ab817e 0x594012813e855f 0x2ec231402582c2))) (q (q (w 0xebe05e85da827f 0xb3a231c26d0701 0x178a3d6c3d50cbe 0x8a408e45e38652) (w 0x1a1c33f47af844e 0x12e23d8c39d0892 0x1a9421244b9880e 0x1ece0f8839b06d6)) (q (w 0x111a272c43109c9 0x5c432d47b587c2 0x14dc0dd81608f6f 0x15b4143824282c3) (w 0x9a41e041bb877a 0x14de1f582b484d3 0x111a0cbc073032d 0xe9c1de47b987ce)))))) (q (q (q (q (q (w 0x6ea3dec38f0f77 0x182438f41bb85be 0x55c1c0471f81d6 0xe7c3504157829e) (w 0x1d321cfc3bd077e 0x1d361cf86a1857e 0x1efe064856908a9 0x1f060d781ab0889)) (q (w 0x13a23e1c6870585 0x32436e44e987ee 0x1e5c13286c68dbb 0x99433f46c78aaa) (w 0x1f162aa87970f6a 0x46c1f681a50745 0x1f260b885ae8f8f 0x1a3e5c3650769))) (q (q (w 0x5c437a47cd8056 0xd6e1ad81648deb 0xeea3e7c04502c5 0x76c11a45a98b52) (w 0x1f4e21484ec8fa3 0x13fa3eac42709e1 0x11d23ebc3fb0802 0x5bc2ce47d98306)) (q (w 0x83c0a882308fb7 0xc2430647dd8416 0x1f7e0a9820c8c1b 0xe641c047e182b6) (w 0x1f8e1ee84be8733 0x130620484010981 0x1e2284c2490a11 0x136203cc3cb079a)))) (q (q (q (w 0x3dc1a384870e2a 0x1f9635284228797 0x12b21e5c10f0795 0xf2e08583cb065a) (w 0x43c3aa8739069d 0x42c07b83cb068e 0xe660a183988797 0x16cc24182a90915)) (q (w 0x1d563ea84f48b67 0xc142cc47d58322 0xb7c13283248fcf 0x124a3f4c4230842) (w 0x108a2c9c5930de6 0x17ea379c3ed03de 0x16ac39f47eb87c2 0xe5423145ab8f6a))) (q (q (w 0x161609d858488c7 0xf843f6c5f10239 0x1b2e365837c8fdf 0x832059c07b0165) (w 0x5ec08e47f18de2 0x4723fac1790fe7 0x1df23fbc1e903ca 0x1fdc0e5477d8446)) (q (w 0x46c0a986a88ff3 0x140a4870e8d53 0x1aa41d183ed0332 0x195632a82088d53) (w 0x18823fdc2230719 0x88c3ef462182e2 0x1ff61ca86a48fbf 0x17c418f85fb06ae))))) (q (q (q (q (w 0x1ffe1f0818d023a 0x1435286f30331 0x83435481490736 0x16cc1a846a98fbe) (w 0x17c43d983051003 0x1ece10f843d023a 0x16cc2db83b309dd 0xe1c3d986a9071e)) (q (w 0xbac3ef87ff0fbe 0x1aa62d9834e8767 0x53c19a8283077a 0x1114106832905ca) (w 0x1ece22b82230892 0x4741a683050be1 0x1d1c1f085e70652 0x13b421684549007))) (q (q (w 0x1306260880589e2 0x9f4403c35906f9 0x112422282e5066a 0xd641bf480988ae) (w 0x130440482011017 0xecc3d9880308ae 0x1ece0b787ce8767 0x4ec26c8803890e)) (q (w 0xd1c07b83b3041e 0x43c06f810b0796 0xfac3e1839e8767 0x1f7c10686c3029e) (w 0x1dea1cfc4570446 0x1f6c24348098446 0x203e27984bb101b 0x204624681db08fd)))) (q (q (q (w 0x204e11b823502de 0xecc07b810f101d 0x7b4046879e8767 0xc843c888008f3f) (w 0x49c0968425060a 0x203e0f684571003 0x1124194839f0d51 0xe7e40787810fbe)) (q (w 0xe7c11188010239 0x73c0c381ed08ae 0x37c071810f0396 0xf2c1a380f703da) (w 0x514003439f8766 0x15b405943f187e2 0x4b41f88791047e 0x47400a812b024e))) (q (q (w 0x115c10685a10fbe 0x72c0c381910ad6 0x16dc11b4015839e 0x804402880b071e) (w 0x6443eb80150422 0x168200ac4570396 0x82c08e81910fbe 0x7a40f2811d0446)) (q (w 0x37c071810f002a 0xf2c1a380f70216 0x1ea00ac39f0766 0x13f2032c06505d2) (w 0x8e2059c4af0436 0x5427140df8b6e 0xafc19a4015868a 0xe7440482e5077a))))))) (q (q (q (q (q (q (w 0x38e0bc84570d86 0x49e1a3834509ad 0x1fe2174c7d508a9 0x1514256439f8f02) (w 0x132c085848702de 0x1f4200ac10f002a 0x8a43bd43b38426 0xfc621584f48797)) (q (w 0x12b226bc52708a9 0x74c0e7450b8a16 0x15b63e187bc8a8b 0x6441ed8557000d) (w 0x1aa63be811c8aaf 0x1dee3de81790239 0x16ae2aa831f0b55 0x1a21ac4350469))) (q (q (w 0x10b4278477d87b6 0x148c059442d89da 0xb8c2b240b3846a 0x1e2a2b2c0b5015a) (w 0x14ca3c5c11d0f02 0x15923c8c20b0d32 0x23432581cf0016 0x1f0e108815e8c97)) (q (w 0x133a3eac36b0849 0x2b2308c4fd0c22 0xcc4358407780ee 0x2c03b46b18452) (w 0x23430781cf023a 0x2361b5854080ef 0x1aca2a0c00104a5 0x1ec407147df8446)))) (q (q (q (w 0x6443fc40e388ae 0xe5c114873e8f63 0x7940c487769003 0x1a1c0bd877a9017) (w 0x85a3bdc67f0582 0xd1c26c421788ae 0x19b6080866c901f 0x2fc34c82b901d5)) (q (w 0x205633684ac8d33 0x115421484ed0d32 0x132c14084f50086 0x7e00f80ac902f) (w 0x115240cc12108e9 0xaac3d2481b8502 0x1a640258790903b 0x121c40a8791817e))) (q (q (w 0x1d5421484ed103a 0x206c27184cb09ea 0x205600a8817101e 0x1fc240bc0c504e5) (w 0x188427747f1817e 0x1cb41c387ff073a 0x138a40ec3e10e7e 0xa1420f481f8ca6)) (q (w 0x1ffc1d087a70d4a 0x1cec1f0873f0e5a 0xe86216881e850b 0x1e74385c4570e15) (w 0x1e9e06283590242 0x83407581450571 0x10c14283a10f4e 0x6fa1d0c045090e))))) (q (q (q (q (w 0x2fc10580eb0306 0x76c11c8101095a 0x5414083a109e6 0x6fe021880f068e) (w 0x17c435481951039 0x1ed414386a50de6 0x115421683e10e7e 0xde43ff82088743)) (q (w 0x1aa639f86c9072e 0x1d1e3a387fd0de5 0x156c08e81f10039 0x664104820b0286) (w 0x15234cc73b0d32 0xc03381f1003e 0x1fec0cc8145023a 0x39c074820b041a))) (q (q (w 0xe8435487470d32 0x1fc4256401f8502 0x13cc0ed82390202 0x203c25d81bf003e) (w 0x11f200fc015068e 0x37c033c1010212 0x2fc2d581d3050a 0x1cb43ff86c30fc2)) (q (w 0xf841a380150e76 0x1f843ff40df8e7e 0x1cfc06f80e70416 0x39e1aa85a081bf) (w 0xe5435286f30fd9 0x3a61f0873f072e 0x7e40a801f0995 0x7b42b585570ad1)))) (q (q (q (w 0xa163258006837f 0x155c1aac75508a9 0xe860f6856b037e 0x155e0c883570ea1) (w 0x1a66106854301d5 0x13a63eb84e909d5 0x2242ab875508aa 0x155e35987b089d7)) (q (w 0x224275835586aa 0x224275855709d2 0x6fc40243a18742 0x1eb2275c3a101be) (w 0x82c06186a986ae 0x13a4402872d8322 0xa12275c4eb0e5a 0xa162b580bf018a))) (q (q (w 0x1fec0a2879f000d 0x7b42b58285041a 0x1cee27580150742 0xe7c0f482850d31) (w 0x13ac39d85570b2a 0xa1600a83a10112 0x16aa1d0c46908a9 0x100426884698f8a)) (q (w 0x13ae1d081ed09ae 0xd1400f82850995 0xa160f887d4803f 0xf960f783e50845) (w 0xe4622b839108d9 0xa941a584330829 0xd2e20b8363077e 0x13d21dfc4090971)))))) (q (q (q (q (q (w 0x11b640d84338fa6 0x11b406f84c109c5 0x149c1df845481bf 0x115206fc0df096a) (w 0xc2420b43bf8a5a 0xefa25cc1db08db 0x60c40c44c18866 0x13cc24380e30caa)) (q (w 0x5a426084ef0976 0x14b426b816f02e2 0x142206fc01f01be 0x205c1c044c18812) (w 0x115c0a18393041a 0x6dc1674393868e 0x63435e820b00e2 0xa1408e41b783de))) (q (q (w 0x121c1c883930d4a 0x206c3aa81b709de 0x6de0b7817102d2 0x12b21c9c17109dd) (w 0x121c3c883090b32 0x1d5427a84e309e6 0x7c0b781b7077e 0xb0a0dbc0df002a)) (q (w 0x14d43de838f04c2 0x5a40db839304c3 0x37e26580df003e 0x192c23b80bf01d5) (w 0x7b433481cf024a 0x20120dbc08908ae 0x1cb40db84e30fae 0x1afc03b41b782d2)))) (q (q (q (w 0x49432584770016 0x115c0f68669039e 0x6dc24085270742 0xe4c044816f02d2) (w 0x2e00a801f01be 0x155c3aa81bf08a9 0x2241aa40778112 0x2242ab807709d2)) (q (w 0x2e06f800b0996 0x63c00380c50e3d 0x38c1cf87f90c1e 0x1f5a03bc089090a) (w 0x1cb403b8805037e 0x13aa03bc16f02d2 0xe4c03b84e30a4e 0x5400f80df0016))) (q (q (w 0x5a4005839304c2 0x1092005c345003e 0x7e1da836302fa 0xae428e8145006d) (w 0xf402180eb00b2 0x7c18f86a5004e 0x87411b8109090e 0x19b425680bf0442)) (q (w 0x1f4c214880f0552 0x115427a84ef0422 0x12b200fc39309c6 0x844110802784d6) (w 0x121c0848528806f 0x7c41b585a902f6 0x108a01ec457023a 0x7bc0d984ad0fce))))) (q (q (q (q (w 0x84401b803d043a 0x11c054403d89ea 0x9cc21180c50c12 0x5643a6856f07c6) (w 0x115c1c886a5068e 0x7bc0d9842280b3 0x1a941428059023a 0x13d43e984870722)) (q (w 0x5a40b784550eaa 0x13ca00fc01f007a 0x16625d803d83b6 0x1de25b81db09bd) (w 0xe4c054c0590465 0x84405440df8422 0x164184834a81c7 0x5a422a84e309e6))) (q (q (w 0x37c07184f508ae 0xa040058015003e 0x844013401f8996 0x4043e84027844a) (w 0xdac0f8879481bf 0x38e0b4811d08ae 0x84425680590aed 0x9c1c980e3044a)) (q (w 0x2c265821f0446 0x1a00fc345003e 0x72a013c5b70c12 0x7b404480e385d2) (w 0x8841cf41b7803e 0xdc1cf41bf8112 0x7a407140378112 0x183201bc089006e)))) (q (q (q (w 0x13f427384fb0202 0x159a071c171095e 0x6fc071839f02b6 0x38e0b4808908ae) (w 0x9c1d2859b0e15 0x804096835901d6 0x15ac0e780bf0322 0x7a430782310ff2)) (q (w 0x5a40718119022e 0x6dc1a38089006e 0x7c005801508ae 0x73c0958564804f) (w 0x22408e87f903d2 0x9c10f82250446 0x132c00f800b002a 0x1014271400b868a))) (q (q (w 0x2c013c345003f 0x2c1f884548017 0x38e08084aa806f 0x10bc29380e909e1) (w 0xdc00581f908aa 0x18a419485b481d3 0xfa43bd40eb8612 0x13bc1c784450892)) (q (w 0x424256848701d6 0x203c22b82390202 0xe3c2b640eb89e2 0x6de0b4817109de) (w 0x149c279805901d6 0xdc0748455085e 0x2c0fc84e308ae 0x3a615487ca80b3))))))))) (q (q (q (q (q (q (q (q (w 0x1154217846909e1 0x4ac2fa41bf83da 0x13bc19180b503e3 0x3ac0e981cf01d2) (w 0x149c0db84f3101e 0x2240df8455085e 0x5422b8059006e 0x16600581f909c6)) (q (w 0x1f92075c3530981 0x1b220dbc43d072a 0x203c25d84f101d6 0x7e422a842f0a4e) (w 0x5dc2b7811c81d7 0x15542f3812d0642 0x69427881b70f2e 0x73c0e5842f0a4e))) (q (q (w 0x3ac04481ed08aa 0x1db2075c1f908ae 0x4b622b837f02a2 0x14f2075c0eb09c5) (w 0x6961e783d100e6 0x46408b832f0455 0x90c1f385670b46 0x13c41c783910d0e)) (q (w 0x10bc29384ef090e 0x5a40b8816f08aa 0xdc07581f908ae 0x168a0dbc00b00b2) (w 0x72c05883c90362 0x4720d8c0890ce6 0x7a40f2856702aa 0xc8c09680a90362)))) (q (q (q (w 0x2a61088457071e 0x13c405480e909dd 0x10bc293880f09e6 0xdc07581b708aa) (w 0x2c0fc801500b2 0x2e1a2801f068a 0x47200ac2230239 0x14bc22a4037829e)) (q (w 0x924184864e80b3 0x3a60d983d08153 0x1352075c42b0999 0x132a096c4310852) (w 0x6ce22a81b187e2 0x6de217842b0a01 0x6dc26a842709a1 0x132c21784f0836f))) (q (q (w 0x125c18984de837f 0x9ae18984d28463 0xaac246831308f5 0x8c61a6834f0462) (w 0x3ec248810508f9 0x4160c8866481f7 0xa1625283130a05 0x1382135c26b0929)) (q (w 0xf72155c4ab065a 0xf7427742e98e72 0x136402284868647 0x13bc24385df065b) (w 0xd5605f820c8697 0x8ba075c12d01d5 0x8be3cb855504ca 0x155437d836d0649))))) (q (q (q (q (w 0xdec33a436d8f2e 0x195c03486d908b6 0x189c2934391800a 0x9e416a81a08727) (w 0x1db20d0c5130562 0x177213cc3a7071e 0x3ac27b42b1801e 0xacc1c440eb825a)) (q (w 0xb563248420825b 0x134a1cfc3f909f5 0x99c18043a187f2 0xc9a1d2c0230bee) (w 0x27c00343bf8482 0xffc27f43c9812e 0x13f438984f887c7 0x135409e84f687e3))) (q (q (w 0xf8e1fc83e2887b 0x11521f8c3f109f5 0x1394264446987c6 0xc0c12c832688fb) (w 0x6841a6448585fe 0x6861b283f906a2 0x128e25185f30941 0x1b8a264c0190249)) (q (w 0x153a266c6250eba 0x101427344d1817a 0x139e23b800689cb 0x1e3c07780f3017a) (w 0x11c36a44eb8ce6 0x13f604c867889f3 0x13fe39b809d01e5 0x15c02e82630045)))) (q (q (q (w 0x15e05e80ee8047 0x98e246804509bd 0x2a032c1b500c9 0xd1c126400b8676) (w 0x9361a087a4836b 0xeba19dc3ab0a1d 0x79c3b74341821a 0x14060358774875f)) (q (w 0x1b3a281c3ab0b0d 0xff425c4509830e 0x7ee21881fa8973 0xfba27fc34509fd) (w 0xff43c343ef8236 0x143e0ca865887fb 0x1a22296c3f9082d 0x153e04e80dd0b82))) (q (q (w 0x10c624e84310929 0x11741bf83ab04e5 0x155e04c838486ff 0x1dc420b87130ec9) (w 0x134a1f8c3f1082e 0x10bc2694417882e 0x14342e784a08acb 0xf8c1f88313050a)) (q (w 0x105e1b284168ad7 0xfc22b6c1e30a45 0xfc63aa84a303c6 0x1a251c4670a56) (w 0x4ac0924577808e 0x127c3db84a48257 0x12941ec84a08b0f 0xfd21ecc1e3093e)))))) (q (q (q (q (q (w 0x64430583570a12 0x64428a85dc8a13 0x142606285088b2b 0x18440d087b70995) (w 0x43436f41a18786 0x165428486668b37 0x142429581b28a13 0xf642b541b38946)) (q (w 0x63c04b85d287b3 0x12842138454812f 0xf8c1ec8313050a 0xf640c8873087b3) (w 0x8543d443d98366 0x9ac142840d0b0e 0xf8c1f8856b0626 0xfe41ec81a1036e))) (q (q (w 0x27431f80068343 0x6cc0d080f70bae 0x196c0ef81748343 0xabc0f0846f0692) (w 0x14341b2842b042a 0xc3c188826b050a 0x11a20bac3d90342 0x43c23541a18eaa)) (q (w 0x77e2d7820a8367 0x5d40d080890b29 0x686024850282eb 0x5d60ba81b10bfd) (w 0x7860c785150d55 0x314135c60b0d51 0x834111878a855f 0x9ae0c8826a861f)))) (q (q (q (w 0x50618781410f15 0x126a135c00504d5 0x112a187c52303c6 0x77a0c0c181070e) (w 0x44a0efc007031e 0x3bc023802d0dfa 0x8943d5431181ea 0x3dc08081070922)) (q (w 0x83a1a4c175061e 0x51440243d98de2 0x1a1f8c5af041a 0x602206c20b031e) (w 0x144c1a683d70652 0x10ae0c887ac884f 0x5d40b885af084d 0x112e04884e2884f))) (q (q (w 0x112c2ca83e307e1 0x109c184834902e2 0x11a62a2852287e3 0x77e0b883f103bd) (w 0x80c17b84650301 0x165427185d305fe 0xc1418481df0896 0x5d61a48175084e)) (q (w 0x5d407b876b0691 0x149a0bac4ef0ab6 0x136422a84870342 0x138c18483390dea) (w 0x5d418780910a56 0x16cc0b885308303 0x68607a804700a2 0x12413883ab053d))))) (q (q (q (q (w 0xa9415484d903bf 0x11542438527076a 0xd941fc81710672 0xacc0ef8486853f) (w 0x77e2988527054a 0x11ea0c0c1810341 0x424083876b0bb6 0x2b20c0c18101ee)) (q (w 0x132a03ac0750222 0x73409580750a16 0x126c00381930106 0x74c0f181bf090e) (w 0x5c403ac5230672 0x1b4c00340838bfe 0xc1418484e3037e 0x6040ba85ff0106))) (q (q (w 0x3dc36f80068107 0x138a041c1810106 0x446182830905fe 0x136424385b30e81) (w 0x3cc12281df021e 0x138c24d80910602 0xa7c18283090626 0x20c01585ff02e2)) (q (w 0x44403a412b82ea 0x5c4003806900e2 0x5d4041812b0bfe 0x2f4044849080d3) (w 0x1a015c02b01e6 0x404083802b0bae 0x20c034802b81ee 0xb2c1e9406989de)))) (q (q (q (w 0x20e21784c680eb 0x1a034c06909e5 0x42c3b541118682 0x25e04b80068257) (w 0x90a0bac3a90545 0x38607081818cba 0xf520d0c62700d1 0x10b20e6c1930cae)) (q (w 0xe4c03441df8c4e 0xa7e3138432848b 0x9ac04886450935 0x84414f8627052e) (w 0x2460c8820b0b2a 0x9ae2cf815104f1 0x17fc0ef80910489 0x974129409180d2))) (q (q (w 0x916039862a83bf 0x2420d4c1a90e09 0x6fc2ff425d8ab6 0x1c42a9425d84ba) (w 0xd5c12e809108b6 0x1d8a048c3f909ae 0xa54139425d80de 0x2460d08090852b)) (q (w 0x686084810708f5 0x1c07b80890bb6 0x24407b86df01de 0x6041af828c852f) (w 0xac14b4181874e 0x146c0fe402b8122 0x1ae43b94091846a 0xa5e3bc83da83fb))))))) (q (q (q (q (q (q (w 0xc16b82d10b91 0x1d61f38074853f 0xbde0c982cd07a9 0x1a240c880c50ab1) (w 0xc4e04d8678861f 0x165a19cc819097d 0x21c1c24095812a 0x17c41d883d08693)) (q (w 0x84438d43b18846 0x8ce108823287e3 0x2bc05a81ad00f5 0x138421e87ce80f7) (w 0x3c18041ad891e 0xfe426f40138026 0x126c3998748884f 0xc040098252887b))) (q (q (w 0x1152225c09d060e 0x136c25b813d02c2 0x42424141618192 0x11be084848688cb) (w 0xd321a7c0c9069d 0x4f43d9447b8192 0x1bfc24144a1890e 0x4c00344a3821a)) (q (w 0xa242f4834100ba 0x1cf42f583330506 0x5a41a28095066e 0x8f411f833280bb) (w 0x196c02e868089af 0x582251c3370946 0x119427f868100ba 0x7e40d884a301ee)))) (q (q (q (w 0x13b202ec345012a 0x17419b810d0942 0x1286009805482c3 0xd04392870d000d) (w 0x13b409e87b3090e 0x17404a833702c2 0x32438a405d868a 0x3cc05e84a082c3)) (q (w 0x1a02250c08b01de 0x17602e84a3874e 0x12861a2810b0941 0x7e4247816f0359) (w 0x17602e84f4835b 0x18e2281c2830c0d 0x140a284c283050e 0x12ea0abc27d02ae))) (q (q (w 0xdac357450b880e 0x144e065870c8a1b 0x274180844b04a6 0x27428980688a2b) (w 0x14bc06483450896 0x6c419b84d70f36 0x1e6a289c05d03f2 0x13cc0fc81b107f2)) (q (w 0x151620384b68a37 0x145225ec4070979 0x178c2e84515868a 0x144c02e81f90362) (w 0x1dda02ec21509ae 0x101c25f451383da 0x11fe203847e8ab3 0x32428a862f0989))))) (q (q (q (q (w 0x7e40d8833709ae 0x187424d405d80ba 0x146c18e83050652 0x3ca02ec0c900ba) (w 0x32e04e83070196 0x12c228ac4070989 0x23a28dc21307f2 0x1504180408f849e)) (q (w 0x93e225809d018e 0x12b425d821301bd 0xcd411e824f09e6 0x7e404a835707be) (w 0x112e399834c81bf 0x12822a0c3290879 0x150402c810b09fe 0x7e4293805d01be))) (q (q (w 0x12b202cc0c9012a 0xd1402c40df8202 0xe3c1d3868680b3 0x150610982348943) (w 0x12ea2b5c23d0da1 0x93c27984ad0766 0xece2b581f9012a 0x3442ba87a100bd)) (q (w 0x4c03440d1816a 0x274065853b0302 0x112a065c0c9065e 0xe3c1d382570a32) (w 0x19fc26c83230192 0xecc19880590652 0x27c21d418180ba 0x6061a2818084af)))) (q (q (q (w 0x2dc0d043b381be 0x474097813102f6 0xf1c11380d30452 0xe9c12186910942) (w 0xcbc19880f7071e 0x14ec06880ae816f 0x11bc04580210196 0xecc05b867f0e3a)) (q (w 0x60407b805900ba 0x14f41e84059868a 0xf8404a8357049e 0x1640fc856b0aaa) (w 0xb340e240af80ba 0xd7c1ab849907a2 0x15540fc80af0cfe 0x17402c83e1083e))) (q (q (w 0x11641ba87c0815f 0x2de04e86c903e6 0x6ac1d3856f0455 0x15ac2dc85d10b9a) (w 0xb642aa83e103f2 0xd7c28c80b68197 0x32c198867f04b6 0x17c42aa80af0932)) (q (w 0x17402c83e1083e 0x76c3374059868a 0x2de2b58508815f 0xc14194861f0959) (w 0x10f2065c0c900b2 0xca406583310636 0x12ba068c05900ba 0xcfc07140d38202)))))) (q (q (q (q (q (w 0x2da098c0c9069a 0x32a0bdc6930662 0x16406883190cfe 0x64429f405980ba) (w 0x17142ca405d8c06 0xd142b940cb8bba 0x12dc14e849681a3 0x71614786308303)) (q (w 0x6141b3814d0229 0x67420984370872 0x1841e883f507ae 0x48423a81c10306) (w 0xfe402e84bb03b6 0x17ac1e1832909e6 0x34208ac4cb09ea 0x32431740d1817e))) (q (q (w 0x8240a783c0829b 0x47436282210832 0x116c30181c50a1a 0xa1c0a684bb0322) (w 0x4542fe83330506 0x1641ab85eb0996 0x148a08ac433066e 0x41c0ff418583a6)) (q (w 0x67626e84b7092e 0x1a020e2c0bf0dd9 0x115208ac115075a 0x1640d880c90742) (w 0xb6416f861a849f 0x71600981c4853b 0x83c10e837b07e9 0x71430c421d8416)))) (q (q (q (w 0x186c10e83cd0706 0x2fc0688459064e 0xa74199828704fa 0x45426b824f066e) (w 0x202c08e41c5868a 0x32c2ee83270246 0xe040a280970792 0x33429040978732)) (q (w 0x9f404b821d06f6 0xa74199805d050e 0x64408a84d7066e 0xb6417287a280bb) (w 0x1761a2805c812f 0x140c1c081690f39 0x33613e8287074e 0xf7210ec121097d))) (q (q (w 0x17c43c6424f820e 0xcfe16c82e50d7a 0x1dfa0abc3a702ad 0xe9c28181570f12) (w 0xe0e1ee84ce86cf 0x93e12780d10935 0x48412780cd09dd 0xcfa066c4cb0652)) (q (w 0xccc351829d0016 0x45419b84d7019a 0x12ec02c84cb09b2 0xd9c27740cd838a) (w 0x174289871d07ba 0xccc26c81910652 0x16426580cd012e 0x164265405d822a))))) (q (q (q (q (w 0x45605b8382819b 0x1a520e2c2a90b4d 0x1604335804b008e 0x121c09c8117078a) (w 0x5a40b783c106e2 0x12b427981010b3a 0xa0c143856b019a 0x1741ab83df066a)) (q (w 0x37c191424f8976 0x93e194824f09b2 0x1de03b852309b9 0x94c00680130789) (w 0x67c20a400d8602 0x18400683050262 0x5ac19c81c100fa 0x16740b485b702da))) (q (q (w 0xca427d81db0242 0x22c300400d8a5e 0xca41ee800c8027 0x1f8c03b856b00b2) (w 0xa7419a80b700ee 0xd142b5824f0652 0x59409084a6801b 0x19c24880130086)) (q (w 0x34c0b88101020e 0x93c00683450c4e 0x1c640868230801b 0x89419480bf01a2) (w 0x33400680c900ba 0x18407b87aa80c3 0x17400680cd044a 0x4bc363400d868a)))) (q (q (q (w 0x1c025811280c3 0xa3c07a831101de 0xa741e785d50762 0x11642b583e10e7a) (w 0xeb402e800d019a 0x3341f084590a1e 0x16e203bc05d001a 0xf84066829d002a)) (q (w 0x7bc2b5805d001a 0x1dc18e85550be2 0xd1402e800d07c2 0xc1407d834c80ef) (w 0x12c34a40b78192 0x17c1e2804701ba 0xca409c80b7816e 0x2da069c2890506))) (q (q (w 0xdec0698797026a 0xca4313845900c2 0xc7419a82890506 0x87c111811d0be2) (w 0x3342b5829d0b72 0x1741f080770d92 0x35a030c345001a 0x28c05280070182)) (q (w 0x654005835f011e 0xd5c0ae855d0762 0x107c1b487c50746 0x1de1f082250d46) (w 0xe5c1bc87270239 0x1f142f780770d92 0x89433f83e10662 0x184198832f0d82)))))))) (q (q (q (q (q (q (q (w 0x3602e80cd001a 0x5241ed872f0b95 0x1aec2908031000e 0x1cf417b8603087e) (w 0xc4290406188b2 0x18435b40318d76 0x1861a2800d019a 0x40414e81150669)) (q (w 0x131c03083290ad6 0x105a03bc0590952 0x5ec24a84cf03c6 0xe8412b808f060a) (w 0x1dc198867f0056 0x134c030800d00ba 0x1661a280c900b2 0x72c0088721064d))) (q (q (w 0x2742ee85950196 0x16404b856b0322 0x8940824061801a 0x174006805900c2) (w 0xa3c0e54059868a 0xd5c3ef87890aaa 0xf842d881910f46 0x1740068059019a)) (q (w 0x186c14e8682801b 0x3241a84059801a 0x18606482ee80bb 0xa4203bc0c90a61) (w 0x324329408f8192 0x18e0648062812f 0x191a051c0c904ed 0x3242cc40b78192)))) (q (q (q (w 0x32e064861e8183 0x1a2015c0c90055 0xe6c12140698192 0x10c12640c98bce) (w 0x34e194834e819b 0x141a06bc2db05a1 0x3dc11b41038206 0xd0c04f86ee820b)) (q (w 0x4c604e81ca822b 0xdba09cc2f90849 0xe74388415d86be 0x5ae028800682cb) (w 0x141a0b6c3450ced 0x11c4003417b83a6 0x2060408006833f 0x11720f7c0c50ded))) (q (q (w 0x9ec14a4231872a 0x8c61368230849f 0x1e12129c3db0a9d 0x94c0e74257831e) (w 0x94e04d80c3068a 0x111a136c3590b3d 0xfb421182778356 0x5540ac805e850f)) (q (w 0x9ce13e82728513 0x1e6a0a0c0c50281 0xe3c1614291880a 0xdf413d863a852b) (w 0x40e081848284f7 0xa7615e83a90779 0xc92161c1ab0dc1 0x1c416742ef8016))))) (q (q (q (q (w 0xbe6352855485ef 0xc4610f85f90889 0xb3a191c04f0ac1 0x97610583d504ba) (w 0x195217bc2d905ed 0x46c1d3873d01d2 0x75c06d40e9831a 0x960908239004a)) (q (w 0x1a3a06dc1db09a5 0x159a0c6c1ef028a 0x1d0a0ebc117073a 0xffc2784325861a) (w 0x1ef4099828c8663 0xcce124833c8267 0x58a19bc3870c41 0x7fc24d41638b6e))) (q (q (w 0x12b411283548673 0x87c00a433f81fa 0xd363aa81bf043f 0x6fc1a6838d0239) (w 0x2c38e4351885a 0xd7e07b80ef06ab 0x14d427781710472 0x1ac1a8812f026e)) (q (w 0x10b43aa819900de 0x11221a8c1a303a6 0x1c22e805304e6 0x4740a08143072e) (w 0x68c2168755069a 0x5060df8351031e 0x5c40258547090d 0x121c156845c86cf)))) (q (q (q (w 0x15240a28047005e 0x10b40b88367000e 0x14d427742ad837e 0x4dc0f4849b055a) (w 0x10b43aa8141025e 0xd440df818f03a6 0xab629184ee8283 0x139a1a8c6f909dd)) (q (w 0x14a21b3c18f028a 0x8342438211067e 0x6fc003855b008e 0x63c1b384770eaa) (w 0x63e0a0842d037e 0x2b419cc33909dd 0x3941c78009067e 0xc442ad80dd0b02))) (q (q (w 0x188c0cc820d034e 0x2c413385c281cb 0x184c02a40b1815a 0x1c6c24d800b0366) (w 0x1ac387835f0422 0x10b4001800500de 0x3940df818f0976 0x5042168755037e)) (q (w 0x58a037c18f0976 0x1c5c003874b0096 0x4ec0c780430eaa 0x1bc100842d028a) (w 0x10c22f40e5837e 0x9ea0a0c06f0276 0x4cc3a585a10a6e 0x13bc1d3838f06b2)))))) (q (q (q (q (q (w 0x3940c5811d0282 0x80421681430eaa 0x93a037c1bf00de 0x4cc403802f805e) (w 0x10b41c783a7069a 0x5bc1ec40e58eaa 0x2c06181b3090e 0x19418f85b88283)) (q (w 0x2b405a84f3069a 0x1d540e981db003a 0xae40a080070012 0x10b403781ef0086) (w 0x260df80bf01ba 0x74c00481c70975 0x5bc1ec80110472 0x504003804b090e))) (q (q (w 0x10c21681ef0572 0x12b2004c1bf00de 0x241af80fd017e 0x504003804b090e) (w 0x1bc0f780430572 0x1992004c1bf085a 0x16142c0401d844a 0x196021820b0412)) (q (w 0x19410880e506a1 0x6fc03780090e3a 0x5c413684ee8013 0x84438e823680cb) (w 0x6fc102806f80ca 0x3ca056c755085a 0x2b415c800b020a 0x24216820500ca)))) (q (q (q (w 0x1963aa81bf0422 0x2b615c800b01e9 0xe9c1a3835904f5 0x10b41a68133071e) (w 0x1be427786270eaa 0x7bc03280ad0e3a 0x6fc1088009085a 0x194100806e80cb)) (q (w 0x1be3aa842d037e 0x181407a80890319 0x80c037800b015a 0x6fc004842d00ca) (w 0x1be0a2852480cb 0x5fc08e839702bd 0x8c402086270c1e 0x2fc3aa870909b2))) (q (q (w 0xae407980f7015a 0x1bc0038471090e 0x2c0048605085a 0x6fc0328209030e) (w 0x184c08f834a8083 0x2d60f681cf0c4e 0xc24271817b04a5 0x2b402080b509e6)) (q (w 0x121c15c80f301ee 0x194037800708e2 0x6fc0048605085a 0x34c0d440418016) (w 0x1c5c3a584ef0566 0x1d5410480410332 0x121c15c80f301ee 0x194037800708e2))))) (q (q (q (q (w 0x6fc0048605085a 0x86401240418016 0xdcc11c823703aa 0x12b40fc848702de) (w 0xae407980f7017e 0x2c302800708e2 0x10b4032806f015a 0x71a012c009037e)) (q (w 0x9425d87f705e2 0x10409d8143040e 0xae4238848702de 0x2c30280ad000e) (w 0x10b4032806f0012 0x199c3c14009837e 0x10b40a1806500de 0x48c2ad4025837e))) (q (q (w 0x1622020c20b038e 0x81c20680ad8246 0x1bc33380250082 0x960df842d00ca) (w 0x9438780ad000d 0x6fc216806500de 0xdfc13e86a68083 0x4741cb845d06b2)) (q (w 0x9410481870082 0x10b4032806f0eaa 0x1c740ff4025837e 0x1c3c38b874b09de) (w 0x6fc21687550412 0x12ec004849b00ca 0x6d43654041804a 0x1d2c1be82e504e6)))) (q (q (q (w 0x1bc1d3838f0892 0x12ec0048338815b 0xd6405640b5804a 0x1c3aa80b5015b) (w 0x6fc216806500de 0x376004871c816b 0x4cc073875f0529 0x4740ff84ef071e)) (q (w 0x2d4061820b0eb2 0x12ec020814301ba 0x6fc2168755004a 0x26004849b00ca) (w 0x4dc09785350559 0x1c3c2be8143023a 0xab2012c1d30186 0x3740128007015a))) (q (q (w 0x10b4032806f0eaa 0x2600481d3037e 0xb22012c00b0601 0x14140dd4041860a) (w 0x2b6004879a80cb 0x2d60c8809d0ad2 0x13642db82a90769 0x39600f879a81bb)) (q (w 0x3dc0d080470045 0xd143df40e78002 0x3207ec1910012 0x1a2a082c4570476) (w 0x15f408e411f8312 0xc2c3a141338252 0x50611784cc826f 0x9720a1c0b5039d))))))) (q (q (q (q (q (q (w 0x88c1ce8449001a 0x40a0b1c1910cbe 0x54c01b83c10d42 0x10640e9865f0a42) (w 0xfd40f6849707a2 0x1894074873d02c6 0x11641d48191022e 0x88415584388207)) (q (w 0x138421481030422 0xea431384db02c6 0x116439e83d107ae 0xa3c28641038322) (w 0x1ca40e984df0396 0x189c32a8211046a 0x116c0748103023a 0xea408381910e7a))) (q (q (w 0x1ddc3d6416388b2 0x4740b1849703d2 0x1cf407481cd0206 0x40e0c884590752) (w 0x58e00c80170bb9 0x14020b7c0110561 0x4ca0bdc25702a2 0x1a099c5e102a2)) (q (w 0x4cc35d417f8a02 0x4ce0c881cb03a2 0x61e00183910b29 0x137429081710465) (w 0x40c1ab861306f6 0x6440e581d308b2 0x106c18087ac8317 0x58c0c38223052e)))) (q (q (q (w 0x4a41e881af023a 0x6360c881d10396 0x45420d872f03ed 0x148435983ad0856) (w 0x11640c3811d031a 0x6bc0e881290266 0x154c0c881cb07a2 0x4cc22c81870206)) (q (w 0x64415741038316 0x6362b684de8317 0x26404e818b000d 0x40e22c8103030e) (w 0x3d20a1c1430391 0xc40bf418780a6 0x95c0bd81488063 0xc1c3d6417b800e))) (q (q (w 0xc4102802d06ae 0xf6c0e5817b000a 0x156c2f0417b885a 0x5ee21683db02f6) (w 0x10b42f080990ab5 0x12b407c849a82ff 0x7a410881d3044a 0xc40d58151023a)) (q (w 0x5ec216817f0132 0x15740fb40f98866 0xc2420a417f8d2e 0x148439380148317) (w 0x1eb4397817e802b 0x10cc061801506ae 0x3e42ee81330252 0x176200ac42d02f6))))) (q (q (q (q (w 0x149a030c061058e 0x7406f4015802a 0x25200ec4330a4e 0xf841e74095868a) (w 0x416082876881f3 0x4a0bdc0bb0b35 0xd1c30a4013868a 0x4fe085813e82ff)) (q (w 0x7820c3c347030d 0x4187418f8006 0x4d609a83a48333 0xf4a015c40b0055) (w 0xfc410441a7887e 0xc340ee8060836b 0x5240a9873f09e6 0x1fc216844f040a))) (q (q (w 0x31424d80150976 0x12ec00e81b50866 0x82a030c49b002a 0x126c25d806107e2) (w 0x204a030c01d002a 0x43c05380a50aaa 0x81433580f501e2 0x7421682110446)) (q (w 0x18400580150866 0x12ec00e880c814f 0x82c2ad8471002a 0x1cfc27980610016) (w 0x19540a98433085a 0x1aa42164061814e 0x18410780c305d6 0xad407040618a4e)))) (q (q (q (w 0x76c25d40a78752 0x113c2de40e1802a 0x11241ce86548293 0x29c006858d0866) (w 0x7404d814909de 0x102c216843300ea 0x149c03084e301c2 0x1c062858e80eb)) (q (w 0x149c070801d00ea 0xf441ea83d7059a 0x10b403084e306ae 0x13cc1ab855c803b) (w 0x762168433003a 0x5600a81910a4d 0x1860ac815b04d1 0xeda03ac25b0c65))) (q (q (w 0xd1407240a78c92 0x1d1422c816701d6 0x38608b862502a2 0xf3c37d82f305dd) (w 0x364019875681cb 0x1474171805d01ee 0x3941ab83810526 0x122206cc305054a)) (q (w 0x7ec27b80e58e02 0x36422c40eb8996 0xef40ac81510a0a 0x1334116815b02aa) (w 0x38421181170236 0x3f422c40d986d2 0x36608b862501b2 0x80c092847701e9)))))) (q (q (q (q (q (w 0x2d62668143016a 0x60c36281fb0995 0x13b410881170c4a 0x115c05a80d9074e) (w 0x45c312811b01b2 0x84435080ea816b 0x109417083c10306 0x56c0aa83bb074e)) (q (w 0xfcc36286250842 0x2d608b811b016a 0x50439e800d0bf5 0x15542f385e500ca) (w 0x2d411184cd07c2 0x56c0aa81170236 0x8c07b823480cb 0xa2c3ab82c50002))) (q (q (w 0x8e0178241047e 0xbe02e830b0935 0x49c31340b5854a 0xd1c073875681b3) (w 0x8c06c80b50c4e 0x74c0ac8211022e 0xe9c1c081550f76 0x1940f6815102b6)) (q (w 0x120432d848e8047 0x179c0ad811c80cb 0x36c25a40b58f6a 0x1ed40ad85e681b3) (w 0x13740c6849681b7 0x12a410d84d481c3 0x8443e840e78ac6 0x6442bd40eb89e6)))) (q (q (q (w 0x3f62938009003a 0x149c07b87ab01bd 0x10cc29380df044a 0x74c2aa803c824b) (w 0x12ec0c1844f037a 0x10cc00e85270322 0x64425d81210012 0xf62938009003a)) (q (w 0x764279831d0935 0xd14092852303b6 0x2400e81910976 0x496277803d0a4e) (w 0x11d427983190191 0x1cf41d483df001a 0x12ec2198183024a 0x149c004801d0322))) (q (q (w 0xd1422c80fd007a 0x49608684fc8193 0x4da093c24909b9 0x17b423e4137889e) (w 0x1a4c19083190862 0x8f419480090abe 0xdbc161414186d2 0xc1406541438232)) (q (w 0xe4c19484ad0ba2 0x52600483e10cfe 0x3426c863709c5 0xd4c1ba837705ba) (w 0xe4c22781e70d92 0x474004852706c6 0x15ac0a441518be2 0xc84379817c82a7))))) (q (q (q (q (w 0x1f140a8855e82b3 0x54c293839707c2 0x1d6a0a8c0090e7e 0xa6425d84d900fe) (w 0x17ec1ba83770f12 0x97c12c831909c6 0x56424d8151060a 0x54c3e28527072e)) (q (w 0x241f0844f0e7e 0x8d20a8c149047e 0x33c06a805f0342 0x84408e812f0456) (w 0x17e22087c103a6 0x8d407b828901f5 0x97c133805f0452 0x74c10881490642))) (q (q (w 0x8a42b540cf82a2 0x1f0406785f1023a 0x11040a4800907c2 0x9942aa40cf82a2) (w 0x524067879701ab 0x562067c1b10012 0x8f42b582f91002 0xe5c2b7873e81f7)) (q (w 0x9241a384c6825f 0x526067834509c6 0x1bcc16f832105dd 0x54606781b1068a) (w 0x12ea0a9c2a9099d 0x4de3f48789026e 0x6c41f0834509c6 0x54424d8009019e)))) (q (q (w 0x138c09b849a82a3 0x16e209bc0cf068a 0x4dc190867f0456 0x54408e85f105be) (w 0xf8422b8527025e 0x52400480cf0362 0x4de00580ce825f 0xcd40f980230d99)) (q (w 0x6ac2f8811d0f5e 0x17a011c3e10fd2 0x141413383351002 0x1fa401182df02ee) (w 0x149c1bb873f026e 0xf84082812f04fa 0x2406783450362 0x47)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1982587),(5,1826969),(6,133605495595214),(9,118207768830094),(10,133606367748219),(14,15704932475),(15,1753207),(17,1121517815733379130),(18,972895730300821654),(19,1826935),(21,122058072703097),(23,83568722837536),(24,8965964399369407094918),(27,98967926169768),(30,15705243771),(32,119304595562528),(43,999887088743792779),(44,8191349783006375690440),(46,5906235424),(48,596749970051835241733584781457),(49,102158585702496302587871302),(50,9297996761848363614224),(51,10470162465),(52,1117024663882883206),(55,129205234262155),(58,131957033328807),(59,544997682687901728),(60,9187573052623585460403),(61,534854175943384603354314457224),(64,84122774093958),(65,927843786075037774),(70,9187564034427402395801),(71,43985767284750),(72,55313890820063541456011290),(74,133605160050835),(75,8187994167),(80,963870386017198219),(81,51132592922694),(83,75264487658527835016290471),(84,545000431936987158),(86,1982582),(87,72846562344924362911965216),(88,66800678634040638034854036),(89,1135039057962139680),(90,9335174031209676570792),(91,7969961798434873278543),(96,8389328925),(100,15705235579),(101,6174736413),(102,78620920512591),(103,1121518367838519419),(104,118210050629785),(105,14831714336),(106,9335174031210549158072),(107,134706416476306),(108,1116994974383554617),(109,1139547611231649965),(110,1080977169931182184),(111,1277985),(112,9150666037730405367840),(113,113260167282721),(114,1053921486031372347),(115,138550948626493),(116,1094507216642728117),(117,136352125870112),(124,1139547611231699154),(125,76473745663677919556870297),(126,15704481831),(127,136351656640551),(129,1094496767792570446),(136,999885438738112646),(138,972895730905047175),(143,1094475326912929942),(146,999899733127471239),(147,1080977167783485511),(149,999899733127544985),(150,563012083009323025),(152,118209849516210),(153,1094477526070411414),(154,67103315921813118318092422),(156,9187523502031762817175),(159,122056328028307),(160,76473745654663022378434683),(161,1121528262033907893),(166,999479),(169,1080966170586767418),(171,1085496717645291693),(174,8855486616153982566550),(176,50582836740113),(177,1094484123408851079),(178,9335137999663073304749),(181,113809252540550),(182,16174997711),(183,1094477526070321287),(186,8892330556458291216526),(189,999899733127487633),(191,113809789468811),(192,927841588997636144),(194,12416065568),(195,113809789468807),(197,545000433883209784),(199,102816619348115),(203,950361788171845811),(204,1094492919501873291),(206,1080977172481638478),(207,999883239714857098),(208,10201727009),(210,9003105606937009922230),(211,9150679556779517911218),(212,139102986346675),(214,9298212968721781063739),(216,16912957563),(217,999901931882307729),(219,138554706968699),(226,8121098319),(230,133605830877331),(235,9335169526511745499309),(239,113263053447302),(247,129205167079563),(248,1368201),(254,9335151500564874297500),(267,9335137991416534663313),(270,131953610063911),(271,139100906021032),(290,116010826260627),(291,1080977172481056822),(294,47834125164558),(296,128101024284710),(304,1139543212648005808),(305,1117005966950203407),(309,9335137998015013822650),(315,1139544860908789941),(316,9335137998015013798060),(320,14362787959),(322,1135043455740772441),(323,1139547609688113333),(324,7674696810111240904840),(326,1139543212648366288),(327,14564352151),(328,999511),(333,936862535504150670),(334,1085497266461343889),(335,1089989321216409735),(342,16106586144),(346,132505379938511),(347,116562259992721),(349,1094477526137757846),(353,136904768463029),(356,62128313196576),(362,9187523499831867146419),(363,968391031765778567),(372,1134992875588280352),(374,531473140380483663),(379,121510397894811),(380,9335174031208602861721),(387,118209782169742),(393,999917325514842247),(397,119311441690777),(401,1071971074416623761),(402,4464643538427195088921),(406,13825605647),(408,1982583),(409,47834057859097),(411,15905726543),(413,8670969627573977489550),(414,47833453879321),(416,122056327962763),(420,113810192146567),(423,6174670880),(426,1826849),(429,65427988676622),(432,8191322758109472145551),(438,626472924476808980763803721880),(440,74962293209714411527602344),(450,113810192121991),(452,563012083009585200),(453,7933036814230610911367),(463,136355548946544),(464,136351925067834),(471,1121523862846480534),(479,1117012018358452376),(485,1139543211641249949),(493,1094477526137757831),(494,62128581632032),(497,16644980855),(498,1121529912375025817),(503,9335169527061702738093),(510,544983387358937113),(519,4464621021529240969264),(520,8191327264457341984921),(531,136353267245134),(534,16242262139),(537,16913350779),(538,563017579628003360),(552,102262970384416),(553,8929061901821495361679),(557,1094498968359362743),(560,213310893555784),(561,9335124487214856773802),(562,113259361976353),(563,136353804386393),(564,824250001341161504),(565,999901932352118931),(566,545000433077903416),(567,1179681),(568,122056059527303),(569,3187027),(572,66528037240857),(573,6174736416),(575,100065222778896),(578,74961592138866218084008086),(593,16175161559),(604,66527433515063),(606,128655075237994),(608,53881908879415),(612,13356040359),(616,999912927468429451),(626,131955757604976),(628,136355683942519),(629,73450434724720396893134986),(636,999910728445075595),(638,999899733328797831),(639,968374535937212561),(643,3758358545),(645,1491063),(647,1099011915446182035),(648,1117012018828288152),(650,138550679928951),(651,100617260703894),(653,1116978477481304123),(655,8781618566815152193671),(657,7583760416),(659,15704998011),(660,4026794001),(661,16644751479),(662,66527433523256),(663,16644489335),(665,1094477525801844870),(666,1139543212648366256),(668,9298276039463032791218),(670,837771247731761298),(672,32439351377949),(673,11476787248),(674,113261912449102),(677,1117010367546597430),(678,1121496924475826326),(680,999912929280393355),(682,1139547611231617208),(683,113811735707783),(684,131953610121328),(685,12550627462),(686,1139547611231699122),(687,1139547611231748312),(688,1071971074416623758),(690,1116994970424639603),(692,16242098295),(693,14832705692),(696,4353823445353052291097),(699,80274080784518),(700,999917325514940563),(701,1490983),(703,1053945129088532618),(705,1139513522210095274),(709,71939277558301695017074823),(710,12684034080),(712,11878727712),(713,136351656902713),(718,66524144861216),(719,1139543212648317098),(722,7584153680),(724,623997044324505297010300420268),(726,119311374540934),(729,131955220938833),(731,16107307057),(733,8191327264457946112150),(735,999893136259006603),(739,9150670558927856992456),(740,968389382498336903),(741,136351858401432),(744,1121530463741739208),(745,100617260548230),(750,1094477526070509718),(752,1094477526070542490),(755,1139547611231781084),(757,133605831188693),(760,136905573990569),(766,1121529913046163637),(769,1099011914909311159),(777,15772401871),(779,130307900334302),(780,8966176068551625236614),(781,8191327264458147479752),(787,16175161566),(790,1121529913046130869),(793,131957033336999),(794,1121529911972389045),(798,1085498367919128681),(800,131402378166411),(801,67102983740807103183405190),(806,1949903),(808,48383880978464),(813,68723436552224),(816,9187564047075276095689),(817,9335151511563212128460),(819,12282159242),(823,8892402629995649237024),(824,102265051635847),(825,133603012305043),(829,12415533088),(830,118761685926041),(831,139103053611165),(834,118761685827734),(838,1139544311555596466),(845,101167351947411),(846,1139544862318362829),(847,8929061901822569136274),(848,132505379938449),(849,136903762043084),(850,136903761952921),(854,1121529912375042229),(856,139101979648157),(857,8966176069101918019757),(858,8892393620597372199057),(865,1139544862318100653),(866,1094477526137757864),(870,1139547611030290645),(875,851282596369686674),(877,133055471313042),(878,16644751482),(882,999899733328863374),(883,999912927468372113),(884,116008611299462),(885,8191327264457341853834),(892,7583793184),(893,133605831155925),(897,119311374639250),(899,1925327),(909,32989040082969),(910,1245217),(913,73450434864344629054169222),(914,14429642890),(917,121510397894802),(922,1974479),(923,9799082127),(924,16912711773),(926,16175194339),(927,1139547611231781052),(932,6174736409),(933,1139544862318485692),(935,1121515618388508818),(937,133606367969458),(943,136903225057464),(944,999899733328896147),(947,999900284628238483),(949,999899733328871577),(956,76171477315281164759933111),(958,8965959894120512241802),(959,1094477526137757873),(960,842273747646120104),(964,136901614297260),(969,113261912113191),(971,1139547611231748280),(972,128655343706227),(973,999542),(981,999902483919929501),(982,1094498968627724434),(985,5301944337),(986,1139547611231649980),(987,68727060520992),(988,1139544311153205436),(993,8707655931444491026493),(995,9335174029561348661427),(996,12684501024),(998,85221950218374),(1000,66524480462880),(1004,98414411309094),(1005,66524144730129),(1006,9298001285247925452954),(1007,9335147005211651268781),(1012,9187577548526832779416),(1013,9335174031210079502548),(1015,9335174031209408135340),(1017,1085466478122467473),(1018,132503232192657),(1025,9664323626),(1028,1139543211641364653),(1031,1826894),(1032,1116992772810154000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fa40e9871d0a45 0x19fc0a080fb09de 0xf840678527068a 0xca4065405f8012) (w 0x17e02f84ad060a 0x8a425680df0a81 0x17c401181ab023a 0x17c2aa81d307c2)) (q (w 0xf7440740238012 0x174427780fb0e3a 0xca402f80230e96 0x2406783e10a4e) (w 0xe3c0a140238362 0x6a4161801d04ca 0x17e3da85e7050e 0x113c1ae8249101d))) (q (q (w 0x1a941b1836d06a6 0xd1427185e7072a 0x17c08e85f1083a 0x6c41f0802301b6) (w 0x41c38d40cb8012 0x844067c49b0976 0x17c41ca86a50f6a 0x1e5c2f381eb07c2)) (q (w 0x36c02f811d0196 0x149c00481b10046 0x8440f580ce80bf 0xe542f886a50f6a) (w 0x241f085e70a4e 0xdb2065c1b10046 0x1a9435180cb0c2e 0xe5402f83e10be2)))) (q (q (q (w 0x240d885e70a4e 0x3540a1405f8046 0x17c08e81ab0586 0x179c3da8527071e) (w 0x2401181b101b6 0x4c202fc4f30047 0xb343a940cb83a6 0xf842f840cf8326)) (q (w 0x37e10984aa81ab 0x1e6a07dc1d90935 0x6bc13b41058046 0x4ae005812a825f) (w 0x1c8a084c1090919 0x472098c003068a 0x1ed42aa80d50356 0xb2c18b82fe826f))) (q (q (w 0xcbc3dc4141868a 0x5260d284228287 0x54608381010921 0x155a09bc0db026d) (w 0xc2402e415981ee 0xa2c1a3810282b7 0xa2c081856882cf 0x2b61458103015a)) (q (w 0x2b200ac0150011 0x5de08280ad868e 0x3c2c5417d8ad2 0x72c31982d4831b) (w 0x1cd42db867a834b 0x6a40d281ce8353 0x45404f85c90632 0x1014198816709c6))))) (q (q (q (q (w 0x59c08241a58e6a 0x5dc04f829f034a 0x27c14f41a5834a 0x13920bec17d0353) (w 0x74c39a81770a46 0x6d61a186128357 0x8e411a81690f85 0xadc01f838b04fe)) (q (w 0x6d40a5811d0d46 0x45404f82d70206 0x7ac0be81ab0686 0x414581d303ce) (w 0x29c0e5417d834a 0x1cd404f85c9039e 0x2b41ed81a8814f 0x29c00f8176834b))) (q (q (w 0x29e0ac817d034a 0x78c0bbc00b0935 0x53c0eb417d80be 0x6c41c78381028e) (w 0x43138345015a 0x19ba0a3c3a9014e 0x51c14983a902b2 0x2b40d8817d071e)) (q (w 0x51e00a8627068a 0xa94182815900b9 0x51c1b284ee834b 0x56c02f41a980be) (w 0x454152815909c6 0x169427741a5834a 0x11a20d5c1a9028e 0x121c02682a10032)))) (q (q (q (w 0x6340d581590566 0x6940a384ef0756 0x11b4271404d802a 0x6a4026834502fa) (w 0xb42026c44f00be 0x27c2e482d70206 0xa2c02680ad0686 0x1b4099404d8006)) (q (w 0x64422d87ad00e2 0x2b60b38008813f 0x2b402f804d0055 0x1324012402b868e) (w 0x1360b88076804b 0x69a056c3650971 0x11c07641478dae 0x6e429740ed817a))) (q (q (w 0xc54165861a82b3 0x3b20b3c345047e 0xd142bc40ed821a 0x90c125832282fb) (w 0xd8407a418d856e 0x14e427841a5868a 0x6a600685e6834f 0x10b20a4c14909e1)) (q (w 0x14001801d0a66 0x4c609884f08357 0x136a0dac4330f35 0x6ee12484e10852) (w 0x13c20cdc3c30335 0xfa427841898312 0x6fe1e984f0837b 0xb420e3c53309e1)))))) (q (q (q (q (q (w 0xf8427841c98786 0x7561f384f083a3 0xb4a0eec2cb09e1 0x64427841e18786) (w 0x6560ca84f08323 0xd620c9c19309e1 0x186427841fb8786 0x8062f384f083ff)) (q (w 0x13c2101c5dd09e1 0x19cc27842058c6a 0x8262f584f0840f 0x13c2105c6ad09e1) (w 0x1bec27842138d8a 0x86e1e1869e8433 0x114a112c5fd09e1 0x1574278422b8786))) (q (q (w 0x8be3bc84f0845b 0xfba118c77f09e1 0xf6c27842338786 0x8ee30184f0846b) (w 0x13c2127c73f09e1 0x1e5c27842538d1a 0x96635984f084af 0x13c212ec50f09e1)) (q (w 0x18b4278425f8aaa 0x9a63be84f084cb 0x15a2136c3c309d1 0xf0c1f142738786) (w 0x9ee27584f084ef 0x13c20dbc3c3036d 0x734278427d86da 0x6660cc84f0839b)))) (q (q (q (w 0x13c2006c00d09e1 0x254278427f8fbe 0x1e603c84f0812b 0x13c2143c5e109e1) (w 0x3e427842938fd6 0xa562af84f081f3 0x13c214bc2f909e1 0x40c27840e981d2)) (q (w 0x261e180088207 0x13c2099c13309e1 0xf0c36d40318062 0x5be0b784f08533) (w 0x13c206bc3c301ad 0x36c278416382c6 0xa7e3f784f081b7 0x13c205ac0b509e1))) (q (q (w 0x33c27840d581aa 0xa8615d84f0819f 0x13c20a1c14309e1 0x4dc2784147828e) (w 0x5060a084f0826f 0x13c20b3c16709e1 0x6a4278409f813e 0xaae1f284f08353)) (q (w 0x6a08fc11f09e1 0x121419382f504ce 0x99e1ff879a8037 0x992157c2a5069d) (w 0xca423d426586ae 0x8f611e83be8563 0x2c612082e70161 0x6a2057c0af09e5))))) (q (q (q (q (w 0x100c1ce815902da 0x1ad20b6c40909c6 0x40425841a98582 0x8ce11482328573) (w 0x2415dc16d0f35 0x115c0bc81d68583 0x75c00581a083af 0xd043d5814a83af)) (q (w 0xdc201dc03b02be 0xafe19a856b057e 0x5e4130839d0075 0x45c2378179057e) (w 0x11140ea844903ae 0xee07b82c1073a 0x184144802106e1 0x542010c155022e))) (q (q (w 0x51c0df806b0162 0x1a840ea844305b2 0x8a40fa80670042 0x6e4160803b0446) (w 0x3dc1ce81170236 0xe42df815e8043 0xe61ce8179008e 0x8411180230575)) (q (w 0x186235819e8077 0x25c271831b00b1 0x57c01f84490ad6 0x3dc01c80610296) (w 0xa7438e824f0012 0xec033817904c2 0x6a201cc39d0042 0x19fc1e5403f86d2)))) (q (q (q (w 0xe4237839d007e 0x7cc3af40398042 0x1ac412186610016 0xfac22b81170236) (w 0x85a01fc39d088a 0xfc033833502f2 0xe4224844507d6 0xec010839d0372)) (q (w 0xe74160824e8043 0xee11980398452 0x32427181db0315 0x11141eb879b007f) (w 0x13cc0b68229073a 0x9441dc40598072 0x3fc0b084df056a 0x167c1a9859d091a))) (q (q (w 0x9840b48179006e 0x46c0dc8059074e 0xe4010816d022e 0xec22483290286) (w 0x104a01bc39d0452 0xc140a4403983b6 0xe201dc73d08f6 0x17c293853506c6)) (q (w 0x1660fc82bb02da 0xcd40ab85270f35 0x554224844505ca 0x5b41ce81f900b2) (w 0xfc2794059806e 0xfe0b683a70f36 0x134c0aa863d0071 0x5b41ce88090892))))))) (q (q (q (q (q (q (w 0xe42c8863c80c3 0xe60dc84d301b2 0xb9419a8283015d 0xe7401c8223088a) (w 0x18401b802102da 0x41201cc059007e 0xe7401c824f0446 0x34a01cc2c102da)) (q (w 0x45c1b882a50042 0x1b0c0aa80370ad6 0xe41eb839d0886 0xec1578164806f) (w 0x1b0c1948223006e 0x6e401c83d70886 0x861608021073a 0x9d201bc3470dcd))) (q (q (w 0x63414d83ab09f2 0xd14125804f056e 0x2413340398486 0x12ec07d81c08077) (w 0x12415b829a807f 0x166214879a8093 0xeac14086630369 0x6c43cd40618482)) (q (w 0x25e1a3855080d7 0x8fc16d85d100d1 0xd1c036828f059e 0x2be39a809d0132) (w 0x12ec090807d007d 0xfe057850b015e 0x1a058c241059d 0xfc043806d04e2)))) (q (q (q (w 0xa5c075820c810f 0x34e25d84330a4e 0x29406982810f35 0x784057834701e2) (w 0x9d401a803300a2 0x1b401f808b0162 0x8fc12a4033810e 0x1b417d8017059e)) (q (w 0xd61d5803c802f 0x97c06a822503e5 0x145412f822d0a7a 0x12423f81730712) (w 0xa042ac808b03ba 0xd43cd84bd0a5e 0xa6c1d582a506ae 0x1b402882a302ea))) (q (q (w 0x5c14780af068e 0xb6c03040358066 0x5d401fc72b059e 0x1ba4029809b0546) (w 0x2bc1a3806d006a 0x6d201ac0170066 0xea41d5866307fe 0x72416c824101ae)) (q (w 0xa8a030c06d006a 0x78404d806102d6 0x1b40198017006a 0x3243cd4017868e) (w 0xd61d4803e8067 0x193401a808b0e39 0x5e03680af002e 0x12f423f812d0a29))))) (q (q (q (q (w 0x9bc3a740358ab2 0x18617a85ac807f 0x1f440b4821104c1 0x1a8a036c1db0472) (w 0x21e0e881370d3a 0x1342052c3470205 0x3404340af868e 0x3dc283848e810f)) (q (w 0x34e02580f48163 0x35e1d580530a3d 0x366086817d09fd 0x203c164830b02ed) (w 0x15c2075c34509c6 0x126c25d857b01f6 0x5a4118845081f7 0x7ac12b84f50b52))) (q (q (w 0xd14271811701f6 0x3ac277836b004e 0x9e1aa800b08ae 0xd5a075c35704f9) (w 0x27c0c8826903de 0x190a07dc207068a 0x2ec002800302f6 0x49408840058126)) (q (w 0x14bc3cd40bb82f6 0x6fc17b812e81ff 0x4460de81890396 0x45e08e87810b05) (w 0x1e6a08dc3ab08c5 0xc7404a412d8012 0x33a04ac1590806 0x5f2067c3470c26)))) (q (q (q (w 0x94c0fb412f81ee 0x2fc1434143845a 0x64008829a828f 0x661a283128023) (w 0x2a20a4c3fb0649 0x101417640a987f2 0xebc0f381388297 0x54613b879a8273)) (q (w 0x1c0a0aac2a50ca1 0x82c10281e7048a 0x57e1ad83b482af 0x3ca0b2c58d04b1) (w 0x172c00584710162 0x30c003816f03a6 0x2c60c881ef0266 0x79425282850e91))) (q (q (w 0x2fc39c80b1023a 0x135409982030252 0x13541ab822e8163 0x7bc33380b082d3) (w 0x2c626a819102d2 0xd5a052c0a509c1 0x74c058878902ca 0x7e41a2809f01f6)) (q (w 0x27c20d830082d3 0x1c1ab81630476 0x5a409980c50186 0x7ac0f3811d02ca) (w 0x5960e981f90162 0x1c11080c50fb9 0x64404980990062 0x79c0f5811d02ca)))))) (q (q (q (q (q (w 0x84a018c1f90162 0x123c05d87dd0232 0x314107813b0f66 0xc41038235000e) (w 0xc60c880a502d2 0x4cc04481070949 0x40425940a58062 0xc601880a5017e)) (q (w 0x29606280bd01cd 0x2c604980cf0261 0x2ee14a80d502b9 0x6fa08cc0230299) (w 0x1e6a09dc1af0346 0x743cd415982b2 0x12e025846e82bb 0xd1434282990605))) (q (q (w 0xd1402580f282cb 0xae2025c09b01ee 0x19f418e879b07ee 0x1c638e80c700e2) (w 0x4c204ac0950f35 0x22c033804f00e2 0x3dc07980c70e3a 0x1c638e808b068a)) (q (w 0x1dac25d8095000d 0xd1402580f700e2 0x11c07940718e3a 0x1c74045806700e2) (w 0x12ea038c0f7068a 0x1c406c8095829a 0x12c097800681e7 0x22c07b834500ae)))) (q (q (q (w 0x15e03880f30342 0x1042038c31d026d 0x5c17e40f3868a 0x2160428130825f) (w 0xd14027833b0071 0x1c07684ac8073 0x4042378039010a 0x3dc1a281410192)) (q (w 0x1c7404580570096 0x3ba01cc0570012 0xd1438e808b0ab6 0xe601c804b01ee) (w 0xd141a08019000d 0x70200cc10d02fa 0xe54100404b83b2 0x216005846a80af))) (q (q (w 0x14b2076c00b08e1 0xd14139410186c6 0x138a086c0090f36 0x4c61a2849b0616) (w 0x4b61a2826d0259 0x14aa088c11103ed 0x78c2794169868a 0xe3c0aa866e82d7)) (q (w 0x5426c847909de 0x5ac1a384570f36 0x1ac098816909e6 0x145c088406b82d2) (w 0x7bc33380fb0266 0x6440ae83450322 0x199c0a2815c81f7 0x12b40a380bf0266))))) (q (q (q (q (w 0x5a407d80310182 0x4b4098806b0322 0xccc26f406b820e 0x3061a284e30986) (w 0x12ec054c07f0151 0x138c1a380c109b2 0x11ea035c06b068a 0x1ac24d40c1886a)) (q (w 0x3ee1a2815680d7 0x1ac09882b101b5 0x18c239846081b7 0x174051832b054e) (w 0x13d4031c24908f6 0xd14271880f003e 0x3ec08e80db0262 0x9e086806b004e))) (q (q (w 0x138c40783330975 0x126c0838027068a 0x6f4113874a804f 0x2e005802680d7) (w 0x2c22c40278c4e 0xa3412d85c68147 0x16ec12140db871e 0xe436e40fb8636)) (q (w 0x4360a984c6820f 0x4da038c00d00e1 0x99a088c0570d46 0x53c130412d8046) (w 0x4c6135859f04f2 0xc6c097800b01f5 0x3ee00582430496 0x4be116819701f1)))) (q (q (q (w 0x3ba07ac00b01e9 0x2c07840ef8016 0x51e00586ea81e3 0x1d820a7c00b0ecd) (w 0x2c13d41538016 0x4d6005813482ab 0x1a20abc00b09f9 0x2c3b540698016)) (q (w 0x5a600581b282bb 0x40a09fc00b027d 0x2c09241038016 0x5ae00586e4824b) (w 0x1200dc00b0035 0x2c06940058016 0x2e00580ba81a7 0x138a05dc04301e1))) (q (q (w 0x240a6416d8072 0x5d60ed82ac82e7 0x5d40b680ad09dd 0x6e402f80fe815b) (w 0x1b603680ad815a 0x101c036805f0f35 0x13c06d856080db 0x11bc06dc3a7057a)) (q (w 0x1fca0bac0ad00da 0x1304071846500d6 0x14d2010c16d0042 0x76c18480210202) (w 0x5d4098835302da 0x8603680ad02e6 0x42406d84c109bd 0xd4c036816d0042)))))))) (q (q (q (q (q (q (q (w 0x3ea010c0ad0262 0x6c40a6406b8282 0x3408840218042 0x101c0828020801b) (w 0x1b608780a08043 0x28611687c7025d 0x1be41088337049d 0x5640108526815b)) (q (w 0x5c00540218232 0x38e01084ba81b7 0x26406981250ce1 0x38c015815081a7) (w 0x24c0c985d281f7 0x40603480e28127 0x40404c80d70db9 0x1e6a06bc0e30056))) (q (q (w 0x8da080c0e30056 0x1c0bf80bd0a36 0x14ac0b880cf013a 0x3ec080839f0742) (w 0x9d400840cf81c6 0x42c11e85110036 0x14ac08a82d7018e 0x14c0c383850f36)) (q (w 0x33c00080030132 0x6071802b01ae 0x38c000802b020d 0x22401b40018e6a) (w 0xe07b80670e3a 0x1312008c12d0001 0x864366401b8f6e 0x18401f80488057)))) (q (q (q (w 0x3e401580170016 0x1cac09b4017814e 0x39c37c40378e06 0xae0158292807f) (w 0x8425a801b097d 0x14c04d851e8037 0x1edc05084c48093 0x401084b5097e)) (q (w 0x14e38383570022 0x5c18e80bd0225 0x1c005817f0c82 0xac05181cd013a) (w 0x242005c001014e 0x27418380b9014a 0x132c00380510046 0x1c1c00883570016))) (q (q (w 0x7c0008053014e 0x14c05380930202 0x639a80010022 0xc0a980af000d) (w 0x8425d80f70aae 0x196c27040018002 0x103c1644003898e 0x10bc041810d0a46)) (q (w 0x40b8879b0aca 0x6140e5400b87fe 0x59403a81390336 0x8da008c09d0436) (w 0x5e00084c701be 0x2da015c1850d35 0x5c154802b0082 0x2740008011000a))))) (q (q (q (q (w 0x46071800b02e2 0x138c20081050015 0xda005c4ef0022 0x71402f401180e6) (w 0x19c200bc00109b2 0x10c131830701b2 0x109c154804d02be 0x1a40b880170f36)) (q (w 0x28a00bc00101c6 0x106006802b875a 0xa021c105002d 0x1140af40038002) (w 0x16cc03280430006 0x5c4020803f01b2 0x400580e3002e 0x6c056854a8007))) (q (q (w 0x8425b824700ba 0x2e001800b0002 0x3841b280ed01b9 0x3b4131401789be) (w 0x23c02e830908ce 0x1a400b82a90492 0x2c00184e30002 0x2c01182908017)) (q (w 0xe277800309c6 0x12ec07b815700d1 0x5aa005c0210006 0x11940d085b3019a) (w 0x12ec0b680f70002 0x2e00580210006 0x5740b5814f0f99 0x3dc0ab871d03da)))) (q (q (q (w 0x5ac1158154802f 0x4ac05e81ed0112 0x5c03381a102a6 0x5e01084bb01ee) (w 0x73a001c0030016 0x7b418e808d004a 0x4c40db879a8017 0x6e13b81fb0006)) (q (w 0x9dc00d87990f35 0x9c00a401b825a 0xfe427940158006 0x5607180150f36) (w 0xdc07c4021820a 0x1cf410482928047 0x21c0e880a303fa 0x6c01382650002))) (q (q (w 0x960718003002a 0x21c051873d0045 0x5400d80030002 0x5c2948482806f) (w 0x1401b81ad042a 0xc0718015004e 0x39200bc4cb0002 0x5c01fc803027a)) (q (w 0xdc2658027035a 0x38c00c8001000a 0x16010801f0006 0x16c09a81f1039d) (w 0x1c18380290fea 0xfc06987370d42 0x2c26584d909ea 0x99404e81670162)))))) (q (q (q (q (q (w 0x9c00280250002 0xc00d80e3002a 0x514000c021003e 0x160e380008007) (w 0x2005c0c50001 0x30c0004015817e 0x661078000802f 0x200dc1910001)) (q (w 0x214000401f832a 0x962ad80008043 0x2014c1ff0001 0x8ec00040378406) (w 0x10612e8000807f 0x2021c18f0001 0x344000404582d2 0x1462bf8000809b))) (q (q (w 0x2029c1ef0001 0x1bc000405b81d2 0x17e081800080bb 0x2030c21f0001) (w 0x5bc00040658266 0x1ce0b1800080df 0x203ac2a10001 0x6ac0004083813e)) (q (w 0x2360cc8000810b 0x2047c27f0001 0x45c0004091812e 0x601880008127) (w 0x2406480850045 0xc6054849a8013 0x3c4077800f00a9 0x3d403680f080ab)))) (q (q (q (w 0x12c24b4047808e 0x4fc003404b8f26 0x3c02780670342 0x3dc04880ef01e2) (w 0x13e0e980b2801f 0x2d2036c00b000d 0x2160e880eb0fd2 0x25e051873d0105)) (q (w 0x23c3c4866700e9 0x1d601d801b00a6 0xe439287c900b9 0x3d42a1801880bb) (w 0x5c40d280790133 0xba203cc03b09de 0xe402e8079002a 0x60401d800d09de))) (q (q (w 0xba006c4ef02e2 0x674277871d0552 0xab2006c00d09c6 0xbe00685930072) (w 0x127c093814909f5 0x164c38e8523097e 0xac01784e3001a 0xae2858032801b)) (q (w 0xc140a5402f804e 0x3e40f982c701aa 0xcf202ec4e3010a 0x127203cc79b0376) (w 0x16603c84a500b2 0x124c262830b00c5 0x16c39e805d00b2 0x9c38e84e30146))))) (q (q (q (q (w 0x3401d802f0502 0x12dc03f804a80b3 0xa042718059092e 0xca017c00d005e) (w 0xbc00684a30a5e 0x13cc01884d8801b 0xbc00684e30976 0x6c06582ac801b)) (q (w 0x1cac226402f8076 0x1840d7813b06f2 0x10c09181f70126 0x199c03480370396) (w 0x23c03a802f0106 0xec006801b00a6 0xd5c09481428063 0x6c04e80370396))) (q (q (w 0x20a019c03b001a 0xc4019c03306ae 0x13a018c03b001a 0x6c03281cb002a) (w 0xc600680310076 0xc4333805306ad 0x3400d802f0106 0xca017c71d0076)) (q (w 0xc601d800d004e 0xfc0d3841b028d 0x5c003835700e6 0x27402880370396) (w 0x25c01d801b011a 0x340178031004e 0xbe383800d8076 0x127c27d821d07f9)))) (q (q (q (w 0x164c2914031897e 0xa2c02f802a8067 0xae01d802f001a 0xd5c116801101f1) (w 0x46015803b005e 0x138c00880330061 0x34145805f0056 0x1cd400640118076)) (q (w 0x2404a40118022 0xec1ab828b00be 0x142c017800d036a 0xec006828b00be) (w 0xbc00884328013 0xa2c02f800901fe 0x2638e800d0076 0x93a006c1830385))) (q (q (w 0x35414f8061072e 0x46004803b0556 0x1c2015c3090181 0x7c011831d01b6) (w 0x2401d822d01f2 0x1cdc078401f86ae 0x8601080ed004a 0x94017c047000d)) (q (w 0x3c1a480248063 0xac402b400f81ee 0x2400883050d4a 0x4a008c01f0076) (w 0x2402280ed0aee 0x114076802e8027 0x4c018401f8012 0x4e00480ed008a))))))) (q (q (q (q (q (w 0x16dc277807709e5 0xbe00980110b66 0x114018c091000d 0xce004810f01da) (w 0xa400380170131 0x124035811b0006 0xeac004803b0116 0x2404080988007)) (q (w 0x13ca002c03b000a 0x2044291402982b6 0xc27180290566 0xbc00880330b6e) (w 0x122c3ed84fa8007 0xbc0198003097e 0x43c01040038022 0x1f6425d40218012))) (q (q (w 0x7600e84f301fa 0x4429780030f36 0x1a140ef807a8007 0x22c026831d02ce) (w 0x114076810f0076 0x11c00240118012 0x114076801100da 0x13bc0b880310012)) (q (w 0x2408780ed008a 0x13439c834e800b 0x1362008c0030012 0x44271832d049a) (w 0x1638380050b66 0x5c4279859d0975 0x1e6a002c00509de 0x140018433006a)))) (q (q (q (w 0x7a001c0210b6e 0xc01c80ed004a 0x5405d40058012 0x19c23285b3049a) (w 0x3dc0b6800f000a 0x8a001c0090006 0x9c00140058076 0x74402080048023)) (q (w 0x1512002c03b010e 0xf43cd847f02c2 0x24026831d0e72 0x441ab80050026) (w 0xa040da401f8006 0xd5c0018005003e 0x4400e40058022 0x14297879b000a))) (q (q (w 0x62001c0030e6a 0x3c403e802d001a 0x5409080ef00aa 0x5b425d800f080a) (w 0x4c001806701ee 0xac27140038012 0x23c000879b09e6 0x3cc041852b06ae)) (q (w 0x3b40b580670156 0x1c08e806f00e6 0x5400b81d303d2 0x72c2a6811f0016) (w 0xc00d808900ca 0x90076 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h48 h79 h87 h95 h96 h109 h112 h115 h123 h125 h128 h143
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u23 := (R (R (R Z4024 u45 45) u87 87) u109 109)
  have u32 := (R (R (R Z4069 u45 45) u96 96) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u51 := (R (R (R Z4127 u45 45) u109 109) u115 115)
  have u31 := (R u63 (R u32 (R u23 Z1562 23) 32) 63)
  have u55 := (R u63 (R u51 (R u23 Z2824 23) 51) 63)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1478,(R u63 Z3030 63),(R u65 Z24 65)⟩,⟨(R u79 Z539 79),(R u98 Z1938 98),Z3902,(R u79 Z539 79)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2221 u123 123),Z4166,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z2750 u125 125),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨Z185,Z1534,(R (R Z3119 u123 123) u128 128),Z185⟩,⟨Z562,Z2009,Z3937,Z562⟩,⟨(R u51 (R u23 Z935 23) 51),Z2269,(R u51 (R u23 Z935 23) 51),(R u51 (R u23 Z935 23) 51)⟩,⟨(R u18 Z1303 18),Z2799,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1739 98),Z3223,(R Z295 u66 66)⟩,⟨Z652,Z2056,Z4047,Z652⟩,⟨Z1057,(R u63 Z2399 63),Z1057,Z1057⟩,⟨(R (R Z1366 u31 31) u155 155),(R Z2911 u128 128),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1837 98),Z3493,(R u1 Z420 1)⟩,⟨(R u79 Z755 79),(R u98 Z2157 98),Z4113,(R u79 Z755 79)⟩,⟨(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R (R (R u51 Z2620 51) u55 55) u179 179),(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1412 32),Z2992,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1495 u95 95) u125 125),(R u63 Z3037 63),(R u65 Z115 65)⟩,⟨(R u79 Z544 79),(R u98 Z1949 98),Z3913,(R u79 Z544 79)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2229 48),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1265,Z2755,Z1265,Z1265⟩⟩,⟨⟨(R u65 Z225 65),Z1546,(R u63 Z3126 63),(R u65 Z225 65)⟩,⟨Z599,(R u48 Z2019 48),Z3945,Z599⟩,⟨(R u82 Z998 82),Z2329,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u127 Z2840 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z330,(R u51 Z1763 51),(R (R Z3227 u125 125) u128 128),Z330⟩,⟨Z700,(R (R Z2089 u33 33) u45 45),Z4054,Z700⟩,⟨(R (R Z1072 u81 81) u87 87),(R u48 Z2448 48),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2947,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1841 98),Z3559,(R u65 Z443 65)⟩,⟨(R u79 Z768 79),(R u98 Z2163 98),Z4121,(R u79 Z768 79)⟩,⟨Z1182,Z2690,Z1182,Z1182⟩,⟨Z1428,Z2998,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1500,(R (R Z3092 u64 64) u188 188),(R u65 Z126 65)⟩,⟨Z548,(R (R Z1983 u55 55) u167 167),Z3918,Z548⟩,⟨Z814,(R u48 Z2240 48),Z814,Z814⟩,⟨Z1274,Z2782,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R Z1552 u96 96),(R u63 Z3139 63),(R u65 Z237 65)⟩,⟨Z614,(R u48 Z2028 48),Z3959,Z614⟩,⟨(R u82 Z1008 82),Z2375,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1790,(R u63 Z3239 63),(R u79 Z341 79)⟩,⟨Z715,(R (R Z2115 u97 97) u109 109),Z4062,Z715⟩,⟨(R u82 Z1107 82),(R (R (R u48 Z2460 48) u64 64) u176 176),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1894,Z3661,(R u65 Z450 65)⟩,⟨(R (R u79 Z774 79) u95 95),(R Z2195 u171 171),(R (R Z4130 u45 45) u109 109),(R (R u79 Z774 79) u95 95)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z2697 u114 114) u115 115),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1440,(R Z3015 u114 114),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u32 Z1514 32),Z3112,(R u65 Z130 65)⟩,⟨(R u79 Z555 79),Z2005,Z3929,(R u79 Z555 79)⟩,⟨(R u82 Z907 82),Z2257,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1285 u81 81),Z2789,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z276,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R Z3200 u64 64) u190 190),Z276⟩,⟨Z618,Z2043,Z4039,Z618⟩,⟨(R u82 Z1012 82),(R (R Z2379 u109 109) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,(R Z2906 u128 128),Z1341,Z1341⟩⟩,⟨⟨Z401,(R u98 Z1827 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z401⟩,⟨Z719,(R u98 Z2148 98),(R (R Z4104 u45 45) u109 109),Z719⟩,⟨(R u82 Z1119 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u32 Z1400 32),Z2966,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1916 34),Z3866,(R Z509 u66 66)⟩,⟨(R u32 Z789 32),Z2205,Z4162,(R u32 Z789 32)⟩,⟨Z1224,Z2733,Z1224,Z1224⟩,⟨Z1447,(R u63 (R u51 Z3023 51) 63),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1479,(R u63 Z3031 63),(R u65 Z25 65)⟩,⟨Z541,(R u98 Z1942 98),Z3906,Z541⟩,⟨(R u32 Z794 32),(R Z2222 u123 123),Z4167,(R u32 Z794 32)⟩,⟨Z1235,(R Z2751 u125 125),Z1235,Z1235⟩⟩,⟨⟨(R Z191 u66 66),Z1535,(R (R Z3120 u123 123) u128 128),(R Z191 u66 66)⟩,⟨Z594,Z2010,Z3938,Z594⟩,⟨Z951,(R Z2270 u112 112),Z951,Z951⟩,⟨(R u82 Z1316 82),(R Z2802 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3224 u125 125) u128 128),Z300⟩,⟨(R u79 Z656 79),(R Z2058 u112 112),Z4048,(R u79 Z656 79)⟩,⟨Z1058,(R u127 Z2425 127),Z1058,Z1058⟩,⟨(R (R Z1367 u31 31) u155 155),Z2912,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1838 98),Z3496,(R u1 Z421 1)⟩,⟨(R u79 Z757 79),(R u98 Z2158 98),(R (R Z4114 u45 45) u109 109),(R u79 Z757 79)⟩,⟨(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),Z2647,(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1413 32),Z2994,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),Z3071,(R u65 Z117 65)⟩,⟨(R u79 Z545 79),Z1958,Z3914,(R u79 Z545 79)⟩,⟨(R u79 Z804 79),(R u48 Z2230 48),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1267,Z2767,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z231 65),(R Z1547 u96 96),(R u63 Z3128 63),(R u65 Z231 65)⟩,⟨Z610,(R u48 Z2020 48),Z3949,Z610⟩,⟨(R u82 Z999 82),(R u48 Z2341 48),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),(R u127 Z2846 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1777,(R Z3228 u125 125),(R u79 Z331 79)⟩,⟨Z701,Z2093,(R (R Z4055 u45 45) u109 109),Z701⟩,⟨(R (R Z1075 u81 81) u87 87),(R (R (R u48 Z2456 48) u64 64) u176 176),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2948,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1877 u33 33) u45 45),Z3632,(R u65 Z446 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2170,Z4122,(R (R u79 Z771 79) u95 95)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2691,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1429,Z3003,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1503 32),(R (R Z3093 u64 64) u188 188),(R u65 Z127 65)⟩,⟨(R u79 Z550 79),Z1986,Z3923,(R u79 Z550 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R u48 Z2242 48),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1277,Z2783,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3183,(R u65 Z238 65)⟩,⟨Z615,(R u48 Z2031 48),Z3960,Z615⟩,⟨(R u82 Z1009 82),(R (R Z2376 u109 109) u112 112),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1795 u97 97) u115 115),(R u63 Z3242 63),(R u79 Z344 79)⟩,⟨Z716,(R (R Z2116 u97 97) u109 109),Z4063,Z716⟩,⟨(R u82 Z1109 82),Z2488,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1900 u97 97) u109 109),Z3697,(R u65 Z452 65)⟩,⟨(R (R u79 Z775 79) u95 95),Z2197,(R (R Z4131 u45 45) u109 109),(R (R u79 Z775 79) u95 95)⟩,⟨(R u23 Z1192 23),Z2700,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z1441 u96 96),(R Z3016 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨Z139,(R u32 Z1516 32),Z3113,Z139⟩,⟨(R u79 Z556 79),Z2006,(R (R Z3930 u45 45) u109 109),(R u79 Z556 79)⟩,⟨(R u82 Z910 82),Z2258,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1286 u81 81),Z2793,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z287,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3201 u64 64) u190 190),Z287⟩,⟨(R u79 Z645 79),Z2044,(R (R Z4040 u45 45) u109 109),(R u79 Z645 79)⟩,⟨Z1023,Z2382,Z1023,Z1023⟩,⟨Z1350,(R Z2907 u128 128),Z1350,Z1350⟩⟩,⟨⟨Z402,(R u98 Z1828 98),Z3324,Z402⟩,⟨(R u79 Z751 79),(R u98 Z2151 98),Z4109,(R u79 Z751 79)⟩,⟨(R u82 Z1120 82),(R u51 Z2603 51),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),Z2977,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1932 98),Z3895,(R Z510 u66 66)⟩,⟨(R u48 Z790 48),Z2211,Z4163,(R u48 Z790 48)⟩,⟨Z1227,Z2739,Z1227,Z1227⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z3024 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1481,(R u63 (R u51 Z3035 51) 63),(R u65 Z28 65)⟩,⟨Z542,(R u98 Z1943 98),Z3907,Z542⟩,⟨(R u48 Z795 48),Z2223,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R Z1260 u17 17),(R Z2752 u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1536,(R (R Z3122 u123 123) u128 128),(R u1 Z206 1)⟩,⟨Z597,Z2011,Z3939,Z597⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R Z2271 u112 112),(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u82 Z1319 82),(R Z2804 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u23 Z310 23),Z1746,(R (R Z3225 u125 125) u128 128),(R u23 Z310 23)⟩,⟨(R u79 Z658 79),(R Z2059 u112 112),Z4049,(R u79 Z658 79)⟩,⟨Z1069,(R u127 (R u79 Z2427 79) 127),Z1069,Z1069⟩,⟨Z1370,Z2919,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1839 98),Z3517,(R u65 Z437 65)⟩,⟨(R u79 Z761 79),(R u98 Z2160 98),Z4119,(R u79 Z761 79)⟩,⟨(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),(R u51 Z2652 51),(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151)⟩,⟨Z1423,Z2995,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1497 u95 95) u125 125),Z3087,(R u65 Z118 65)⟩,⟨Z546,(R (R Z1979 u55 55) u167 167),Z3916,Z546⟩,⟨(R u79 Z805 79),Z2233,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1268,Z2768,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z232 65),(R Z1549 u96 96),(R u63 Z3135 63),(R u65 Z232 65)⟩,⟨Z612,Z2021,(R (R Z3951 u45 45) u109 109),Z612⟩,⟨(R u82 Z1000 82),(R u48 Z2345 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),(R (R Z2855 u87 87) u115 115),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z333,Z1779,(R Z3229 u128 128),Z333⟩,⟨Z707,Z2106,Z4060,Z707⟩,⟨(R u18 Z1094 18),(R (R (R u48 Z2458 48) u64 64) u176 176),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1391 u123 123),Z2958,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1881,Z3639,(R u65 Z447 65)⟩,⟨(R u79 Z772 79),(R Z2191 u171 171),(R (R Z4128 u45 45) u109 109),(R u79 Z772 79)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2693,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1430,Z3004,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1504 32),(R (R Z3094 u64 64) u188 188),(R u65 Z128 65)⟩,⟨(R u79 Z551 79),Z1988,Z3924,(R u79 Z551 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2252,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1280,Z2787,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3187,(R u65 Z239 65)⟩,⟨Z616,Z2040,Z4034,Z616⟩,⟨(R u82 Z1010 82),(R (R Z2377 u109 109) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1334 82),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z1796 u97 97) u115 115),(R (R (R u63 (R (R Z3247 u31 31) u55 55) 63) u64 64) u191 191),(R Z349 u87 87)⟩,⟨Z717,(R u34 Z2134 34),Z4064,Z717⟩,⟨(R u82 Z1113 82),(R u51 Z2499 51),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1395 32),(R (R Z2964 u123 123) u125 125),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z486,(R (R Z1903 u97 97) u109 109),Z3756,Z486⟩,⟨(R (R u79 Z776 79) u95 95),Z2198,(R (R Z4132 u45 45) u109 109),(R (R u79 Z776 79) u95 95)⟩,⟨(R u32 Z1197 32),Z2727,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1442 u96 96),(R Z3017 u114 114),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨Z175,Z1532,Z3117,Z175⟩,⟨(R u79 Z557 79),Z2007,Z3935,(R u79 Z557 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2259,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1288,Z2794,Z1288,Z1288⟩⟩,⟨⟨Z288,(R u98 Z1735 98),Z3221,Z288⟩,⟨(R u79 Z646 79),Z2047,Z4045,(R u79 Z646 79)⟩,⟨(R u23 Z1038 23),(R u63 (R u48 Z2388 48) 63),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2909 u128 128),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z403,(R u98 Z1829 98),Z3328,Z403⟩,⟨(R u79 Z752 79),(R u98 Z2152 98),Z4110,(R u79 Z752 79)⟩,⟨(R u82 Z1121 82),(R (R (R u51 Z2615 51) u55 55) u179 179),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1404,Z2978,Z1404,Z1404⟩⟩,⟨⟨Z512,(R u98 Z1936 98),Z3896,Z512⟩,⟨(R u32 Z791 32),(R Z2217 u123 123),Z4164,(R u32 Z791 32)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z2747 u125 125),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 Z3025 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1490,(R u63 (R u51 Z3036 51) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z543 79),(R u98 Z1948 98),(R (R Z3908 u45 45) u109 109),(R u79 Z543 79)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2224 48),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1262,Z2753,Z1262,Z1262⟩⟩,⟨⟨(R u1 Z213 1),Z1545,(R u63 Z3125 63),(R u1 Z213 1)⟩,⟨Z598,(R u48 Z2016 48),Z3944,Z598⟩,⟨(R u82 Z997 82),(R Z2275 u112 112),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R u127 Z2834 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1751,(R (R Z3226 u125 125) u128 128),(R u79 Z328 79)⟩,⟨(R Z669 u109 109),Z2064,Z4053,(R Z669 u109 109)⟩,⟨(R (R Z1070 u81 81) u87 87),(R u127 (R u79 Z2428 79) 127),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R Z1388 u95 95),Z2946,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1840 98),Z3553,(R u65 Z440 65)⟩,⟨(R u79 Z765 79),(R u98 Z2161 98),Z4120,(R u79 Z765 79)⟩,⟨(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R u51 Z2656 51),(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151)⟩,⟨Z1424,Z2997,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),Z3091,(R u65 Z125 65)⟩,⟨Z547,(R (R Z1982 u55 55) u167 167),Z3917,Z547⟩,⟨(R u79 Z808 79),(R u48 Z2235 48),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1273,Z2781,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z233 65),(R Z1550 u96 96),(R u63 Z3137 63),(R u65 Z233 65)⟩,⟨Z613,(R u48 Z2025 48),Z3957,Z613⟩,⟨(R u82 Z1007 82),Z2374,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1781,(R u63 Z3237 63),(R u79 Z335 79)⟩,⟨Z713,(R (R Z2112 u97 97) u109 109),Z4061,Z713⟩,⟨(R u82 Z1103 82),(R (R (R u48 Z2459 48) u64 64) u176 176),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1882,Z3641,(R u65 Z449 65)⟩,⟨(R (R u79 Z773 79) u95 95),(R Z2193 u171 171),(R (R Z4129 u45 45) u109 109),(R (R u79 Z773 79) u95 95)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z2696 u114 114) u115 115),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1436,(R Z3013 u114 114),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u32 Z1513 32),(R (R Z3096 u64 64) u188 188),(R u65 Z129 65)⟩,⟨Z554,Z2003,Z3928,Z554⟩,⟨(R u82 Z906 82),Z2253,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1282 u81 81),Z2788,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z244,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R Z3198 u64 64) u190 190),Z244⟩,⟨Z617,Z2041,Z4038,Z617⟩,⟨(R u82 Z1011 82),(R (R Z2378 u109 109) u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1337,Z2897,Z1337,Z1337⟩⟩,⟨⟨Z400,(R u98 Z1826 98),(R u127 Z3260 127),Z400⟩,⟨Z718,(R u98 Z2145 98),Z4103,Z718⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1399 32),Z2965,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z497,(R u34 Z1910 34),Z3848,Z497⟩,⟨Z777,Z2200,Z4161,Z777⟩,⟨(R u32 Z1200 32),Z2732,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1446 u96 96),(R u63 Z3019 63),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨Z184,Z1533,(R (R Z3118 u123 123) u128 128),Z184⟩,⟨Z558,Z2008,Z3936,Z558⟩,⟨Z917,Z2265,Z917,Z917⟩,⟨(R u18 Z1297 18),Z2795,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z289,(R u98 Z1736 98),Z3222,Z289⟩,⟨(R u79 Z647 79),Z2053,Z4046,(R u79 Z647 79)⟩,⟨(R Z1048 u17 17),(R u63 (R u48 Z2390 48) 63),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2910 u128 128),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z405,(R u98 Z1836 98),Z3488,Z405⟩,⟨(R u79 Z754 79),(R u98 Z2154 98),Z4112,(R u79 Z754 79)⟩,⟨Z1126,(R (R (R u51 Z2616 51) u55 55) u179 179),Z1126,Z1126⟩,⟨(R u32 Z1407 32),(R Z2990 u50 50),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z522,(R u98 Z1937 98),Z3901,Z522⟩,⟨(R u48 Z792 48),(R Z2219 u123 123),Z4165,(R u48 Z792 48)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z2748 u125 125),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R (R Z1471 u31 31) u157 157),(R u63 (R u51 Z3029 51) 63),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
