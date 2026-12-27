import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2552012 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201096216) (lf 90119) (lf 90119)) (lf 12416589993) (lf 14698520779) (lf 1657386792259289136)) (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688721) (lf 120410953375891) (lf 2040049)) (node (node (lf 118207768879251) (lf 15436914790) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501730326) (lf 1117012018962530456) (lf 3506487)) (node (lf 1288081172555055118) (lf 499757) (lf 1892455) (lf 3359079))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 11611234443) (lf 13758980237) (lf 133605898215603)) (node (node (lf 10035389090457605750796) (lf 117659958689846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 32439284441139) (lf 7852433429) (lf 3178761)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 990912328639266970) (lf 3547567)) (node (lf 434221) (lf 11953940565911115726914) (lf 127008761233574) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 639006) (lf 92919001391241) (lf 92919001391241)) (lf 11611234445) (lf 5436465229) (lf 134706483601589)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 121510666338460) (lf 3408207)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 10403045515) (lf 639011) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 50033618231379) (lf 136905641238713)) (node (node (lf 1237015) (lf 16241279054) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 66526426882121) (lf 3309867)) (node (lf 10478164998020038606868) (lf 103366643826858) (lf 193520355475536) (lf 3359067)) (node (lf 6715398561535624495238) (lf 14027399367) (lf 7584194637) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 119860459298954) (lf 16175145137)) (node (node (lf 25840603750411) (lf 11677581358) (lf 25840603750411) (lf 25840603750411)) (lf 7583703081) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 118209782145171) (lf 16242221170) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 51133398278171) (lf 3359035)) (node (lf 10805805208) (lf 103916332548268) (lf 56631493189671) (lf 3178857))) (node (node (node (lf 13355786375) (lf 10469810204) (lf 13355786375) (lf 13355786375)) (lf 12550758539) (lf 14832738445) (lf 133605831098546)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 14295916693) (lf 3277077)) (node (lf 1269787) (lf 3825639449) (lf 6241869901) (lf 3260741)) (node (lf 1482915) (lf 1745101) (lf 62129454243881) (lf 3539315))) (node (node (node (lf 1138699) (lf 1875998) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 5436465169) (lf 66528306077785)) (node (node (lf 14161207443) (lf 14630469699) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 119311441649815) (lf 3195173)) (node (lf 120407060603019) (lf 33539064487963) (lf 778327) (lf 3539279)) (node (lf 88859811084653856798556166) (lf 127007083520135) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 50033618214931) (lf 136904835801273)) (node (node (lf 30238650343447) (lf 15369683030) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 8120901705) (lf 3457327)) (node (lf 103914386186381) (lf 102816283967642) (lf 13060808269526108487714) (lf 3539291)) (node (lf 3288670247) (lf 14564335817) (lf 16175177901) (lf 9664503824)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 6241787981) (lf 64329148424243)) (node (node (lf 43432789794823) (lf 15369355310) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 5973385299) (lf 3293443)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3522875)) (node (lf 352291) (lf 21475328056) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 44535523139599) (lf 66528306159669)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3522841)) (node (lf 50029859676187) (lf 8120639513) (lf 761941) (lf 3342663)) (node (lf 1482925) (lf 1630279) (lf 66528037642281) (lf 3375481))) (node (node (node (lf 2885804043) (lf 16643981342) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 7583965257) (lf 1693419988130267224)) (node (node (lf 7748434236364146507923) (lf 16241279043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 118761685827734) (lf 3326245)) (node (lf 837755303000948874) (lf 1414163272303001626) (lf 6376087631) (lf 3293523)) (node (lf 127005338443943) (lf 1646665) (lf 15906660523) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 1876131) (lf 86321394720907) (lf 86321394720907)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 7852499005)) (node (node (lf 30238650327059) (lf 136353804124246) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 136903762043093) (lf 3162419)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 827491) (lf 3440993)) (node (lf 3825606697) (lf 14564270217) (lf 1974385) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 7315496973) (lf 1666395641519685682)) (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 6241853525) (lf 3482023)) (node (lf 119307280490633) (lf 1515577) (lf 120410684874907) (lf 3440961)) (node (lf 1400995) (lf 614467) (lf 127008828350631) (lf 3457393))) (node (node (node (lf 9740061028098951421958) (lf 11677319198) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 7315267629) (lf 12322848423588720623630) (lf 8121131061)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 48934106488855) (lf 3522845)) (node (lf 32437673615371) (lf 101717107875993) (lf 761885) (lf 3244363)) (node (lf 1368103) (lf 56630687948871) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 132505178579089) (lf 16712114409)) (node (node (lf 99516339658901) (lf 827470) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 66526426882133) (lf 3309863)) (node (lf 981886983751221386) (lf 103916399648939) (lf 6375989279) (lf 3473751)) (node (lf 100617059360903) (lf 5973352521) (lf 15839543466) (lf 9663922192))) (node (node (node (lf 112711552966797) (lf 16107462768) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 118211795902611) (lf 208914994659388)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 31339772698647) (lf 136903762043033) (lf 3359031)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 1876195) (lf 3539297)) (node (lf 11879653543) (lf 50033081294923) (lf 62129454063665) (lf 10939990040))))) (node (node (node (node (node (lf 548871) (lf 10201186328) (lf 548871) (lf 548871)) (lf 11879653513) (lf 120410282221707) (lf 16175177961)) (node (node (lf 25840603766799) (lf 100067235512366) (lf 25840603766799) (lf 25840603766799)) (lf 3288702993) (lf 133605092909203) (lf 2031856)) (node (node (lf 100615582834823) (lf 16107044965) (lf 100615582834823) (lf 100615582834823)) (lf 1396146124410372118) (lf 1117012018962432152) (lf 3522871)) (node (lf 1288081172555022350) (lf 499741) (lf 57731273482311) (lf 3424615))) (node (node (node (lf 9597689991) (lf 10469621788) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 14832771277) (lf 134156727894226)) (node (node (lf 6493974569610265067656) (lf 119858981978166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 14564368595) (lf 3178765)) (node (lf 7969822186296669536392) (lf 8120639543) (lf 120410617757850) (lf 3178821)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1908841) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 14362001438) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 62127843434573) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3490079)) (node (lf 102814874558611) (lf 833265998702641304) (lf 121510666272924) (lf 3440975)) (node (lf 56628003266567) (lf 98531217821732469624815622) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 11476787339) (lf 1335374) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 63227757764691) (lf 16712016089)) (node (node (lf 17044108140563) (lf 16643981390) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 66526426882073) (lf 3326251)) (node (lf 10478164998020038606860) (lf 103366643826842) (lf 193520355442768) (lf 3391835)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 7584194605) (lf 9664315408)))) (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 43432789794827) (lf 117659421818926) (lf 43432789794827) (lf 43432789794827)) (lf 7583703057) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 118209782145159) (lf 16643981413) (lf 118209782145159) (lf 118209782145159)) (lf 100617327796375) (lf 51133398212635) (lf 3391803)) (node (lf 10805805200) (lf 103915929829532) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 15906480269) (lf 2007157)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 14832836821) (lf 3211543)) (node (lf 17044376608787) (lf 8120639541) (lf 761947) (lf 3293509)) (node (lf 1417385) (lf 1876173) (lf 66527500755017) (lf 3309941))) (node (node (node (lf 1006739467) (lf 15435874334) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 62127843434513) (lf 66528306077753)) (node (node (lf 12013756563) (lf 1876035) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 118211661586583) (lf 3227941)) (node (lf 120409073885339) (lf 33539064422427) (lf 778319) (lf 3244369)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 63227757748243) (lf 1121530463204868280)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 12416622741) (lf 5973286937) (lf 3506479)) (node (lf 121508719763613) (lf 1548349) (lf 16309346531) (lf 3318163)) (node (lf 3825541159) (lf 15638077641) (lf 15906480301) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 10994466657705893576714) (lf 7315529805) (lf 63228563054643)) (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 6241820755) (lf 3326211)) (node (node (lf 10330573028832560988180) (lf 133057014022256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3350935)) (node (lf 417827) (lf 21475328048) (lf 128108608643271) (lf 3309933))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 44535523106831) (lf 7852679253)) (node (node (lf 1812111379) (lf 12482887738) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 1761367) (lf 3244315)) (node (lf 50031738724379) (lf 94300641405253634983526424) (lf 6241820701) (lf 3424585)) (node (lf 1876141) (lf 47834058006599) (lf 108807456308923179341512744) (lf 3424633))) (node (node (node (lf 5033287691) (lf 11677319203) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 5436416017) (lf 1693419988130267192)) (node (node (lf 46732801187861) (lf 16643981379) (lf 46732801187861) (lf 46732801187861)) (lf 4094074931) (lf 118211594469526) (lf 3162407)) (node (lf 981870491076804746) (lf 1414163272302936090) (lf 6376087583) (lf 3342675)) (node (lf 100616656707719) (lf 5436416071) (lf 15906463915) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 15435874339) (lf 112711552835723) (lf 112711552835723)) (lf 1450033) (lf 102158438020455122562727954) (lf 7315628093)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 119311441764505) (lf 3277107)) (node (lf 8117288054694580748428) (lf 499771) (lf 860261) (lf 3473761)) (node (lf 3288670217) (lf 15638012041) (lf 62129722695761) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 95667980976156) (lf 2617368583) (lf 2617368583)) (lf 11745468587) (lf 14027432139) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 7852466261) (lf 3514795)) (node (lf 119309428007061) (lf 3825655861) (lf 120960977617098) (lf 3473729)) (node (lf 1466531) (lf 680003) (lf 127558852821190) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 12214255646) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 12322848423588720590862) (lf 112434528969722038816768052)) (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 47834326425623) (lf 3359007)) (node (lf 50029859659787) (lf 136901614297257) (lf 121510733455517) (lf 3293515)) (node (lf 56628003282983) (lf 47834057990151) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 10403029131) (lf 12482723875) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 132505178546321) (lf 16712114393)) (node (node (lf 117108525703317) (lf 1876046) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 5973401673) (lf 3326247)) (node (lf 1286173) (lf 103916399648923) (lf 6241853521) (lf 3490135)) (node (lf 127005875364007) (lf 7047094345) (lf 15839346858) (lf 95667175669776))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688745) (lf 133605361361107) (lf 208914457788476)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 136903762026649) (lf 3408183)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 1908965) (lf 3162467)) (node (lf 12416524455) (lf 50033081278475) (lf 1657386792527921232) (lf 95667712540696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657945423896) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 13758980235) (lf 132507057856689)) (node (node (lf 43432789811215) (lf 102266258800686) (lf 43432789811215) (lf 43432789811215)) (lf 7583703085) (lf 133605361344659) (lf 3162371)) (node (node (lf 118207768879239) (lf 16108003440) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957927) (lf 1117012018828214424) (lf 3211577)) (node (lf 10551960965571011592206) (lf 103916399665309) (lf 57731273482279) (lf 3457383))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 12550791339) (lf 15906513101) (lf 134156727894194)) (node (node (lf 7674566190327676371080) (lf 12214640694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878454323) (lf 14832804051) (lf 3244303)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 1810525) (lf 3195205)) (node (lf 1384611) (lf 1745097) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 110512261177481) (lf 14630469662) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 5436465225) (lf 1117027413064843444)) (node (node (lf 10403111059) (lf 639043) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 119311441748167) (lf 3522847)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 121510263619740) (lf 3457359)) (node (lf 56628540137479) (lf 127008023060679) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (lf 97318524477583) (lf 63228026200147) (lf 16712016057)) (node (node (lf 30238247673875) (lf 119861129461846) (lf 30238247673875) (lf 30238247673875)) (lf 12148170901) (lf 8120901717) (lf 3359023)) (node (lf 10478164998020038557708) (lf 103366643761306) (lf 1859683) (lf 3440987)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 13429734148748914294828) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 5436448843) (lf 1990771)) (node (node (lf 43433863536651) (lf 119858445107246) (lf 43433863536651) (lf 43433863536651)) (lf 91882494582086001678942224) (lf 1089990970954113170) (lf 3260675)) (node (node (lf 819738705199775878) (lf 16644874360) (lf 819738705199775878) (lf 819738705199775878)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3440955)) (node (lf 1335331) (lf 4094107697) (lf 1612345848116297766) (lf 3309929))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 8707854109071898132620) (lf 8121131123)) (node (node (lf 7674638256168252833928) (lf 133053121708086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3277079)) (node (lf 17044376608779) (lf 3825541145) (lf 6241869853) (lf 3342661)) (node (lf 1482921) (lf 1876181) (lf 66527500754985) (lf 3342709))) (node (node (node (lf 1812045835) (lf 16107044894) (lf 1812045835) (lf 1812045835)) (lf 15906349229) (lf 7583965261) (lf 66528305946681)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3260709)) (node (lf 120409073868947) (lf 32439015923739) (lf 778271) (lf 3162451)) (node (lf 100617059377319) (lf 117661167575174) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 1876003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688270) (lf 63228026183699) (lf 7852630109)) (node (node (lf 30238247673863) (lf 131955757547606) (lf 30238247673863) (lf 30238247673863)) (lf 16443187381) (lf 8120901657) (lf 3522863)) (node (lf 121508719730837) (lf 4094124085) (lf 1089997568963535010) (lf 3375457)) (node (lf 2751782921) (lf 14027399305) (lf 132507057627309) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 10469228572) (lf 1105927) (lf 1105927)) (lf 10994520700901422022666) (lf 5436448781) (lf 1666395641519816786)) (node (node (lf 43433863667727) (lf 131953073193006) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 7852433491) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 136355548954736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101167352037526) (lf 121510733439179) (lf 3375425)) (node (lf 811043) (lf 21475295280) (lf 128108608643239) (lf 3285391))) (node (node (node (lf 13356032135) (lf 286750) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 43435743043599) (lf 7852679221)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 100617462112403) (lf 48934106587207) (lf 3391773)) (node (lf 32437673615379) (lf 101717107974297) (lf 761933) (lf 3162443)) (node (lf 1876149) (lf 56630151028807) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 2885902347) (lf 11678277678) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 7583965201) (lf 1693419988130136120)) (node (node (lf 10182981059645284720658) (lf 14362001486) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852171315) (lf 1777753) (lf 3211559)) (node (lf 981886983818403986) (lf 11584825526706189451290) (lf 6376054863) (lf 3359063)) (node (lf 127005875314855) (lf 5973286983) (lf 15235375275) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 120410953392339) (lf 208914994790492)) (node (node (lf 47832446984211) (lf 15369715802) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796967) (lf 136903762043081) (lf 3309875)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 893029) (lf 3490145)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 62129722695729) (lf 10200793112)))) (node (node (node (node (lf 4764852231) (lf 100066027552796) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 14832738507) (lf 134706483716307)) (node (node (lf 79174434898054) (lf 12214362166) (lf 79174434898054) (lf 79174434898054)) (lf 1080961228892078224) (lf 5973385237) (lf 3547567)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 120960977617050) (lf 3506497)) (node (lf 1859747) (lf 811075) (lf 127558852821158) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 12482723870) (lf 92918464454791) (lf 92918464454791)) (lf 11879686315) (lf 12322848423038629232654) (lf 136905641320661)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 12617996333166656897094) (lf 3408159)) (node (lf 50031738740763) (lf 136901614297241) (lf 121510733389981) (lf 3342667)) (node (lf 56628540153895) (lf 56630151012359) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 131955422757064) (lf 16712114361)) (node (node (lf 954862087250813074) (lf 15435874382) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074901) (lf 8120901719) (lf 3162411)) (node (lf 33537051025421) (lf 103916399583387) (lf 1585318752055656528) (lf 3539287)) (node (lf 127005338427527) (lf 7047159881) (lf 15168258218) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 3288719377) (lf 120410819158163) (lf 1711431637323710524)) (node (node (lf 84023517546404981246148614) (lf 136354072559706) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146674501828646) (lf 136903761928345) (lf 3424567)) (node (lf 17044242358287) (lf 4094074909) (lf 1941733) (lf 3309923)) (node (lf 11342766217) (lf 12175202411205714526218) (lf 1657386792527921200) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 119856968712216) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 14698504331) (lf 16175177905)) (node (node (lf 43433863553039) (lf 11677491246) (lf 43433863553039) (lf 43433863553039)) (lf 3288670225) (lf 981902380739747986) (lf 3187075)) (node (node (lf 118209782161559) (lf 16241279077) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957911) (lf 1794139) (lf 3326265)) (node (lf 88521223381137) (lf 103916399599773) (lf 57731273252903) (lf 3506535))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 11745452171) (lf 15906611405) (lf 134156727763122)) (node (node (lf 7674638247921714299016) (lf 15369420854) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 16443416787) (lf 3457297)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 6241869909) (lf 3227973)) (node (lf 1417379) (lf 1876169) (lf 62129454243913) (lf 3506547))) (node (node (node (lf 900812294652502150) (lf 827422) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 7583965263) (lf 2039929)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 119311441748119) (lf 3178789)) (node (lf 102814874558603) (lf 1531963) (lf 778331) (lf 3490127)) (node (lf 88858040197222780681601030) (lf 118210990497927) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 63228026216531) (lf 16711884985)) (node (node (lf 17044108140551) (lf 14362124374) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 5973385241) (lf 3440943)) (node (lf 103914654638235) (lf 846779546229620890) (lf 13060754226330580041762) (lf 3490139)) (node (lf 1384489) (lf 13490512009) (lf 16175177933) (lf 119856431841296)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 6241755211) (lf 64329148555315)) (node (node (lf 25840603750407) (lf 11677769774) (lf 25840603750407) (lf 25840603750407)) (lf 97318524526737) (lf 1744981) (lf 3285391)) (node (node (lf 963853893275631750) (lf 131956831289446) (lf 963853893275631750) (lf 963853893275631750)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3506491)) (node (lf 319523) (lf 175925887434800) (lf 1612345848116068390) (lf 3342697))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 44535523139655) (lf 66528306159701)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3424537)) (node (lf 32437673631771) (lf 8120639529) (lf 6241869853) (lf 3162439)) (node (lf 1876137) (lf 125358554317000) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 1812062219) (lf 16241279006) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 5436448785) (lf 66527500640313)) (node (node (lf 14161436819) (lf 16107044931) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 118761685926038) (lf 3309861)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 6376087639) (lf 3277139)) (node (lf 96218610196615) (lf 126457260597382) (lf 15906660555) (lf 3473791))) (node (node (node (lf 9887797121270329483274) (lf 1335397) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768655502) (lf 102157552558725185994768402) (lf 7852630077)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3211569)) (node (lf 121508719730829) (lf 4094124077) (lf 1876069) (lf 3408225)) (node (lf 7046766631) (lf 15638143177) (lf 1080994217999302828) (lf 133050571571216)))) (node (node (node (node (lf 1006706695) (lf 10469269532) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 7315628109) (lf 1666395641519816754)) (node (node (lf 81605370723237347941498886) (lf 133052584837166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849681) (lf 5704933397) (lf 3449251)) (node (node (lf 88520954929289) (lf 136355683172466) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 121510733373595) (lf 3408193)) (node (lf 1368227) (lf 581699) (lf 128108608413863) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 1335326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 12322848423588720623686) (lf 8121131093)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 48934106587159) (lf 3490077)) (node (lf 50029859659795) (lf 136901614297269) (lf 6241755165) (lf 3195211)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 108807751488355205353373736) (lf 3539321))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 101553901283135817486237712) (lf 1693419987324829752)) (node (node (lf 86321931657363) (lf 14630469710) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 5973401685) (lf 3260711)) (node (lf 981886983818403978) (lf 1414162721943142426) (lf 6376054815) (lf 3424599)) (node (lf 127004935774343) (lf 7047028807) (lf 15839543498) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 133605092925651) (lf 208914994790460)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 119311441666201) (lf 3326259)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 958565) (lf 3514795)) (node (lf 7046897705) (lf 1663051) (lf 62129722499121) (lf 10200834072)))) (node (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 12550774955) (lf 15906480331) (lf 134706483585203)) (node (node (lf 1187857) (lf 12214452278) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 7852499029) (lf 3383707)) (node (lf 7969714099905612644488) (lf 3825655849) (lf 120960977551514) (lf 3522881)) (node (lf 368681) (lf 696397) (lf 127558852591782) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 548894) (lf 92919001325703) (lf 92919001325703)) (lf 12684992683) (lf 1712209) (lf 136905641320629)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 12617996333166656897046) (lf 3440927)) (node (lf 50031738707987) (lf 136901614280857) (lf 121510666338508) (lf 3359055)) (node (lf 30239724199943) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 13624254603) (lf 1335363) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 1728595) (lf 136905641238745)) (node (node (lf 954862087519248530) (lf 16107044942) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852236853) (lf 5973401625) (lf 3244331)) (node (lf 51131384569877) (lf 102816351084699) (lf 193520355475544) (lf 3211609)) (node (lf 127005875298439) (lf 99135754527527676485877768) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 7583703087) (lf 133605361377491) (lf 3129438)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501828630) (lf 1117012018962530504) (lf 3473719)) (node (lf 1288081172555055126) (lf 499765) (lf 2007269) (lf 3342691)) (node (lf 15637749927) (lf 12175256454401242972170) (lf 1657386792527724592) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c48cc54b086d 0x24761f483ae9237 0x1c5448fc7c90f01 0x248e3e486ba9243) (w 0x249e0bf89258e2a 0x1b9e3c187b50dcd 0x203a494c7c90e29 0x5fa495c91509da)) (q (w 0x1a7438f492d827a 0x1c72497c3950e3f 0x24c636183950d36 0x1eca499c12906c5) (w 0x24de38c89358f6a 0xeba49cc56b0b35 0x1f24372493b89ee 0x1ecc3da8770927b))) (q (q (w 0x250632a8563127f 0x19424a1c54d0ac5 0x248c3b649458b4a 0x1a7c3e3867e928f) (w 0x252e3e487b09293 0x1db44a6c7c90f8d 0x158c4a8c67f129f 0x1c263e4870892a7)) (q (w 0x1ec24aac6990f09 0x256633f8957929a 0x1be24adc9290dc9 0xc64188494b9296) (w 0x257e0ff85cc92bb 0x1e5a4b0c41b1239 0xb0c18849638f92 0x1a74362496581fe)))) (q (q (q (w 0x25a610785d892cf 0x9724b5c22504e1 0x83c1b2496d8382 0x25c6160831092df) (w 0xd924b9c93d0f2d 0x9fc1ca49758252 0x25e63e8867e92ef 0x1b1433f869d0fa5)) (q (w 0x1ba43cd86c092f7 0x25fe1b8882e92fb 0x26061c88371104d 0xc5a4c1c0e10621) (w 0x13424c2c5910372 0x15244724987820a 0x4f40c049898a8e 0x167c104830e9317))) (q (q (w 0x193c300498d83aa 0x26460ee859e931f 0x264e0cd82c50025 0x1b1c378c7b90de1) (w 0xbf24cac1a3055e 0x12b431149978646 0x172a4ccc477099e 0xe3a4cdc3e50b2e)) (q (w 0xbb4322499d86e6 0x1e064b18780933f 0x176a4d0c3e1079d 0x17a44d1c26d00ca) (w 0x6024d2c21b0522 0xdac49949a792fa 0x1c5436083910302 0x1b94374869f0d32))))) (q (q (q (q (w 0x24ce07481828dcb 0x1c524d4c2e1058d 0xe441a789ab8e12 0x76c2ce49ad86e6) (w 0xe4c4928182935f 0x1efc3e0876e9363 0x26d643380129367 0x47234fc69f0f79)) (q (w 0x1ddc3ba49b78672 0x15844ddc71d1373 0x26fe3cd8744937b 0x1bac3a3c7770e8d) (w 0x1a5e34b86fc8dd7 0x158235dc69f0d75 0x1f0438b46fd928e 0x270e1c989c18f7e))) (q (q (w 0x27160a281490025 0x1db44e3c7c90ec1 0x272e34d870e9393 0x1af4385c7c10e15) (w 0x272e4e58766939b 0x273e42e89c5116d 0x51c435c86b0025 0x273e4e7814b0286)) (q (w 0x1cb242ec85d0025 0x274636883a10d2a 0x24ea4e9c7cd0cfd 0x11fc266493b89e6) (w 0x275e4dd839293ab 0x9844ecc6990dd1 0x152444549db8e36 0x55c006815493bb)))) (q (q (q (w 0x21042ab88d482ab 0x21c400941578a96 0x1f2437c4871875e 0x278649b865493bf) (w 0xc044f1c9df0e29 0x279e14f835093cb 0xc044f4c69b0e01 0x1ed43ab49eb8d86)) (q (w 0x13044f7c6bf13db 0x27ce3e4875493e3 0x1a5c35f49f58f62 0x1b0c4f4830293ef) (w 0x216642c801293d3 0x1ba44fcc79b0f9d 0x27ee13086e98cfe 0x9b2376c69d0dd9))) (q (q (w 0xc8c47842198432 0x76c18b49fd9142 0x228426e88ae93ff 0x280e4f9876c9403) (w 0x1b0a502c7c10f7d 0x1eec364469b8d36 0x1bca361c1a30e0a 0x1a3e36682b10d1e)) (q (w 0x1b364748867036d 0x1b42433c7230741 0x1cb434ac1a30d2a 0x9c216cc3a105b2) (w 0x32c182801300c2 0x1b4610b836506c2 0x15e4474c57f0c49 0x28260338360940f)))))) (q (q (q (q (q (w 0x12042674a0b86c6 0x65c0cd8316941b 0x2846112826a941f 0x4a509c2250bb5) (w 0x15ac2ec4a158196 0x276e4ed8392942f 0x1cfa50cc5490ac1 0x28763b68a1b8f92)) (q (w 0x1f043b14a1f8876 0x288e2b586289443 0x60a512c9bf0d81 0x156441c49f193e2) (w 0x76c2cf4a279112 0x28ae0ed82709453 0x19fc1c989290f8d 0x28be1c1881a945b))) (q (q (w 0xcca518c9310305 0x4a361c90b0d86 0x283c0094a3390aa 0x218e4318012941f) (w 0x28d62bc857f0c45 0x60a51bc22304d9 0x133a51cc26112fa 0x78a23cc4f308f2)) (q (w 0x1ddc3e841e3832e 0x28f64bd81829477 0x28fe07f82bf0621 0x176a520c6990f31) (w 0x137444c4a4380d2 0x16ec1fa4a459116 0x8fc12685da948f 0x15f421285ee9493)))) (q (q (q (w 0x29364b985fc9497 0x1e823d2c7b50f49 0x27041c84a4f8f92 0x1e8c3e086fa94a3) (w 0x1a7e34f87a094a7 0xd8a3d0c7b10cad 0xd4252ac2e105d2 0x1a1252bc3911356)) (q (w 0x143638a598f72 0x168c3294a5b8346 0x297e316885094bb 0x1e8a530c36b06c5) (w 0xa7c18647a38f82 0x1a1c342800494c7 0x1a1e31686188d0b 0x252e180894b0cad))) (q (q (w 0xe42532c4a50a89 0xc8c4094a6786d6 0xc8c4414a698642 0x25be1b5896e94d7) (w 0x1c42536c3270fe9 0x152c420469d8d3a 0x177c33d4a6f8a9a 0x7042c84a718bae)) (q (w 0x6742bc856c94e7 0x29d638487bc8adb 0x1a42ee4a7786a2 0x19e253dc06714f3) (w 0x177c2ec4a7794ee 0x18c03285dc94fb 0x258e4b1873e94ff 0x9c234cc6990e35))))) (q (q (q (q (w 0x1a643cc4a81841e 0x1d343dc86c68d33 0x53428e47998346 0x8fc122826c9507) (w 0x2a1e1548350950b 0x97a544c69d069d 0x1ee43a6497392e6 0x1cd2545c7230e9b)) (q (w 0xf9410647358f72 0x9f43f64a8d87ce 0x2a3e129827f112a 0x148a548c9f30f2d) (w 0x1ed43c14a9388fe 0x29365268260952b 0x2a5e018803509a5 0xa7254cc4ab075d))) (q (q (w 0x177c2ed4a9b8362 0x25ce4b985fe953b 0x78a54fc9d904bd 0x2a8e1888aa183f6) (w 0x1fe40094aa5862e 0x1452c87228ff3 0xa9c52d4a598742 0xbbc32242a18542)) (q (w 0x6960d28012954f 0xc5a554c5650c49 0xb041b44aab8582 0x27464e881a2955b) (w 0x2abe445854f1119 0x2ac644183210ff5 0x1160d78045075d 0x157a559c3e30799)))) (q (q (q (w 0xea42a149d793ae 0x1ddc3ce45418a82 0x1e7623f84ce8a87 0x188a55ac93b130d) (w 0x11ec28e8ab7895e 0x134c1f184ce9573 0x1a3e34781a29577 0x2af6291841d0a39)) (q (w 0x2afe2ab80eb02fd 0x15b2560c2c10c51 0x1f0435e4ac38b32 0xd444e68180958b) (w 0x255c32a4ac786e6 0x2b2631689578cfe 0x1f2a565c9510abd 0x19fc2868acd9442))) (q (q (w 0x2962567c5470a56 0x188a568c3f907f6 0x27341a94ad38ad6 0x2b5e1c1839095ab) (w 0x11a56cc9e10721 0x158a56dc02907ce 0x2b7e2608add9406 0x2962562cac50ec5)) (q (w 0x71a230c46908c2 0x2b862c8858b0b52 0x2b8e17382ef06c1 0x604572c9470ac5) (w 0x5fa573c0850892 0x11d42044ae9825e 0x14ac2884aeb875e 0x143c4e4855e95db))))))) (q (q (q (q (q (q (w 0x1a4c389873c95df 0x1dd2578c00507fa 0xa242fe45438a86 0x1dac36781a30b52) (w 0xb7c1c083a10e56 0x1ef433a867b0936 0xb043124af38f2e 0x2bde16d839095eb)) (q (w 0x2be61bf867706fe 0x2bee2d384510bf5 0x289c2b084471111 0x17a42e64afd8eda) (w 0x2bfe320863d036e 0x2c062b18a1d086d 0xbfa581c52d1035 0x2b940bf49f793ee))) (q (q (w 0x2c1622385fa95cb 0x2ab2583c0fb1071 0x16f42ce4b098452 0x158a586c1d51617) (w 0x1f2c33f4b0f888a 0x2c4e3df87c11623 0x28ee33f8a3b0eb5 0x25ec4964b158982)) (q (w 0x2c6629c8aca962f 0x2c6e41c8b171109 0x2c760e983390629 0x1f2a58fc52b1595) (w 0x19d2590c7bf0f82 0x18ac2958b239626 0x1cb639683a0964b 0x1b6c21b87130882)))) (q (q (q (w 0x16b42d581c715a2 0x12f42c5859108d2 0x1e6c3ab87830e8a 0x1f343e785650f6a) (w 0x221c592867f0c46 0xee4247888f10a6 0x2c9e295855e8db7 0xc542f481d3036d)) (q (w 0x130418c889501c2 0x1ec43ab8655128a 0x1f1c3e687c90f6a 0x215431586410cfe) (w 0xea42044b299122 0x17bc0eb8b0a9657 0xd42ce4b0b836e 0x2c2c0d58aff0b36))) (q (q (w 0xea42b586230c82 0x2cbe0d585c8965b 0x2c6e41c85531635 0x162c33f89f90f09) (w 0x2c7a3c2c8950b4a 0x270433d49f98a8e 0x2cce1b988849663 0x31c08682c11635)) (q (w 0x38425684f30c4e 0x2bf258dc4d3099a 0x14ac4a6c67f129a 0x3bc56f4b35912a) (w 0x2ce63b68560966f 0x2cee34085511669 0xcf42f78b2f0cd5 0x27e426a84df0ff6))))) (q (q (q (q (w 0x2cbe34083a91122 0x1e062fd87810b15 0x2c523adc7770eb5 0x220c58ac83901f6) (w 0x61259ec3b90aa2 0x1b6c4bd80f90122 0x177c2a88839027a 0x2c8433d46db910a)) (q (w 0xb0436d4b218cfe 0x2c943138b3d05e6 0x264a36dc5df0aa2 0x291436d4b258452) (w 0x8aa59ec8991116 0x1f4a59fc2c7001a 0x19fc1ab8b418d3a 0x2c6c59d8b3c9687))) (q (q (w 0x224c4468889079e 0x2cee1e784cc9637 0xd4453aca750cf5 0x4c0a7888506f6) (w 0x206c094829f0196 0x12bc3138855138a 0x2c6c291851b0a4a 0x1b6c44449c58bbe)) (q (w 0x188c58dc63d1132 0x291444688930b9e 0x222c2e786230c7a 0x101c50a851c967b) (w 0x12b42578b3b167a 0x173c42a86230c52 0x1c7c56b49c5938a 0xee458a4b3d8ef2)))) (q (q (q (w 0x1c843814b159112 0x19fc17f87d30e07 0x133401984ce968b 0x2d2626a89f8968f) (w 0x2c6c4494b4b968e 0x2d3619e866a9637 0x222436d8b2f1131 0x2d2c4458b1b1126)) (q (w 0x220a36dc88d138a 0x222c55786db162a 0x224c4e2888d1696 0x29143408b348db7) (w 0x2abc36d89c51696 0x1b6e44689c51696 0xc6458acb3d0abd 0x17bc0d585c90cd6))) (q (q (w 0x2c6e340881b1122 0x162c33e864b0721 0x1ddc38e87870f86 0x22242af83b90eea) (w 0x19f62a485df145e 0x22623e1c37b06a1 0x15244498b1b0cfa 0x220c58382fe8cfb)) (q (w 0x1f2418c833d0df2 0x6ac2e48afd0cd6 0x224434088950bde 0x291426f87fb053e) (w 0x189c44585650cfa 0x12ac2578b470c46 0xea428d85250a76 0x2b6233ec6db138a)))))) (q (q (q (q (q (w 0x29ac163814b145e 0x22645228b2910aa 0x224c31e888b0772 0x2774004862b0c82) (w 0x2ae444484ad168e 0x19f42e786230c52 0x8aa33ec9c50db6 0xd8444246db86be)) (q (w 0x6dc58682c68df3 0x15ac1218b250bde 0x7541818882938b 0x6dc2de859d0372) (w 0x1d0448d88950bd2 0x19d43df87c10df6 0x177c44888550a56 0x27142ee83f701c2))) (q (q (w 0x133c1d880c71112 0x224459683a9099a 0x12b4320862b10aa 0x15ac3118629053e) (w 0xf342cd47418cfa 0x15ac0d58aff0f7f 0x6dc2de87be938b 0x22343a089c50bde)) (q (w 0x21544488b2d0752 0x19f42b586230c82 0x146c0348a148e83 0x18a425787411572) (w 0x19f42b58b2d0c46 0x2cea33ec89110aa 0x2bec5794741968e 0x1f243b687970aba)))) (q (q (q (w 0x214c443867f0f8e 0x111c4498895111e 0x271644a87bf9112 0x285601a80330629) (w 0x177c29585471389 0xebc2f389c58816 0x17fa57ec8910cfa 0x1f3c33f4aff888e)) (q (w 0x251258dc79b160f 0xc40f1495992b2 0x2ca6187831103c7 0xc3c18881ad03c5) (w 0x1b6e03386da83c7 0x107c57e851b1119 0x224433e83af084e 0x7545928b3e95fb))) (q (q (w 0x17042cd859d006a 0x177417381b70c8a 0x2bf42b586230c52 0x19f41d7841f0bd6) (w 0x1efa33ec89110aa 0xd3a3dfc8950bbe 0x1be253ac37314ea 0x1884590836b06e6)) (q (w 0x17bc29582430bba 0x19f42ef8891138a 0x2a4425e46f98a8e 0x222422383b90bf6) (w 0x1f243b68b26938b 0x22241dc84bd0eaa 0x11dc4458681148a 0x224437c85e7075e))))) (q (q (q (q (w 0x151c449867d08be 0x19f422f8ace8df3 0x29142d289c49523 0xfdc54849c59132) (w 0x2b7425e46f98df2 0x1efa548c4470a92 0x8ac0a5881b0a72 0x215430e85dd00ce)) (q (w 0x17ac213851f0a92 0xebc2f3841f0816 0x11fc445889108f6 0x187633e86f9111a) (w 0x20e43dfc0fb02fd 0x19fc3e987210d8a 0x147c09485491106 0x11fc445841f084e))) (q (q (w 0x1be4446847b075e 0x18745a688910cfa 0x168c26f87fb09aa 0x1dac3be85690f02) (w 0x136c26b83a10e56 0x1834443845f1522 0x111c1dc888f10a6 0x179c44a840b1112)) (q (w 0x222c448847b075e 0x19f437c888d08fe 0x22544e285df1126 0x222c1d785490bce) (w 0x1be4446847f08f6 0x19f422f85df1122 0x1ee4391461d9126 0xc52362c3a10ef6)))) (q (q (q (w 0x27b425f46f98402 0x32418847238ee2 0xebc2f581b68f03 0x17724e2c4a70c7e) (w 0x7542ce4a918456 0x189257ec5c115bb 0x147a590c63f056e 0x109c2f585dd0db6)) (q (w 0x15ac23d83af083e 0x1c9e39383a08db7 0x111c593c9491671 0x14ac2a3894c965b) (w 0x75c009494d912a 0x147c2e080670b3a 0x107c21389c50bba 0x121436d83af0c4a))) (q (q (w 0x21544a6888d08f6 0x18742b5867d1122 0x111c4a8855c8db7 0x14ac2a38889129b) (w 0x1b6e36d868292a3 0x27162ce80350799 0x257c2d04b2f8b36 0x1024548495f8b36)) (q (w 0xf340f085a09523 0xadc15d8a91000e 0x15ac59785bd036e 0x11ec23b84a70c4a) (w 0x1b6c2f485e7075e 0x15ac33e889110aa 0xdcc1a7461d8c3a 0x13544a888948cfb)))))))) (q (q (q (q (q (q (q (w 0x289c33f46db8e82 0x15743ba87770fa2 0x289c3a0844709aa 0x100428d85251112) (w 0x22441d786db111a 0x3d426146db912a 0x16440e2846115a2 0x1cac3b5877d0ad2)) (q (w 0x136c26b83fb0742 0x1e0c3a2855d1236 0x1ed43cd876d0eae 0x1f1c3e687cf0f92) (w 0x19fc22383b90a92 0x214c443888901eb 0x22441d7840b111e 0x15244418893112a))) (q (q (w 0x28620e2c52b1116 0x19fc3e387c90eda 0x146c2928889088e 0x15240e2888d0802) (w 0x222c44a8891075e 0x16420e2c6db0c1a 0x1b642b48ae10036 0xe84395876b0efa)) (q (w 0x157421d84db09ae 0x1e6c3b687830e8a 0x1f343e787c90f6a 0x223c42988870f8e) (w 0x118622383b90a92 0x19fa3e8c1ff0b91 0x102c306888908c2 0x15241798893112a)))) (q (q (q (w 0x19fa4a8c52b1116 0x2224230888b0a92 0x2234200851b0a4a 0xebc205860d12a2) (w 0x225436d888b1122 0x7160e282f31126 0x214c44380f51105 0x15942c540f5911e)) (q (w 0x1b6e39583a088c3 0x19fa395c4010a35 0xb9c32249518aa6 0x71250cc6230c52) (w 0x4043fd4a918d02 0x2b8626a84ed099e 0x2cd63a084d51595 0x2ce652285471595))) (q (q (w 0x2a442a3852b166a 0x1e6c36081809523 0x149459a4b3b8e8a 0x2a4444684010a36) (w 0x2cd65138891075e 0x11cc545ca8b0741 0x16ac0588497167b 0x162c0b084bd0982)) (q (w 0x1f243c386b90eaa 0x1de43b687770e42 0x22242af83b90eea 0x2cd444589dd148a) (w 0x149429e881b0706 0x221c55e851b0252 0x1594205860d111e 0x1a0444c84010bae))))) (q (q (q (q (w 0xebc0e28a91111a 0x716449861d1122 0x1d0224bca1f0ac5 0x1ddc3b346b989e2) (w 0x246c1fc80f48eab 0x221416088890772 0x18342ed820f0cfa 0x14ac44a829f0c3a)) (q (w 0x1d143e987210e22 0x222c33f87cf0f36 0x141c55786811126 0x162c2f98af281eb) (w 0x158426d84b5089a 0x1f1c3e4876d1596 0x19fc3e687b50f06 0x1d8c07a83f70a1a))) (q (q (w 0x14ac33f87cb0f82 0x214c4438681112a 0x222c2838aaf111e 0x188c2b286b91126) (w 0x3d60e2863d0c4e 0x19fa2f9c14f0a45 0x2d0c442467d9682 0x83c094871186be)) (q (w 0x1d8e14f85db0a46 0xee448d8b1b0e89 0x189c3b183f71112 0x1ae444585490c7a) (w 0x3d44468681112a 0x3d60e288930c3a 0xbfa35cc9290ec1 0x1e14449476181f6)))) (q (q (q (w 0x3d42958b388ecf 0x175c03584088eeb 0x19f41a847858bb2 0x1d0426a8b1e8f97) (w 0x24dc1c847758eea 0x16ac2208b3c9253 0x12f42c584370172 0x1d5c3c187450982)) (q (w 0x1f343e787b50f36 0xfdc3abc67f0772 0x183444788870ec6 0x2914444888d091e) (w 0x187431186270aca 0x224c07a8899038a 0x1d5a3b1c88b0eea 0x123c306888f110e))) (q (q (w 0xfdc07a8899038a 0x1c423abc7751126 0x18a42ec829f041e 0x222452287570aca) (w 0x12bc28d851d0252 0x3d40e2861d0ec6 0x1c464458775111a 0x1c540a58b330721)) (q (w 0x1f1c29c87c91036 0x1fec198867f1596 0x1354255893b0a3a 0x22641d488910e82) (w 0x1dd4446871101ea 0x158207aca27038a 0x7162958951129e 0x1c4633f8acd0a1d)))))) (q (q (q (q (q (w 0x8aa3abc3b91235 0x19421acc359047e 0x22645978a450b46 0x1dd606380128ec7) (w 0x1ed4386837306a9 0x22145a387630f66 0x4a4065835f0026 0x18ac10788551572)) (q (w 0x18f42568629053e 0xea403584090c46 0x18742b585d7142e 0x5e4581435581ea) (w 0x2b8406580c10aba 0x1ec43b183cb0026 0x246c39f87c90eda 0x215444c895f0762))) (q (q (w 0x222444a84471122 0x2a5c3ba84ce8e1b 0x196c32c859d165e 0xd64311862b0e1a) (w 0x28621acc8550c52 0x223451383590d02 0xebc200841d0842 0x1ac1fb889106aa)) (q (w 0x3d450b856b0bae 0x2140c040f58c3a 0x1d141d8843a86ab 0x1f3c070879b09a2) (w 0x10221acc67f147a 0x66c166465980d2 0x7860cb81e0859b 0xb2a321c57f0c85)))) (q (q (q (w 0x66411542cb8336 0x7960cb81e48457 0xb22386c57b1335 0x66c16342c98336) (w 0x1cfe2bf899e858f 0x1722322c57f0c89 0x15ec2e645c98af6 0x17be2be85ee8b9b)) (q (w 0x26a22e5c57b0b95 0x12bc55347458336 0x84e0c882128ec7 0xf0a2d9c5730b65) (w 0xe641ff43c3872e 0xff61cc83fc87ff 0x16d210ac1910429 0x15cc2db45b58ae6))) (q (q (w 0x18ee2bb863a8b6f 0xaba158c1930561 0x64c15642af8326 0x71e0c781c6855b) (w 0x11ca2f2c5750bc9 0xe6c23744738736 0x11c61cd847088df 0x7220e5c18f0395)) (q (w 0xe5c1e041c9831e 0xefe1cb83be8783 0x15a22b3c1950acd 0x15344994569832a) (w 0x11e608084788eeb 0x2c722a9c5531259 0x151c57647838206 0x1f1e2a6898a8f67))))) (q (q (q (q (w 0x1b0a3e4c1931329 0xe6457846c390fe 0x1f3e2a48ade8f9b 0x2c0242ac39915a1) (w 0x1564573492d8a96 0x253e2a68ae49267 0x1b424a8c54715dd 0x15340e246d1834e)) (q (w 0x262e26f8b36838b 0x124cac00b1615 0x1a4c00246918d22 0x1a2634480048d27) (w 0x12345c68b0009 0x1b1c0d140058d1a 0x1b1e36481a28d1b 0x68a364c6cb0345))) (q (q (w 0x1c941d041a38d9e 0xe8639483a08d97 0x19fa1efc73307bd 0x1f0435a467f8fa6) (w 0x1abe3da86ae8d6b 0x1a9a1efc7b507bd 0x1ddc35b46a78f36 0x1ac639086b08d6f)) (q (w 0x1cba367c7b90ef5 0x1ee436947218f72 0x1b763dc86dc8da7 0x1a22392c7bb0e6d) (w 0x1eec36346898f76 0x1b2e3dd86ca8d8f 0x1b22345c7af0d15 0x1ebc39346c98f5e)))) (q (q (q (w 0x1b5e3ca86d68e4f 0xe82002c7950009 0x1dac39d43a18f2a 0x1cbe3b587508e53) (w 0x1b6a348c76b0d21 0x1c4c37146db8ed6 0x1bde38986f68dc7 0x1a4a383c7130e0d)) (q (w 0x65c00946938e26 0x6a60d48012832f 0x4a0cec19d0025 0x664009418d831a) (w 0x66e0cd80128333 0x4a0d3c1a70025 0x21bc009471390be 0x1cde41b80128e67))) (q (q (w 0x4a39dc8750025 0x21e4009475190fa 0x1dde40c80128ed7 0x6da009c8810025) (w 0x3c0db400b8016 0x4600881b6801f 0x15a20dbc39d0acd 0x15c40db4567873a)) (q (w 0x159e2b88566836f 0x1d8a2b4c1ff0e19 0x155c3df470d8afe 0x1dee0338a428ec7) (w 0x17ea3cac57d1329 0x5f421e479b8cda 0x27b44df85130986 0x2c444e98b071442))))))) (q (q (q (q (q (q (w 0x1ed60ef82c68f5f 0x33c0cd83cb090d 0x4ce09987c28f73 0x66a3a2c3070e89) (w 0xe423ddc00f0016 0x16b44e847bf86e2 0x32455247c18b56 0x252438a47c38012)) (q (w 0xe4c34c85fe8fa7 0x1bd634886f49033 0x20de32a89f5097d 0x18a242fc4a5156d) (w 0x10f2437c625094e 0x3cc34948759676 0x1a5243cc18301f2 0xecc52c487d8702))) (q (q (w 0x1a641c943bb8776 0x2cc41c9488186e6 0x266e0678486932b 0x195a4cfc7d30729) (w 0x1d4a49bc395126e 0x2c51949a98d26 0x189a4eec00f0022 0x2cec21c49f588be)) (q (w 0x2aa250fc0850896 0xa7c4ae4a43853e 0xdcc0a588849523 0x2a9e56b83911036) (w 0x2aa6094845f0a39 0x1a6c0bf4aaf897e 0x11b442a4ab792f2 0x2b4638f8390959b)))) (q (q (q (w 0x20da56fc7bd0cf1 0x1f4c1c8483781de 0x2b9e2ef85d695cb 0x14bc1c189c30cf1) (w 0x90c2f749c38c5a 0x1342577c5dd15db 0x3bc25f4af181c2 0x2c06016819695e7)) (q (w 0x20da4c1c29f1305 0x1b6c3c64837864e 0x179436d87929607 0x16ca58dc23b1617) (w 0x28ca58ec6c70f16 0x2cc62678b47018a 0x147406280691465 0x2cce2678b470a36))) (q (q (w 0x17844e84b3588ea 0x1a740994b378bc6 0x1a4c39883c08267 0x2cee094851e9673) (w 0x180259ec45f099d 0x1f0a59fc3950d32 0xbc26947c3819e 0x277644889dc9683)) (q (w 0x16ca545ca8b08e1 0x255c3288b4b83ee 0x175c1fb850c969b 0x2d3e07a856b08be) (w 0x225c5a8c62d1645 0x194a5a9c5df0c3a 0x16c62d8860103e2 0x185c32985a5036d))))) (q (q (q (q (w 0x16c40d182d305ae 0x178c2f086db0efa 0x13a427286750cf2 0x1e9449a8a051482) (w 0x274c5888b07129a 0xbfa5aac4470c5a 0x68c05a80bb063a 0xef40f481c710aa)) (q (w 0x18043b3858d0bc6 0x1df42d285670bf6 0x1b2c36d88930daa 0x13941fc8b4f0a1e) (w 0x2a545108a4109d2 0x2c1c4a68acf0e06 0x111c33f89d31622 0x225c07a845f16a6))) (q (q (w 0x214c295889516aa 0x2d525a9c88f110e 0x250c41c4b558a56 0x214c5aa889896af) (w 0x122a5aac88f110e 0x2d6626884cd0192 0x19d433c823b0bc9 0x1e463c885e496b7)) (q (w 0x19d433c84411635 0x221c447862d0ac2 0x13942748b11140a 0x16ec2cd4b5d9132) (w 0x2d545ae4b5f878a 0x26e42af89791372 0x166a5aac52b12f2 0x224c2b58b5d878a)))) (q (q (q (w 0x29042fd85a30b4a 0x194a5b0c447160e 0x71c0d18639063a 0xef42c6860103d2) (w 0x223c44987670b4a 0x274c49a8a9510a6 0x1b5444a8b071482 0x1b2c36d85650ad6)) (q (w 0x177c2f185e10f0a 0x223c5a983a316c2 0x22542238507110e 0x225c52284e509d2) (w 0x2d7a3b3c89916aa 0x2f42384b538ad6 0x2d861c081a288e3 0x14325b1cb530c39))) (q (q (w 0x162a238c7b308e2 0x1df42388567085e 0x11041d086db0e9e 0x26e433a85610c92) (w 0x25e454a8a21140a 0x2d8c44989d31622 0x225c443888f0bbe 0x2d8e27484dd09ca)) (q (w 0x193c30582730729 0x10be217858b0b46 0x2d3c2b08893087e 0x1c7c54a8a211372) (w 0x274c5888979159e 0x2d3e07a845f0cfe 0x2d3a4c3c3cb130d 0x102c36d877d0ace)))))) (q (q (q (q (q (w 0x224407a8477075e 0x139444b8887111e 0x11c25a7cb6309d2 0x11041d0874f085e) (w 0x28844dc8561087e 0x2c444bc871f152a 0x224c2b2867f13a6 0x2d3c1d18b530f0a)) (q (w 0x141c443888f16c6 0x139426e84e9112e 0x2d5444c8a450ece 0x15ac50c442f9596) (w 0x1d9e2b585d688e3 0x224a217c52b085d 0xbe40e34b4f9272 0x163c32b81ed002e))) (q (q (w 0x11142d583df0876 0x221c44786d70742 0x2d820e3c935152a 0x7dc2d582d70db6) (w 0x18b456486510cee 0x14d40e3874f08e6 0x214c443888f0bbe 0x1d1c5888a05126a)) (q (w 0x130405c849312f2 0xee44e989ed097a 0x1044207843683db 0x14c00c86928daf) (w 0xe4a5aac43b086e 0x182c139832b16c2 0x1b6c3968b55087e 0x19440fb85a30b56)))) (q (q (q (w 0x1d3c239862d1592 0x2e40f686d7038e 0x1d1c25e84c10926 0x25e438f89ed126a) (w 0x223c1dc867f13a6 0x10bc44c8853110e 0x11ca0e3ca451116 0x7b625e84c10172)) (q (w 0x2e42398b550ea5 0x24e25b0c4bd0982 0x7b41d8861d0b76 0x223c22288670e9a) (w 0x2d5c44b8893110e 0x68c22286da96af 0xcbc19583810ac6 0x2d5c3168ac90cee))) (q (q (w 0x223c2ef85350a62 0x10bc44c8853110e 0x27b40e38a451116 0x26e45888a0513a6) (w 0xecc5b04b5792f2 0x28f441c4b63888a 0x24d45a644bb8976 0xadc4ee4b4d93a6)) (q (w 0x68c18885bd045a 0x7c418c8a6b0c16 0x19c41c9839104e6 0x12fc0708b4d0c72) (w 0x223c21f84330976 0x19fc38f85f110a6 0x158c44989d313da 0x219c3c5874d03da))))) (q (q (q (q (w 0x26e444786cb0db6 0x25e43a38b63112e 0x221c42989d313da 0x12ec20885628977) (w 0x2d3225dc9791372 0x2c3c4eec6cb0f16 0x12ec29a8a6b8c5a 0x10bc44c8887111e)) (q (w 0x71c2f88a451116 0x14c45ab89791372 0x3d41e883a0838f 0x12f40f6845f0e9e) (w 0x12ee44b8887111e 0x22441d7847b01e9 0x19445a58654969b 0x17fc11a86769697))) (q (q (w 0x185c16881a30bc6 0x16bc36d877d036e 0x18b456485b10ca2 0x28144e989350f4a) (w 0x16be5838a411622 0x16c62fd866d0ca1 0x225c25d83b11271 0x214c443888f0b5e)) (q (w 0x225444989d313da 0x14c42d885a30b4a 0x29044e989350a6a 0x71c44a8447160e) (w 0x10bc44c888b148a 0x185405f846e838f 0x2d4c07a45b18c2e 0x24ec5984b5788fe)))) (q (q (q (w 0x146c28e84070802 0x10042eb4b639122 0x5245194b658bce 0x2d9e28d851f0902) (w 0x26e4443888f14d5 0x29ae2c085f112f2 0x22645358b57112d 0x14d4217888d038e)) (q (w 0x8e41c94a6b8a62 0xcac0d183810cee 0xffa5abc853111e 0x2da621d843700a6) (w 0x16b42d586db16ad 0x223c564862d0ca2 0x24d433f871f110e 0x14d45888a0513a6))) (q (q (w 0x10840524b578a62 0xa43fd81871276 0x38434984d301c6 0x6040bf807d0116) (w 0x224421f84450e5a 0x14d44298887111e 0x5429c881b0a62 0x2cc449987db0ac6)) (q (w 0x1a40a288391466 0x11fc28d851d0252 0x1f6e29c881b0a4a 0x11142238b5713b9) (w 0x14c429a8887111e 0x2d5c44949dd8c5a 0x1f6c44b889914d6 0x19fc4b389791372))))))))) (q (q (q (q (q (q (q (q (w 0x29ae217888d038e 0x29ac44a89450b5d 0x1f6c44b862d13ba 0x221c44785350a62) (w 0x10bc446889910a6 0x24d433f8967038e 0x16be4bc89b913a6 0x2d8c55a84811465)) (q (w 0x1f6e20384011122 0x13443ed810516cd 0x1ce42ad8b690762 0x1394443888f0e4e) (w 0x135427687fb09d2 0x206c29a888d0a4a 0x27764bc87470a72 0x71a535c3b109a1))) (q (q (w 0x22642d7842f13ba 0x16be23f8b32838f 0x2d324eec6950f1d 0x5242a24b318802) (w 0x71c5654b339526 0x2d8e4d9855e96af 0x26ec2af4b6b8cf2 0xaa453b4b6d8722)) (q (w 0x53c40d888506f6 0x220c29181290292 0x2d1c5198107080e 0x1fec26a8ae1099e) (w 0x16c2442c62d09da 0x1d340db8b5b0d3e 0x1b6c433877d0f26 0x1e9c4dc85608d3f)))) (q (q (q (w 0xebc5af85650c2a 0x11d434f840b0882 0x223c448888508be 0x139426e84e9110e) (w 0x160431685f1111a 0xf1c3ed469f912e 0x120428a8aeb1466 0x13b43fd8891110a)) (q (w 0x177c2eb84070802 0x2c44502862d0cea 0x223444b869f0ada 0xe8c1d28b328d3f) (w 0x28cc23f80f5080e 0x11fc2d78ae1168e 0x291426a81c70d3e 0x22645ab842f111a))) (q (q (w 0x16c405f89a8885f 0x225234fc6150c2e 0x71c2178885965a 0x10be203851e838f) (w 0x1041064a45829e 0x53c203852094ef 0x90c1d185ee8a43 0x15ac3b385dd0c3a)) (q (w 0x16841f2859c95c3 0x1c8e391855e9667 0x78e322873f03c5 0x1e125abc2ef0c89) (w 0x2d6e2b58767083a 0xb2a5afc3cb09a1 0xda41b28b6f85c6 0x2dce1e384d096e3))))) (q (q (q (q (w 0x2a4a5bac6fd02fd 0x51c1b24b77880e 0x1c541ca4b798452 0x314065831096f7) (w 0xa24197899c96fb 0x2e061b98a2c96ff 0x2e0e204800d090d 0x12f25c2c0f910a9)) (q (w 0x117c25e4b878772 0x2e2e32686789713 0x110e22185e10bf5 0x2d661d283c516b1) (w 0xc3a5c6c0e11679 0x14d43964b8f8582 0x2e4e18c83909723 0x2e5629e853b075d))) (q (q (w 0x175c2ee842715d9 0x1b2436f821295db 0x2da439a8866972f 0x136c1dc840f1733) (w 0x2e6e24c84470eae 0x14c429a8b030b69 0x15842b181f507ba 0x29044dc85fb0bfe)) (q (w 0x17fa581cb0712f2 0x26cc33d496392c6 0x26ce29c837b0ac2 0x16742cd803503c1) (w 0xc5417082cc973b 0x13d42684b9f862e 0x10041d74ba1878a 0x11ac07984c29747)))) (q (q (q (w 0x13d427883ae974b 0x158c5cd8560974f 0x25e44dc8b07137e 0xaac3424ba9888e) (w 0x19b444188670c32 0x158c2b0810b09ce 0x1fec22f84811466 0x22c3ed84cd09a2)) (q (w 0x1f6e1d883bd076a 0x1852519c4d50ac5 0x1cd40db8b69096a 0x136c33688670d9e) (w 0x17844a1856109ae 0x2c0c3d289bf1372 0x111c4e98b0712f2 0xec42df859a896b))) (q (q (w 0xfdc200891b075e 0x159434f4bab8bae 0x1584298866d1756 0x26e42ef808b0122) (w 0x2c0c1ac87a5137e 0x191c4e98b0712f2 0x2d721acc4470b02 0x42c5af469f8b7e)) (q (w 0x224459a83589607 0x225c4298887111e 0x222c0e3888d1072 0x28bc142839286b3) (w 0x77c3488b670346 0xca407180e70116 0x6042cf832d1562 0x13140948aa702fe)))))) (q (q (q (q (q (w 0x146c28f871f12ce 0x250c20087fb0ef2 0x13543318ba709f2 0x111c25a888b06b2) (w 0x223c4488681112a 0x225c3238853110e 0x71c2c0888d1072 0x166c1f18b2e86b3)) (q (w 0x13f427d83ae896b 0x224634088948ff7 0x71c443888f1752 0x10e43ed8436945f) (w 0x221c44783f7080e 0xa1434a47db90a6 0x17ec2ff872d0b52 0x221c4478afb15f2))) (q (q (w 0x1f6c2eb4aa790a6 0x14c429a8aa70bbe 0x28144e987a50ac2 0x2c1c52089bf1622) (w 0x19fc38f89791372 0x1a0444a8447112e 0x22542238a33038e 0x71c517888b0d02)) (q (w 0x26e42b6888d1072 0xd661ac889312f2 0x1f6e25584231239 0x22164428681038d) (w 0xe421acc3590a4a 0x51428e491d86e6 0x28ce1b98392945f 0xb2a553c31914c5)))) (q (q (q (w 0x2ac61b083650196 0x1cf257cc5f70cf5 0x2da404580910d26 0x2cd61dc8ba50876) (w 0x2d764e987a50c29 0x22125b3c2bf062d 0xd661ac8ba98a56 0x18025d5c2ef0c85)) (q (w 0x15942ec48819102 0x11962328acc975b 0x2242566c467170d 0x2e1e0e3852b129a) (w 0x3d251dca3b1599 0x15ac1f184b5098a 0x294433c44b59272 0xb0410f8360898b))) (q (q (w 0x16fc5988ae094a3 0x2b862428628959b 0x146a598c0e902fd 0x2cea5d7c427083e) (w 0xb041b14b3b8a4a 0x2e1e26a8b869763 0x71c23f84f501e9 0x2ece1ac8b87111a)) (q (w 0x25542c585650bad 0x224c1dc84bd0eb2 0x2d3422f84010ece 0xfbc44680f50c3a) (w 0xd645c384d50b46 0x2d8207acbb31116 0x25343a3875b0a62 0x187622383b912f2))))) (q (q (q (q (w 0x13543068853110e 0x3d425a8893170e 0x22445d9888b06b2 0x11845b240f5838e) (w 0x170c4498b4d0772 0x2d3a230c5a30b72 0x187225ac3b10772 0x17c456688931736)) (q (w 0x18344298887111e 0x16bc44589790e8e 0x22340e388850a4a 0x170e07a83591752) (w 0x222c4e98a9508c1 0x223444285250b5e 0x22541ac80f51752 0x1c9a0e3c1c70b86))) (q (q (w 0x2da425d873909b6 0x1834443888f096a 0x11842ad84ba88c3 0x222c0e3860d096a) (w 0x14c429a85250b5e 0x22144bc87470eb6 0xd645d480f5111a 0x71e362856681eb)) (q (w 0xd66311899b0c49 0x1a32230c2c11651 0x8aa25ac5670d9e 0x1b1c37744bb8486) (w 0x137c579428d851a 0x170e18c866a8b5f 0x147a30ec2ef06c5 0xa8c30b46c7972a)))) (q (q (q (w 0x841e046ef8c6a 0x19e21e0c4bf097a 0x24fc2af48538c5a 0xa141448694910b) (w 0x224607d8182911f 0x18ea449c2d10f91 0x2a6244ac6db0f56 0x126c44a499b883a)) (q (w 0x53c5844acd85be 0x120c08484ce95e7 0x19ec5668674969b 0x12140a68522959b) (w 0x2d8624184ce969f 0x13fa497c92f0ef1 0x182a5c3c3a30752 0xfbc27f4b9b8bbe))) (q (q (w 0x2ece17182c69753 0x158a5dac6f30559 0x12145174bb789ba 0x2ee6251848a945f) (w 0x2eee2cd83ef12bd 0x158c32b85f90729 0x25244dc89350e2a 0x18022fcc97913a6)) (q (w 0x119c25f4bbd8a86 0x2f0623384bc977f 0xd4a5e1c62d15b1 0xa7c18749cb9396) (w 0x3d607a8888978b 0x2cda444c69d06a5 0x257a5e3c6390c6e 0x6c42f7495f8ad6))))))) (q (q (q (q (q (q (w 0x3240cb4bc98c8a 0x1b7410a4bcb8062 0x181c1364bcd8d1a 0x88c1b24bcf8bb6) (w 0x105424e82d897a3 0x58c0b081f1046e 0x127629c8b1485b3 0x2c561c1853913ad)) (q (w 0x125a5e9c331115d 0x133c26984d50762 0x8941b444978a96 0x2f5e27689f897ab) (w 0x26f629589bd1465 0x26725ecc56b0bb9 0xdec33d47d38fa6 0x2f76113826c97b7))) (q (q (w 0xa5c5ee4bdf8132 0xcc45b64be18132 0x4e43494b6d89da 0xdfc1c84be3826a) (w 0xb6c33c4be58656 0x1a325f3c37f0722 0x1a425f4c27504f2 0xe425f5c1370276)) (q (w 0x68a5f6c36d0652 0xda25f7c27504f2 0x21625f8c36505c6 0x2c4538011001e) (w 0x12b4251862297e7 0x2fde04d826e97eb 0x2fd25fcc22506c9 0x18b43284bfb8ad6)))) (q (q (q (w 0x2ffe148826c97fb 0x1f32600ca031285 0x18345614c0380a6 0x147c066851a980b) (w 0x27c607589f0980f 0x27262af89c90a19 0x30262ec841f0811 0x24842c64c0b8bba)) (q (w 0x303650e84389243 0x140628083a50a05 0xd8a281c8a717e5 0x169449b4bf3858a) (w 0x111c44f493784fe 0x1d9c2b58aee981f 0x21644c98ae095df 0xaec31f86249823))) (q (q (w 0x30560e8826a9827 0x305e1b280cb06c1 0x306618a866709a1 0x19aa60dc37b1029) (w 0x2f2c2684c1d8c56 0x6e44a54c1f899a 0x252e2cd85a10b46 0x1472610c6ed04bd)) (q (w 0xe2a611c3af0956 0x309e1228c2585c6 0x13424f2c9e50729 0x31c0cd4c299772) (w 0x188c17382c69857 0xf8c1e74c2d8c52 0x30c626984cf185f 0x11fc3144c338902))))) (q (q (q (q (w 0x188c1738628986b 0x8c452d4c3788fe 0x30dc16386289873 0x88c5b84c3b88fe) (w 0x308e55e8c22987b 0x9c261fc1db0629 0x2792620c199032e 0x7fc0f049e58642)) (q (w 0x1682621c59b0b42 0x109c2f74c458796 0x177425d85d6988f 0x70c0dd8a5a8977) (w 0x312636e868c8387 0x972625c7a30c31 0xaa417e4c4d8dda 0x256e4ad825c989f))) (q (q (w 0x31461f783e509a1 0x314e38a89df05f9 0x30ba2e4c5c90cd5 0x30be26984cf005e) (w 0x29aa62ac24d0bdd 0xbc2d04a6b89aa 0xf146114c57805a 0x1342611c4d3099e)) (q (w 0x13542684c59878a 0x31763d1861a98b7 0x17cc24484a50a3d 0xd3c0dc8bc498bf) (w 0x2f16376869d04ba 0x2992630c4a50911 0x176c28f8523084e 0x3196064862698c7)))) (q (q (q (w 0x1772633c5b90b39 0x1f62634c5d9083e 0x1f8a043c087012a 0x31ae04388410106) (w 0x10ea513ca2701e9 0x112c3004c6d8772 0x31c604a8a3c98df 0x30362238c0d0ac5)) (q (w 0x20ba639c0fb097d 0x31d645f884d025e 0x176263bc5390abd 0x111c21c4c798bd2) (w 0x243c1dc843c98f7 0x2b5c40a4c7d91be 0x177428c865898ff 0xd9232cc35f18d2))) (q (q (w 0x315663485d918aa 0x2a261b98a890cfd 0x1894311865918a9 0x177c4b1891a8cb3) (w 0x111c2ee85d907ee 0x3c005875092c7 0x2c42e4c819212 0x9aa641c8bb001e)) (q (w 0x3c0058199032e 0x321e424800e990b 0x1cda644c8490015 0x272643cc89190e) (w 0x1845804c8980c2 0x320a580c26d04d6 0x305c5804c838022 0x32160088c849917)))))) (q (q (q (q (q (w 0x85c645cc8b06c9 0x323e4248c85191b 0x321a368c2450da1 0x1762643c8490022) (w 0x40c18b4c918492 0x21bc39f4c9383b2 0x221432a4c958c4a 0xda411f8362910b)) (q (w 0x326659983cc992f 0x326e1f983e70b3d 0x167264ec56b0b41 0xba41b04c9f8ad6) (w 0x8040fd826a9943 0x329610d82709947 0x329e10b8a8506c9 0x237a650c2e11941))) (q (q (w 0x71a654c44908aa 0x13b43f941c78b56 0x13b44034cab9066 0x31442e54cad91fa) (w 0x32be2418c3098a3 0x2542658c1d9062d 0x14e44134cb38a56 0x18b44704cb58a56)) (q (w 0x32e60328a92996f 0x302a65dc2251941 0x8942ee4c0b844a 0x27d631589f4997b) (w 0x43265fc225182d 0x2fda660c4cf168e 0xc41374cc3839e 0x90c6434cc58056)))) (q (q (q (w 0x33262f485da998f 0x9240d581b1191d 0x86c63c4c8f849a 0x101c0a4851e9997) (w 0x14e44228815199b 0x175a667c5250a56 0xd8a668c5d900d6 0xb9c1778ae300ce)) (q (w 0x334e223856095c7 0x54208fc043023d 0x29bc5654cd580d2 0x336621f8b2699af) (w 0x147266dc45b075d 0x14ac4224cdd8296 0xfbc1f1893899bf 0x2fec4248a1899c3))) (q (q (w 0x3425d4ce38ad6 0x33960ea81d1058e 0x18a431f8b25190e 0x1672673c56b0c46) (w 0xdac0bc4ce98b82 0x33942ce4ceb902a 0x90c5928c870b7a 0x15ac3b385dd15de)) (q (w 0x48c536865299cb 0x15444a48ce30f62 0x15ac311862b1082 0x308c4224a6d90a2) (w 0x82410583cd14da 0x7442ce8b330b46 0x15ac4248c870456 0xea450c4a6d80d6))))) (q (q (q (q (w 0xf941e68c230812 0x29b40d5821b173a 0x32c06080c71076 0x2406782bd0586) (w 0x29b6035856b1092 0x2862671c2090629 0x1ee620483a90f72 0x33b62b5806b1092)) (q (w 0xd3c60dc1791835 0x2c445a1870b0252 0x338c6438241047e 0x188c32084b1058e) (w 0x10041d7885f08f6 0xcc597815719da 0x1cdc1e583c9006a 0x15ac424883d14da))) (q (q (w 0x90614f806b041e 0x21242008ab9075d 0xd7c1e487b90ad6 0x15ac42482411326) (w 0x24243424180d6 0x120c39b47b9879a 0x10043dc4a6d8796 0x121439b4ced875e)) (q (w 0x33b41d183c90f0a 0x904314886f14da 0x15ac42485d300d6 0x121420387368483) (w 0x9825c1cb8319df 0x9fc4b14cf18dd6 0xf245c18a1899e7 0x31a442483a5078a)))) (q (q (q (w 0xf3267ac56b0482 0x2406580c71846 0x6ac63c85cc99ef 0x1cdc1e58795165e) (w 0x11ec311864119ee 0xebc43785d9080e 0x21241208c6919ea 0x14bc6754cf78ad6)) (q (w 0x25243de86750cee 0x11dc311862b0962 0x1c02f8069079a 0x33dc42284090aa2) (w 0x177c67a83af10be 0x212412085d918d2 0x339202fc8410ad6 0x21bc23b86230c82))) (q (q (w 0xc42120c56b0752 0x2e7415b84b1992a 0x1672672c1ad0b9a 0x189416381d519c6) (w 0x132c6728645190e 0x9041d785e71432 0x341138229079a 0x1d9c1218849000e)) (q (w 0x338e2b5805f0bba 0xf2c53682411431 0x90602f856b1092 0x1ee62b587b91431) (w 0x181415d826f0455 0x1d9c1218aef0f2a 0x21bc1d48c570bba 0xf342cb87b90ad6)))))))) (q (q (q (q (q (q (q (w 0x21246718241165e 0x1e52302c05f0ad6 0xea423d86230c82 0x136427087268f2b) (w 0x27cc5b484bd0e72 0x112c2fd87971436 0x81422f80a70fb2 0x109442685cd1432)) (q (w 0xebc2058b650856 0x168c62b80290f2a 0x210c0ab8b2f079a 0xec4423883f1092) (w 0x90c2ef88511082 0x15ac02f85dd0ece 0x90226cc6050a0e 0x181426c8a9300ce))) (q (q (w 0x9062b5805f0bba 0x9746358273014d 0x112421d44d984c6 0x21e05387d9010e) (w 0x17441c86e909b1 0x17741078a7f044e 0x55c1f383e100be 0x90459981b9078a)) (q (w 0x121450c405f8ad6 0x20dc188883a89c3 0x30c09187f509c6 0x1cfc22f80cf1796) (w 0x13841ac862b1432 0x210c0ab805f0e6e 0xf141e483e71666 0x214412083a507c6)))) (q (q (q (w 0x2bba02fc56b1092 0xe8c1e48b830d02 0x331a120c05f0c7a 0x2cbc63487670b82) (w 0x29b412083af19da 0x18fc31e856b1092 0xd4673424180be 0x90c64385c10b3a)) (q (w 0x138602f856b0ece 0xd40e88b250455 0x15ac64385c10b3a 0xb0c39b460580be) (w 0x1e562ce8b9d006a 0x246c40a81330e91 0x1cdc06580c102f2 0x4ce14f88410762))) (q (q (w 0x240198315058d 0x1e542cb86610266 0x8fc10f821b107a 0x1a0442686050356) (w 0x100420e8421108a 0xebc63484e107ee 0x17c31f863d1092 0x306a099c56b0c52)) (q (w 0x1ef433a86770a4a 0x25242ef824f049a 0x6ac3ca821b0bb2 0x1a042f744e18ad6) (w 0x20f427086050bb2 0x1cdc4c980cb0182 0x16fc1e283c902ae 0x90431481330746))))) (q (q (q (q (w 0x17c2b5862b0c7e 0x1d6c2d787f48267 0x20ec33189790246 0x189415b82e105ca) (w 0x9062b5862308be 0xb1c270c6650629 0x2cbc3118625019e 0x87c32c45978ad6)) (q (w 0x16e41208c870b2e 0xa40198b2f0b82 0x55c39b83c9006a 0x189453680cf1086) (w 0x17c2b581330c46 0x9b467988388267 0x92453f88410762 0x88463c884d0bb2))) (q (q (w 0x20f20abc56b0266 0x333c1078b2514ea 0x33442f785df18d2 0x15ac14f81570d02) (w 0x55e02f8133000e 0x7f404386eb09b1 0x321c525883903f2 0x83c121822700ba)) (q (w 0x2e0a043c1b91082 0x177463483af078a 0x18a409980071092 0x9062b5815710de) (w 0x29fc1d88a6f010d 0x17042ce806b0ece 0x4cc1208221190e 0x17c0ab86250c7e)))) (q (q (q (w 0x17e02f86810ad6 0x21e2f385bb075d 0x21c2e683a315dd 0x1894437863f0267) (w 0x1d9c6218c87056e 0x1c03582270442 0x15ac2d081ff1092 0x1cda0abc05f1272)) (q (w 0x189411580cf03ba 0x90631f8c130c46 0xaec39b81dd0455 0x165e3118625019e) (w 0x9042cb86410265 0x212412185d3190e 0x24e42b585a103fe 0x1a32099c15700be))) (q (q (w 0x39434745af8de2 0xc0417e827704f6 0x1edc376870304ba 0x8ac19383470ca6) (w 0x77c0ee883b1072 0x83c0dc8847106a 0x1544374432790a2 0x106c210884109b2)) (q (w 0x136642485bb075e 0x2eec19381230fe9 0x146442284d9109a 0x8ac62b802706c6) (w 0x168c30688391886 0x1d9c10781b91272 0xbbc31582cf0266 0x28645e5831105e2)))))) (q (q (q (q (q (w 0xb9c17688490c82 0x55c0d882410b2e 0xc9e2b5805f0b42 0x194226cc52b0a19) (w 0x13643b2893509ba 0x120c42288431312 0xc9c0ee873719de 0x18ac3208a1908be)) (q (w 0x6c4120859710a2 0x168c2b585a11092 0xfdc0ab805f1272 0x310a120c1330ece) (w 0x191400486610622 0x86c253861f090e 0x24e40ff8241190e 0x15ac02f85a11796))) (q (q (w 0x1ed439b432782ae 0xc9a2cbc0cf09b3 0x197c1d78401183e 0x189443786450b7e) (w 0x1d9c0ab88490b2e 0x904643821f0266 0x24e42b585a103fe 0xb0c621413380be)) (q (w 0xc9e2d084d90012 0x87c19381330c51 0x55c1208c870436 0x24e42b585a103fe) (w 0x323c163413380be 0x29320abc1b103b6 0x29c3ec8c6b0502 0x24e42d1832714fe)))) (q (q (q (w 0x177c02f85a10372 0x20e42b581330bb2 0xc741928c488483 0x98417e8051042a) (w 0x1e7c376870304ba 0x29c3ec82810bfa 0xb0441d8c4318ae 0x55c41c8241068e)) (q (w 0xfcc3228625053e 0x21442e683a507d6 0x6e42d18847106a 0x17c49c85a103fe) (w 0x8b40d8884d0bbe 0x31a42f7824f0492 0x55e2b581330bb2 0x117c2ee83f7159d))) (q (q (w 0x18f4311847b108a 0x17c49c85bf075e 0x21242b5813318d2 0x17c49c860302ae) (w 0x55e2b581330bb2 0x21c64382bd10dd 0x16840ff884918f2 0x4cc2ec805f1272)) (q (w 0x257a043c1570ad6 0xeba120c3a50c7a 0x188c1208a190b7e 0x17c49c8849019e) (w 0x55c2b5813318d2 0x16fc5e44157810e 0x55c312886f075e 0x4cc2ec8c69010e))))) (q (q (q (q (w 0x21242b5805f1272 0x21e190899e80bf 0x4ce26e84df1025 0x1fd20abc4ed1009) (w 0x55c478424189da 0x137c46a41338266 0x1e5c2fd41579006 0x13341f287408503)) (q (w 0xc9e031826a863b 0xc5418780c70599 0xfc082812489b3 0x16e611389a28b2f) (w 0x213a193c32704dd 0x7fc137405f80be 0x147465a45d3840a 0x1b8c39e46038a4a))) (q (q (w 0x1b2c00181ca8c0b 0x16d43c4878b0da6 0x227a001c57303de 0x25444f41ef8892) (w 0x18f660788aa8c3f 0x1fec19f80d9024d 0x197e2578baa8cb3 0x1eea330c57b0fa1)) (q (w 0x155c63946eb8022 0x1e262a78bbe8ecb 0x32c23c5c21b1991 0x15641aa47958216) (w 0x1e7e2ab8ba486ab 0x25e23dac5571121 0x28d450c47b98a9a 0x1f462a4898a8f77)))) (q (q (q (w 0x225241bc39b1515 0x154451d48398aee 0x19660da86589123 0x2cda44ac559143d) (w 0x151c4de49898aea 0x268e2ba8bc69317 0x1f020e1c18f0385 0x155c4f847c18ae6)) (q (w 0x155e2ab8878937b 0x2cd23d7c5590f5d 0x153c5e048798ab2 0x27c62a58c7a8a9f) (w 0x303250cc54b19a5 0x3461e4a1f8a96 0x25362a5894c9477 0x25e34586a5012d))) (q (q (w 0x1892352c8bb1905 0x2d02525c86f0c8a 0x7645cf4a4d8056 0x1c004815094db) (w 0x2a2e292851c94eb 0x271649c856b1389 0x2bbe3eb84491045 0xc42592c3b90b1d)) (q (w 0x15f43c24b3585c6 0x134259bc5790756 0xac18a4b41879e 0x2e961dc88409707) (w 0x2c025d5c2c3062d 0x2ccc2e64bbb80ce 0x86c1354bbf8b3a 0x2f1e310856c9783))))))) (q (q (q (q (q (q (w 0x17642eb806b0455 0x27764ee85b48457 0x17ba5e4c0331855 0x3102606c5d918d2) (w 0x440094c0f8022 0x306e486800b001e 0x23ba61ecc990b41 0x8946454c738c5a)) (q (w 0x320e062815298f7 0x9bc193802b0139 0x32660628362991f 0x3252658c1070621) (w 0x119c30a4cc78582 0x24343168908999f 0x4c3168c8099a3 0x3344005800f0022))) (q (q (w 0x3c008819c99a3 0x1baa669c5790016 0x440cb4ce38566 0x190a673c00f19cb) (w 0x18b448944a7894e 0x20cc29788fc99d7 0x20c429788fa99db 0x33ce042889e99df)) (q (w 0x22ba67ac14b17f1 0x1a40a94cf78c5a 0x284a67ccc1706ca 0x11fc3114cfb8bbe) (w 0x33fe23f8b4699fb 0x4ae096812b0d25 0x147a680c0e70d25 0x101c2f94d038296)))) (q (q (q (w 0x341e14b826c9a0b 0x338a684c56d18a9 0x342e1b48365070e 0x592686c09b04e1) (w 0xb041b0406f80de 0x344606283689a1f 0xb045c780310621 0x74c67183109a27)) (q (w 0x223c3964d158062 0x346603087369a2f 0x2a625c8c6951721 0x346e26784d307c6) (w 0x190a5c1c02d1705 0x2a1268ec2c10566 0x347e1b0836900c2 0x3462690c2bf06c1))) (q (q (w 0x29fc4b54d198056 0x32466488c0c9a47 0xc3a692c1090621 0x117c5454d2783b6) (w 0xc540ea8ce29517 0x2c4c4294d298622 0x143c4fa86789627 0x25243aa87bd13eb)) (q (w 0x29bc5894d2b92f2 0x34be54586189a5b 0x2b7a698c14d1601 0xaa417f4adf9292) (w 0x32846518cd29a67 0xcdc19d8cd29a6b 0x2f265e4830e9a6f 0x2a4a30ec61d15e9))))) (q (q (q (q (w 0xc5269cc06700d6 0x85c60b4d3b839a 0x4400581989a7b 0x3c00588629a7f) (w 0x227a6a0c8db0022 0x16326a1c8dd0382 0xad418746e78dce 0x351e09788269a8b)) (q (w 0x351a6a4c1810f8e 0x3a44024d47827a 0x13b45654d4b81f6 0x353e53787ff1a9b) (w 0x35365378d4d1021 0x352c3fe80eb1141 0x44005873a9a97 0x32026a8c901001e))) (q (q (w 0x313433f4c818022 0x2af468d851c989b 0xfbc4ea4d5388fe 0xfa44ea43ef87ca) (w 0x164c18e43e987c2 0xebc4cd885f13aa 0x147455e8a9307de 0x156443a431d88fe)) (q (w 0xee404a843c87df 0x266e07d830090eb 0x98412e80511871 0x355e07d89e89aab) (w 0xda26accc2b099d 0x53c11485dd178e 0x24841c74bc78be6 0x16343158a429243)))) (q (q (q (w 0x1a5c54a8653132e 0x17545604a43926a 0x5345a7848506d2 0x331c32e8af49ab7) (w 0xd94107825c9abb 0x293454b896a9abf 0x9fc1c94d6188fe 0x359620085da9ac7)) (q (w 0x32426b3c3210721 0xc52648c5d90c0e 0x1541094d699a2a 0xc426b5c34f06a2) (w 0x31926b6c2c318ca 0x10ac2f74c659856 0x28e604a8a388857 0x5d40b880770a7d))) (q (q (w 0x35be191899e82e3 0x133a6b8c2c10c4d 0x2b9a6b9c0cf018e 0x2352573c3f70aca) (w 0x35de4768d75888e 0x2d426bcc703132d 0x1b3c36d85670826 0x2f942b0868d0346)) (q (w 0x25e44dc867f0e3e 0x2d465c884e909ca 0x231c27284e917ca 0x1c7c478886511ce) (w 0x159a5c8ca6f0cfe 0x1f0436786510c5a 0x18e44ab4d7b8d1a 0x14d42988d7b0656)))))) (q (q (q (q (w 0x274c49a8b9119ae 0x239c463827904ea 0x2e4653788f110ca 0x18ac6398af51169) (w 0x24d41c8865306e6 0x29bc33f89d30e3e 0x18ac3128c729afb 0x24d44cb8653053e)) (q (w 0x29bc33f89d30e06 0x35fc6be88a09aff 0x23c42d681e9065e 0x18b431c84b49afb) (w 0xdcc63d88b4896b 0x8e425a4d8186d6 0x19da6c1c6790cf6 0x68c3268d858472))) (q (q (w 0x14d436d8be50722 0x2c4438f8a051b06 0x35f427484e50cfe 0x23c443288e7118e) (w 0x2e444458d8114de 0x1b6a6c3c56504e6 0xcc41c84d898a62 0x195c56481c69b17)) (q (w 0x159c22286c4838f 0x8e433b862d11aa 0x71c1958d7b12a6 0x24d46c185350a62) (w 0x35f458889d3140a 0x23c443288e7118e 0x2e444458d8114de 0x71e6c3856504e6)))) (q (q (q (w 0x32441128b811169 0x2e4638f83928d8b 0x1b145378d811459 0x1b160e38a6f0aca) (w 0x83c1b58d0f18e5 0x22d412e838f0ca6 0x276438f89351142 0x19fc4e98d7f0fa6)) (q (w 0x16b41978a6f160e 0x71c47885650376 0x2d420ddc6c51116 0x1c7c1c9837f0702) (w 0x219447388c70cfe 0x13940dd81c714de 0x21f21c7c8f109d2 0x52c6af47d386fe))) (q (q (w 0x27e432888e50b0a 0xdcc1c088b5096a 0x2c54412839306d6 0x276438f8935071e) (w 0x6ec583867f13a6 0x219447386c51116 0x6ee0e38a6f11e2 0x322a0e3c5f10d05)) (w 0xdcc45a82251922 0x29bc4a4438f86d6 0x96b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(34,954875282531164297),(47,15503081502),(55,47193029763942231168648880212066566154),(67,51680737886233),(75,1582191371073917348503010435743750),(122,11677712430),(143,65289410570967669760229521),(149,123615100178952994481725446),(153,136353804386393),(170,119859250954395),(171,117657945448526),(184,539805937133561809179447034001),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,23757373539),(221,1117010362245079126),(225,2089335797133173826439968242941962),(226,6107562015),(227,2031729),(228,10847144907794660253702),(229,10847144912192706764806),(240,819750800968704134),(241,74962440756647601322213550),(242,1035927981128999046),(246,6937420966373282454330931436748870),(247,100060994387985),(265,1342097980676988938),(266,1342104577746755594),(268,792729753295634571),(277,1062973769357050028),(288,83571004612638),(320,1855545176132223056),(326,2271877479334687806636249575604240),(336,16616688732438838669006218255830958086),(342,11289668611578937106450),(343,11289920813158069854226),(344,11289920815357093109778),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(358,1089973376486105234),(364,25942769225122153660684405521167855167062856146970),(398,8966167083895043580058),(403,96768768655499),(426,1288072926217846801),(428,9003105606939157643476),(455,1017931175274659901),(464,14794739153262386675778),(477,16617114724944771795730637837180223498),(479,12027664488512367419398),(480,6937391252185562137352696987500616),(481,12027736550504451858438),(495,127243279833567804797796360),(500,1094495120404390089),(503,2914918868503522131982),(510,1486230763086635018),(511,1486237360156401674),(533,131957301543053),(535,120960977158283),(545,1657386792259280973),(560,73450729886136926427529384),(562,2332724719933924086383570313297926),(567,12470404365078758055954),(568,9150679562278284198098),(569,12470512453668838203410),(572,118211795427475),(587,7933045790085596438542),(590,51682952544285),(595,134706416476340),(600,9150679559526484951190),(602,413),(605,1017924578943811722),(610,63777848918072),(620,8929061902373466046630),(624,1121524412602171542),(640,136354006220952),(641,819754099772031030),(656,990912328639144075),(672,14832844956),(673,3023201),(679,12618090910408166268998),(681,1288079525166702614),(683,1012721393541574235948121702410),(691,23757471843),(692,136355079839911),(694,16242229475),(715,65289927187896921448718471),(727,11326751249810657181730),(728,916177787583101432530488442964),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(732,129754184671371),(737,1121530463204868153),(740,616567892894588971334980010152),(741,1117020816129196200),(742,1117024664621220008),(745,128104850071694),(754,1639371844329504812),(759,131957301805228),(761,986403780672577675),(764,544997683627753528),(769,115459191160925),(770,2711851),(782,73450582312183786861117594),(783,819684822149750799),(797,13724918087124272185396),(798,131953609809974),(801,134706416484532),(802,136355885252788),(812,75263159357832243644145800),(815,134706416558269),(816,1080992019110232231),(830,2580574),(831,3539038),(834,14351864145614343323654),(835,1666398390298755122),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,2312442300355490579888528234397714),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,3449143),(844,3023169),(845,3514655),(846,3547451),(847,1121523315976626377),(850,837768498281513018),(851,3481873),(855,3449113),(856,3547417),(858,3416349),(859,3514653),(860,2842945),(861,3121439),(865,614054529363309102598229131288),(867,8412701696994047139994),(868,14647165183078376472610),(869,14499591248083033849922),(870,963869287847886934),(871,3187043),(872,56524108186547236784939142),(873,3186983),(875,12322848430735546228806),(877,14942313105852063088706),(878,3186987),(881,3350827),(882,91583030719784141833101326),(883,1364647868610920486),(884,2482270),(885,1026919683100868776),(886,3547439),(887,1666395090622799925),(888,3186995),(890,11326598117525976858630),(891,3350835),(892,824256049930616982),(894,157786227572816),(897,3547447),(899,3350841),(900,3383611),(901,3416379),(902,136355885326525),(904,423388948615282714),(905,80273610948675),(911,3547457),(912,3187015),(913,3468402265407464554518),(914,3219787),(915,14647165200672710262850),(916,3318091),(917,120960977617101),(918,15052993570294320398402),(919,3318099),(921,80273610948709),(922,3187019),(923,80273610948638),(925,1035908187906162790),(927,136355885252793),(928,1035946675981140168),(930,837771247530205330),(931,3514703),(934,3187027),(936,1089951383434608754),(938,3514715),(939,12322934004626561294410),(941,3514711),(944,11437373169657520209951),(945,1288077325875011610),(946,12617969311018801094687),(947,133606502359242),(949,1080944184179867760),(954,1288059732078305294),(955,702641815480746012),(957,15838961803),(960,950360688727310483),(961,100616656593031),(962,129757540466892),(964,12618090910408166268950),(965,132504708571309),(968,1783487032405360684),(970,968374537145409671),(972,12507342870528068485154),(973,13577330621536019390544),(974,1094495120471548054),(975,12618090908207934595091),(976,1855549573910167608),(977,3416435),(978,3449203),(983,27506272499040244306853919),(985,190221619118106),(986,1288077325875011598),(988,3506207),(989,1117026313418997970),(991,175925820325917),(992,2454431560583041301546289728946210),(993,1035943925054292115),(995,1288079525166702606),(996,282280554095039643588122443794),(997,423371354281492506),(998,23576857725373137717116934),(999,396364601333694486),(1000,391857152744415257),(1001,1842027227269890082),(1005,125359158403281),(1020,684627416971264024),(1021,1121521666105114777),(1036,508966136889966640),(1051,282280555275775397087943393298),(1052,297140974714950986839901093940),(1065,1711434386572542012),(1066,2028466290842674116885172300431366),(1068,819735405792378934),(1070,837749804301860922),(1071,133605831188693),(1073,80273610948686),(1075,14315123807345938333762),(1077,981864992377716826),(1079,133605831123122),(1080,7822338331537795268742),(1082,826975079550868842794516340767),(1084,3813882065300684681442640847924237334619635743),(1088,508963937866702896),(1090,4464634535077707710520),(1092,1950091627960025114),(1095,15089945614031377539106),(1096,4243215057748501389391),(1097,282280554205729115229634494482),(1098,4169319985712931749905),(1140,133606032556210),(1164,1504246261309063238),(1165,1504264403250921542),(1166,21475319864),(1167,3383655),(1168,31435871780645295299624998),(1169,3383583),(1170,2629919),(1171,1445707159513022486),(1172,25300533304),(1173,1117024659184681049),(1174,396360752975921222),(1175,23689887792),(1176,19260702768),(1177,396360199998488593),(1178,3449209),(1179,4464621029226359226415),(1180,133606233923782),(1181,1026940026482163865),(1182,3383599),(1183,3088737),(1184,4464634535077439209528),(1185,193519952723999),(1186,13872496542763753201752),(1187,2892063),(1188,3383390),(1189,571996609764109550677930729494),(1190,62128581705807),(1191,396360749754302486),(1192,414381199403401242),(1193,6308954192),(1194,3481959),(1195,544999332895195192),(1196,4464634545523806421080),(1197,1445681871819456550),(1198,100617260548153),(1199,74962367014717751138255046),(1200,1026940026280878283),(1201,8338693995381079457840),(1202,1094475876802961555),(1203,3547423),(1204,15839543339),(1205,102816082608270),(1206,11142297321521979711530),(1207,102814672461867),(1208,1094477526137757846),(1209,34156139261147557071765518),(1210,103366643761179),(1211,175929444204591),(1212,3506270),(1213,2351198),(1214,2482463),(1215,1080949679992578107),(1216,11806898077660827050040),(1217,101167351095319),(1218,108205613165563492789141574),(1219,1040450275608043655),(1220,279807395206457740615961870370),(1221,50033148256304),(1222,1040440377856114857),(1223,111225640025567413313937456),(1224,1044962120431952007),(1225,1094477525801844870),(1226,59379802406960),(1227,1396182408629731366),(1228,1094498968695120022),(1229,11437373169657520111647),(1230,175925820325936),(1231,6308692016),(1232,126457864577158),(1233,299616854756740847033538379810),(1234,132502896615563),(1235,1364642366220353550),(1236,12507189738243388162054),(1237,2629947),(1238,32439351525418),(1239,1044962122311065775),(1240,3468258128225397555214),(1241,486440442171711517),(1242,963850593868234838),(1243,55314591967526261657600136),(1244,3514721),(1245,2892097),(1246,3247018808625449869326),(1247,3481935),(1248,3121473),(1249,544998782937727005),(1250,1094502268303753416),(1251,3383643),(1252,3468402267056799105098),(1253,1562782060006162458),(1254,2580767),(1255,707150362641645626),(1256,2028448957264014187371642338213922),(1257,3440734),(1258,1094495120471548102),(1259,423388948413775920),(1260,3481903),(1261,270242369075724302),(1262,2434149150677748454006948261855266),(1263,3383607),(1264,1445722008624758840),(1265,2629943),(1266,247724370334785558),(1267,1414228693312036890),(1268,1292563332980850710),(1269,1292563883072208918),(1270,3449175),(1271,2810143),(1272,1504264403250921486),(1273,3383639),(1274,7708172377343631250118097261527066),(1275,1292563883072307222),(1276,745560),(1277,423364756406321166),(1278,1117010367546572857),(1279,1040432131183337622),(1280,1117010367546597430),(1281,2892119),(1282,3416445),(1283,16309330098),(1284,846779546229497995),(1285,103366643826827),(1286,986407080079573139),(1287,824241204979908742),(1288,102816149790886),(1289,129755929600175),(1290,109413756493959),(1291,133606502359210),(1292,193521630543951),(1293,3383631),(1294,2892111),(1295,508955141706694670),(1296,3416411),(1297,133606166642866),(1298,2744607),(1299,1425454),(1300,1044962120432017583),(1301,1040432130981970062),(1302,6308724784),(1303,1094495670428213395),(1304,3468240113826888073230),(1305,21475319856),(1306,16309330130),(1307,842269899086741643),(1308,28412671562706054902177814),(1309,8929066404873044705419),(1310,51679127060494),(1311,842274297670213779),(1312,3481969),(1313,1042418959786412277014991396902),(1314,120960977428619),(1315,72846304000435343800713352),(1316,13557538989),(1317,1117026313418735794),(1318,118211594018951),(1319,3383667),(1320,1094478076094898349),(1321,3039543),(1322,102816753819802),(1323,270248416993755162),(1324,2028448957264014187361744988487686),(1325,2028404384168011861222355525255174),(1326,1693481561117065272),(1327,136347294523422),(1328,102816283836477),(1329,828762947891413043),(1330,121510196510876),(1331,21476384824),(1332,136349642858551),(1333,118207567044679),(1334,73146875099735434166681735),(1335,95),(1336,1711492116771471420),(1337,13208332681418425950255),(1338,102265051635847),(1339,70124486732194071539032209),(1340,124256223715467),(1341,15167873163),(1342,15167996013),(1343,15167774859),(1344,96218408665131),(1345,990912328639144083),(1346,103915594293390),(1347,11585073225236054728730),(1348,51681006338090),(1349,120406858768467),(1350,7416487435123968778406),(1351,131951059410991),(1352,100615380738099),(1353,1094495120404332698),(1354,3449191),(1355,118211594215559),(1356,1026942225639637192),(1357,1080963428250878096),(1358,13557383277),(1359,1914056233065988110),(1360,1035929630799093894),(1361,69519986937908557633470598),(1362,8486326530506415587462),(1363,824250001340702771),(1364,120960976576539),(1365,1094477526070509718),(1366,1094477526070542490),(1367,846817485871376203669716557846),(1368,8929070911221921120426),(1369,119311374540934),(1370,8412683683694915035271),(1371,51679127093270),(1372,1094498968963555482),(1373,118211594494102),(1374,120410617782426),(1375,1288077324264357913),(1376,1094498968359362743),(1377,133056142303399),(1378,2842911),(1379,3468253625725281845262),(1380,544998783139381304),(1381,6308986968),(1382,63140763971218915807341201539184787522),(1383,6107578442),(1384,29058629688),(1385,134156727935186),(1386,1292566082363932698),(1387,21475295261),(1388,544999332492312632),(1389,109412682498185),(1390,1044962122311065769),(1391,63777983397948),(1392,1094498968963268755),(1393,134702725243019),(1394,6308724792),(1395,7315677259),(1396,10551960980964509982742),(1397,68916704768357243251392650),(1398,131956563747018),(1399,85771571306524),(1400,118761685827607),(1401,1094495118525128843),(1402,1099011914909311159),(1403,175929712672821),(1404,14020034453360123281457),(1405,1657386792527913033),(1406,1121523315976364201),(1407,1657386792527716400),(1408,792729753094414482),(1409,1040450275608289415),(1410,1657386792527921231),(1411,3473502),(1412,1094477526070411403),(1413,277331515718236839119298248748),(1414,1085494518957400233),(1415,1585318751787147337),(1416,3407966),(1417,544998783139414076),(1418,51682952478749),(1419,423388396711567382),(1420,6308954141),(1421,277331515718236839119298248765),(1422,2271889873848535090615370251567138),(1423,6308978776),(1424,1121529913046130869),(1425,63778922938460),(1426,13208337187767973437478),(1427,6308986960),(1428,8486331036855090659496),(1429,119861063278730),(1430,62128715956303),(1431,1044962122311319752),(1432,10551960978765486702617),(1433,127008761258150),(1434,851281496925184150),(1435,1876186),(1436,2068998919981883390543564107759622),(1437,120410079993883),(1438,118761685434451),(1439,508963937866678320),(1440,8486475169636828758150),(1441,423370803921633306),(1442,423369154989801494),(1443,118761685926023),(1444,1777755),(1445,931039717331005828323848421448),(1446,1094493471136735379),(1447,1094495119531794579),(1449,1094507216106086601),(1450,67963555842068352477073370509482319890),(1451,136355885252797),(1452,8929264583050610270409),(1453,1094504467327066330),(1454,522480785271013458),(1455,1040450275608019079),(1456,1094493471136465043),(1457,209463274078296),(1458,132506319544525),(1459,842273746773524627),(1460,827043686091145484349154623558),(1461,522469239996219452),(1462,544987238132842521),(1463,1089975025887764626),(1464,8929066404872709161106),(1465,972895730502123655),(1466,3468402261005659488278),(1467,1094495120403939467),(1468,103366643654795),(1469,27649310768),(1470,101167351947411),(1471,1441218408795824169),(1472,6308716592),(1473,101167351849095),(1474,136128068501605072126751667825461470355474),(1475,136354006221005),(1476,12618523257621661278278),(1477,14020070482157679116345),(1478,118761684885527),(1479,1094477526137757862),(1480,29058629680),(1481,21476352060),(1482,1026942225773822109),(1483,247603725590029681966163705866),(1484,454633859463090455976202208202782331682882),(1485,1085495067505197165),(1486,8560329705972183711912),(1487,8929061901822569136274),(1488,1121523315238314134),(1489,1026941125792456904),(1490,56630687883294),(1491,1121521666105204940),(1492,1117020815256895700),(1493,1094475325906272403),(1494,15839084643),(1495,130306826453197),(1496,1094478076094898330),(1497,851282596369686674),(1498,14757656497436332810258),(1499,1585333595596841040),(1500,1089990971155439762),(1501,792729752087707787),(1502,1589832797848731696),(1503,9150666051479267508390),(1504,96768768712870),(1505,544998782736498744),(1506,1072111691360620170398830813226),(1507,1035948324375978123),(1508,7342632904284292964490),(1509,116009685147786),(1510,247605539200120032794440384522),(1511,1085478572616138894),(1512,846779546028163211),(1513,1116992766971658265),(1514,102816284008602),(1515,8120918041),(1516,133606166577322),(1517,1711427238203187229),(1518,96768768458891),(1519,96768768483467),(1520,132502896386187),(1521,123615100291544634567647238),(1522,21475827765),(1523,208928684867637),(1524,14315123789751940145186),(1525,122407096840658888262115334),(1526,175925820301337),(1527,14905419600110645796898),(1528,102816485294234),(1529,1094478076094660755),(1530,133605831155925),(1531,792729752825897095),(1532,103366643802266),(1533,133606166700245),(1534,1693419988063158360),(1535,1085463729074946190),(1536,188572150399007),(1537,23576857725373137717157894),(1538,124807925784691),(1539,120960977551507),(1540,1017933376177651850),(1541,1017933375103950986),(1542,131956563345578),(1543,564555066033151200969620537478),(1544,601707171482019217629267410998),(1545,1121529913046163637),(1546,1040428282691272873),(1547,103366643761299),(1548,9187446931491174793366),(1549,1116991675178483832),(1550,1121523865061097589),(1551,972895730300936330),(1552,1950085030084952078),(1553,69823878784448976383066262),(1554,103915862720668),(1555,103915862761628),(1556,73148055835491134084399250),(1557,98416425255046),(1558,8966135548799832473746),(1559,1035946125889290383),(1560,1035946125889290374),(1561,8486488680432355401862),(1562,1094498968963571890),(1563,1094498968963571893),(1564,16616688737389691836617105506075492358),(1565,73450582456316567458594962),(1566,1040455773099180166),(1567,1040432681274695830),(1568,788210208669253766),(1569,8523413684433464967302),(1570,1040455773166289031),(1571,131957301944492),(1572,11031603344631304355874),(1573,1878064824006098994),(1574,423364756406353958),(1575,11437499272096421175334),(1576,9150634525731381903510),(1577,1445686270402904102),(1578,1080988167933608090),(1579,127008760782983),(1580,1040450275608436886),(1581,118210788769881),(1582,1878064273109434418),(1583,599229175598864247485581377675),(1584,1089992620221554834),(1585,986399380478328986),(1586,9003105565702706249862),(1587,1121528813870399654),(1588,15168282794),(1589,9664061455),(1590,100949106390486919353589774),(1591,13577312602188029493265),(1592,423381798836494358),(1593,1089988765688963158),(1594,1080966175620202523),(1595,193520355442717),(1596,132506319167658),(1597,103366643810479),(1598,827016490277817630130642173966),(1599,175932329885726),(1600,8929251051358054056050),(1601,981870491076845706),(1602,8412526042313250930856),(1603,98967590600734),(1604,85221816000646),(1605,846779546095444138),(1606,846779546095444141),(1607,792729752825946256),(1608,15168053418),(1609,824256600088977543),(1610,1117026313418776754),(1611,102816283992218),(1612,846779546229465235),(1613,127007083249801),(1614,133606166544550),(1615,133606233923750),(1616,102816753819818),(1617,101716571013289),(1618,96218878623886),(1619,842269349196808334),(1620,16106790929),(1621,1116978479696125980),(1622,1117012564556595289),(1623,8966153565944704819334),(1624,968375087236792473),(1625,50033685315610),(1626,14631010397),(1627,133049028091982),(1628,8966104026349072146571),(1629,102816753819823),(1630,124258371461295),(1631,103366643802259),(1632,7969961829223346929810),(1633,792729753027223687),(1634,96768768532615),(1635,9150679559526753444023),(1636,132504708554922),(1637,132506319184045),(1638,120960977182859),(1639,13651113095330339184727),(1640,9150675030637351862389),(1641,124806650757288),(1642,914332989407846546),(1643,753752),(1644,14026522716),(1645,8892357580805304320145),(1646,990912328639144093),(1647,14630494238),(1648,133606166700233),(1649,8412557571359201657000),(1650,68915413320611904489603206),(1651,8412526040113757872262),(1652,1121523315976249510),(1653,1090003059340124272),(1654,1117012564825276509),(1655,1089990967061004381),(1656,1508732266602610702),(1657,819684821075894287),(1658,986391685037940893),(1659,1116992770998689846),(1660,8043694750228364476572),(1661,111063225196653),(1662,1099011914909573335),(1663,1094495120471548039),(1664,1012654900665982928595003260938),(1665,990912328102273181),(1666,120410617634955),(1667,1085463728873414798),(1668,8929305122042379845786),(1669,68915671624569631903293594),(1670,788223404419457159),(1671,1094478076094898346),(1672,842270998262898835),(1673,1094477526137757831),(1674,68915671629080378624761991),(1675,2292159898610742275262896285294626),(1676,698140965169389598),(1677,8412710711340798935190),(1678,1103498469489172659),(1679,6899884020519922909323),(1680,846779546565165203),(1681,1017916331868340363),(1682,968375087236792467),(1683,1040432681274720431),(1684,69823878640316744065187990),(1685,73448811005867911578877978),(1686,66528171753532),(1687,111833718681875605451677746),(1688,8080516174183870578843),(1689,11437499272096421175318),(1690,8375664084311025746090),(1691,1121521114201645228),(1692,1094495120404078731),(1693,828762948495548566),(1694,846779546028318867),(1695,8412526040113959207050),(1696,98967590600782),(1697,1035927975088218151),(1698,828762948898177171),(1699,981870484633411611),(1700,86446239585475346231975950),(1701,963870386016215063),(1702,1089954680828477532),(1703,837753101695549498),(1704,1035926881885814886),(1705,8966144560948835467414),(1706,3367548648892260790728930442054176270729756678),(1707,10588822941716789379103),(1708,7969961829223145488518),(1709,8966104010957855801491),(1710,1094498966815842487),(1712,8966104026351287001223),(1713,175929444237359),(1714,129757070598314),(1715,175925887426585),(1716,68915671629080378624622727),(1717,94911671369464737698267180),(1718,1099011912090706067),(1719,66526762164272),(1720,1099011913835569335),(1721,118761685672083),(1722,117655328178257),(1723,131955757334609),(1724,1950125162796302374),(1728,963867089025286205),(1730,1711431634102132781),(1732,14942313110799865413698),(1733,175929981108249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2552012,get4 s2552012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2552012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x322a362cd770c01 0x17646068c91049a 0xb14570487d844a 0x19cc66c860a96a3) (w 0x1f0266cca6f0bbe 0x29bc33f4d5f8a6a 0x8526bec71f1af7 0x1e5c3624d7f80a2)) (q (w 0x29bc34088ed1292 0x258c46a46c58376 0x160c2c2825d041e 0x1a0443e888b11da) (w 0x1bb436285650376 0x28cc45a8a6f0cfe 0x2be459346c59afa 0x26224b1c9490f7a))) (q (q (w 0x83c1ea8a89054a 0x177c57385d91236 0x26fc2b28865118e 0x1a044768a6f160e) (w 0x160c5cc4ae78376 0x235457385fb15f6 0x290447388c711de 0x23b45378b07137e)) (q (w 0x160e0dd86811aee 0x1b8c44782d11ad5 0x160c30685670efe 0x14d42988d7712a6) (w 0x19fc34e89630a56 0xa14537886511ce 0xe4443e88b50512 0x9fc445838f1afa)))) (q (q (q (w 0x6ec34088ed0d8a 0x14c439641bb8aca 0x83c606438f8a6a 0x1b1620385dc8b07) (w 0x2b9e12e8d7f04c1 0x2e3c5258ae31795 0x2bd41608ac112e2 0x13a45874ae3998e)) (q (w 0x2c3e29a8d8895f3 0x22d46bbcd7d1465 0x77c08183149aff 0x201451f89b51b07) (w 0x2de418f832d1142 0xe0c1c088250d2a 0xc641c9836b06fe 0x35f443288e7072a))) (q (q (w 0x6dc3bf88eb1afe 0x9fc44548a18376 0x35aa6bfc8ed10fa 0x223c1c882d10cfa) (w 0x29bc476827f050a 0x1b8c43288e70d02 0xc9c5e4467d86e6 0x27f40ed8c3f0b42)) (q (w 0x159444583910632 0x19f41b9827311d6 0x6dc3bf88a11afa 0x2f945f44bc98376) (w 0x19f44788bc91b0f 0x1b3c3bf886511ce 0x35f445081bb036e 0xe440ed89fc9793))))) (q (q (q (q (w 0x222c1128d8104d6 0x1a044788be517d2 0x35f45e488b51afe 0x23ac2b2886511ce) (w 0x9cc0dd81b70d9e 0x183426c41bb9142 0x331419389b49143 0x7225e4cc3f03b6)) (q (w 0x174c5df4d7f803e 0x2c3c5914d898b3a 0x347e1118d1e9b1b 0x30fc187802f1855) (w 0x81410485d3064e 0x26bc0ed85a1177e 0x16be2d782ac8ba7 0x363e46a83d516d1))) (q (q (w 0x15842958535071e 0x1cf447388c70ac6 0x344c64c819c9b23 0xdac18c8a0b12e2) (w 0x25c61608393072a 0x15826c9c4851505 0xe4c6ba85ff0ce6 0x25c44fe4d9594de)) (q (w 0x1c546ca4971872a 0x365625a87970eda 0x1cf46ba8d8f12a5 0x14d4298867d0e5a) (w 0x258c4df871f0a56 0x231c1b98b070cfe 0x19f66ca8a6f11ce 0x33c541852512c5)))) (q (q (q (w 0x7144728d3106d2 0x26d446a8843088e 0x9b41b5802d0132 0x22d41128c8b04d6) (w 0x222c1398a6f0cfa 0x365414587e504fe 0x29fc5ee41c7838e 0x239451788248cfb)) (q (w 0x258e292852b0a72 0x86251bc099146d 0x1a4c1c742198132 0x1a4c39883c297bb) (w 0x235457c83a08787 0x14d4298846f0e9e 0x185c33c80bf0a56 0x231c4778c730c2a))) (q (q (w 0x23c453781bb11ce 0x101c5e346158d02 0x1a046be89709aeb 0x35dc45a81c711da) (w 0x2b8c4fe899e92e3 0x29bc4b88d77116a 0x25c60e388ed0d02 0x293c50289b90c29)) (q (w 0x185638a87170e3a 0xcbc1c080bf0b5d 0xe541c98be50c2e 0x2c446b787150f46) (w 0x21944738b5d1292 0x23c46398a6f0376 0x35dc4b888ef0d02 0x9ba05fc1c711da)))))) (q (q (q (q (q (w 0x2e6a2d7cb8303b2 0x192c4a98677087e 0x6e42c685a30c9e 0x23ac2d789b5064e) (w 0x27f440289651792 0x25541c88d8b0632 0x252458387150f7a 0x1a044788a6f0376)) (q (w 0x22d41b980bf04e6 0x1e62327c1c711da 0x19dc2d881f10472 0x14ac2988be50722) (w 0x2c4c38a87bd0f46 0x23bc63989491622 0x6ec43288e70c9e 0x2fc34088f114de))) (q (q (w 0x71c47688b506e6 0x1ef45c58aca8c9f 0x1a541c787999292 0x1db45f2839115f2) (w 0x35f446a88059292 0x29bc43288e7118e 0xdcc475c68111e2 0x222c13a8279116a)) (q (w 0x71c47680bf0c9e 0x53469588e48c9f 0x26d45ea89630252 0x9ac0168a6f1326) (w 0x9cc327822504da 0x7144724963817e 0x210c2b58bc70892 0x28dc33e80650fca)))) (q (q (q (w 0x89413688d512c6 0x1f9632780bf04e6 0x20164a487151009 0x222c13a827911d5) (w 0x71c47680bf0fca 0x1b6c2728aca8fcb 0x235457c8441161e 0x2c1c3b689bf1b22)) (q (w 0x23c453788c71292 0x9e434a8bef0d02 0x2fc1398d811116 0xdfc432838111ce) (w 0x1f960e388ed0fca 0x1ec43378a5d19b1 0x2092475ca6f1292 0x14e422f88e519ba))) (q (q (w 0x1e645ae85250a56 0x29bc0dd86150722 0x1a044788c730c9e 0x71c47687e511de) (w 0x23ac2748d8c8377 0x36044458bef12ae 0x231c0dd837f071a 0x9cc537886511ce)) (q (w 0x1a044788c73017e 0x2fe0e388ed0fca 0x33a20ddc1390d09 0x1b243c841c783a2) (w 0x193e444867e8c2b 0x162a3c8c54d15c9 0x179c6b2479987aa 0x222602183ae8fcb))))) (q (q (q (q (w 0x121e314886f090d 0x27d2445c449164d 0x9ba4b1ca051442 0x2c3c0d1497180fa) (w 0x1f40dc8268933f 0x3dc34242698606 0x4e4048868493eb 0xf6452c49fd826a)) (q (w 0x12c25080b10032 0x157c2b08679082a 0x58c0b0818102fe 0x1adc34d89b90f7a) (w 0x14e41a8870f0e12 0x12e2a6837b025e 0x153409e852b16e9 0x5862268d168163))) (q (q (w 0x2e0220ac97b06a9 0xf5c2db44a184fe 0x6ea2dbc58d0b22 0x25ee34681bb826a) (w 0x15724fac0f113e9 0x1b3c0db4a5d89d2 0x6dc318861695c7 0x1772572c77d0346)) (q (w 0x2243484bc78a32 0x84412e4bc9811e 0x33a606782c699b3 0x17fc2fe83db0b69) (w 0x210a2dac2350476 0x25f412f4d179a96 0x14ac09e89629acb 0x36362b58c3c9b03)))) (q (q (q (w 0x36026c7cb0f17dd 0x13ba4f3c13d13ce 0x176a6c0c6cb0ebe 0x336a124c23d0492) (w 0x2ec4494cdb88b2 0x10da6c8c353069e 0x1cb41ff83b5088a 0xa946b544378e7a)) (q (w 0x365e371888f1b2b 0xc3c1938cc51855 0x26d26ccc1db187e 0x82456e4d9b81fe) (w 0xc4e0dc831295bb 0x60451e801f0375 0x25e434d809504c6 0x16da6cecb0713b2))) (q (q (w 0xba41874d9f8f1e 0xed42c54da185c6 0x369604a87c69b47 0x20c26d3c0650491) (w 0xc8c40e4da98c5a 0xac637a82b09b57 0x195237ac52b11f9 0x1ec41c88dad8ce2)) (q (w 0x140a6d8c7151b5f 0x238a6d9c385070e 0x2144714db58892 0x36e60a38d0a9b6f) (w 0x36d26ddc3b10b3d 0x36d62af856109ba 0xd8c1b4823f0715 0x1a2c35981409b7b))))))) (q (q (q (q (q (q (w 0x1ace04a88e28283 0x1f726dfc0951045 0xe6c26141ef83de 0x1a6c3dc4dc1872e) (w 0x96413780f49b87 0x3716139807d0372 0xac60c980bb0561 0xe52610cc210cfd)) (q (w 0x27dc3b14dc7850e 0x1740bc49f781f6 0x372e29586789b93 0x176a6e6c0831361) (w 0xe0c41145eb8bd6 0x37462b5882c9b9f 0x1a326e9c3b914e5 0x2440a04dd58636))) (q (q (w 0x30941b44dd78116 0x20b26ecc22506ca 0x8946864ddb8b42 0x136c22287ce9a1b) (w 0xacc1c543b38766 0x377602a82628f9f 0x37322f5c21f0bd5 0x1b8410a4dcd84fa)) (q (w 0x157c26e87f09bbf 0x2bbc5db4db59b6a 0x2ede6da85391066 0x32a43f184470fd9) (w 0x36d62b58a4a9953 0x28f43a384b90875 0x167a6f0c97912a6 0x23c5f54de38b82)))) (q (q (q (w 0x379e2578d1c9bcb 0x158c295844911ad 0x171c1d74de98abe 0x2b7e2958ade8b8f) (w 0x85c6f5c28f04d9 0x187e30f883a9bdb 0x2f4e5348bd30ff9 0x12cc6a580ef0fe9)) (q (w 0x37c610f8c789bdf 0x3ac6f9c0950305 0xa4c0e6826e9beb 0x37e613f8a2c9bef) (w 0x143a69fc00f1a7d 0x27ea6fdc755096e 0x75c59949fb8382 0xa6414d86ea83af))) (q (q (w 0x25e46fd8ab69bfb 0x142425f4dfb9596 0x25e45658ab70eb6 0x28d651a89088a13) (w 0x2bfa640c9091901 0x101c2ed4aff84fe 0x38060cb830e9bff 0x150e57f85431431)) (q (w 0x2ef62238bbd1431 0x1f9a701c52b11f1 0xe0c4174e058a56 0x20bc09888f89c0f) (w 0x28644dd89769c13 0x383622481c49c17 0x14ce29b85330e59 0x37ea29bc32f0fa5))))) (q (q (q (q (w 0x33c46364e0f827a 0x83c63c4cf18382 0x384e14f87ca9c23 0x7b226cc1d509b1) (w 0x95c3e34e1587a6 0x25e45c0864f0d36 0x308270bc13d06e6 0x30866e181810696)) (q (w 0x370e2bb85730ca1 0x38660dc83190629 0xe5270dc34b04bd 0x32c270cc2611c32) (w 0x3ec4514e1d853e 0x83c1314e1f91ca 0x19e42098b1a9c43 0x103428844138cea))) (q (q (w 0x14a45888b271442 0x1c00481529637 0xe444bb8e069c47 0x53c0a688629c4b) (w 0x38a63e9838e9c4f 0x226a715c2e70dd5 0x1dc0b94e2d827a 0x38c62f3842c9c5f)) (q (w 0x3802719c0d90239 0xf2c2cf4e018336 0x1aae35580fc9c6b 0x98a374c6e904c5) (w 0x2fa271bc191031e 0xadc6584e3993ea 0xd2c6ce4e3b866a 0x308434d8be90302)))) (q (q (q (w 0xd2e1b680950f72 0x942610c27f1add 0x367603a821f0bd2 0x1f2a71ec4090bb5) (w 0x15942c84e3f8552 0x29762228a5c9c83 0x119628884650a1d 0x195a592c1c11649)) (q (w 0x1642721c32309ba 0x1443484e458772 0xe1c1c28c869c8f 0x392e4dd8a189c93) (w 0x238a6d5cdab1065 0x306a726c89f0646 0x1dda281c5030646 0x393e007800b0022))) (q (q (w 0x394626d844512a5 0x3c00580110ed5 0x21a446489d09ca7 0x92c0b94e5591e6) (w 0x118c52c4e578712 0x8f611e8d3e9cb3 0x396e3758011090d 0x20f20f0c1e1177d)) (q (w 0x8aa72ec8b3012a 0x177c4b94e5f8afa 0x3ac2844973841e 0x2414729450989be) (w 0x39861dc890e9ca7 0x398e40184ed11c5 0x1f52732c4ed1185 0x398c22487f109da)))))) (q (q (q (q (q (w 0x1d9a3eac55f0ac2 0x1ffa733cbd90486 0x14e44194e659cca 0x39ae29c88229cd3) (w 0x1f52736c539105d 0x2f5c4284e6f8a56 0x2adc4f68aae97af 0x2b2c29280eb13a6)) (q (w 0x27bc2a94aaf89be 0xac5554e718f12 0x39d606285229ce7 0x254a73bcbf50f75) (w 0x32b46f44e79888e 0x1f563ea8e6f1c0a 0x6726f4c3f10a09 0x1fba702c1090216))) (q (q (w 0x287a737c8e10892 0x333447e4a1f812a 0x39ee292852b1cd2 0x1bb413180550301) (w 0x2244bc867f0d36 0x13660d684d89cfb 0x177273fc62d0ced 0x2c6724e818452)) (q (w 0x25243d04ce5801e 0x397409e88d68f43 0x3a0e0c1817f012a 0x25344a4866d0501) (w 0xa0622385a512b2 0x132601984c91565 0x19b640f8131116d 0x502559c52b1625)))) (q (q (q (w 0x8142ce4e8588d6 0x269c12f4e8783aa 0x393e4158e4e934f 0x2bba744c2291c01) (w 0x137c4764e8b8a72 0x11544174e8d901e 0x137c45a44558fae 0x137c4124e8f8ffe)) (q (w 0x93c2154e918fe6 0xc762bd831c849f 0x37ba10cc28f0431 0x1554636442b85e6) (w 0x32660638c9898db 0x28e243ac55510e9 0xacc30e4a398ab2 0x2be62a58af88c3b))) (q (q (w 0x31926adc2c51ab5 0xa646ce4c658012 0x2cd61748b349b3b 0x2c2a4eec57313b9) (w 0x15d430a4b0b8aea 0x15562aa8df48c2b 0x16d22a6c54d16e9 0x64c150419f833e)) (q (w 0x16d62ac8c708543 0x2eda20ac5590829 0x151c4f345498a92 0x279e0628d188ab3) (w 0x367252ec54b14b9 0x151c56f4b75870e 0x11962a884648a8f 0x10e221bc54b086d))))) (q (q (q (q (w 0xbc614454b8892 0x90c69f4551949a 0x2b7e5d2884a8487 0x30325d2cdc1118d) (w 0x7345084bb7849a 0x30a615f819a9423 0x22d2638c1db177d 0x145da48b589ba)) (q (w 0x19dc29c8da8976b 0x15b42ec4d198cf6 0x370658c881e9b3b 0xd4a578c3b115e1) (w 0x11fc28d4353841e 0xdec09783509bdf 0x2cf626a8b3c9beb 0x306a039c0730859))) (q (q (w 0x23b2749c6cd09ba 0x230a74ac91509ba 0xafc69248b5916a 0x3a6610b8d3e9d2f) (w 0xc9a5bbc14916ed 0xb0c6924e9b839a 0x9b45808cb89d3b 0x6646064cb99a72)) (q (w 0x3a7e0848a0c981b 0x97249bc331126d 0x101c62f425d84fe 0xb045518aaa9d43) (w 0xafc0848aa49547 0x28fc5508b669d47 0x2fbc5164ea581fe 0x2b2c1c78b0f0fa6)))) (q (q (q (w 0x3aa60838a0e9d4f 0x3aae0ce8cc71c01 0x2d8e2958b631b95 0x3ab61c883731181) (w 0x2e7a757c64d0c5a 0x2a2758c317019e 0x3ace0c3809900e2 0xd8c15f8b790335)) (q (w 0x3ade0068ea09d6b 0xd941b182bf0331 0x19c2b68a789d73 0x366e0838d9a94f3) (w 0x147275dc1471029 0x256c1c94ebd8f86 0x117c292872292b7 0x472391c5230a3e))) (q (q (w 0x2fa75fc0d7030e 0x3b0626a84dd099e 0x1fe2761c09511b9 0x237a6cdc0c51b36) (w 0x154c6564ec5812a 0x38408387f51cca 0x3b2611386c49d8f 0xda2754cea90ff1)) (q (w 0xd12765c225057e 0x38040d281a90222 0x6472341a59d52 0x1acc3e34e478346) (w 0x5e617281789d53 0x143a570c2c315c1 0x25e43aa8acb167a 0xbac08d8344967b)))))))) (q (q (q (q (q (q (q (w 0x2d3418b80d1039a 0x42416184831d3a 0x2adc0708b3c8237 0x37ee6fd88f085d7) (w 0x213c26e88911081 0x2c2442588451086 0xe942518b409d9b 0x297c30c4b418916)) (q (w 0x2a94267829f08be 0x135427687f5020e 0x213c4e98acb0f4a 0x1764303867c94bf) (w 0x15b43418a5f0446 0x297e5848ecd19be 0xda41b28c790f9d 0x65430d47cf8452))) (q (q (w 0x1f3c3414ecd8326 0x26468347cf8ada 0x3b4632685469d9f 0x2de41b589f90f22) (w 0x297e5848a5f0f9e 0x2de42ef836b1cfd 0x1ef43e782290bb2 0x297c47d856d1292)) (q (w 0x3a8c0d247cf9612 0x14ac2098b2694bf 0x231c4738c731cff 0x27e426e84e509d2) (w 0x1a0c2f889490f7a 0xda2769c7cf14be 0x3b5676582250336 0x2f52769c7cf1da6)))) (q (q (q (w 0x13745b14ed78582 0x3aac63280bf0c56 0xdac76b8aa314be 0x1f3c76982c106c6) (w 0xcbc2d58ea69da7 0x18b45648be50ca2 0x252438a89d3126a 0x297c47284dd0b57)) (q (w 0x21a447988c9111a 0x3b4c47d87cf11ee 0x1e4276cc7cf1daa 0xdac40388450662) (w 0x3b6476b8bf31d4a 0x1f3e3e78ed310d6 0x371a5a0cb411861 0x137458f4dc7865e))) (q (q (w 0xdcc5594ea5817e 0x27e473284ed1022 0x1f3c7528b41020e 0x2d0c42d4ab3801a) (w 0xe52752c1910326 0x104c36d864d17de 0x2f945678b27081a 0x25243de87150a56)) (q (w 0x117c769c4e909ca 0x13b445a8ec71d82 0x216c4bc869b13f2 0x1a0c2f888b91162) (w 0x20d47694ed981ea 0x4f45678399108e 0x3b1c7608b3d08be 0x1a0c2f889790d36))))) (q (q (q (q (w 0x137405f84ed0a56 0x1f3c07a8ed913f2 0x22cc295888a9da7 0x222e1138ecf0fbe) (w 0x19f274dc2951d35 0xbaa33ec2271922 0x38ec3fa813d0a56 0x2c7c26e84ed017e)) (q (w 0x269433e8cd31116 0x1a0c5598ed31d36 0x13744fc42eb8f9e 0x6a40cd8a4a9117) (w 0x222c05f4ab3833a 0xa442f4860a963f 0x39944d083350d4a 0x25243de8e7e9ccb))) (q (q (w 0x252438a891c9cff 0x7342b48e650632 0x13440678eb11a4a 0x4244fc84d51d82) (w 0xbac3e78b1f034a 0x35b22b4c6831da6 0x1de4315871f1726 0x14ac1b9855f16c6)) (q (w 0x46e08d81a49727 0xbac7698569163e 0x19dc11c87c085d7 0xdcc5c08be50ca2) (w 0x1ec438a85310c5a 0x2b2c20889490f7a 0x734135456992a6 0x13a46c74b1f852a)))) (q (q (q (w 0x16ac5c08be51626 0x39964a4871506e6 0x13a429a832f1ca9 0xe4433b823909ca) (w 0x2e042b48be51626 0x21a4464862d06e6 0x23dc4a487bd0e2a 0x1f3c17588b711f6)) (q (w 0x3a9c3978e149627 0x14c45f2827917de 0x13744a98acb1702 0x25e43ad89490e2a) (w 0x22dc43488f31192 0xf4c2c74e158c1a 0x21a446487c11caa 0xa0c75987e69cab))) (q (q (w 0x10fc19381b91caa 0x25944354ea784e6 0xc6419788071d4e 0x14c45f283911b16) (w 0x1c5454a8cb50a6a 0x274c56589531702 0x3d4753c3731292 0x23dc05f84dd1c2a)) (q (w 0x95472a4e15916e 0xe4413a82791b22 0xdcc5c08be50a62 0x2a544a4871511e6) (w 0x104433f869d13a6 0x18341798acb12a6 0x2c3c33c4e5591ee 0x2f941c88bef0c9a)))))) (q (q (q (q (q (w 0x1ef438a83731702 0x3d472a84e91292 0x22dc43488f31192 0x177c4d0860a9cab) (w 0x3b1c33b84d118a2 0x135427682730c9a 0x2e043c887bd0d36 0xdcc4a489791d4e)) (q (w 0x395408d8e9b108a 0x23dc45b8b131c2a 0xbae34187cf05d6 0x1f3e035800d18bd) (w 0x3b524d0cbd11d71 0x297a589cecb1d42 0x20125e8cd751daa 0x18b465b88d110f6))) (q (q (w 0x19dc2d18b9a900b 0x1f3c1b24b9b8ca2 0x16ac3a847cf9d72 0x1ccc39d818d0e26) (w 0x2dac2928ebc98a3 0x20145cd4e158c5a 0x1ef4139827504f2 0x2524516843f0f62)) (q (w 0x314470a890712a6 0x1f3c1b58eb701ea 0x201617586831626 0x2012589c62d16d5) (w 0x28b2402c2eb17a2 0x2f941b586791b1e 0x219446388e718e6 0x1c5427484dd0f9e)))) (q (q (q (w 0x297a3e7c9490f7a 0x201407a87cf1aea 0x89436247cf85d6 0xbac2b687cf1daa) (w 0xf9e1f383ce8d8b 0x16ae34381930b55 0x22f45198be51b1d 0x16ac47047cf90e6)) (q (w 0xe5c1e987cf0772 0x370c28e845f097a 0x1ec43ad87a50a4a 0x274c56589530e2a) (w 0x3d405f894912f2 0x12042038c508b57 0x2b2a402c51d0a3e 0x16ac40288658a4a))) (q (q (w 0x16ae17586c501ea 0x148c08384070ff1 0x2fc74f84ed1d82 0x19d23fcc4d509ba) (w 0x14943de87151d5e 0x25242eb851f0bbe 0x1c4c7328750900b 0x1cec42e8733031a)) (q (w 0x1ccc20388048e67 0x135426e80bf1d3e 0x1b1407a856d0b56 0x361451645ab85d6) (w 0xe741c787d30d2a 0xf6c22f8b5d032a 0xcbc3288dc30a3a 0x1ec43de85250656))))) (q (q (q (q (w 0x252456589531592 0x222475f47338c5a 0x1d4473780c908fa 0x147c4088319080e) (w 0x20c46c583910a3a 0x254c58c87150a4a 0xdcc48489491596 0x15b45b287331182)) (q (w 0x1cce067878088fb 0x1a0c17586c508f9 0x1f7c042854a88fb 0x9cc5c0883d1166) (w 0x1940358d0704da 0x3b240d246c587ee 0x135426e80bf1d3e 0x15b417585ab08fa))) (q (q (w 0x16ae5848eaa88fb 0xe5c05f83b90f9d 0x12142038ab28f03 0xbac23e851d0a3e) (w 0x12143868d708f9f 0x1c3616085ab06c6 0x137405f847f0ff1 0x1494175847d1596)) (q (w 0x1141fa42eb8f9e 0x1c346c940458b8a 0x302c52f43f58b56 0x119c659447d94f6) (w 0x16ae4358751136a 0x16ac0a18cb51595 0x16ae2b68a7b0252 0x31cc46388e71cfd)))) (q (q (q (w 0x137427284e911ca 0x1a0c2f8847d0b56 0x2c4a23ec2eb0ada 0x26d41c1853909ba) (w 0x5343bb81a50ea2 0xbac53d847d0296 0x29ec17541a58ada 0x15a44e7447d8ada)) (q (w 0x27e446488f711f6 0x4a47528acb196a 0x171611787c88b57 0x16ae17581a50b55) (w 0x366c76080cd02b1 0x11f42d584dd09da 0x15a223ec1a505d6 0x1d44389873b031a))) (q (q (w 0x185468c418d90ba 0xe4411782d1065e 0xdcc3278a2d0f96 0x370438a87bd0822) (w 0x3a944a48acb12a6 0x29ec094818d028a 0x6645e3418d8ada 0x2fc6cd8e9f1d82)) (q (w 0x63426a84dd09da 0x17c40d2847d14f6 0x6362b682eb0d06 0x2cf20d2c2731601) (w 0x149428d447d8a56 0x32c06686288ad3 0x6b465084608b57 0x51c5058a490716))))))) (q (q (q (q (q (q (w 0xb04755806900ce 0x13744fc8e548e1b 0x634175870d017e 0x3b044ae89568e77) (w 0x334313862b018a 0xbac39d87cf8196 0x3a8c386473b831a 0x259c763847c8ff3)) (q (w 0x27e427681290cfe 0x63439d87f91caa 0x19c5e7447d85d6 0x38f239dc06900c2) (w 0xea466985e90436 0x189c176873f039a 0x3342d58311062e 0x1cec55980cb018a))) (q (q (w 0x63434182eb08fa 0x39443c08b8888fb 0x14947358dc30a36 0x2b2c49a89ed0e3e) (w 0x2fc26e89d30cfe 0x1fe625587408f03 0x11fc28d8545074a 0x5242ed85e70f02)) (q (w 0x3d4559806900ce 0x63434182eb0e1a 0x63417587cf08fa 0x1c3621f860a88fb) (w 0x172c14885e91282 0x1cfc0e683a519a6 0x3b04315831905da 0x16ac3138311062e)))) (q (q (q (w 0x2acc06580c5019a 0xbac0c6847d0e76 0x30cc05f418d8d06 0x11f642f853e85d7) (w 0xe4413183190625 0x3ae41b4836b041e 0x3962189c00d057e 0x16d4471446b88d6)) (q (w 0xfe426b88668bd3 0x238c43a88911ca2 0x17a407980f90d0a 0x242c469887f11e2) (w 0x25e43a389170092 0x3846f947819222 0x23f43c088e31682 0x4c4bc869b10a2))) (q (q (w 0x3aa44614781831a 0x6343c088988f9f 0x20166ba80128f03 0xb6c15284630c31) (w 0x155c361840d0e5a 0x3ac43a8de11ca2 0x1d1c48588d310fe 0x37cc04a89d30f4a)) (q (w 0x29c2231c9790d36 0x238c1a584071cf6 0x25243de88051186 0x214448588d310fe) (w 0x6342b688990026 0x3842f446198f02 0x1a6c3e788991546 0x186444c885112f2))))) (q (q (q (q (w 0x15623c0c18d11fa 0x1772402c70b06e6 0x9541dc84071c82 0x354c6c888f1041e) (w 0x28b407081f104ea 0x238c1a58df30f22 0x19fc34d8a950d3a 0x234c43f897913a6)) (q (w 0x183444c890d1216 0x18643c083f51186 0x4c428891105e6 0x38344714255831a) (w 0x23f41118ecf0fe2 0xd545f087f087eb 0x4f447189790d36 0x214447e83f51186))) (q (q (w 0x63434182550026 0x634009856d1d92 0x38ec3ea43f584aa 0x20147678c1b0ede) (w 0x14ac6fd8227134a 0x3a6c42888fd027a 0x1866341818d1186 0x19ec5f382390d85)) (q (w 0x147c4788525155e 0x9cc0f886c51972 0x1e443a387150f7a 0x21444bc89491702) (w 0x3b5c30c88c306e6 0xbcc009825507ea 0xc4a12ac18d0d06 0x17a46fd80e102fa)))) (q (q (q (w 0x214412a8ea30a56 0x19fc37689490e2a 0x1a6c3e7818d1132 0x226442888fd12f2) (w 0x1acc18943f5831a 0x23c4557881301fe 0xfd412a88511d46 0x19fc37689490e2a)) (q (w 0xbaa189c18d1132 0x4e40f8827508c6 0x6043c88a2d01c2 0x238c04a834b0b6a) (w 0x25e434d83131186 0x242c469887f05e6 0x244444c825510a2 0xbae1fa818d122e))) (q (q (w 0x23c44bc874710e9 0x4246a943139222 0xfdc47183130697 0xbac1fa84850a46) (w 0x634428890d1132 0x2a441a842eb84aa 0xc4e38e870f0722 0x135c3d78b850985)) (q (w 0x119c4488e510772 0x230a1fac9790eb6 0xc643c88ed506e6 0x23c40848c310e66) (w 0x21fc48b88e307ea 0x3442889111216 0x23f41758255015e 0xc644b243f5831a)))))) (q (q (q (q (q (w 0x2e4c38b81330722 0x46c4618373100a 0x214447e83f51dae 0xbac12a800d031a) (w 0x9566638d128237 0x9bc13882011d31 0xfd601a84d085d7 0xda2231c0090aa1)) (q (w 0x53c62f45518446 0x4246194619801a 0x1b162408a828d67 0x13623c0c4070a35) (w 0x10ac68b44d995ba 0x1ebe0d38c0c8857 0x1f3e1c1862d0989 0x1ea3d7c19d0f5d))) (q (q (w 0x1ee05280ab048e 0x176a3eac0c301b9 0xac268424f849e 0x4f42874875805e) (w 0x384c695488994de 0x3a4493489194de 0x14fa44cca6f1ace 0x2e2a493c3a3074a)) (q (w 0x2c445658791140a 0x704374495d94de 0x109c23e46e994de 0x224223ecb5b0ad6) (w 0x1bf41aa49a5827a 0x222237eca6f0892 0x26724dac13d1396 0xef411c858b0c96)))) (q (q (q (w 0x19ec52e88551616 0x26e454a813f0c6e 0x151c567871f140a 0x2c444bc89d31122) (w 0x2104428884b0cfe 0x26d4423883f106a 0x15941078a6f06e6 0x109c20e85d70bb6)) (q (w 0x117c252853f0816 0x17c4292847d0e82 0x257209fc681124e 0x4fc42288fd06e6) (w 0x268a09fc5250d02 0x210441f883514ba 0x4f44268b7f027a 0x1c7c448867b0cf2))) (q (q (w 0x26e45888a050cfe 0x21561b98a6f12f2 0x2144402876f1431 0x149442a88e3122a) (w 0x6f41804805827e 0xb5c3294855864a 0x7a44d189890cf2 0x219c36785670b1a)) (q (w 0x2c1452e860109ca 0x2a5422184470502 0x28144dc87970f62 0x2c444bc894913a6) (w 0x23cc464860d0a4a 0x23dc2d288d710d2 0x23f409f88f908fa 0x2692140ca6f100a))))) (q (q (q (q (w 0x368a221c84106e6 0xd3c16a883907ba 0x175c2ed8565041e 0xdcc4a685470936) (w 0x20fc1fb83f9084e 0x143429f884b109a 0x149422f84a51112 0x110c3a08a6f0c8e)) (q (w 0x1a745108a95124e 0x11f433f8b1113a6 0xa0409f860d0a4a 0x31c3a2428194de) (w 0x110e19e8cb085ab 0x1af42acc70b0ab1 0x1d165378b268cff 0x23e446b84470a4a))) (q (q (w 0x219209fc13f0502 0x4fe537813f09aa 0xa0646b844711f1 0x9ba402c3c71569) (w 0x27ac0bf4865852e 0x111c426489194de 0xcac346494d9082 0x26760858b729313)) (q (w 0x78e57a82c103c5 0xfd655583f51545 0x268e40783211155 0x2fda4d2c0950dd1) (w 0x50c0cc49b583ba 0x272e6878bb100ce 0x60407880f70281 0x211404a8e7d0b6a)))) (q (q (q (w 0x56c0e089790d36 0x297653788691192 0x2642538c1430339 0x7446f14a918796) (w 0xf2c0ee85a09547 0x29c60a38a70955f 0x2ad60a3814310c5 0x66256ec27f1779)) (q (w 0x7a42c64b098446 0x1b3c3e983950ace 0x104c433872d0c9a 0x11041c084e50f82) (w 0x2be44ae8acb17ca 0x26e438a8a95164e 0x25e44a489d3140a 0x11f445e883d1622))) (q (q (w 0x22cc42d860d0a4a 0x4fc46188b11172 0x2cb2565ca6f0be2 0x22cc56588bf0a4a) (w 0x1fe2565ca6f027e 0xdac64547f9894a 0x284a593c39104e6 0x14fa509c427083a)) (q (w 0x11f45098b2d8ff2 0x290a59ecacb124e 0x165c5e94a438646 0x5ac66983910632) (w 0x4a41b1836b070a 0x120c310850f1566 0x2884292874108be 0x29bc4a487151622))))))))) (q (q (q (q (q (q (q (q (w 0x176c2eb82291692 0x14fc213841d0bd6 0x249c56585410ff2 0x1594373459788fa) (w 0x74c71d8cd28dcf 0x38141fa8aab0a0a 0x17ac2ed822914be 0x14fc0f18427083a)) (q (w 0x78e23e89270ff2 0xfd625284af1ae1 0x2b2c59e81e30b2d 0x1a0450c88be894b) (w 0x149445989490eda 0x141653784a5027e 0x237c6a1827f1899 0x2694426459794de))) (q (q (w 0x1d124a4c90f1156 0x165c4a489a5888e 0x1494537820f01ea 0x141450986810bb6) (w 0x14fc20e8427094a 0x3d6493847d0ff2 0x34dc6898e971d11 0x175c2ed85050bd6)) (q (w 0x1fe429f8427083a 0x3d423e8927094a 0x12961138e0481eb 0x2232282c68111f1) (w 0x2cb445b8a1314ba 0x1504493847d11ee 0x3d4451813f11ae 0x6e436f8ae688fb)))) (q (q (q (w 0x178c5c786c90dda 0xc6419683290ef2 0x9fc7058a190a86 0x78c22188070a0a) (w 0xb0443488f30a4a 0x14fc509888d11ae 0x4fc45b847d07ea 0x27ac6f940f581ea)) (q (w 0xa2c518413f94de 0xe520f1ca6f010a 0x29bc38843f5964e 0x29bc51888408887) (w 0x2ec40338d0e88fb 0x14fe65b88e28a0b 0x295a2a0ca6f1109 0x30fc18b8319053e))) (q (q (w 0x29bc0bf459783b6 0x60e537818282ff 0x158a25eca6f0979 0x29bc2af456394de) (w 0x60653781808abf 0x14420c2ca6f0309 0x29bc287451194de 0x1436537850c8a1f)) (q (w 0x15722b0ca6f0ac1 0x29bc260455d94de 0x130e53784c28983 0x144a25fca6f097d) (w 0x29bc21c451394de 0x10ee537843a8873 0x26c221eca6f0879 0x29bc37246c994de))))) (q (q (q (q (w 0x1c465378a3c8dcb 0x275a442ca6f1461 0x29bc563488d94de 0x26c65378ac8924f) (w 0x2d124ebca6f15d1 0x29bc4ab49eb94de 0x274e53789d292af 0x25e2509ca6f1621)) (q (w 0x29bc583497994de 0x28f65378b689463 0x2d0a52bca6f16a9 0x29bc0f64a5d94de) (w 0x297e5378ab683db 0x26ca36bca6f0dad 0x29bc5cc49b394de 0x2b1e5378b6c956f))) (q (q (w 0x31f21e0ca6f0781 0x29bc4a94ac994de 0x2a265378a8892a7 0x2d72565ca6f1629) (w 0x29bc4a04ae994de 0x21e53780869283 0x2cc24acca6f12b1 0x29bc5914b0794de)) (q (w 0x2c565378d489623 0x35ba3e5ca6f0f95 0x29bc2504b2394de 0x28b65378a2c8943) (w 0x31324b1ca6f12c5 0x29bc7074b2794de 0x27ee53789fa965b 0x1272598ca6f19e1)))) (q (q (q (w 0x29bc6e2449d94de 0x2c6e5378b1a967b 0x3732327ca6f0c9d 0x29bc70b4b4394de) (w 0x14265378508968b 0x37e25aaca6f1841 0x29bc71f4b5b94de 0x269e53789a696bb)) (q (w 0x31da2a5ca6f0a95 0x29bc3d04b6994de 0x2db65378e828f43 0x2e9258cca6f1631) (w 0x29bc5894b7394de 0x636537818c9627 0x2daa5b1ca6f16c5 0x29bc73c4b6b94de))) (q (q (w 0x17e653785f896ff 0x37ca58bca6f162d 0x29bc3914b8194de 0x272653789c88e47) (w 0x9c208dca6f0235 0xafc185819b0056 0x2e161368a2694df 0x20ea5c4c75b0981)) (q (w 0x26f2215cd4b0856 0x18fc72d49bd812a 0x9bc513435986b2 0x2d860808b609717) (w 0x143a5c9c02d03c9 0x60a5ccc6bd1442 0x33e42ee4b9b810a 0xac2314ba5844a)))))) (q (q (q (q (q (w 0x2bc6578843a88c7 0x5ca5dec9470ac1 0xa2c3644bc780e2 0x13ac3964bcf810a) (w 0xec421d4bd189ce 0x2fde4dd856297c3 0x9cc606cd99144d 0xe4c6b183910632)) (q (w 0x30ce1478bc09843 0x2382626cdbb0875 0xad46924c51812a 0x158420b85fe98bf) (w 0x31ce226876d0f2e 0x10ea63bc44711c1 0x17b40394c7d812a 0x1104294856080e7))) (q (q (w 0x133c17384a69917 0x31dc48942e78622 0x106e20d845c996f 0x60265cca2513e1) (w 0x38c3494cf1825e 0x345e0a58d0a99f3 0x158a68ccd650305 0x111c695c9230eda)) (q (w 0x2f452c4d379702 0x7ac61c4a598926 0x97c05a8055003e 0x1bb40c1818104c2) (w 0x1a4a61cc2d712ce 0x97c05a801f00aa 0x24f45c0818104c2 0x29da6a4c0951246)))) (q (q (q (w 0x29de0ea85bd0672 0x30c26b2ca1d0ac1 0x27723e1c0090f86 0x30e41c949dd83ee) (w 0x5fa61cc71f072a 0x2ce07181130166 0x359e38f86ed1c31 0xc52173c2e70cd5)) (q (w 0x134417383e50cc2 0x15721f2c4f9067a 0x198626e89791372 0x284a6b7c69b12f1) (w 0x345dd4d85940a 0x5cc08c80ac9777 0x158a6cdc0771b1f 0x111c5fb4da398ee))) (q (q (w 0x1c744dc8da297ef 0x6b42e64da392ee 0x37061f880469b77 0x111c2b18a1d0875) (w 0x37161c18d62943b 0x1f4a446c27f1119 0x37361ca839103d2 0x9c2688c2bf1a21)) (q (w 0xc2c671826b1b4e 0x15b46054da78446 0x378e015896a9bc3 0xc440ec82bf032d) (w 0xcec1884df3862a 0x16860ed85a09bf3 0x6026fdc4670885 0x303a706c74912ce))))) (q (q (q (q (w 0x2ffa607c00f0016 0x12fa707cc0f0436 0xaa41814e1393de 0x385e4b58a269c2b) (w 0x2dea706ce0d0871 0x20c0c04b7b896a 0x38f6233850e9c33 0x158271fc4670985)) (q (w 0xf842cd4e418a4a 0x290451843e1965e 0x2dec520898e965f 0x1814109498f9462) (w 0x8c402c840f07fa 0xd5c1a888890a26 0x1ea43d3869d0eaa 0x258a02cc13d0c36))) (q (q (w 0x86c6f543578a5e 0x18163ad84c28a5f 0x130a3d3cc4b1425 0x10d62898185086a) (w 0x26da568cad11af5 0x157a01fc03f0206 0x24940bf49b78a56 0x37ae61c8d7a9897)) (q (w 0x2b2498c9310301 0x5ca22cc07708b2 0x2540c04e5181ae 0x39661268a169cab) (w 0x2e4e1368b9304d5 0xb2a72dc52b1431 0x2dc3474e65819e 0xb4e169868e9cdf)))) (q (q (q (w 0x158a347c22507e9 0x7d458e4e79888e 0x39ee3a38978963b 0x50273ec32315a1) (w 0xe14642404d809a 0x361433d4c85870e 0x135c26d872c9cff 0x3a2629c87449d07)) (q (w 0xee45c4cb8912f1 0x8d416e8a5a9d33 0x2cc08981f3002e 0x5e0c18115072a) (w 0x2c4208ac3731cfd 0xa1c4c441f38c5a 0xb761c983910506 0x296e227845310cd))) (q (q (w 0x2c4628d8cd50a39 0x338c72982e90621 0x2a1266ac1cd120a 0x1c54491818100fa) (w 0x2134188831915ae 0xe1c417812906b6 0x2ab46ce4a8599aa 0x3354126823f150a)) (q (w 0x7644d04a8583b6 0x51c5d24cd5950a 0x3354065876b029e 0x343c0ed856d03b2) (w 0x85c1b08217150a 0x8946904ba5950a 0x2e946718a090ed6 0x335454281cd120a))))))) (q (q (q (q (q (q (w 0x15b46914a0983b2 0x28245558c3f150b 0x328c1228e52974b 0x282466ac2e904d6) (w 0x26825d2cba50446 0x2e94003827100c2 0x37cc5d2ca090446 0x248c4ba83549a43)) (q (w 0x335413983950e2a 0x213446f831904d6 0x2824175809b0fda 0x1dac4828d210566) (w 0xc5c1128ba5057e 0xce472949759412 0x5c1c84a09866a 0x9c404c829c802f))) (q (q (w 0x33561118ba5864e 0x2c041398c4b0725 0xda4094884d06d6 0x312e4ba8d1101c2) (w 0x1f413986c91099 0x312c185827104d6 0x312e4ba80e106d6 0xc2c138806114dd)) (q (w 0x25d4625836106ca 0x42c3b54975844a 0xc8c4614a6f8212 0x26064c088b69897) (w 0x348645687b5109d 0x348e47c813d117d 0x185a20bc4170c29 0xaa452e4d9d8c5a)))) (q (q (q (w 0x27364e68df494bb 0x247273fc2951829 0x11ca4f1cd3313c6 0x34ce26084c30922) (w 0x18ea74dc4010d8d 0xdcc08a8677093e 0x2bfa750c4b50f7a 0x25ec0c046998d32)) (q (w 0x3dc18d831f06de 0x1c445bd8a2d12ce 0xdb43464ea39af6 0x3a960be89f506a2) (w 0x297c4f581bb1ba9 0x35ec34e82a11d4a 0xc7c04580911bab 0xe4c1ca8ea306de))) (q (q (w 0x1342751c4b50e2a 0x1a646b14be197c2 0x3a9628c8b468d33 0x201208fc187023d) (w 0x138c49b48058746 0x9b40fc896a926f 0x30546f04ea7844a 0x3a9c11282930132)) (q (w 0x4841f88a989bc3 0x251c0bf4a99823a 0x3aa604a843c928f 0xc4259dc3f71675) (w 0x2e2a755c3350566 0x148a5c5c27304fe 0x2a12532c51f14ca 0x17ba542c30b0582))))) (q (q (q (q (w 0x19ac2ed8d1d0752 0x2a1455185c10992 0x88c18381ab163e 0x91466a4a8580ca) (w 0x1a0418589a1064e 0xae030802b150a 0x9ac542c2910dd5 0x26f266ac2b3163e)) (q (w 0x3a1425f49bd8772 0x1c4452f89ed0112 0x239426f8b1913a6 0x372a472c807108a) (w 0x21024e0c3931382 0x1fd442684df16fe 0x335c54584be9a3b 0x55c742c9d313da))) (q (q (w 0x347452f85b50252 0x40c0708681017e 0x385a757cc290216 0x30a41838b830616) (w 0x1a4c7414eaf9d5e 0x4dc4db88090fee 0x21a447247f78a12 0x11343fb480991f6)) (q (w 0x20240e289b71d1a 0x2244bc89b914be 0x274c4f68b730e22 0x2fc4b58a271a3a) (w 0xc2c07083470d02 0x40c1838b83002a 0x30a41608eaf0216 0x20261dc8e3e8fef)))) (q (q (q (w 0x43a472c22319a9 0x1b22087cba70ff6 0xe4a5b9c8411b9e 0x9fc46f4d1d9c0e) (w 0x3abe20285da9c7f 0x337c4268add1081 0x3ace2da88de95bb 0x3aa275bcadd16b6)) (q (w 0x2702512cb81144a 0x21344228ebd84fe 0x237c75e88d69d8f 0xdac76385b51d7b) (w 0x129c3c0862b01c2 0xb046f387f70566 0x38452f4ecb8d02 0x20541c18ec69d9f))) (q (q (w 0x3b1e09481471d9e 0x1e047638ecb06c9 0x18ac15984a71bce 0x8a416087f70d02) (w 0xac13844a78fee 0xae3fb830b0446 0xd941b585a31d6d 0x13242cf8d088f03)) (q (w 0x38428f87810cd6 0x22344264d09944e 0x1e0433584d50e22 0x22361b2836b01c2) (w 0x19ac2bd85c71a15 0x17cc30c853b098e 0x3424292888d0a7a 0x184032807d144e)))))) (q (q (q (q (q (w 0x171c5248c248b8f 0xc2c18382c1094e 0xac0328a270d02 0x171e3fb806106ca) (w 0x315230cc0951095 0x13242cf856d14f2 0xac2538a268993 0x1e042e08d74894f)) (q (w 0x1e062bd8a271a16 0x2e443a48ca90871 0x22365478c6b16e6 0x6221f5c3eb0835) (w 0xfac05480a7022e 0x92c03683f7111a 0xdac3c08c27184a 0x289c34080e106ca))) (q (q (w 0x45e3fb85c70056 0x4a40a78a5f15b9 0x1fdc07085a3022e 0xae340802b144e) (w 0xb0401584c90cd5 0x1a043fb830b060e 0xae3fb8229094e 0x45e0a781471969)) (q (w 0x92e4258b430fd5 0xc1e1148a7b18a9 0x17621f5c27f16f5 0x35bc3e3441b844a) (w 0x13262b585aa894f 0x27722e3c52b1659 0x37e41ac478187b6 0x15fc06487330e7e)))) (q (q (q (w 0x2bd4560848710de 0x1a0441943598582 0x34fc13f8385105e 0xdac0dc81d512b6) (w 0x295469f47eb841e 0x315c65247f783f6 0x297a446c1db187a 0x6624fec71113fa)) (q (w 0x27344eb4a798196 0x22243088dca939b 0x288450283510c23 0x1f1c09e86bd0e16) (w 0x260c3e548898a56 0xac18a498394be 0x954713861c9583 0x63230ec2c11496))) (q (q (w 0x1a0430e88e30ad6 0x208c1c38a5095bb 0xcd424e8cd31687 0x1e0c6898b738632) (w 0x235426e861d15ba 0x95230ec68111c6 0x2b763c18d1316e6 0x334c41183871395)) (q (w 0x2dce18c8339093a 0xd62612c2c11b69 0x63461281b10ad6 0x235426e861d15ba) (w 0x12f21acc68111c6 0x27cc6b883b108be 0x350438a862b131a 0xe1c1c28d8b15b2))))) (q (q (q (q (w 0xb040c689cb06d6 0x200c198849d1046 0x238c46a84dd06b2 0x1754391461d8d02) (w 0x142446b814b155a 0x74c55580e11082 0x117c65988d68e47 0x29546b881290296)) (q (w 0x954391834505da 0x1274411861d1a26 0x13741ac88030662 0xd6634088e311aa) (w 0x11fc26a89f911ad 0xc5c01a8a97183e 0xd6416080070216 0x235c23f8cdc8c3b))) (q (q (w 0xdac56385250a56 0xcc424e88231396 0x166462d472389da 0x41c525831716e6) (w 0x1c8c4018e3b1962 0x238c1ac861d031a 0xc5a1acc6810582 0xb046328d6d0fee)) (q (w 0x3345d88aad047e 0xcc555461d9ae2 0xb47394723806a 0x237449b88e29397) (w 0x8fc6a0898d0676 0x4a45568bb114aa 0x25dc38a8923157e 0x2354420896b144e)))) (q (q (q (w 0x2aac081810b1006 0x344c18c87230582 0x97249bc8df1396 0xbb41078af50dce) (w 0x159449046e79942 0x35045288d5d06d6 0xc6447185a50dce 0x2d0a373c27f11ba)) (q (w 0x350460f8157093a 0x1b9c19b8667067a 0x344c18c8723000e 0x289c0e981b911be) (w 0xd6449b81df03b2 0x24861ac86828dcf 0x339c68f861d034d 0x2a8449083370cba))) (q (q (w 0x7ec46d86e70582 0x24862b58af48cbb 0x339c10f8e5914a1 0x7ec32e892105da) (w 0x289a32ec8db0dce 0x1c546b18393034a 0x4a4420817f1246 0x3841608d1106d2)) (q (w 0x289c13f895a834b 0xdac0d2820f044a 0x197418881b911be 0x218a490c3590582) (w 0x248449bca0b1932 0x1b9c160865d0622 0x23542718ad88cbb 0x218c30e81090c56)))))))) (q (q (q (q (q (q (q (w 0xb0449b836b11b6 0xcec401822911c6 0x69411f8d410672 0xc6449b836b05d2) (w 0x237c32e8aab171e 0x69637383590582 0x8fc3fb8cd311d1 0xba40fd82c1155a)) (q (w 0x343c64c8198847f 0xc5c11f8bb086b3 0x34c211fc2c10622 0x53c3a8435d86ba) (w 0x197626e89448c3b 0x157a30ec14d0c39 0x13742b146e789ba 0x23a604a8c388fef))) (q (q (w 0x2d407c815d0099 0xd540428b9b0142 0x286560830e809b 0x5761d78ba71339) (w 0x24860e9833b0141 0x98a121c57d0485 0x3192372c0950dca 0x243594937801a)) (q (w 0xa6e14d8a768d67 0x1fe21acc50506b1 0x6445cb47f9874a 0x26362b98b1c928b) (w 0x2962022c3a50089 0x61c6cd4a598736 0x11ae1cd846a94ef 0x9b2550c18f1b99)))) (q (q (q (w 0x191c0c64ac1844a 0x20161d38804831b 0x1f0a022c45b0089 0x41c1f2445b8212) (w 0x1f0e27c8cfe87cb 0x150256ec095144d 0x53c2a84b1d89ba 0x2d0e65c81828aa3)) (q (w 0x26325b9c3231075 0x26ec3734b9784ea 0x266a5d8c3911377 0x9cc4b84b3d967a) (w 0x30960e68a2692e3 0x14e428f89cf103d 0x335a4e7c5070a4a 0x3a9a61ec9531d16))) (q (q (w 0x60262dcc0b14fe 0x143a562c50f158a 0x19fc3e34c6588be 0x17bc3c2467f86e6) (w 0x1fd45eb88448f0b 0x201c07488a297af 0x55402d817a9933 0x395c0ba405b82b2)) (q (w 0x5666f68a2682ab 0x210446b813d1165 0x351c56a8b1482f7 0x2c543368180994b) (w 0x120c1628628962b 0x1be60fc86f89963 0x32ce004800d0139 0x31ac513821704e1))))) (q (q (q (q (w 0x337c3a24cb980fa 0x56604a815899cf 0x1d1265cc07d1972 0xb441584d098892) (w 0x35b6145898e9a23 0x226a6cdcb7310a1 0xc8c48a4c4b9896 0x2dfc48a4db59156)) (q (w 0x31ac54789a69b97 0x373618d888e934f 0xf3a6f3c3231239 0x34ac0c04a8d951a) (w 0x395e22388229a57 0xd8272cc28b1459 0x2132533c71514ce 0x4040684e739d8a))) (q (q (w 0xdcc1c1881e81a3 0x16e02d81749d17 0x263275bc52b11ad 0xa545424ec58f82) (w 0x2a161dc84bc852b 0x318628f8c610a45 0x90e2eb82430bb9 0x2a4053818715b5)) (q (w 0x3b1e14f89fe95b7 0x133a730ce6111bd 0x2440c14ecb89f2 0x3b4e22388be9d9f) (w 0x30ac062819d0c51 0x2d1c20384cf0a3a 0x2ada76bcdef08fe 0x3b6648c840f0732)))) (q (q (q (w 0x280e73c8a031509 0xe3a5d2c2271749 0x3b6e2af8563088a 0x19ec5f382390d19) (w 0x3b761c9839103e2 0x39e444083dd071d 0x9fc2238d491432 0x358c38e89b90e2a)) (q (w 0x8bc4a24d4986e6 0xd441a78055128b 0x1fd419888509dbf 0xb661ec82d89dc3) (w 0x1a5406a823702c9 0x3561d0872d0d52 0x9d4108836f1789 0x8463818d7a82cb))) (q (q (w 0x8de51889bf0879 0x28b4353869b0099 0x19b2026ca3112f2 0x2e640bf466d9a8e) (w 0x56603e81588d4f 0x30e2354ce2d1145 0x21dc48188cf151e 0x20cc4ac882c9733)) (q (w 0x3a9c5134959905e 0x351e13f85fe978b 0x138e42884e30fe9 0x238a716c33d1b05) (w 0xb642af4dcb9b96 0x1db41c983910ac2 0x1af449186b50e2a 0x136c2994ee386e2)))))) (q (q (q (q (q (w 0x3d2772c5611286 0x246574ee79526 0x3ba619887f2995f 0xc7c5f48cd90d19) (w 0x13cc2674cd98636 0x307c59944f388ee 0x307e2b583c519c2 0x11dc4378bf51ab1)) (q (w 0x3bae26e89529ab3 0x602776c47f1499 0x1d6c4bc4eef9ade 0x3bce4c98bd49de3) (w 0x177277ac4450e89 0xeba4b9c5d712e6 0x1d125fdcbfb19c2 0x4f42894ce18a56))) (q (q (w 0x2cbc3004ef788ce 0x9f40418c389df3 0x3bee33280a08107 0x23cc4838ccf11cd) (w 0x12f2473c5770ae2 0x8246714ccf89ba 0x8262bd8315062e 0x83c77ec273164d)) (q (w 0x20e0418d7a9dff 0x3c0648e89250aa5 0x38ca536c00914d9 0x109c0bb4e33866a) (w 0x2d3203cc07904a2 0x3232128ce9d0cce 0xdac7458a2704e6 0x32361c88e25072a)))) (q (q (q (w 0x289c04a827f1bd5 0x208440b882903b2 0x30fc56e81809bd7 0x2fc3bc8b4112ce) (w 0x45c4138dfb1432 0x208c6f58777029e 0xac0508681105e 0x4a41608831102a)) (q (w 0x2d6c4b78b269683 0x39643eb496f84fe 0x2684671836b0432 0x289c0ec81cd1be6) (w 0xac15f8b4112de 0x20bc05081b91056 0x1fac594402b8d02 0x6b40d88223144e))) (q (q (w 0x191c4158dbd06d2 0x1fae0158a0b0142 0x3aec08b8e570a99 0x1a0441787eb0252) (w 0x1fae015831101c2 0x3143018e9119ad 0x1ddc5e58a3f1d2e 0xac18880310fd6)) (q (w 0x17dc08a402b8142 0x20bc08acd770e8a 0xac2fbc81f0d02 0x1fae5be87330c06) (w 0x289c0ec8bbb1c01 0x1c541c98d6304e6 0xc5414f83510e12 0x3a2c340882f0622))))) (q (q (q (q (w 0x4a43f5802b103e 0x9cc5dd8a2692df 0x20524d0c3931ac6 0x268438a892302fe) (w 0x3a2c340882f0eee 0x38409487eb0056 0x25be0158a7512de 0xa2c4c58c63104d)) (q (w 0x1a0441787d708aa 0x208c6a48a269317 0x18c4c580991683 0x208440b882900ca) (w 0x1b24c5c681105e 0x20544c58681049e 0x1b6015881f12de 0x2d02127cd491045))) (q (q (w 0x205c414806d044e 0x2054340882f1042 0x93a036c02b103e 0x20bc41088171052) (w 0x2054015881f0d02 0x2d061398d76849f 0x1ac1278a2704da 0x25bc40a898b00da)) (q (w 0x16ba036c02b103e 0x208c6a48a271682 0x1fac40a806d0eee 0x205c414802b103e) (w 0xae340882f1042 0x39e404583d517b9 0x208c4f8891b0122 0x20a42928c0707ee)))) (q (q (q (w 0x1a044178821102e 0x2864411406d815e 0x20c42ac8a12849f 0x2074413866d16ba) (w 0x1fae1b983470056 0x25be08084f90f39 0x4544df876d00d9 0x20943b186c11246)) (q (w 0x20bc44c87f312de 0xdcc015881d0d02 0x180c08a406d8fd6 0x20bc242806d0252) (w 0x208a036c7eb0d02 0x278c18d868d13fa 0x20c441088171052 0x28324b7c02b103a))) (q (q (w 0x3ec3f980bf09f2 0x1b44b780e101d2 0xa14144802b103a 0x1b63f58681105e) (w 0x193c54481390541 0x5404d826d041e 0x289c3eb806d0eee 0x9fc1458289050a)) (q (w 0x20844148d7704e6 0xac40e8681105e 0x289a036c81506e6 0xdac5ad87eb97aa) (w 0x20bc30180cf06c6 0x1b440f87450d02 0x262e72b882e92df 0x25be4b789fd8d02))))))) (q (q (q (q (q (w 0x53441389fd0389 0x1b440f881512de 0x11441bf816092df 0x254c0438ad10a62) (w 0x13e43f9832119ae 0x208440b882909aa 0xac40e8681105e 0x9fc6628a2682c3)) (q (w 0x1fcc1908b7b04e6 0x207441784d1020a 0x1a044b787770056 0x6b417885c8941b) (w 0x1fca06fc4a901be 0x2e2c06f8123010e 0xd401983c70052 0xac40e882f141a))) (q (q (w 0x25bc3bb816110ea 0xf2c50640878d02 0x25bc3bb8161010e 0x208c145804c810f) (w 0x1f5c22a8507102a 0x205c64e8d0d091a 0x209440f882f1042 0x3ec388404d83ba)) (q (w 0x207440a809501bf 0x13451341238056 0x1ddc34088230246 0x21c412806d12de) (w 0x15842078ab6809b 0x27cc4df876d1232 0x71407d84c30eb2 0x280c40a84db09ae)))) (q (q (q (w 0xee422f88211052 0x2074340882f088e 0x208c04388250056 0x208a026c04d105a) (w 0x207c6868a270246 0xd4043882500da 0x1b64b78777009a 0x1f443f9818b0249)) (q (w 0xcc014806d08aa 0x2074340804d0762 0x20944b787770056 0x1d9440a404d810e) (w 0x27f42b1876d13e6 0x21c412804d09aa 0x136015881d08be 0x20bc26a8b7f1045))) (q (q (w 0x1d8c40a406d8d02 0x1a6c30180878252 0xac40e89790e8a 0x1b45a38825009a) (w 0x395c026896f0eee 0x32d2015c681105e 0x180a026c5250a3e 0x208a036ccb508fe)) (q (w 0x48e340882f134a 0x586139827f1709 0x48c0c5c4071969 0x3a2c4d041238056) (w 0x149465a851f029e 0xac0918d7b0e3e 0x111c3a28681105e 0xae340882f1046))))) (q (q (q (q (w 0x289c40f8a370fad 0x389448e82730516 0xc64340882f072a 0x26e412741238056) (w 0x1a0441781230e3a 0x123665d802a849f 0x330c41181e30fad 0x20741a180e90402)) (q (w 0xac18c8681105e 0x392c64641e38fe6 0xcec1a1ce4f1046 0xac18c8681105e) (w 0x78c1a083428b93 0xc64340882f0b92 0x78e40a848d0056 0x78c3bb8a491a79))) (q (q (w 0xe2c65f4343849e 0x12340f187770686 0x382c41141e3849e 0x78c513802b0632) (w 0x78e2fb8681105e 0x1c5449181590301 0xcec0058823191a 0xc64340882b066e)) (q (w 0x20543bb81290056 0x32d428f8c0702a2 0x393a0acc1e30a4a 0x1fcc646833f0682) (w 0x297c25a80e90e2a 0x4a401583190d02 0x78c2928cb50a3e 0x56640a8159103a)))) (q (q (w 0x2fc5438def1061 0x1ab45e88e8301fa 0x6405b80050d26 0x6040bf83511286) (w 0x1c7449187091372 0x3a2c40f81230e2a 0x1240a789fd102a 0x14d441088171052)) (q (w 0x149465a851f0252 0xd5441140fd83c6 0xe5438a8923102a 0x3f40ac87d70516) (w 0x149465a851f0252 0xc64340882f03c6 0xfd8056 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(11,3568508561317665567577733999289327069268459530),(21,136901546967068),(31,6752269527285920596103),(34,72845750544066088493457553),(37,30225580726323327115976733),(38,111061144649821),(44,2332719768173730046861926101008415),(45,544759510679549847462585991314),(47,15503081502),(54,1094492917421260893),(55,47193029763942231168648880212066566154),(57,72845898136035275971076235),(60,507612242114560930430376452250),(61,515044717463179285298995609736),(65,3689646078158121984017),(67,10552240256921723396124),(75,1582191371073917348503010435743750),(80,1121499123901980838),(88,409871550515503126),(89,86448526675474818955157523),(95,1753174),(104,64987511238522682488291475),(106,1740989771712052234733328252064278093857697229139720994834),(111,47832447049742),(122,133605495619799),(126,136902754926620),(135,75264044963701557141061766),(138,7584055355),(139,102814740209757),(141,9150621008333282427014),(143,65289410557456870878118033),(149,123615100178952994481725446),(153,136353804386393),(159,23878351220449002249248790),(160,1825580289944514897476308764278790),(170,66497783078335928956305556),(171,117657945448526),(174,75264044954698759489904775),(176,93468018745393),(178,15975709130773181620269),(184,539805937133561809179447034001),(188,66497856869826268782346380),(189,119859250315291),(191,157232243359766),(192,157232243359758),(193,157232243326990),(194,1288046537603203086),(197,111610900340829),(198,126456119214201),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,111234457600773039487164461),(209,14905419600110310195234),(210,133603213631566),(211,95117554827398),(212,99515601338502),(219,23757373539),(221,117570471193471488694116358),(225,2089335797133173826439968242941962),(226,6107562015),(227,1121523315976298665),(228,10847144907794660253702),(229,10847144912192706764806),(235,1040455772226789511),(240,614090803558139169737283010694),(242,1035927981128999046),(246,846853145309220565352855535686),(247,100065222467638),(249,66528171884636),(260,8597025012095827361942),(264,311),(265,1342097980676988938),(266,1342104577746755594),(268,96218878451851),(277,1062973769357050028),(283,43435675926542),(286,1026919682966642856),(287,1094477526070411414),(288,83571004612638),(289,124258371403944),(292,13557440685),(293,8486150848331855028246),(296,1121529912307933331),(298,9150679559526753427591),(302,1360149213027319846),(308,767576023550124882096065527823),(320,131956025802833),(326,2271877479334687806636249575604240),(330,8892357563211104788655),(333,8892371075658583056529),(336,2028404386284037923462673126735878),(342,11289668611578937106450),(343,11289920813158069854226),(344,282270278373146871828672757766),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(358,1089973376486105234),(361,2312442301262406305528384630046738),(362,102266997989527),(364,3166841946426044148030950735741819418986127386),(366,117277610963816738579562513),(371,616567288136468207895427080342),(373,68915671633582329186009230),(387,131956563468427),(393,15791237168294584082458),(398,1094502817254269082),(403,96768768655499),(421,73450656243292862095245459),(425,1414224295265525786),(426,1288072926217846801),(427,126039482614135679782985754),(428,8965964399369407094918),(430,8080525187430506422427),(455,1837523629790265410),(464,14794739153262386675778),(473,47834058006550),(477,16617114724944771795730637837180223498),(479,12027664488512367419398),(480,846849518089030855946956030024),(481,2069018727022511956627962493747206),(495,127243279833567804797796360),(496,1044962122311319761),(498,75264561576132710384459929),(499,126457192980614),(500,1094495120404390089),(501,7583760431),(503,2914918868503522131982),(506,1441254696841199672),(510,1486230763086635018),(511,1486237360156401674),(521,7707602885330361681725441530462274),(522,43432789884945),(523,33853944758281041174921250),(525,129757540212911),(533,117659959230487),(535,120960977158283),(538,57496048109911269118111202800784588822),(539,67797402364884203735086739887042871306),(540,1504246261309063182),(541,1504246261309030414),(542,1504245711217672206),(545,50583642456090),(554,1080949682140225564),(556,72845344589573134576918664),(557,1035946124077547667),(560,73450729886136926427529384),(561,1089990971020664967),(562,57491443542417847953778846112267059206),(565,2332724718724998253256490438705158),(567,12470404365078758055954),(568,9150679562278284198098),(569,12470512453668838203410),(572,118211795427475),(574,351311560481882126),(579,8966135553199758000274),(582,9187320821355222630428),(587,7933045790085596438542),(590,5906038813),(592,7583785007),(594,8375790184001080483991),(595,50031738740750),(600,9150679559526484951190),(602,413),(605,1017924578943811722),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,63777848918072),(612,133606166192275),(620,8929264587446643253417),(624,1121524412602171542),(625,1116976276444995614),(633,1094492921246458006),(640,136354006220952),(641,9150404814659709632569),(642,1094478076094898315),(644,50033617788953),(646,1558296054712647754),(647,1558296054712647706),(648,1558296054712582170),(649,1558295504352788506),(656,990912328639144075),(663,96218878451854),(665,15052993575241854238749),(667,15089981642829000548386),(671,136355683147854),(672,544999332760977464),(673,508966137695428655),(675,7785373756),(676,1585403418746421335),(677,1504245711217238030),(678,414375148263784470),(679,12618090910408166268998),(680,986391134678147211),(681,1288079525166702614),(682,10551929466763308425241),(683,1012721393541574235948121702410),(684,15385678982215023157279),(686,193520221225040),(687,23623073880),(688,23623073872),(689,23623041104),(691,23757471843),(692,120410617757789),(694,16242229475),(705,131956563345451),(715,69822218379288214724108314),(720,1040455772025577647),(725,133605830647955),(727,828762948562706567),(728,916177787583101432530488442964),(729,13282160193960348811304),(730,43433863667734),(731,891425031574052344718489354278),(732,129754184671371),(737,1121530463204868153),(738,2312442299146564760276648040136722),(739,50033618018335),(741,1117020816129196200),(742,1117024664621220008),(745,9150666051479267631279),(754,1639371844329504812),(756,1116958681439920150),(757,112713499369645),(759,131957301805228),(761,986403780672577675),(764,66528037503032),(769,115459191160925),(770,1932092074401251350),(776,7708172338654832168940892412338207),(778,33853944681719847509622818),(780,1035883994690215951),(782,8929210522808557289586),(783,100059182391311),(797,13724918087124272185396),(798,131953609809974),(801,134706416484532),(802,136355885252788),(807,32989308600346),(812,75263159357832243644145800),(814,13872496542763753201751),(815,134706416558269),(816,66526628208720),(822,981886983817388059),(830,15168037003),(831,1094424741189771278),(834,14351864145614343323654),(835,1666398390298755122),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,175934411235384),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,3449143),(844,508966136822857775),(845,3514655),(846,3547451),(847,1121523315976626377),(850,837768498281513018),(851,3394610782210705539094),(852,8043618185727237677083),(853,118477903405421912725274630),(855,3449113),(856,3547417),(857,1035948325248360595),(858,3416349),(859,3514653),(860,2842945),(861,3121439),(865,614054529363309102598229131288),(866,990912328974688403),(867,8412701696994047139994),(868,270242368001851406),(869,14499591248083033849922),(870,963869287847886934),(871,3187043),(872,56524108186547236784939142),(873,3186983),(875,1504253408134668358),(877,14942313105852063088706),(878,3186987),(881,3350827),(882,463043374806542864877130924063),(883,193522167414871),(884,463901001343385614),(885,1026919683100868776),(886,3547439),(887,1666395090622799925),(888,3186995),(890,136354072559709),(891,3350835),(892,100617193595030),(894,414374598507970577),(897,3547447),(899,3350841),(900,3383611),(901,3416379),(902,1085497268139065425),(904,2080555022),(905,80273610948675),(911,3547457),(912,3187015),(913,1094484123408851079),(914,3219787),(915,14647165200672710262850),(916,3318091),(917,120960977617101),(918,15052993570294320398402),(919,3318099),(921,116010826260627),(922,3187019),(923,80273610948638),(925,132502896468107),(927,136355885252793),(928,1035946675981140168),(930,753744),(931,3514703),(934,3187027),(936,1089951383434608754),(938,3514715),(939,12322934004626561294410),(941,3514711),(944,11437373169657520209951),(945,1288077325875011610),(946,12617969311018801094687),(947,133606502359242),(949,1080944184179867760),(954,1288059732078305294),(955,702641815480746012),(957,15838961803),(960,297137347494756763937762803746),(961,100616656593031),(962,1080988170014261420),(964,12618090910408166268950),(965,132504708571309),(968,4026990623),(970,968374537145409671),(972,13208337187768711716937),(973,13577330621536019390544),(974,1094495120471548054),(975,12618090908207934595091),(976,66527433523256),(977,3416435),(978,3449203),(979,63779392602162),(983,131951194357894),(985,190221619118106),(986,1288077325875011598),(988,3506207),(989,1117026313418997970),(991,175925820325917),(992,2454431560583041301546289728946210),(993,9187573043827760636039),(995,1288079525166702606),(996,282280554095039643588122443794),(997,32989308665882),(998,23576857725373137717116934),(999,544998783004901405),(1001,1842027227269890082),(1002,954879131560116373),(1005,125359158403281),(1010,132505849667754),(1013,102816283836462),(1019,193522167373904),(1020,126458670014677),(1021,1121521666105114777),(1026,118210990121095),(1028,103367400792108542871592982),(1036,508966136889966640),(1051,282280555275775397087943393298),(1052,297140974714950986839901093940),(1065,1711434386572542012),(1066,11437526317883373985814),(1068,819735405792378934),(1070,837749804301860922),(1071,133605831188693),(1073,80273610948686),(1074,1085463728604979342),(1075,14315123807345938333762),(1077,981864992377716826),(1079,133605831123122),(1080,7822338331537795268742),(1082,118761685377159),(1084,3813882065300684681442640847924237334619635743),(1086,131956563468463),(1088,508963937866702896),(1090,252227969492369422),(1092,4243160997508596097038),(1093,8120918103),(1094,8523413693229625106605),(1095,15089945614031377539106),(1096,2066283055127776673814),(1097,282280554205729115229634494482),(1098,4169319985712931749905),(1100,270246216292581401),(1104,6863017558368784269427),(1114,1117010367815032890),(1138,596756014607177867081553330315),(1139,1666464917665529957),(1140,1072086300081512511404958302239),(1141,8892123343590189932600),(1164,1504246261309063238),(1165,1504264403250921542),(1166,21475319864),(1167,3383655),(1168,1121499123834757255),(1169,3383583),(1170,2629919),(1171,265739867886141454),(1172,25300533304),(1173,1117024659184681049),(1174,396360752975921222),(1175,23689887792),(1176,252227969492402190),(1177,396360199998488593),(1178,3449209),(1179,134156727279763),(1180,133606233923782),(1181,1026940026482163865),(1182,3383599),(1183,3088737),(1184,544999332492476472),(1185,193519952723999),(1186,30225064172451068555624458),(1187,194065882890262),(1188,72544035498868367010684970),(1189,571996609764109550677930729494),(1190,16106790942),(1191,396360749754302486),(1192,414381199403401242),(1193,720976),(1194,3481959),(1195,66528238829624),(1196,74962256289176073404088348),(1197,270242369075757094),(1198,66526627987487),(1199,74962367014717751138255046),(1200,1026940026280878283),(1201,126039482614136231619428378),(1202,1094475876802961555),(1203,3547423),(1204,15839543339),(1205,102816082608270),(1206,11142297321521979711530),(1208,96218407903247),(1209,68311761801783068609339406),(1210,1080966727188471920),(1211,175929444204591),(1212,428),(1213,16616688732437931716369072554770653190),(1214,2482463),(1215,1080949679992578107),(1216,11806898094157930905656),(1217,6789226010846232305690),(1218,108205613165563492789141574),(1219,1040450275608043655),(1220,117270269065076169429549090),(1221,131951864979484),(1222,277330306866150144393750085666),(1223,544997683292143664),(1224,1044962120431952007),(1225,1094477525801844870),(1226,59379802406960),(1227,1396182408629731366),(1228,1094498968695120022),(1229,11437373169657520111647),(1230,972895730502393991),(1231,247616118039010507887974088738),(1233,1080963976328511545),(1235,8855085699568268206106),(1236,12507189738243388162054),(1237,2629947),(1238,32439351525418),(1239,1044962122311065775),(1240,66528171720760),(1241,59378997092381),(1242,1040428282691068039),(1243,23623065688),(1244,3514721),(1245,176479737184343),(1246,31133086873890275574669337),(1247,3481935),(1248,63777781809200),(1249,544998782937727005),(1250,1094502268303753416),(1251,3383643),(1252,414381199403401290),(1253,1094477526070321287),(1254,265739867886166038),(1255,8080583733673087180858),(1256,2028448957264014187371642338213922),(1257,420),(1258,1094495120471548102),(1259,1288061931101593622),(1260,3481903),(1261,270242369075724302),(1262,297137347494716231541116469282),(1263,3383607),(1264,1445722008624758840),(1265,517946396499173398),(1266,247724370334785558),(1267,85222285762590),(1268,1292563332980850710),(1269,30790016974870),(1270,3449175),(1271,2810143),(1272,1504264403250921486),(1273,3383639),(1274,117570471175457090184601610),(1275,3209985700644520189978),(1276,745560),(1277,463901001410535438),(1279,1040432131183337622),(1280,1117010367546597430),(1282,3416445),(1283,16309330098),(1284,8855270421928506237040),(1285,103366643826827),(1287,824241204979908742),(1288,842273747444818089),(1289,416),(1290,109413756493959),(1291,133606502359210),(1292,193521630543951),(1293,3383631),(1294,508955141706661902),(1295,4169360520861243007007),(1296,3416411),(1297,133606166642866),(1298,2914918868504595914774),(1299,1425454),(1300,1044962120432017583),(1301,1040432130981970062),(1302,491568),(1303,1094495670428213395),(1304,424),(1305,21475319856),(1306,15369650290),(1307,842269899086766219),(1308,2914801762269296582678),(1309,8929066404873044705419),(1310,100957481194278136622710854),(1311,842274297670213779),(1312,3481969),(1313,127248408177052279909048358),(1314,120960977428619),(1315,72846304000435343800713352),(1316,13557538989),(1317,1117026313418735794),(1318,118211594018951),(1319,3383667),(1320,1094478076094898349),(1321,3039543),(1322,102816753819802),(1323,8296332496021207130562548075782162),(1324,2028471242300489109506482273075206),(1325,14315123807346273828881),(1326,517946396431958042),(1327,2080587798),(1328,102816283836477),(1329,828762947891413043),(1330,986400482137440410),(1331,1855585862760611896),(1332,136349642858551),(1333,118207567044679),(1334,8929061901823173116039),(1335,8855405529915917942896),(1336,1022419930287661190),(1337,13208332681418425950255),(1338,102265051635847),(1339,4462667441652123926058495919726737),(1340,806238351946498182),(1341,15167873163),(1342,15167996013),(1343,15167774859),(1344,96218408665131),(1345,990912328639144083),(1346,12618036865563303231567),(1347,11585073225236054728730),(1348,3959832618),(1349,120406858768467),(1350,69520577260741613749321862),(1351,131951059410991),(1352,1044962121572802695),(1353,1094495120404332698),(1354,3449191),(1355,118211594215559),(1356,564567458592767445992035500180),(1357,1080963428250878096),(1358,13557383277),(1359,1914056233065988110),(1360,1842148176166322215),(1361,1121523314097250473),(1362,8486326530506415587462),(1363,824250001340702771),(1364,120960976576539),(1365,1094477526070509718),(1366,1094477526070542490),(1367,1040455773166362759),(1368,8929070911221921120426),(1369,1117026308049682566),(1370,842259452384034894),(1371,55497297287835200326191574136708972610),(1372,1094498968963555482),(1373,118211594494102),(1374,120410617782426),(1375,1288077324264357913),(1376,102816149790862),(1377,133056142303399),(1378,3394610782210705539086),(1379,66526627987481),(1380,100954161410866409458188302),(1381,5905973277),(1382,63140763971218915807341201539184787522),(1383,6107578442),(1384,491576),(1385,134156727935186),(1386,1292566082363932698),(1387,21475295261),(1388,544999332492312632),(1389,515043206896254627164032450700),(1390,95662813470735),(1391,126449676247070),(1392,1094498968963309715),(1393,26106183779),(1394,67133518578307852587661242631723483170),(1395,91284893901607603404111910),(1396,63779392733266),(1397,68916704768357243251392650),(1398,131956563747018),(1399,85771571306524),(1400,100953275899579284265820174),(1401,1094495118525128843),(1402,1099011914909311159),(1403,175929712672821),(1404,193522167308361),(1405,1657386792527913033),(1406,1121523315976364201),(1407,1657386792527716399),(1408,792729753094414482),(1409,1040450275608289415),(1410,1657386792527921231),(1411,1288059732078313497),(1412,842269349062525062),(1413,33853944717761840547381292),(1414,1085494518957400233),(1415,1824012830908153922),(1416,8117553796211801292946),(1417,544998783005163580),(1418,10552519497145680912398),(1419,50031738740758),(1420,720925),(1421,6107537434),(1422,544999332760969272),(1423,1085468127255675049),(1424,1121529913046130869),(1425,8120623152),(1426,108202698242195238399959087),(1427,26391433527334),(1428,8486331036855090659496),(1429,119861063278730),(1430,414381199336103967),(1431,369),(1432,255041945181199821217651351566),(1433,127008761258150),(1434,103916131229846),(1435,1876186),(1436,2068998919981883390543564107759622),(1437,120402764980251),(1438,93694961005834405492809743),(1439,508963937866678320),(1441,4169319985712931717134),(1442,50031738871839),(1443,118761685926023),(1444,1777755),(1445,931039717331005828323848421448),(1446,1094493471136735379),(1447,1094495119531794579),(1448,1094498968963342483),(1449,1094507216106086601),(1450,66528037232687),(1451,136355885252797),(1452,8929264583050610270409),(1453,7583793199),(1454,517946946456313882),(1455,1040450275608019079),(1456,1094493471136489619),(1457,63777782038588),(1458,132506319544525),(1459,842273746773524627),(1460,23623041053),(1461,63777849147452),(1462,10552519497138366046230),(1463,1089975025887764626),(1464,8929066404872709161106),(1465,100063678767134),(1466,1085470326144606353),(1467,1094495120403964043),(1468,103366643654795),(1469,458800),(1471,7584022607),(1472,1288072927291629590),(1473,101167351849095),(1474,96768432914478),(1475,136354006221005),(1476,48384350666774),(1477,91268995489841),(1478,118761684885527),(1479,1094477526137757862),(1480,29058629680),(1481,8486322025807343861928),(1482,1026942225773822109),(1483,277330306866150144393750110242),(1484,130875075059018910893596686),(1485,1288072926217814033),(1486,8560329705972183711912),(1487,8929061901822569136274),(1488,1121523315238314134),(1489,1026941125792456904),(1490,8855225379884650250379),(1491,1121521666105204940),(1492,1117020815256895700),(1493,1094475325906272403),(1494,15839084643),(1495,130306826453197),(1496,544986138285670456),(1497,851282596369686674),(1498,1338782651207984607975840436797446),(1499,1080994217864962218),(1500,1089990971155439762),(1502,19260997712),(1503,9150666051479267508390),(1504,96768768712870),(1505,544998782736498744),(1506,102815679758382),(1507,66496823744058005491163275),(1508,122406174417886809864421391),(1510,247605539200120032794440384522),(1511,4169319978016350322705),(1512,15052993573043099418649),(1513,136351656902713),(1514,102816284008602),(1515,136354072821790),(1516,133606166577322),(1517,1711427238203187229),(1518,247616118039010497990624362502),(1519,96768768483467),(1520,100953275899617767240359950),(1521,123615100291544634567647238),(1522,21475827765),(1523,208928684867637),(1524,14315123789751940145186),(1525,122407096840658888262115334),(1526,175925820301337),(1527,14905419600110645796898),(1528,102816485294234),(1529,1094478076094660755),(1530,133605831155925),(1531,176479200280655),(1532,103366643802266),(1533,1094501718346637516),(1534,1693419988063158360),(1535,1085463729074946190),(1536,188572150399007),(1537,23576857725373137717157894),(1538,124807925784691),(1539,120960977551507),(1540,1017933376177651850),(1541,1017933375103950986),(1542,1040432681274703918),(1543,8412526041763293757582),(1544,601707171482019217629267410998),(1545,1121529913046163637),(1546,1040428282691272873),(1547,103366643761299),(1548,9187446931491174793366),(1549,1116991675178483832),(1550,1121523865061097589),(1551,1094501717474091146),(1552,1441278886633414716),(1553,69823878784448976383066262),(1554,100616656707630),(1555,103915862761628),(1556,842273747645841542),(1557,98416425255046),(1558,8966135548799832473746),(1559,1035946125889290383),(1560,1035946125889290374),(1561,96218878623889),(1562,1094498968963571890),(1563,1094498968963571893),(1564,1072086299601816100144589037582),(1565,73450582456316567458594962),(1566,10470162520),(1567,1040432681274695830),(1568,788210208669253766),(1569,8523413684433464967302),(1570,1040455773166289031),(1571,131957301944492),(1572,11031603344631304355874),(1573,1116994974383554617),(1574,100953866267494516076961806),(1575,11437499272096421175334),(1576,1089933785140813839),(1577,1445686270402904102),(1578,1080988167933608090),(1579,127008760782983),(1580,1040450275608436886),(1581,1017933375103951017),(1582,1878064273109434418),(1583,968375087236817043),(1584,8929210537655118545042),(1586,1558361475721682970),(1587,1121528813870399654),(1588,15168282794),(1589,9664061455),(1590,12322888959833724805134),(1591,13577312602188029493265),(1592,74962256293718160435437736),(1593,226506979254320),(1594,1080966175620202523),(1595,133048558297169),(1596,132506319167658),(1597,103366643810479),(1598,12322785372643577421855),(1599,175932329885726),(1600,1089970077414260850),(1601,981870491076845706),(1602,68915745429563624255717533),(1603,98967590600734),(1604,85221816000646),(1605,193520154042445),(1606,1441283833765003320),(1607,792729752825946256),(1608,15168053418),(1609,824256600088977543),(1610,1117026313418776754),(1611,102816283992218),(1612,8043600154838469697559),(1613,127007083249801),(1614,133606166544550),(1615,133606233923750),(1616,102816753819818),(1617,101716571013289),(1618,65892212823396703455666190),(1619,842269349196808334),(1620,16107307089),(1621,1116978479696125980),(1622,1117012564556595289),(1623,1094501167717859475),(1624,1094498968694907027),(1625,9866182799),(1626,14631010397),(1627,133057014022225),(1628,6899861497567674359823),(1630,124258371461295),(1632,7969961829223346929810),(1634,96768768532615),(1635,9150679559526753444023),(1636,132504708554922),(1637,132506319184045),(1638,120960977182859),(1639,1540297598853333062),(1640,9150675030637351862389),(1641,124806650757288),(1642,596756014607177867081553363110),(1643,753752),(1644,7870322672225898957079418149060642),(1645,1085492868750647441),(1646,990912328639144093),(1647,14630494238),(1648,745552),(1649,8412557571359201657000),(1650,1026919682631073959),(1651,14630387742),(1652,950361788171845811),(1653,1090003059340124272),(1654,1117012564825276509),(1655,1089990967061004381),(1656,1288061931101593614),(1657,819684821075894287),(1658,986391685037940893),(1659,1116992770998689846),(1660,1012654900665982928595003195398),(1661,111063225196653),(1662,1099011914909573335),(1663,1094495120471548039),(1664,1012654900665982928595003260938),(1665,990912328102273181),(1666,120410617634955),(1667,1085463728873414798),(1668,6174662673),(1669,68915671624569631903293594),(1670,842269348726972551),(1671,1094478076094898346),(1672,282270278373169389826809610246),(1673,1094477526137757831),(1674,68915671629080378624761991),(1675,68916852234211894783967389),(1676,1771099123350428106766),(1677,8412710711340798935190),(1678,1441283832623792176),(1679,842270998598623371),(1680,10552627581334896435214),(1681,8855419042361449373723),(1682,968375087236792467),(1683,1040432681274720431),(1684,69823878640316744065187990),(1685,396360749754302478),(1686,66528171753532),(1687,111833718681875605451677746),(1688,8080516174183870578843),(1689,846853145309220564801958363154),(1690,8375664084311025746090),(1691,4169360520859430936598),(1692,1094495120404078731),(1693,828762948495548566),(1695,1026919682631098536),(1696,98967590600782),(1697,1035927975088218151),(1698,828762948898177171),(1699,1657386792527724591),(1701,963870386016215063),(1702,1089954680828477532),(1703,837753101695549498),(1704,1035926881885814886),(1705,8966144560948835467414),(1706,3367548648892260790728930442054176270729756678),(1707,10588822941716789379103),(1708,8966135551550423122054),(1709,1094495118525128851),(1710,1094498966815842487),(1711,2454431560583373378968413519839266),(1712,8966104026351287001223),(1713,175929444237359),(1714,22482223184),(1715,15975704609030874193934),(1716,68915671629080378624622727),(1717,94911671369464737698267180),(1718,544997683292143633),(1719,287),(1720,1099011913835569335),(1721,118761685672083),(1722,126458535567499),(1723,483376),(1724,1950125162796302374),(1725,432),(1726,321),(1727,10847144907794660253719),(1728,2434136767347830231678982132613144),(1729,1040432681274515591),(1730,381),(1731,117277610963816737841471522),(1732,74962256293718159898493070),(1733,175929981108249),(1734,1094501717406695558),(1735,36558171682005433899783182154179158156),(1736,52174511276858908223245567086349860904),(1737,1094495670428459155),(1738,777516413887801487880154890284),(1739,556754126814246793268272292275443548389410),(1740,1040432681274704047),(1741,136351656124446),(1742,1666398390298886194),(1743,1010267275345448851108805279782),(1744,103916131229862),(1745,8928737604161256226863),(1746,10551947481162623344671),(1747,564557181948514960797456326795),(1748,1089956879851757596),(1749,1116992773615460380),(1750,13872496530117691416632),(1751,15201558335144124416056),(1752,1855549573171970104),(1753,6973711533059362496566),(1754,1117024661197946937),(1755,1116958680366063631),(1756,68915671624569631903293579),(1757,1117024664621220021),(1758,842272098311438490),(1759,702587382473654287),(1760,977373488317800582),(1761,206716307021912),(1762,175929444130845),(1763,175929980952593),(1764,66497856824778177679360139),(1765,136355548954712),(1766,123616834470147793982201890),(1767,10469621821),(1768,1094499514490601500),(1769,108202661326189092844003375),(1770,136123914096138964260731154650329780404230),(1771,14955417426364607916704153666395979791),(1772,842269349129715866),(1773,8338820125312871612444),(1774,11142045110595588571147),(1775,1819486138248028170),(1776,8929206019210272383121),(1777,842269348727021703),(1778,1002758937318736161087940681743),(1779,175929981100087),(1780,1117012018827821193),(1782,842269349196734606),(1783,1094495670428688586),(1784,132506319282349),(1785,6899911046515867697290),(1786,1414162721943052317),(1787,824254950418817166),(1788,1121496924475957398),(1789,517964540790104090),(1790,8892357563211104788625),(1791,129757070311563),(1792,828762946549137542),(1793,131956025983069),(1794,1022435325195247754),(1795,131951865233469),(1796,8855419025868774957083),(1798,2951834876848101343246),(1799,8892357563210836279438),(1800,132506319167531),(1801,1292581477406097430),(1802,11437499272096353927190),(1803,102815478431790),(1804,1288055334031802385),(1805,91276150149420264703877134),(1806,968375087236587571),(1807,8043744286519219970071),(1808,1360181098864492558),(1809,119857237680263),(1810,1441283832623333423),(1811,986391133134307406),(1812,30226576909058900492615714),(1813,1103507265045233832),(1814,1121523313090437255),(1815,66498483964537087903039633),(1816,8892321549808993648780),(1817,55315034689386229911437448),(1818,1044962121572728967),(1819,166029410197518),(1820,16616688722534411586584996290064736266),(1821,1094492919233421465),(1822,12765664863547799822362),(1823,131946630225967),(1824,23624130640),(1825,1693419987324821559),(1826,13208332681419566997542),(1827,16616688715104353277841031299877453839),(1828,851283145185796126),(1830,136351656296505),(1831,810742502202245148),(1832,66496823744058005826723980),(1833,1080962878159519856),(1834,1288072927291629594),(1835,85769490931740),(1836,7583793169),(1837,193521630535759),(1838,102258474082319),(1839,1031448571965456556),(1840,1080990361923018823),(1841,136349643120718),(1842,1089987120515678387),(1843,133606166577325),(1844,136349911810141),(1845,10469744718),(1846,131951865233501),(1847,2312442300355490579888528234397719),(1848,34759975017706603835285526),(1849,131948911910927),(1850,986403780672282771),(1851,1117026313419038930),(1852,193521630511183),(1853,335),(1854,8120664119),(1855,1085494515534741673),(1856,124258371461259),(1857,15052993573043837698114),(1858,986372986695770134),(1859,1040455771018895529),(1860,655389),(1861,12483526717),(1862,1080981568514555993),(1863,963872585039945786),(1865,9150548929847785488473),(1866,1117024663345430617),(1867,968376736571383955),(1868,463919145969901590),(1869,8412701698643314581658),(1870,1094492919300546707),(1871,986407080079843475),(1872,13724918085474601885748),(1873,247611886577249404253492232223),(1874,8080646800015419990151),(1875,102816082632846),(1876,12322780866295170981919),(1877,842273747780182166),(1878,1441284934148702264),(1879,129756130787467),(1880,8929174493463661822102),(1881,1080925486374445078),(1882,6936818045460960985222),(1883,14630494286),(1884,6936818045460759527558),(1885,842258351797813276),(1886,8855419003876260937775),(1887,55616380669045303061651592),(1888,115458788237401),(1889,1035883992542601231),(1890,164715276911536210420766502787198669389858),(1891,1040432130981806131),(1892,124259512213643),(1893,1121514518809354390),(1894,203417369329699),(1895,1288072926217814023),(1896,544985588664074297),(1897,1080966170586767418),(1898,6899906538516784431238),(1899,1094495670428696791),(1900,6774572423738361095973112252006470),(1901,15054128486197316149314),(1902,117279825469321911720181794),(1903,6368924221690545833409223779008552),(1904,136349642858526),(1905,710607809089796823097303867418),(1906,1010265461218737063579445616669),(1907,1094496219915960474),(1908,702645112874147868),(1909,8120885328),(1910,1094495120403849351),(1911,2080587790),(1912,343),(1913,8965959889170763694214),(1914,6174662729),(1915,104576326557677776622018591),(1916,62129386946608),(1917,1121524412870746278),(1918,97309933518886),(1919,97318255058982),(1920,409860005442084886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2552012 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b417581fb1c9d 0x1f404a8a27091a 0x208c44a8e0d0fae 0xac340882f1056) (w 0x395c07e881507ee 0x602091c681105e 0x32e44f841599b7e 0x323438a88231436)) (q (w 0x20bc19d83051c9e 0x3f41fb83190d02 0x48c0948a551b7a 0x158207ec8150056) (w 0x35cc165898b00da 0x277c4dc8761017e 0xc6434087150e3a 0x29546de829f0cce))) (q (q (w 0x205401581230252 0x31ea036c0fd103a 0xe441398a2706d6 0x1a0403683951c4a) (w 0x2b42036c02b0632 0x3a2c01580fd8632 0x6b454d402b80da 0x17c4015868280db)) (q (w 0x9fc4c789528247 0x35ec0dc8d7883c7 0xd9414f806104e2 0x20cc74582231416) (w 0x93e015881d06d6 0xbae1b585051d15 0x634034806717b1 0xcfe003802b1066)))) (q (q (q (w 0xd0e2928cb5085e 0x147c53284270ecd 0x20cc0c6833f080e 0x335a19fc0070056) (w 0x121a217cad11da2 0x2c3472782b71c76 0x2b1c3f9856b1cce 0xac419818d001a)) (q (w 0x48c41782eb000e 0xe2a175c33f0686 0x23945058d1f1b42 0x16d4411434383b6) (w 0x2cd40708815090f 0x19d2246ca270716 0xd942ef87bd022e 0x185c11485db149e))) (q (q (w 0xa7c6718b0d0aca 0x36a4418848d1416 0x20cc0c6834305d6 0x48c41780070056) (w 0x87466441179056 0x45e091882f022e 0xc4c411869b1ca9 0x28ac513848701c2)) (q (w 0x1340948061102a 0x1c0158833031a 0x87608b8e8b103e 0x13442678ac31d61) (w 0x32ac05f85dd020e 0x87458984d509ba 0xbac418802b1066 0xd3a10ec1171d16))))) (q (q (q (q (w 0xc6434e80bf1c3a 0x13143e284dd1956 0x19c02686791626 0x207c745821d041e) (w 0xbac4188da9022e 0x20ca026c02b1066 0x205208bc02b1a5a 0x20c419f8827168a)) (q (w 0x28ac513881f022e 0x634026806b00ca 0x8760158833000e 0x87455681171061) (w 0x45e026806b00d2 0x8761b583651d15 0x1ac10e818b022d 0x3a2a026c04d00d2))) (q (q (w 0x38e451341178452 0x20a41278b2313d6 0x1244198821102e 0xac0268dab103a) (w 0x3aec505829f06fe 0x3a2c1b5811706ca 0xac0268dab15a2 0x45e5a380be809b)) (q (w 0x157c373845f09aa 0x258c4dc850f1326 0x1c5438b871d138e 0x13401588330722) (w 0x18242ce418b8252 0x77462b826f049f 0x121455c87ba85d7 0x13744ab433f8b56)))) (q (q (q (w 0x36aa1a1c02b1066 0x123601583190e66 0x18ac24183431049 0xd0e24680cf0c4a) (w 0x209426e8e8b16c5 0xb1415e86451ab2 0xd0c31186290c56 0x20cc004833f104e)) (q (w 0xe3a15ec04d0056 0x12f44cb83d31542 0x180c1b1845f053e 0x20cc26e88211052) (w 0x1c0c4f980870056 0x1ec41b5871f12ce 0x195456c89410f6e 0x95440e8dab163a))) (q (q (w 0x137402682bd0eee 0x2a22043c02b1066 0xadc19fce4f1c22 0x40c3c184b1053e) (w 0x3a2c56c8ee91b56 0xaf43bb8087103e 0xac41984dd009a 0x3ba43c1833e810f)) (q (w 0xcfe40f802b1066 0x1541e980b517b9 0x12f425f86e70ac6 0x27cc4dc8351069e) (w 0x137438a871d0e12 0x36ac15b833e8687 0x207c7458343123a 0x5441088171052)))))) (q (q (q (q (q (w 0x20cc02682bd0eee 0x117c312829f0056 0xcfe043862b0c46 0x6e42c383b11bb5) (w 0x24d44cb84bd1c86 0x1c5438c89df13e6 0xd0e015883309ba 0x390c2c383d71319)) (q (w 0x27cc49a8997097a 0x1de43b687710e06 0xe541c086710abe 0x20746d583430722) (w 0xa7c22f833f04aa 0x18ac31c86250c46 0x20cc40b84dd010e 0xaf43bb85f10056))) (q (q (w 0x15c3424087809a 0x32d44a889c9016a 0x26643dd847f104e 0xbfc0f480e10d1a) (w 0x208440b8829132e 0x21c05f80151066 0x36ac40e838106fe 0xaf43bb8e8b04aa)) (q (w 0x157a19fc02b009a 0x277c4dc87b11b5a 0x36ac419833f0e02 0xaf43bb8e8b04aa) (w 0x290a19fc02b009a 0x1f0439689d31542 0x2d7c1d7882d0816 0x1394082880509e6)))) (q (q (q (w 0x20ac26a8cab09d2 0x20cc41088171052 0x39dc5a343438056 0xcfc49789b68963) (w 0x12c423f882708be 0x9546d58087017e 0x13415e87771d16 0x35f41a1433f8056)) (q (w 0xcfc02b82b08687 0x36ac1a189511392 0x3a2c1c08255103a 0x1834410837306fe) (w 0x209c65a845f002a 0xaf43bb84b108fe 0x21c05f802b009a 0x11fc4138cb5085e))) (q (q (w 0x13415e87770962 0xac4198087017e 0xcfe4aa8a30810f 0x1a3436785670b1a) (w 0x169415b8e4f045a 0xc5441683110372 0x36ac6c181030f06 0xc64774832b065e)) (q (w 0xac41988171052 0x13415e87770c1a 0xd0e5688087105e 0x3a2a258c28b167d) (w 0xaf43bb802b04aa 0x12c21a1c343009a 0x20b43eb84550b4a 0xac4198c570136))))) (q (q (q (q (w 0x262c59f4455905e 0x20cc41785a51b56 0x290c4e944b18056 0x16942588b8b0372) (w 0x115440e882f1066 0x21c01583431b56 0x12c602682bd0eee 0x12c441681dd1b11)) (q (w 0x13415e877708aa 0xac1a18dab010e 0x20cc4c581e2857b 0x20bc15e8a270056) (w 0x29043cd4087810e 0x1694518866112b2 0x20cc26e882f105a 0x12b46f442bd8056))) (q (q (w 0x13342698101126e 0xfcc10585cc8687 0x134c0808dc088ab 0x7f40c681e48963) (w 0x12c42664505804e 0x120c1a143e787ce 0xf9c1038203151a 0x141402687770906)) (q (w 0x209a101c02b1066 0x134c26a847f13f2 0x80c014802509a2 0xaf2101c0870ad6) (w 0x17c472b84550b3e 0xac41280270052 0xc6418a8daa857b 0x3a2c56843438056)))) (q (q (q (w 0x11561a18aab07cf 0x30f2012c027004a 0x20cc41284dd10ca 0xcfc6e944b18056) (w 0x2074258881b1046 0x20bc4128023004a 0x21c2b28203057a 0x8e0438dd1004e)) (q (w 0x1c0c1ca8b3d0f69 0x1952012c71f12ce 0xac412883309ba 0x3fc1038046804f) (w 0x1edc012881d061e 0x31c49b862b004e 0x8c3bb8203104a 0x1eda15ec815009a))) (q (q (w 0x20544128027004a 0xcfe0128814804f 0xcfc3ae84dd0ec9 0xac419862708be) (w 0x9c3158825102a 0x180c37340278406 0x33c3b087011372 0x2074013829f0196)) (q (w 0x20cc40a82bd1756 0x1ddc10188250056 0x62a013c04d0046 0xb1460b836906d6) (w 0x182c0e08efc8317 0x83c11285d11036 0x364c4138cb50316 0xe941d186830a8a))))))) (q (q (q (q (q (q (w 0x21c41683f307da 0x63440e804d0eee 0xac41980271936 0x1412013c3e70046) (w 0x21c41980270ad6 0x25946d540278056 0x8c3bb88331dd2 0x9c0158319009a)) (q (w 0x9e08187768047 0x13746558b61017d 0x62e015883309aa 0x335c3e581290c05) (w 0xb04760881f1d16 0xac419829f0c42 0x248c5334203810e 0x2543728181041e))) (q (q (w 0x69411f8129102a 0x80c188831907ce 0x11540dc81d91036 0xaf607084868407) (w 0x206c662827316f5 0x40c7748815057a 0x80e01588330406 0x20cc101856b0319)) (q (w 0x3a2a101c0870056 0x2b642928cb51b26 0x334313862b0a82 0x80c6d588330316) (w 0x17541b042bd8056 0x149465a836b0a36 0x21c419854115b2 0x18ac01582031b56)))) (q (q (q (w 0x137408b43ed8c4e 0xfb4745411789aa 0x189c315811715b2 0xac1018dab1066) (w 0x943ae876487e7 0x209c65a895088ab 0x205422a8824890f 0x36ac40e848708fe)) (q (w 0x117c094802b0406 0x209c65a844288ab 0x115426e80bf08fe 0xaf43bb83f308be) (w 0xac02688330252 0x2b4453083e6857b 0xaf401582031b56 0x157c19f8778857b))) (q (q (w 0x80c6d5881d0c06 0x21c15e86211d82 0x205219fc02b1066 0x207419f812913ee) (w 0xaf414f82031b56 0x37f4055433f8056 0xaec21f8aef0312 0x10041f3892d1276)) (q (w 0xfdc3bb8a4d1046 0x32d4301851b0196 0x134011882b0a4a 0x20bc76082031b56) (w 0x133c01588330246 0xcfc05f84d30762 0x335c04382bd0c42 0x20cc15e86211d82))))) (q (q (q (q (w 0x335a011c02b010e 0xa7c17f89df1b62 0x80c6d5881d1066 0x21e01180e10056) (w 0x1d744f9871f1b5d 0xd8c22a83ec8247 0xaf6043836b1d16 0x48c23f84bf1049)) (q (w 0x117c01180e1196a 0xaf456c862b0c4e 0xac1018dab1066 0x1c744dc855f010e) (w 0x80c6d582bd0722 0x4143bb40878056 0x32ac0c580bf0247 0x20cc011808709ba))) (q (q (w 0x48a011c04d0056 0xd8c74540878202 0x32d424684c506d6 0x33401588331b52) (w 0x1ddc6b980230902 0x14d455b4123809a 0x62e4bc87450e8e 0x20844148815038a)) (q (w 0x7ca0e2c823088e 0x1ec447586531abe 0x12d41c0837f04e6 0x36a41a18ad116f6) (w 0xd441681c5105e 0x13441d8812316be 0x13a405f80871d82 0x205c26e8cab09ca)))) (q (q (q (w 0x8c418804d1042 0x21e26a802b1066 0x1a1a091cbf712ed 0x1c7c34741c588be) (w 0x2f0c32a8e8b0f6e 0x20cc01188311b52 0x37ca101c0870056 0x9e0268a3f004e)) (q (w 0x63215ec10314d9 0xaf43bb80ff187e 0xc647748dab004e 0x13401588330406) (w 0x180c58940278046 0x20c401588331d16 0xc4406580870046 0x1343bb848d01fe))) (q (q (w 0x36ac4198ee90632 0x6ec0ac42038056 0x35ec34d81650d1a 0x207c101801512f2) (w 0x205441088171052 0xcbc19583191036 0x5660158dab1066 0x25e44dc8edb1045)) (q (w 0x8b434a80871042 0x28fc3bb81031ad2 0x5644158ee9009a 0xcbc6d58319004e) (w 0x20cc19588171052 0x8c41889b10056 0x8e043802b1066 0x1762013c1b70b61)))))) (q (q (q (q (q (w 0x196c569402b976e 0x33946698c66809b 0x13c423b8740810f 0x286c48c4159874a) (w 0x2ecc0bc41658eda 0x9946264179858e 0x1eb4750420380fa 0x2040dd4265911e)) (q (w 0x25ea040c18302fe 0x1054427433f97da 0x77468688e10fde 0xe0c2ef89948687) (w 0x18744188cef0ef6 0x15b41a18a71033a 0x8941b28c170252 0xcc46d188968687))) (q (q (w 0x110476243e789da 0xb7c11a849f07b6 0x2dec4ab87a112a6 0x234443d8ad11a9a) (w 0xfb640884ed0662 0xf9e40883e711c2 0x1d121f9c6811225 0xf9c48b83f318ee)) (q (w 0xf9c3408916882b 0x19cc57f88e087cf 0x2d6c44b8a311482 0x105444b83e71226) (w 0x149c222872c87cf 0x322c5e88cd712a6 0x144a20ac9791372 0x30e222aca5f0172)))) (q (q (q (w 0x21ec13f8d7b18a2 0x121e44b890711a2 0x25e43aa813708a9 0x12361b58ad088ab) (w 0xce410680db1751 0x38cc03a8c81007e 0x61c01d802d015a 0x61c6c7403f87ce)) (q (w 0x1d4401f80aa841b 0xf9c0c380d70232 0x1b6c24783ae807f 0xcac08e8bef0086) (w 0x5d41b587910632 0x34841068071007e 0x24ec3fd88ef122e 0x16d4070890914ee))) (q (q (w 0x35ec4688c3904e6 0x604094890710f6 0x61c34d8897012a 0x1114220843f07ce) (w 0x157c29288e112a6 0x123201fc9791372 0x46609081750632 0xbc03a80451901)) (q (w 0x116405580ad075e 0x1160c389090076 0xebc64085ed0859 0x2b403280430082) (w 0x1143a880710152 0x46406b80db01b2 0x157c21f8525007e 0x121c489890912a6))))) (q (q (q (q (w 0x9cc2da80e11372 0x21ec6bd88d11872 0x2540c08129120e 0x25e434d889711c2) (w 0x1ca01fc3e7030e 0xebc640807902da 0x18c03280430082 0x1d4403880a9015a)) (q (w 0x36c06c8cdb008a 0x1160c3890901ae 0x1f4c0b8848f0e59 0x1d1477a836b0882) (w 0xc642928b9515a2 0x11408f81210232 0x24240c3803f09aa 0x384243891307ce))) (q (q (w 0x30e413c82730b6a 0x241c43d8d7b11a2 0x238404a81810252 0xfe4bc869b112e) (w 0x1a8c069837d00dd 0x1a14396853317de 0x84220812b0d22 0x254754843907a6)) (q (w 0x11609680b504ea 0xe0c33c849b01a9 0x1d1477a844117ce 0xfdc28f852519ae) (w 0x20c409888fb008a 0x9e409480b5007e 0x2542da8c390302 0x1d1c502871511c2)))) (q (q (q (w 0x12d46bd86b70d36 0x234443d89791426 0xf9c0888897120e 0x2634329403f813e) (w 0x14946b28438808b 0x18e291851d07ee 0xfdc3b68e410a35 0x4a40c08e0d1246)) (q (w 0x21ec041406380c6 0x241c44b803f0fde 0x1b2201fc84f11a2 0x3a9c508807d04e6) (w 0x2f545b8836b1b4e 0x34070890917f2 0x297a037c03f0446 0x213c070806f0252))) (q (q (w 0x1ce0188de280df 0x1d4461580c517a9 0x1be01f806f00e6 0xc641918d991159) (w 0xfc6bb8ad104e6 0x3a2203cc8c106e6 0xcf418840a9888e 0x11a4079843481a7)) (q (w 0x111c25c843a81ab 0x86c51540db96fe 0x46617089fe8223 0x230208fccf917a1) (w 0x8d463d81a306ee 0x7d42fa867706d6 0x4ae01f890710f6 0x1e5c2ff86731459)))))))) (q (q (q (q (q (q (q (w 0x2bdc41c412d896a 0x4b409586490ce2 0x126425a87bd0e2a 0x2344587853512a6) (w 0x3152095c9070e8a 0x23042b682251a62 0xb444568d6b1b32 0x94c56883190636)) (q (w 0x223c01f8a130e16 0x18043398239025b 0xe3c370812b0bf6 0x241c468887b161e) (w 0x17c43a284b50f2e 0x2382095cce111f6 0x4b20b6c73d147a 0x19cc11c816d0dc6))) (q (q (w 0xf541ee85fb0c02 0x241c43d85350256 0x28c44df84b50f2e 0x23ec2f8874512a6) (w 0x1a3c756412b99c2 0x16bc0c6412d807e 0xc6419188ad1b32 0x4b20b6c03f025a)) (q (w 0x5b448b412d8646 0x244c25a87150d02 0x1f4c73e412b8256 0x28b429b8b7a82db) (w 0x241c468887b071e 0x13a409582730e8a 0xd40c6417192a6 0x8362688c3f062a)))) (q (q (q (w 0xfca0b8c171122d 0x5c451686730bfe 0x1e5c3a2812b04e6 0xd0c43e412b896a) (w 0x2304516836b007e 0x1a0425a87151466 0x23bc10688ac82e3 0x5c448b84dd1646)) (q (w 0x2dec18c803f09aa 0x1c5451988c100de 0x33d447d406f896a 0x20c4460806f13f2) (w 0x1c5401f83831466 0x1be516836b096a 0xf6427282df13a1 0xe443d08653046a))) (q (q (w 0x12d438a89d3126a 0x8360ed8b6682e3 0x2c3c36d84e519ad 0xa0c229844f0346) (w 0x12d438a8be51b8e 0x7640ed818c8447 0x12d438a812c8687 0x3fc5b38078825b)) (q (w 0x23843a8818d07da 0xd0c193826f0136 0x88c3f7812d115a 0x21ec2f88681122e) (w 0x4ac01f890711a2 0x4ac65b806f04e6 0x28cc35c87b2807f 0x1e603e86c880df))))) (q (q (q (q (w 0x27aa095c1dd1a19 0x4b652f8ad10692 0x80a111c7531a65 0xa52101cc6f0b46) (w 0xdde6938d99056e 0xdf66bd871f1239 0x35da1f3c29f1a4d 0xc646cc43ed8516)) (q (w 0x2145788b9a87e7 0x10d664e803e885b 0x113e293852910cd 0xfa0b2c1650ab9) (w 0x2aa43d34453986a 0x3b5a22cc2a914ba 0x156401f446997f6 0x123e67987dc890f))) (q (q (w 0x22aa24dcdb70fe1 0x38aa077c80f01de 0x18a401f449f8afe 0x117c2b286130963) (w 0x30fc3688c1a89e3 0x26fc10145058df2 0x3840c186c11482 0xacc48a844b0a0a)) (q (w 0x76c003890d11ca 0x2643f8827300fa 0x33ec40c420390a2 0xa543f889150896) (w 0x9ac04c806504e6 0xdac1b488e304e2 0x14164868bf106ca 0x384618862118b5)))) (q (q (q (w 0x27a45cd450f800e 0x23c4549850e8a27 0xa7c471851301f6 0x6e4457885106d2) (w 0x28dc3f8826d00ca 0x2ab400381e503f2 0x9a438841e58a0a 0x9aa134cd7b0e06)) (q (w 0x13546e5450584e6 0xd460d84d117fe 0x23c428281cf005a 0x9cc13480e101f6) (w 0x22bc428836b145a 0x2fc41b28369053e 0xda40f28993155a 0x9a60ec896a83cb))) (q (q (w 0x1fc42258a7d1031 0x141448a82690136 0xdac5b781d919aa 0x7942b688e3121a) (w 0x19ea134cbf90012 0xee447886c50a4a 0x306c753807d087a 0x106c1fb85df049a)) (q (w 0x1d1c3de8cbd1816 0x24444718979096a 0x4c15c81e50ada 0x9a65fc836b04d2) (w 0x29fc62d8e0f10f9 0x7945f8856d121a 0x15b41348ec904d2 0x19e20f2cbd503ca)))))) (q (q (q (q (q (w 0x306c1b5838719da 0x1b6a134cbf106ca 0x10f421c840b07a6 0xfc1fb84090c66) (w 0x91450b8a490b72 0xb6c18f81a3049a 0x1c0c3de82fd04d2 0x25e46bd84b50e8e)) (q (w 0x238c43f890b11a6 0x1f41b4829f045a 0x76c45781b9194e 0x8b61b2824504d6) (w 0x2fc47538ca71835 0x355c3da4269844a 0x39944288c2311e2 0xb40ed8c2b115e))) (q (q (w 0x1941358a170372 0x2924122824d045a 0xd940f2890d1836 0x8941b4829f17e2) (w 0x2dba032c26900fa 0x2746598073187e 0x328c134836506d2 0xa4c0e88205193e)) (q (w 0x89403281e5182a 0x8b41018a3a845b 0x30540e88205193e 0x7941b4826900ca) (w 0x3bba032c22511c6 0x1f442880650252 0x796657803e83a3 0x28b2101cec10abd)))) (q (q (q (w 0x3bba102c8bf12fe 0x2d14459422d812a 0x1852134c22d11ae 0x18b457442db8472) (w 0x4f41b983508817 0x35609b80d48897 0x1416238864115a5 0x7c4154831b1dbd)) (q (w 0x144e1488bc08a1f 0x146e2248bbd1735 0x1502294ca17007d 0x21422a0c53f1d6e) (w 0x11fc01f42418482 0xb3630682cc88ff 0xfa15bc2b7007d 0x18fc01f42bb8576))) (q (q (w 0x1576312803e8ab3 0xfa2c3c627007d 0x1834321456b8ad6 0x16c64c9803e8b4b) (w 0xb2a2e4c621007d 0x183424542cb8c1a 0x11de23b803e8917 0x122223dc47b007d)) (q (w 0x121401f44898c1a 0x120e241803e890b 0xb22160c2c1007d 0xb1401f42c98c1a) (w 0xb0e161803e858b 0x15b22e6ca93007d 0x2ae401f456d8c1a 0x17b63dd803e8ba3))))) (q (q (q (q (w 0xfa2fbcaab007d 0x2d4c01f447188e2 0x184e49c803e8bf7 0xfa30ec85f007d) (w 0x1d9c01f462190de 0x18963068b588c47 0xfa313c9d5007d 0x118401f4629969a)) (q (w 0x18fe5a7803e88c3 0xfa320c95f007d 0x28bc01f464397ea 0x198661d803e8cb7) (w 0x2e7a351cc37007d 0x304c01f46ad8c1a 0x1ae63068a3a8d6f 0x197a362cc11007d))) (q (q (w 0x2fcc01f465f8c1a 0x1b9664a803e8da3 0xfa37cccc7007d 0x271401f47019496) (w 0x1d4e67f803e8ea3 0x33aa3acccfd007d 0x344c01f47658c1a 0x1dde3068cd08ecf)) (q (w 0xfa3bdcaf5007d 0x2e3c01f479b9a1e 0x1ede528803e8f5b 0xfa3ddcd71007d) (w 0x34e401f47c1985a 0x1f466b0803e8f8b 0xfa3cec79d007d 0xfa401f431d863a)))) (q (q (q (w 0x1f5e6a9803e87d3 0xfa3f7cd5d007d 0x2d4401f47f39ab6 0x205e590803e9023) (w 0xfa40ccbd9007d 0x1834558481b9c76 0x20a6569803e904b 0xfa415cae1007d)) (q (w 0x1834231482d9d3a 0x20c63068eb088c7 0xfa419cab3007d 0xd2c01f425584aa) (w 0x136630684d88697 0xfa2d5c5ab007d 0x37bc01f40f581ea 0x213e521803e9073))) (q (q (w 0xfa29fc60d0a7d 0x1834173485f955a 0xf9630683e485cf 0xfa437c60d1bc1) (w 0x327c01f487b9446 0x6960d2803e912b 0xfa1abc357007d 0xd6401f423f847e)) (q (w 0x225e3068b7086b3 0xfa456c60d1771 0x272c01f47c38f86 0x2346503803e9183) (w 0x3182391c723007d 0x3b5c01f48e18c1a 0x23ae773803e91cb 0xfa477cb77007d))))))) (q (q (q (q (q (q (w 0x19fc01f48fb9962 0x241e60f803e8cff 0xfa264c4c9007d 0x1834473490997f6) (w 0x244e3068a6c91cf 0xfa15ec60d0579 0x356401f49179de6 0x24de579803e925f)) (q (w 0x3992279c4f3007d 0x94401f49398c1a 0x5660ac803e84a3 0xfa026c04d007d) (w 0xddc01f49519dda 0x25666c6803e86ef 0xfa234c469007d 0x18342a0403f8a0a))) (q (q (w 0x15064bf88be8a0b 0x18363688b0906c9 0x2b42368c3230f9d 0xa3c00747cf8642) (w 0x1a741a9428f8526 0x257e0338dc886a7 0x19da4b1c4dd11f9 0x27fc70f49658c1e)) (q (w 0x1e042fe496f81c2 0x20c426747818bfe 0x22fc5bf88b292f7 0x22ac19089e292ff) (w 0x1a3c513498b901e 0x264e2928cd6931f 0x227c4cacb7f1155 0x207426a8b189333)))) (q (q (q (w 0x1e2677887889343 0x30c06e82e506c5 0x128c4d0814b02ea 0x22bc5e989b08187) (w 0x352c74240dd89aa 0x10845d342e5817e 0xe143ea817301ba 0x340c66e84a30186)) (q (w 0x264c4d0814b114e 0x26840a584d505ca 0x24ec27b8e9a8187 0x30c4d0814b114e) (w 0x47418c89b082e7 0x122427f80d707e2 0x14940708cdd0946 0x52c26a8cd71d0a))) (q (q (w 0x30c45780bf1342 0x108472842e582e6 0x2af429e86c70912 0xb943fd84fd09f6) (w 0x229c0a580c302e6 0x2d2445140c39342 0x1a52061c83b0186 0x35dc1c786770472)) (q (w 0xcac197864b06e6 0x226c44e8857114a 0x335c25a87bd115e 0x24745fe83db09aa) (w 0x1ec438a88af1136 0x1db44a184d5096a 0x30c41d84d5096a 0x5ce34088aa8187))))) (q (q (q (q (w 0x161a172c2450711 0x2f4c00b4389853e 0x12265e9891c87e3 0x10b2251c37d1135) (w 0x221227bc9231436 0x15ac43e44fb8632 0x13fe0fb8e2889fb 0x2d72325c70d1231)) (q (w 0x18ac329470d8252 0x6ac10b8b928fab 0xc8c4948652842f 0xbfc6bf82fc9253) (w 0xa6403a80ac934b 0xa66709818280eb 0x9fc38d8a410bf9 0x31c3eb471b9ac6))) (q (q (w 0x16ae33084530b56 0x22ac3ee8dfd014d 0x198645384470892 0x4a441d894716d1) (w 0x38466e851d103a 0x189c26a847f09a6 0x21624a3c8a70b56 0x2af45d387531a0a)) (q (w 0x16ac22982c508fe 0x62405249c5914e 0x1f42698029091e 0x20ec0bf818101c2) (w 0x13542af876d1246 0x108c21487530f86 0x52c0a785450d8a 0x11fc2f689c50252)))) (q (q (q (w 0x187429288a70b56 0x1084330892c8847 0x190c4b083af113e 0x1d4c1e3802909aa) (w 0x53c1d886c512a2 0x20e428e894707ee 0x114c35185ab0846 0x2da2014c47f114e)) (q (w 0x220c5c089230eda 0x13540708073113e 0x11fc41d8cdd103a 0x187c1f743c78ea6) (w 0xec444f896b1106 0xfdc41d83c709a6 0x254428e81291072 0xdf21e3c47f152e))) (q (q (w 0x10045d3893b17a6 0x226c3a98839114e 0x12b45d143c7878e 0x134c3ce858707c6) (w 0xf1c42c80c50196 0x229c41c851d00d2 0x18ac1c443c788fe 0x226c1bd8b6b06a2)) (q (w 0x13545bf889e86f7 0x20721f1c8ab0713 0x38468d853d06f6 0x11fc094883b02fe) (w 0x157c3bc869d12ce 0xf1c29284d5114e 0x2e9c49d848886f7 0x11fc44d837b157a)))))) (q (q (q (q (q (w 0x229c2af87790e3e 0xdee1e3852509aa 0x5fc0c1804f07e1 0x2e9c49d80e10ffa) (w 0x229428b841d0fae 0x259c38f889d10ae 0x229c2af87790d62 0x20ec1e3852509aa)) (q (w 0x187c432888287e3 0x6044a88a970fba 0x17cc094819d0dfa 0x20ec1f888eb0c7e) (w 0x11fc44f83e306f6 0x157c3bc89670052 0xdee1e3852509aa 0x177c35e8a0517b5))) (q (q (w 0x20ec40e85db13ae 0x341447787c51136 0x149428b80c510b2 0x1e740708753078e) (w 0x104a1f1c47f06f6 0x15842af8a1909ce 0x12d41f8c76d0f7a 0x149444e88a5083b)) (q (w 0xf3c1e8889f078e 0x4043fe86270ad6 0x161c3158029033a 0xf8c2e684071856) (w 0x11fc1bd87530f3a 0x135c26d818a8053 0x141c44e88a512a6 0x62e2238029017e)))) (q (q (q (w 0x22c0f689ef0301 0x219c5f186930e9a 0xdee07980f90e5a 0x2be42b184110a62) (w 0x227442b88a50dce 0xf1e01480bf0a0e 0x17b42d183a50ea1 0x117c414862b0ca2)) (q (w 0x1dc44f98935097a 0x22bc50083c70eda 0xa405f856b0d02 0x2be4220837a878f) (w 0x22944578a011dd6 0x2fc283889d10ae 0xdee4bc89b90052 0xdec37384931509))) (q (q (w 0xa405f88af1402 0xdee4bc89b90eb6 0xdea1f1c3191239 0x22ac1e388a90d02) (w 0x26520c5c89b0316 0x62c01480bf0972 0x246658c4286f7 0x188441487c1093e)) (q (w 0x2d942dd83af08f6 0x10d430981ff06f6 0xec41dc88a90ad6 0xa405f88a70316) (w 0x7fe3c68b4a8317 0x254c44f844702e5 0x119c1e0417389aa 0x2c3c67b81fe86f7))))) (q (q (q (q (w 0x7fe457889d114a 0x5cc453893b01b9 0x30e0b980c281bb 0x1404061818703dd) (w 0x13544a989a101ba 0x100471840c382e6 0x227c22487dd00ee 0x149421f83891156)) (q (w 0x27e466b89531146 0x1de06189a109aa 0x30e0a2814910b1 0x359a06ec2e30591) (w 0xc8c1c8417381c2 0xb8e224856283df 0x236a1c4c9bb03dd 0xf1e12183f70eae))) (q (q (w 0xd3a210c5ad0ca5 0x8cc10a434f92d2 0x10a618c89828847 0x2122244c0951091) (w 0x1a0428182110ec2 0x1d6436688d1053e 0x229c0d781b50366 0x8462bc857f0ef6)) (q (w 0x66428e81171325 0x117c2ec822906be 0x15e44e987a50d0e 0xafc14f890d0afa) (w 0x1b3208bc2110d02 0x202c07081070982 0x26c418c83310622 0x27b40d981b5035e)))) (q (q (q (w 0x38841b4449f93a6 0x21c446d814f0912 0x127c26a8e931d3e 0xe9c0da8a3113b2) (w 0xeb41d581b3035e 0x13440dc8035121a 0x13b44058107062e 0x6d424f84d51d26)) (q (w 0x289c48681b3035e 0x13542688e92874f 0xc641a289b10206 0xec42cd8b29031a) (w 0x6bc2bc81b5074e 0x45c486857b0366 0x15e420d82110d02 0x15e420d41178afa))) (q (q (w 0x192c46d43458afa 0x17641218eff07ee 0xc0407084d10762 0x1a5c4df84d51d26) (w 0x274c51889b10382 0xd145138b9d1aa2 0x15ec2bc890d0a06 0x84408b88a70afa)) (q (w 0x1a040da81b3035e 0x9cc5194117966e 0x2a2438a820f04d6 0xd0c08b88bb096a) (w 0x28d414f80cf058e 0x243408b81b511a2 0x324c0c642118d02 0x2a2422c829f114e))))))))) (q (q (q (q (q (q (q (q (w 0x23d469685250b02 0x1c546c5880b0a8e 0x1ddc4b48373096a 0x22ec2be85790422) (w 0x6d40d981af022e 0x15e41158681121a 0x8460d981170afa 0x15e40d981171cbd)) (q (w 0x23446748a348457 0x1c2c1a743a7836a 0xe9c1548c4f0df6 0x8ac4d788a70a06) (w 0x844480859d0372 0x15f42bd85790d02 0x6bc08b88bb06e6 0x17e208bc1b50366))) (q (q (w 0x244a108c32309ba 0x14ac08a422b8216 0xd3e08b89051176 0xc444058321114d) (w 0x120426384f9059a 0x149418c851d0cd6 0x15ec2bf8115123a 0x22ec25a8715036a)) (q (w 0xb3608b8683120a 0xb3409485830c9d 0x22ec0d983730af2 0xb361a788f5022e) (w 0x25e43a38579078d 0x6d40d78117120a 0x6bc6a882cd0d9a 0x289a0d7c1b50366)))) (q (q (q (w 0x22ec08b89050942 0xb362c18a88836b 0x15e40d988bb022e 0x6d44d788a70552) (w 0x6bc45d857b0af2 0x234414f82cc835f 0x6cc08b8579035e 0x13e417341af9176)) (q (w 0x6ba0d9c107067a 0x286446d41af868a 0x45c48284b50eda 0x17f422884fe836b) (w 0x21b42b786731a8e 0xfac5ad827f1196 0x6bc51384b50f2e 0x45e0da8117120a))) (q (q (w 0x25e20d7c3eb117d 0x61c5e341b58c0a 0xb9e60084be859b 0xd164268d9b07d5) (w 0x19da187c319061d 0x226a1a7c4b50f7a 0xe9e41d88a30162 0x330207ac48b01e9)) (q (w 0x3d21d5c117174e 0xeba07ac3a90a7a 0x45c49d43ad822e 0xf1e08b8aea875f) (w 0x4222cc11708e1 0x45c0074011822e 0x2e08b800a801f 0x1f6a238c117174d))))) (q (q (q (q (w 0x45c5ca4489822e 0x12b608b87fa893f 0x1baa263c1170c81 0x45c61144ff822e) (w 0x140e08b8ce28a03 0x345228bc1171a15 0x45c68d4547822e 0x15e608b8d288adf)) (q (w 0x34fa2bdc1170fad 0x45c363457d822e 0xd2e08b834a8aff 0x336a2c1c1171bf9) (w 0x45c607459b822e 0x16b608b8d168b3b 0x8f22f9c1171909 0x45c54c423d822e))) (q (q (w 0x187608b8db88c0b 0x335231fc11719c9 0x45c0874641822e 0x57608b815c821f) (w 0x242214ac1170529 0x45c0434643822e 0x11a608b8468810f 0xdda01fc117007d)) (q (w 0x45c1474377822e 0x45e08b85aa851f 0x124405e89a908e5 0x2441dc8e99036a) (w 0x11ce3888a5f009e 0x282248c7d30721 0x16ae0d883370a8e 0x5d2325c2f916f5)))) (q (q (q (w 0x3aa20bac49f028a 0xe641cb88c51cf6 0xeb425784688cc3 0x15ac2fd8b650eb2) (w 0xe6c1ce840a88d3 0x3414745895c8817 0x404292871311de 0x11fc3ce875311ca)) (q (w 0x200441f8acf1192 0xe6c1cc84d509da 0x1f82276c68111a6 0x182c0b285830892) (w 0x173c462836917e2 0x17341f485ed0baa 0x149424f853b063a 0xe641cb8cdd0296))) (q (q (w 0x1e4441f416588fe 0x23240b288b106e6 0x20841cd8399159e 0x59634084ed093a) (w 0x231c26e8ef10979 0x234c191840b02ca 0xfa61cd83970d02 0x2f32205c5a30fa9)) (q (w 0xe6456744ed8462 0x45a2c1c8c90736 0xe5c66745cf8ad6 0x1d1c48d45fb8736) (w 0xfa44678399072e 0x45a1f4c979118a 0x246a339c56b09fa 0x23141cc83971cf6)))))) (q (q (q (q (q (w 0x341c44346a3919e 0x1bf43f083ef012a 0xe641cb812900c2 0x1732362c83f0d46) (w 0x23143e286c5080e 0x33342908b108d8b 0x11fc00686c50a4a 0x200419881648a43)) (q (w 0x100423883af11a6 0x59641c86a311ca 0x17dc2b7853d02a1 0x1c4c54b810b0af6) (w 0x148423f83e9113a 0x15ac359416582ca 0xfa444e81651056 0x148634086a282cb))) (q (q (w 0x1e2c2ee8b1f19a5 0x231c77885fa8d47 0x1484469416582ca 0x34d437c416582ca) (w 0x5960b285828a43 0xe6c1ce8c5d1425 0x2a544c2416582ca 0x160e0b289d3053e)) (q (w 0xd2418c80a11161 0x6e40b28a2d16f6 0x22744e98a950b22 0x23341cb839d07d2) (w 0x964137888682cb 0x634469816504e6 0x231c2c8810b0372 0x297c0da8a9500fa)))) (q (q (q (w 0xe741cb89d30e22 0xfa444e883f0736 0x23342c180e1119a 0xfa444e839d072e) (w 0x10041e3851c82cb 0xe6e330883e8693 0x259c1ca89710305 0x21943f0439d8e3e)) (q (w 0x246c224807d119e 0xe641cb8919087a 0xfa444e81db1cf6 0x23140b2839b110e) (w 0xe5e0708ec682cb 0x3b2476a814d032d 0xadc5ce439983b2 0xb1a1cdc56b035a))) (q (q (w 0x22541cd824303aa 0x1a4c111439b8ad6 0x22c09d81808447 0x5940718d00878f) (w 0xf5c02b83c287d3 0x287469580b50042 0x111c04a8a1f1a6e 0x248400543c382ca)) (q (w 0x164619a857c8b07 0x2fc42084e31d31 0x25e4635869b030a 0x28c0708e050496) (w 0x81c513856b0bee 0x1be40e983390402 0x1d9c2c1800b0a42 0x28e3cd836b1182))))) (q (q (q (q (w 0x6160bf89250721 0x65c507830f01c2 0x51c0a181290e6e 0xe141c380a30582) (w 0x1e6c1b5816702d2 0x2352051c1470252 0x2dea0b3c803157e 0x18c44c641698516)) (q (w 0x1a520cbc6570caa 0x6620e9c27504f2 0x81e114821f0a8e 0x116c24081090a01) (w 0x11d43fc851c8497 0x138e23a83ac861f 0x54628f8c0702a1 0x2b7228ac5150add))) (q (q (w 0x1f443187371882 0x151e30c8d428a43 0x167203dc18900f5 0x8947538ca717e2) (w 0x17de24181988313 0x34422fdcad502fd 0x1ed4181899b009e 0x5944b387030ec6)) (q (w 0x18c62e088948c33 0x15ac44a840b0ab9 0xbfc180829f0372 0x316217fc697126a) (w 0x17da205c3ad0c86 0x1e822fbc4cf16be 0x14ac4e446618646 0x23f433088a28d8b)))) (q (q (q (w 0x179c31183f70d8a 0x198c30985a3098e 0x134c0ef845f08fe 0x13543218613086a) (w 0x1c5af83cb120e 0x120c4978458898f 0xe6a22cc56b001a 0x782163c2c71b76)) (q (w 0x89c1638701035a 0x102c1d18c69083e 0x1ebc2b587c108ee 0x133a0f0c4c708b2) (w 0xb1e321840b08ee 0x1ebc20f8e8103c1 0x1164163856b0bce 0x25cc69141e1898e))) (q (q (w 0x32a454789a718d6 0x3a1c10580a70817 0x29fc380800f0736 0x82e02f8a270ad6) (w 0x254131897d1629 0xbc44af8e8b1d7a 0x15740dc862b16ae 0x82c0d682b7177e)) (q (w 0x289c2f381e100be 0x188c212805d11d6 0x1ac11382210452 0x131c22c819900ce) (w 0xb1c634820f0752 0x205c00740678ad6 0x17a035c56b15fa 0x7e40fe80a70816))))))) (q (q (q (q (q (q (w 0x15ac53f800f0c62 0x329456288b6814f 0x78438d8e7283c3 0x17c65a8e8b0cda) (w 0x2e742ae85a302f2 0x117c05381ad0ab2 0x179c212806b0f82 0x23ac2eb8a270bbe)) (q (w 0x101411382210452 0x83c0068a7b00ba 0x19c2b582c718d2 0x17dc241804c80bb) (w 0x131c033805d0332 0x1362b582c718d2 0x1f142bd8a7908a5 0x131c1638c69009a))) (q (q (w 0x39341f5404d8ad6 0x229461c405d91be 0x254130818f0c96 0x28c44ec8d7b0b6a) (w 0x9fc6cd806782ca 0x1a12035c05d07d6 0x29e0b28093011a 0x594116805513e9)) (q (w 0x23c12c861882f3 0x3ec3888d7b16f6 0x135c31d841283c3 0x1db42b089b707b2) (w 0x14ac35e8923140a 0x37940bf420b82ca 0x2ce2110c1650306 0x136c0278137003a)))) (q (q (q (w 0x1e243888a5f036a 0x160a163c16508ce 0x156c48c42f18b56 0x3914439439b8a1a) (w 0x1c421d4c18f032a 0x10a456840db81b6 0x102e26f8562880b 0x11141e389f5089d)) (q (w 0x25e44a98cd70d36 0x5941dd441f82ca 0x10966a288a08777 0x1d8c03e81290311) (w 0x149437344298f6a 0xc41e5843488ef 0x39ec63e44c7898e 0xe1c10f88248a1b))) (q (q (w 0x3a9c4378cb28abb 0x15ac0348c548b07 0x19ea034c2291032 0x213470381810d76) (w 0x2f9c20c86148bef 0x381c43b85f702c6 0x7c435e8a050d6a 0x1c5468e882f15ae)) (q (w 0x8e442681811246 0x248c38a8d1d0bee 0x2b420b1c84d0302 0x21dc02544198a82) (w 0xaa4417884d1206 0x5940a68145117e 0x94c552404b9156 0x17de06580c50012))))) (q (q (q (q (w 0x14bc3f6835511bd 0x1c544918cf100fa 0xbb40fd863f0f7e 0x7ee18883170632) (w 0x161c0fd85f7144d 0x33406580c50252 0x20bc0a688bf109a 0x391c67841fb828a)) (q (w 0x1a6c152822f03e2 0x1f2c3278419040a 0x240c43b897914be 0x150441788bf109a) (w 0x4a405781fb02ca 0x24520fdc145029a 0x6f462783251d96 0x14447686850d1a))) (q (q (w 0x297c678876301ee 0xde41ba8b07101e 0x1f2c52e869b0d2e 0x2bc154897913a6) (w 0x314094890310ee 0x53445f884d019a 0x22ac4878145105e 0x7920a2c16503f6)) (q (w 0x24411141bd818a 0x27b446f8e610116 0x23b407d87630d7e 0x141c43b80af037a) (w 0x7ec455884d0252 0x4a47778165028a 0x27fc0254145909a 0x12e0a280cb018a)))) (q (q (q (w 0x237a065c4c90289 0x32c0258a27045a 0x3642025c84d0252 0x1a741c9839103e2) (w 0x107446f40cb8e3e 0x18ac25783ad07a2 0x404063880f0b0e 0x149455e89030af6)) (q (w 0x594242804b0a3a 0x3bc7468e84828b 0x3be0a288ed0096 0x6f60b2808114b5) (w 0x49c10082471ca5 0x10c05580a50cb2 0x35c0de87ed030e 0x135c03e8c75093e))) (q (q (w 0x1c4452f869b087e 0x21dc4bc874519ae 0x12b445f85251206 0x23b442680fb109a) (w 0x12c55e851d028a 0x29645580ef090a 0x147429283730711 0x23b445f84850096)) (q (w 0x19e2055c915028a 0x161c1b9862b1b0a 0x2aa077c4850586 0x22fa052c8ab014a) (w 0x12c28e852501de 0xda2052c485014a 0x242d884b10baa 0x12c2428523014a)))))) (q (q (q (q (q (w 0x1e3c2d940a5801a 0x2e2421989528157 0x3ac3888e8d01df 0x1f2a093c8ed101e) (w 0x51645f854118ea 0x18141828c331411 0x3040c381550a7a 0xad4004800d1856)) (q (w 0x32a463641bd8096 0x237c48789790e8e 0x282469d41118222 0x32cc04281111ca6) (w 0xa7c0a281bd0fda 0x237c004800d1856 0x44642682b511da 0x1814696833d1229))) (q (q (w 0x5541b985250a7a 0x2e646fa882f030e 0x39cc5098d7b0e16 0x12c4268111144e) (w 0x3461580c1053e 0xad405288bf0012 0xa0c143899e8223 0xdcc36483b30a36)) (q (w 0x1fb442680fb010a 0x237c45f890310ee 0x20ba0a2c1651156 0x6f60c38155939a) (w 0x474021817502a9 0x30ac060829f037a 0x3ec4268009001a 0x22ac45f8145109a)))) (q (q (q (w 0xb2417082cf01ba 0x10e4768111014a 0x14742928e8d0abd 0x33c02584b50eda) (w 0x140461840438086 0x34615804b0086 0x15ba021c0cf0012 0x2af454180091856)) (q (w 0x10c02580cf001a 0xc64629839081bb 0x16542a284ab0cd6 0x1b4413589150372) (w 0x149414f882f184e 0x4462b6836b1156 0x34d430281271099 0x21f4088855d02d6))) (q (q (w 0x37a088cabd17f2 0x476513884d1ce6 0x2a0c06080a50222 0x237c15f88ab0572) (w 0x33c02180dd11da 0x12c004800d1856 0x24112811c8013 0x23b402182bf1156)) (q (w 0x31d40b1400981ba 0x3a543b28654801b 0x11dc48a40c1922a 0x2a0c25785a481bb) (w 0xae400480cf014a 0x2522088c04b06c6 0x14041258369041e 0x47612988df0096))))) (q (q (q (q (w 0x203c06980dd1505 0x23b407d85551156 0x21342da80e1023a 0x25e434d84b50eda) (w 0x37602587eb11be 0x22aa08ec65f0a39 0xd0406041458f6a 0x2941c58ebf0632)) (q (w 0x32402081ab035a 0x35ec5cc84b50f62 0x4447398555101e 0x23b45ea8a27109a) (w 0x25e434d80dd0902 0x512020c04b11be 0x23b40648111166a 0x25e434d80dd0902))) (q (q (w 0x3065138e73109a 0x1040608c971ca5 0x22020c04b17aa 0x44402080cf023a) (w 0x10c004c0a50096 0x213409388de8083 0xee436b87448087 0x1b6474181c90882)) (q (w 0x24407786910d26 0x16d452f87110272 0x7ac0b289790e8e 0x274c4f586970606) (w 0x237c4818877015e 0x29400488bf0552 0x30642688ed01f6 0x3fc064c0d30d05)))) (q (q (q (w 0x10402180c11156 0x1041f18d248183 0x22fc25a87150182 0x3a44c540dd8012) (w 0x446455884d101e 0x34406b8df5105d 0x37445582a90222 0x22fc0258a130e16)) (q (w 0x10442680a50012 0x1ed2004c0c10902 0x34a020c1ef124a 0x12e34180ff0586) (w 0x26da052c2510d05 0x2afc060c9230eda 0x203c05288ed1d1a 0x213400488f90096))) (q (q (w 0x17940d0820a8097 0x2b3436d87930f56 0x136c26b87b3081a 0x1db4701855f0a9a) (w 0x1af44918a21140a 0x3ec47c89030ec6 0x240b2864711da 0x296426804b1156)) (q (w 0x3a5445580c10ec5 0x2447c88ed014a 0x5fa052c04b109a 0x1fc22b40c18182) (w 0x1c9c4fa874b078e 0x1fe0b28527089e 0x34600489f911f1 0x24ac06ec101099d)))))))) (q (q (q (q (q (q (w 0x29424180d109aa 0x2884206851081a3 0x1a9c2a686bd106e 0x139c275852b02fe) (w 0x133c0708101101e 0x23e448180af09aa 0x29424184b3109a 0x3a406041118012)) (q (w 0x203c27c80dc823b 0x120c0688111023a 0x23e402588ab014a 0x1a2a025c84d0012) (w 0x59400240a582ca 0x3460b28690800b 0x155a088c1650d25 0x594393411d82ca))) (q (q (w 0x5160b283a0824f 0x1cb20aac16510cd 0x594365417582ca 0x6f60b286848343) (w 0x295a0e4c1650d11 0x59456641eb82ca 0x8160b2887883f7 0x2faa105c165156d)) (q (w 0x5945f1422382ca 0x70e0b281c2848f 0x2c3a128c1651615 0x5946aa42b582ca) (w 0xafe0b2838e8573 0x2f22161c165086d 0x5944fa42c982ca 0xa860b282a085c3)))) (q (q (q (w 0x14ca0ddc1650375 0x5940a042ed82ca 0xc160b284128283 0x375a158c1650561) (w 0x59461c432582ca 0xd560b28bd08683 0x5a1bac1651ba9 0x594751401782ca)) (q (w 0xe260b28d8086f3 0x25a1c7c1651d05 0x594474409782ca 0xb660b282d88743) (w 0x3b921d9c1651db5 0x594771441382ca 0x20e0b280828833 0xcfa20ac1650829))) (q (q (w 0x5945da433f82ca 0x2060b28080883b 0x38a20b8c16502e1 0x594227443382ca) (w 0x47e0b2811e886f 0x11ca1f8c16507e1 0x28c42f416582ca 0x1dd4027817e8147)) (q (w 0x1c7c4b386b1002e 0x203c2af8a690ef2 0x41429283ab1156 0x147455e80e10216) (w 0x11fc43b89030af6 0xeae3a984d50012 0x1db4089815f0abd 0x2c1c35f89230d5e))))) (q (q (q (q (w 0x44e19080e91132 0x57e160810b062d 0x203c3e18db50939 0x4a40a5882f0226) (w 0x22ac3a984d50756 0x213423f8a9702be 0x44c682876a8227 0xf3a089c00908fe)) (q (w 0x2a720afc4d1009a 0xfdc1fc81fb0452 0x240c5098acf140a 0x27e4295864708be) (w 0x1dac0af83d10d06 0x133c24188df11f2 0xb842da415f8226 0x289c42689fb17d2))) (q (q (w 0x33845f3843112d6 0x27e41cd83fb0a56 0x237c47c88771206 0x25e43aa8747121e) (w 0x35ec38f8a13140a 0x1c8c01a88ab0226 0x117c0af84c710ea 0x2d2426884cf0762)) (q (w 0xe720afc11311f2 0x6e4426815f01c2 0x35ec0af80e10602 0x3b720fdc9d30d2e) (w 0x18340de852b06d6 0x1c4409481370122 0x23e443b890302fe 0x1a6c42688df01c2)))) (q (q (q (w 0x1c7c5098a0512f2 0x1dac02481131af6 0x44e0af8101020a 0x7ec0898321101d) (w 0x16d442641139156 0x44c513815f01c2 0x3acc426411391be 0x3840898975144e)) (q (w 0x6c42ae411382be 0x7ee26f89bc82bf 0x6041cdce1b0725 0x35ec34d871f0dda) (w 0x2ec442843ab92f2 0xaac18143f99b36 0xb7c11a898c87f7 0x1e843c88b7b088a))) (q (q (w 0x147216fceeb12ae 0x5242bf444f88fe 0x1d9c1ac831088af 0x1b5c1c744738582) (w 0xf4c2088a5888ef 0x121611788928907 0x2dec1c0832f0d19 0x12d438a8be5145a)) (q (w 0x139e04d8864895f 0x1c541c88aa706a1 0x60435e89230e16 0xee43cf832489d7) (w 0xec3b5451b9012 0x61c090812501ae 0x1f2c17b8a5e8243 0x12fc545855e824b)))))) (q (q (q (q (q (w 0x1c5438e89f31372 0x15062b587c08a67 0x8da2aac44700c5 0x89c6ff42378772) (w 0x15764f083948aaf 0x39e416b83dd13b9 0x1c543b68393072a 0x8961128a268adf)) (q (w 0x7ba08cc119187d 0x1f322d2ca871356 0x1ecc221805308da 0x25e43aa88611d6e) (w 0x24409b811088db 0x10541f4871114be 0x1a6c1e38857114a 0x103c3a2441592f2))) (q (q (w 0x25e43a384410872 0x60404884648bcb 0x17de390815488cb 0x18042ff823b0add) (w 0x9cc5f78c0c8477 0x38e07180d08bff 0x289a302c0e7023d 0x1fc232460d9452)) (q (w 0x10da03fca5f0302 0x10e400e83d5037a 0xf1c09b850b1232 0x142e0e486aa88cb) (w 0xb8420f84e502a9 0x107e4bc869b078e 0x1104222844700fd 0x1fe4bc87550d36)))) (q (q (q (w 0xdb41b781e90519 0x7a60f78b23132e 0x3112311c22d144d 0xd046bd463183be) (w 0x118e23184c68c77 0x196602684cb0869 0xeb2330c2330c29 0x100c2bf4663878a)) (q (w 0x19b61d7879c8807 0x1e7423f8baf075d 0x9c4100823c8d0b 0x364172420184de) (w 0x36603882cd02ee 0x4640ed828f064d 0x8f634a817482ef 0x38ba147c10103c9))) (q (q (w 0x11e426783ad019a 0x289a06bc10101ae 0xb2c1b342cd852e 0xb9613f863a8597) (w 0x110e52f8b8d0885 0x11e6052873907fd 0xe3c26083d30ac5 0xe3a31dc535057e)) (q (w 0x24412346898222 0x1a4656588268d17 0x1a4e07984b903d5 0x289a353c0e10625) (w 0x329c51346ab8522 0x1b165518a268d77 0x1b1e434816511ed 0x374c181829f09e1))))) (w 0x3bc38844f18382 0x1df 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,1805962143481282566),(4,131956093378672),(5,98967590600839),(6,8855274910680699600910),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,435608955238972847604334823372807269957642),(17,1277980),(18,1950106471165779999),(19,7505368117057444026126415715549268),(20,986406528108871734),(21,131956563484842),(31,1117019715275235442),(32,4464503911994332798990),(33,131955757875312),(34,511804786775564539324151757568452537450530),(37,1080944732324888602),(38,127008022642802),(44,2332719768173730046861926101008415),(45,544759510679549847462585991314),(46,1117024661197668399),(47,15503081502),(49,8080619704192298377230),(50,1116995523670392952),(51,819698566112337951),(52,1080990916712423538),(53,1117024661197955119),(54,131953543487632),(55,409868251980759066),(57,102816082485383),(58,72845455256526777952116872),(59,119309226369078),(60,644047735284293654),(61,515044717315587318310809714824),(63,2332724719933850299396277808652314),(64,117578587760863920896786449),(65,450385803542257681),(67,9187564043223227007144),(75,193132550029904561722414415878),(80,1121499123901980838),(81,842273747042017394),(82,1787947744971800582),(83,14351922699557398528015),(84,7583948829),(85,15053047625036465766440),(88,409871550515503126),(89,86448526675474818955157523),(95,1753174),(96,409875946682925078),(97,8080493645739030790198),(100,1080964527829491862),(101,1072090532096617398152890515498),(104,1823976541990764550),(105,1121496924475826326),(106,856757880895007686586643243027),(107,4462664967887481000125215976611985),(108,4462590679998852837931399955751051),(109,12322933995829931008014),(110,972895731106128019),(111,47832447049742),(113,122404993754203550075928582),(119,396364601266266134),(122,8154429270511741804690),(126,1515580),(135,9187455941986816770182),(136,1841990940500246534),(137,1080982120619196528),(138,7584055355),(139,8338914727845095194738),(140,1040432131384664214),(141,9150621008333282427014),(142,123623216985037856336625674),(143,2028461336663004930983957629059078),(144,4868313150589752855071399657685104),(145,508955141706547247),(146,2213875032562933686298),(147,1787984033285242952),(149,1040434330005020807),(150,265743168031678486),(153,136353804386393),(159,23878351220449002249248790),(160,222846737750257574251306500102),(162,1805998431794724936),(168,8117553791813754781834),(170,1747451636638908488),(171,117657945448526),(172,1121522765482598514),(174,9187446939189165613191),(175,842273197487530099),(176,93468018745393),(177,8855139778501279957006),(178,282281462117727569246540783638),(179,10552501464050239266842),(180,7583760401),(182,15089981642828597755938),(184,2454429083796157685604828032860194),(185,15975704552955713871886),(186,1837523629186318408),(187,8523220017002956595339),(188,963141228878316783730038136855),(189,119859250315291),(191,157232243359766),(192,157232243359758),(193,157232243326990),(194,270246766048395286),(196,102816082509966),(197,542273958972736937284570701847),(198,126456119214201),(203,511804786755282129721090455014657052999714),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,111234457600773039487164461),(208,1769969634775760968),(209,14905419600110310195234),(210,102816619053134),(211,95117554827398),(212,99515601338502),(215,1080966169043075119),(217,9187523502030688821363),(218,47834259308566),(219,23757373539),(221,14351832620417824284678),(222,1751918947952836614),(225,255045873156951779398740230154),(226,1666447868724928562),(227,1121523315976298665),(228,1769933346462318598),(229,10847144912192706764806),(232,1116995523670302840),(233,15089887040847741313058),(235,1040455772226789511),(240,34457595853725325345546271),(241,66528037437487),(242,1035946121862733938),(244,435612939698086789559169020407341461553168),(245,1012735900393213761052850970642),(246,846853145309220565352855535686),(247,175929981108279),(249,66528171884636),(253,3800421135785612533785),(255,62478746290117686690466502209677361206),(256,833264898855452814),(257,1585382527622651996),(258,465561775549399985527666119131376627499039),(259,6899911046515599401106),(260,8597025012095827361942),(261,6774572422831445352318307389734982),(262,8523238035801190350995),(264,66528037494839),(265,1342097980676988938),(266,1342104577746755594),(267,8486344547104082747565),(268,96218878451851),(270,93468958605373),(272,122414291183444772698447894),(273,14942272545964605792262),(274,12550758446),(277,7932937721842857205875),(278,43433863667738),(283,463918595677175822),(285,68462706006797076615653577884627763234),(286,247613398103517349159771635746),(287,842273745968218226),(288,136349643120670),(289,124258371403944),(291,15089702383366206349318),(292,13557440685),(293,8080642278821660410003),(295,1085494518957351078),(296,4132561611054912176172),(298,9150602976892342558834),(302,1360149213027319846),(306,2434171436923296868801944423374882),(308,981886976502521882),(320,131956025802833),(326,2271877479334687806636249575604240),(327,1035946122064060530),(330,1085466478256726191),(332,3247018815222519611406),(333,8892371075658583056529),(336,247605841542286926641138581510),(342,11289668611578937106450),(343,11289920813158069854226),(344,34456525915544701768908806),(346,222657816272968),(347,100617462112370),(348,411077715827796721407849408258558233034758),(349,102816485367922),(350,6863013050369298194547),(351,224307083714632),(352,102816619585650),(353,8276050093369653776255705552617482),(354,102816350888050),(355,284757040001736913736708644886),(356,14942074387581001416719),(357,465521978768795551508016021619),(358,132503030603822),(361,2312442301262406305528384630046738),(362,102266997989527),(364,386577386038335467288713041540026365878298),(365,33853944681719847845167138),(366,117277610963816738579562513),(367,2454448891441507465465813694431263),(368,14351814606019314769930),(369,193519952715793),(370,4169414546461900922894),(371,3247018815225808019478),(373,1085494518957334663),(374,1837523629790265373),(376,1121499123834781831),(383,127247965455200005283831830),(386,940869492838178916226250186824),(387,131956563468427),(391,1035948325248606362),(393,15791237168294584082458),(398,1049459124130234482),(402,1825612476385536330874805383479311),(403,96768768655499),(415,53171148218447224378777975823697911814),(416,130869909538296972991258638),(417,100617059360889),(418,1117024661197414430),(420,66499000721094423130357898),(421,8080642278820318175346),(423,7785513020),(425,1950152650922614810),(426,1837523629521862681),(427,126037084249175721389563930),(428,6936818045460558168178),(430,8080525187430506422427),(442,16616546745664767841152857628687286278),(443,8892371076209278574706),(444,30226060341671993282936863),(445,6937391256114866212516770131591240),(446,483384),(452,297135835857889432578000748568),(455,1837523629521952844),(459,1040432130980995095),(460,8338914712451731021991),(461,96725207668329623993933838),(462,15975668589030484992022),(464,130869909677909112067997727),(467,8043618185728982695958),(468,1612415116274950179),(469,265738769448296462),(470,14228750536),(471,119311441690777),(473,1837662168725258319),(477,2028456387322359838346022978994186),(479,12027664488512367419398),(480,846849518089030855946956030024),(481,2292172283451744102246786865053727),(483,1288079526508879883),(495,127243279833567804797796360),(496,1044962122311319761),(497,21476352059),(498,75264487744112170787610739),(499,1040432681274695731),(500,15089589791725851959306),(501,7583760431),(502,7583784977),(503,2914918868503522131982),(504,124523639515342451184828441),(505,1040432131049119801),(506,1441254696841199672),(508,9150404766275492872222),(509,11437499269896189689875),(510,1486230763086635018),(511,1486237360156401674),(513,8080597252170094690443),(514,824191721117311002),(517,193519885615129),(521,123323420558927864206188573),(522,6715024713830700933145),(523,33853944758281041174921250),(524,86744117320527988788535322),(525,129757540212911),(526,143617366974359995321851920390),(527,20106601902536183983818464085584109591),(528,13872496542763081728041),(529,1342132616232787978),(530,6863017558367844589683),(532,10552379879505288159263),(533,117659959230487),(534,827030392408698227366784393233),(535,66526628241468),(537,3689767689093768347682),(538,127006881923186),(539,1747451637243011144),(540,1504246261309063182),(541,1504246261309030414),(542,1504245711217672206),(545,7969961764346052993050),(549,1414180314733232159),(551,990912328974418034),(553,1017933926738837618),(554,50032745373715),(555,986399382491603083),(556,9150625510281226272882),(557,1035946124077547667),(560,69520134538887693346340978),(561,1040451375119589511),(562,454664764135694342648345186766440924176411),(564,1085494518487900274),(565,2332724718724998253256490438705158),(566,539776617103398464414051065862),(567,12470404365078758055954),(568,136903762043084),(569,846779546632380530),(571,1010260021052575824295135666246),(572,27203635184217025241235462),(573,120410819158130),(574,351311560481882126),(575,120410953375858),(577,2028471242300673572443619741220870),(578,2312442300053332911963914759372818),(579,15385098017863092363295),(580,14832836817),(581,981901281160478835),(582,1548344),(583,819734300642762767),(584,15090877859154511593506),(587,7933045790085596438542),(589,1116971880478400527),(590,5906038813),(591,121510733349021),(592,7583785007),(593,102266795655222),(594,8375790184001080483991),(595,50031738740750),(598,136903761952921),(599,1747463182584512546),(600,124258908258418),(602,413),(605,1017924578943811722),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,63777848918072),(611,127008022519922),(612,127003996086386),(620,8523413677836462268531),(624,1121524412602171542),(625,986406530055766216),(627,1085463728604979335),(629,453136230334256658252011094030),(630,247606446115881701447854997514),(632,7261870192064704909931283600498710),(633,968391028141899890),(635,124829560836968210466332689),(637,833192321423163406),(638,1080990916712718450),(639,98968060395688),(640,8523382168583801094294),(641,842273747646120104),(642,74961444141521928932933688),(644,50033617788953),(645,212942008510136900825406062598),(646,360331405596942367),(647,6368961371981019515980956003868718),(648,1558296054712582170),(649,132502896615590),(650,8154447287109207810198),(651,6899906535768945041562),(653,3813583975953095399874167421898407295639011343),(656,80273610948623),(660,129757875617906),(663,96218878451854),(665,11843796068308227907606),(667,15089981642829000548386),(671,136347294523470),(672,8523341620242357043314),(673,508966137695428655),(675,8486321985116822626319),(676,1585403418746421335),(677,1504245711217238030),(678,414375148263784470),(679,12618090910408166268998),(680,986391134678147211),(681,1288079525166702614),(682,8080619722334240235534),(683,129757070352523),(684,136905640812658),(686,544999332492279856),(687,23623073880),(688,23623073872),(689,23623041104),(691,23757471843),(692,120410617757789),(693,15504007282),(694,15436898419),(695,8356649896469945385711592433614882),(700,8523238036351483216022),(701,986406526230118514),(702,98967590625448),(703,986399382491603098),(705,8043622685486292820083),(707,134154512908402),(712,6826119560573819879577),(715,69822218379288214724108314),(717,132505379938449),(718,810744151738220686),(720,1040455772025577647),(722,4464630012784167804954),(725,1121499123834855559),(726,8080516178031825715357),(727,828762948562706567),(728,842271545871089778),(729,13282160193960348811304),(730,43433863667734),(731,891425031574052344718489354278),(732,129754184671371),(737,1121530463204868153),(738,2312442299146564760276648040136722),(739,50033618018335),(740,124808731189362),(741,1117020816129196200),(742,986406529451376754),(743,8523382168582190710898),(744,1017933926604423282),(745,9150666051479267631279),(754,5302231054),(756,1116958681439920150),(757,112713499369645),(758,1117016966630621298),(759,131957301805228),(761,6973711529761297465501),(763,1472732059369308232),(764,66528037503032),(765,2213875024314985824278),(767,1000325373997896039789326901282),(769,115459191160925),(770,247614909260620719114252640266),(774,1044962120432017454),(776,7708172338654832168940892412338207),(777,127558852591730),(778,33853944681719847509622818),(780,8782565635006407006921443971874822),(782,6899906535768945041547),(783,100059182391311),(784,124259109585010),(785,95662813470746),(786,8523377665534265466995),(787,986407080079966322),(788,972895729294139506),(792,1040455773166428295),(797,123323421648806121728303126),(798,131953609809974),(799,98967590600871),(800,72844680538322124993282214),(801,127008157302898),(802,136355885252788),(805,30239791308823),(807,32989308600346),(812,1040449725583900786),(813,990912325082046578),(814,13872496542763753201751),(815,134705007009907),(816,33853944681719847442513954),(817,1040449725651321031),(822,8080642290365123182706),(825,72544072559046332404588658),(830,15168037003),(831,513460389258977294),(834,8744743097464490475634),(835,1666398390298755122),(836,247614909666638241569009909766),(837,123615579906890551015989263),(838,14315123789751604543522),(839,175934411235384),(840,981870486714253360),(841,8296332498741585417643786171047959),(842,15089887040847405711394),(843,3449143),(844,508966136822857775),(845,3514655),(846,3547451),(847,1121523315976626377),(849,8892240471270127689898),(850,837768498281513018),(851,15791237118816493453335),(852,8043618185727237677083),(853,132503030833198),(854,6863013045421294633075),(855,3449113),(856,3547417),(857,1035948325248360595),(858,3416349),(859,1121520564580032626),(860,6899902034917157068915),(861,842268248410013742),(865,614054529363309102598229131288),(866,1121523314097201198),(867,569518308734706944349917405206),(868,270242368001851406),(871,3187043),(873,3186983),(875,1504253408134668358),(878,3186987),(881,3350827),(882,1117016964818419826),(883,193522167414871),(884,463901001343385614),(886,3547439),(887,1666395090622799925),(888,3186995),(890,136354072559709),(891,3350835),(897,3547447),(899,3350841),(900,3383611),(901,3416379),(902,698121168188039223),(904,2080555022),(911,3547457),(912,3187015),(913,896319142465953906),(914,3219787),(916,3318091),(917,120960977617101),(919,3318099),(921,116010826260627),(922,3187019),(923,80273610948638),(925,132502896468107),(927,136355885252793),(928,1035946675981140168),(930,753744),(931,3514703),(934,3187027),(936,1044962121505898610),(938,3514715),(941,3514711),(945,1288077325875011610),(947,842274297670066290),(949,1080944184179867760),(957,1099002566443196530),(960,61146921975065661993044060364001869858),(961,100616656593031),(962,1080988170014261420),(968,4026990623),(970,968374537145409671),(972,13208337187768711716937),(973,846779546565165170),(974,986407080079573106),(975,12618090908207934595091),(977,3416435),(978,3449203),(979,63779392602162),(982,842274297670320242),(983,131951194357894),(986,1288077325875011598),(987,846779546565189746),(988,3506207),(989,1098993770350174322),(991,175925820325917),(993,9187464955233519591538),(995,1288079525166702606),(996,282280554095039643588122443794),(997,32989308665882),(999,4026982425),(1000,8080642281020750618738),(1001,1842027227269890082),(1010,132505849667754),(1013,102816283836462),(1015,1017916332539568242),(1017,986391135013462130),(1019,193522167373904),(1026,118210990121095),(1032,1017933924859535474),(1035,1121520564311597170),(1036,127007150391410),(1037,968374537346556018),(1042,6936818044912748806259),(1044,134155922456690),(1045,1017933924591100018),(1046,968375087236538482),(1048,7785363769252576936051),(1049,1116972981198831730),(1052,990912328974811250),(1063,127243907139973097386860582),(1065,1711434386572542012),(1066,11437526317883373985814),(1068,819735405792378934),(1070,837749804301860922),(1071,842273747041992818),(1073,80273610948686),(1077,981864992377716826),(1082,118761685377159),(1085,127007687327858),(1086,131956563468463),(1088,508963937866702896),(1090,252227969492369422),(1092,4243160997508596097038),(1093,8120918103),(1094,8523413693229625106605),(1095,15089945614031377539106),(1096,2066283055127776673814),(1098,127558852329586),(1099,6899902032168378056819),(1104,6863017558368784269427),(1110,981904029939548275),(1114,1117010367815032890),(1136,8080637785666051260531),(1138,990912329042026610),(1139,1666451723256750181),(1143,986406526431354994),(1149,1017931725836279922),(1163,6899870498173819601010),(1166,21475319864),(1167,3383655),(1168,1121499123834757255),(1169,3383583),(1171,265739867886141454),(1172,544999333566054455),(1176,252227969492402190),(1177,396360199998488593),(1178,3449209),(1179,986391135013396594),(1180,950359589014364275),(1182,3383599),(1183,3088737),(1184,544999332492476472),(1185,193519952723999),(1186,30225064172451068555624458),(1189,571996609764109550677930729494),(1190,16106790942),(1191,396360749754302486),(1193,720976),(1194,3481959),(1195,66528238829624),(1196,1040449172807925874),(1197,270242369075757094),(1198,66526627987487),(1201,1117012560395837527),(1202,14020043469356679004211),(1203,3547423),(1206,11142297321521979711530),(1207,571994192503022884788084400151),(1209,68311761801783068609339406),(1210,1080966727188471920),(1211,175929444204591),(1212,428),(1213,65289927196911817687482483),(1215,131953878302778),(1216,11806898094157930905656),(1219,1040450275608043655),(1220,117270269065076169429549090),(1222,277330306866150144393750085666),(1223,175934410260526),(1224,1044962120431952007),(1227,1396182408629731366),(1228,131953609867318),(1229,11437373169657520111647),(1230,972895730502393991),(1233,1080963976328511545),(1234,767611684168065468537604784168),(1238,32439351525418),(1239,1044962122311065775),(1240,66528171720760),(1241,59378997092381),(1242,1040428282691068039),(1243,23623065688),(1244,3514721),(1247,3481935),(1248,63777781809200),(1249,544998782937727005),(1251,3383643),(1255,8080583733673087180858),(1257,420),(1260,3481903),(1261,270242369075724302),(1263,3383607),(1265,517946396499173398),(1266,247724370334785558),(1267,85222285762590),(1269,30790016974870),(1270,3449175),(1272,1504264403250921486),(1273,3383639),(1276,745560),(1277,463901001410535438),(1280,1117010367546597430),(1282,3416445),(1289,416),(1290,109413756493959),(1292,193521630543951),(1293,3383631),(1296,3416411),(1298,2914918868504595914774),(1299,1425454),(1300,1044962120432017583),(1301,1040432130981970062),(1302,491568),(1304,424),(1305,21475319856),(1308,2914801762269296582678),(1310,100957481194278136622710854),(1311,842274297670213779),(1312,3481969),(1314,120960977428619),(1315,72846304000435343800713352),(1319,3383667),(1321,3039543),(1322,102816753819802),(1324,2028471242300489109506482273075206),(1327,2080587798),(1329,828762947891413043),(1330,986400482137440410),(1332,136349642858551),(1333,118207567044679),(1335,8855405529915917942896),(1336,1022419930287661190),(1337,13208332681418425950255),(1338,102265051635847),(1341,15167873163),(1343,15167774859),(1344,96218408665131),(1345,990912328639144083),(1346,12618036865563303231567),(1348,3959832618),(1349,120406858768467),(1351,131951059410991),(1352,1044962121572802695),(1354,3449191),(1359,1914056233065988110),(1361,1121523314097250473),(1367,1040455773166362759),(1370,842259452384034894),(1373,118211594494102),(1374,120410617782426),(1376,102816149790862),(1378,3394610782210705539086),(1380,100954161410866409458188302),(1381,5905973277),(1384,491576),(1388,544999332492312632),(1389,515043206896254627164032450700),(1390,95662813470735),(1391,126449676247070),(1393,26106183779),(1394,67133518578307852587661242631723483170),(1395,91284893901607603404111910),(1398,131956563747018),(1400,100953275899579284265820174),(1404,193522167308361),(1405,1657386792527913033),(1406,1121523315976364201),(1408,792729753094414482),(1409,1040450275608289415),(1410,1657386792527921231),(1414,1085494518957400233),(1416,8117553796211801292946),(1417,544998783005163580),(1419,50031738740758),(1421,6107537434),(1423,1085468127255675049),(1425,8120623152),(1426,108202698242195238399959087),(1427,26391433527334),(1428,8486331036855090659496),(1429,119861063278730),(1430,414381199336103967),(1431,369),(1432,255041945181199821217651351566),(1433,127008761258150),(1437,120402764980251),(1441,4169319985712931717134),(1443,118761685926023),(1450,66528037232687),(1451,136355885252797),(1453,7583793199),(1454,517946946456313882),(1455,1040450275608019079),(1458,132506319544525),(1459,842273746773524627),(1460,23623041053),(1461,63777849147452),(1462,10552519497138366046230),(1465,100063678767134),(1466,1085470326144606353),(1468,103366643654795),(1469,458800),(1471,7584022607),(1472,1288072927291629590),(1473,101167351849095),(1474,96768432914478),(1475,136354006221005),(1476,48384350666774),(1480,29058629680),(1483,277330306866150144393750110242),(1485,1288072926217814033),(1488,1121523315238314134),(1490,8855225379884650250379),(1494,15839084643),(1505,544998782736498744),(1506,102815679758382),(1511,4169319978016350322705),(1513,136351656902713),(1515,136354072821790),(1519,96768768483467),(1520,100953275899617767240359950),(1522,21475827765),(1523,208928684867637),(1524,14315123789751940145186),(1527,14905419600110645796898),(1528,102816485294234),(1532,103366643802266),(1537,23576857725373137717157894),(1538,124807925784691),(1540,1017933376177651850),(1541,1017933375103950986),(1542,1040432681274703918),(1546,1040428282691272873),(1547,103366643761299),(1548,9187446931491174793366),(1549,1116991675178483832),(1550,1121523865061097589),(1552,1441278886633414716),(1554,100616656707630),(1555,103915862761628),(1556,842273747645841542),(1557,98416425255046),(1559,1035946125889290383),(1560,1035946125889290374),(1561,96218878623889),(1567,1040432681274695830),(1568,788210208669253766),(1569,8523413684433464967302),(1571,131957301944492),(1572,11031603344631304355874),(1573,1116994974383554617),(1578,1080988167933608090),(1583,968375087236817043),(1586,1558361475721682970),(1588,15168282794),(1589,9664061455),(1590,12322888959833724805134),(1592,74962256293718160435437736),(1593,226506979254320),(1594,1080966175620202523),(1596,132506319167658),(1597,103366643810479),(1598,12322785372643577421855),(1599,175932329885726),(1601,981870491076845706),(1603,98967590600734),(1604,85221816000646),(1605,193520154042445),(1607,792729752825946256),(1608,15168053418),(1612,8043600154838469697559),(1616,102816753819818),(1620,16107307089),(1622,1117012564556595289),(1625,9866182799),(1626,14631010397),(1634,96768768532615),(1636,132504708554922),(1637,132506319184045),(1638,120960977182859),(1641,124806650757288),(1643,753752),(1644,7870322672225898957079418149060642),(1647,14630494238),(1648,745552),(1651,14630387742),(1656,1288061931101593614),(1659,1116992770998689846),(1665,990912328102273181),(1666,120410617634955),(1667,1085463728873414798),(1668,6174662673),(1676,1771099123350428106766),(1678,1441283832623792176),(1681,8855419042361449373723),(1683,1040432681274720431),(1685,396360749754302478),(1686,66528171753532),(1687,111833718681875605451677746),(1688,8080516174183870578843),(1690,8375664084311025746090),(1696,98967590600782),(1697,1035927975088218151),(1703,837753101695549498),(1704,1035926881885814886),(1707,10588822941716789379103),(1713,175929444237359),(1717,94911671369464737698267180),(1718,544997683292143633),(1719,287),(1722,126458535567499),(1723,483376),(1725,432),(1726,321),(1729,1040432681274515591),(1731,117277610963816737841471522),(1738,777516413887801487880154890284),(1739,556754126814246793268272292275443548389410),(1740,1040432681274704047),(1741,136351656124446),(1742,1666398390298886194),(1743,1010267275345448851108805279782),(1746,10551947481162623344671),(1749,1116992773615460380),(1753,6973711533059362496566),(1754,1117024661197946937),(1761,206716307021912),(1762,175929444130845),(1763,175929980952593),(1766,123616834470147793982201890),(1767,10469621821),(1769,108202661326189092844003375),(1772,842269349129715866),(1774,11142045110595588571147),(1775,1819486138248028170),(1779,175929981100087),(1784,132506319282349),(1787,824254950418817166),(1788,1121496924475957398),(1789,517964540790104090),(1792,828762946549137542),(1794,1022435325195247754),(1795,131951865233469),(1796,8855419025868774957083),(1802,11437499272096353927190),(1803,102815478431790),(1804,1288055334031802385),(1807,8043744286519219970071),(1809,119857237680263),(1810,1441283832623333423),(1811,986391133134307406),(1814,1121523313090437255),(1817,55315034689386229911437448),(1818,1044962121572728967),(1819,166029410197518),(1822,12765664863547799822362),(1823,131946630225967),(1828,851283145185796126),(1830,136351656296505),(1836,7583793169),(1837,193521630535759),(1838,102258474082319),(1841,136349643120718),(1844,136349911810141),(1845,10469744718),(1846,131951865233501),(1847,2312442300355490579888528234397719),(1848,34759975017706603835285526),(1849,131948911910927),(1850,986403780672282771),(1852,193521630511183),(1855,1085494515534741673),(1856,124258371461259),(1858,986372986695770134),(1861,12483526717),(1863,963872585039945786),(1866,1117024663345430617),(1867,968376736571383955),(1868,463919145969901590),(1874,8080646800015419990151),(1876,12322780866295170981919),(1877,842273747780182166),(1879,129756130787467),(1882,6936818045460960985222),(1883,14630494286),(1884,6936818045460759527558),(1888,115458788237401),(1889,1035883992542601231),(1892,124259512213643),(1894,203417369329699),(1895,1288072926217814023),(1897,1080966170586767418),(1900,6774572423738361095973112252006470),(1902,117279825469321911720181794),(1903,6368924221690545833409223779008552),(1904,136349642858526),(1909,8120885328),(1915,104576326557677776622018591),(1916,62129386946608),(1917,1121524412870746278),(1920,409860005442084886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2552012 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b42365c36f0725 0xcc466b89570ce2 0x1b3617f87708ce3 0x289a060c13d0181) (w 0xfd451344298852 0x6260c48a2687eb 0x1942347c68f1079 0x13f451346d1972e)) (q (w 0x2364430848289fb 0x740778cd712a6 0x12fc52f8711009e 0x120e5c489790eb6) (w 0x10da36dc4330f9d 0x153c1e9837b0e42 0x25e466b89530eb6 0x7b43a6815486f7))) (q (q (w 0x26fc36b8531088a 0x28c466b895313da 0x2b7c5c4443793a6 0x15c11b46eb8906) (w 0x2a14235808b0302 0x27b44df86d7088a 0x335c4a980f912ce 0x3a646bd89d31462)) (q (w 0xe3428746f98772 0x68c1b782dc8a1f 0x60c07c80d1037a 0x1de438f89671b8e) (w 0x24cc2b181350272 0x229424787dd0892 0x31c216ec89f10ae 0x3ec70a44d989b2)))) (q (q (q (w 0xee436b82048dfb 0x1daa102ca19088e 0x22d44fc47018012 0x22d437c4713916e) (w 0x20f445988b910b6 0x3e4088471b817e 0xb1c58d838f01e6 0x1be444f437b86f6)) (q (w 0x3ec45280fb10ae 0x85e14882168e43 0xa4634984771431 0x81223bc7210dd5) (w 0x2a3c1a046eb8752 0x2fba390cd7b144e 0x143c48e472781a2 0x1c2c25a87151aee))) (q (q (w 0x1d2e250872d9426 0x30fa347cde70d1d 0xcf46cc47538402 0x280416e88ae8eaf) (w 0x214216ec0bf1136 0x227a3acc8c3124e 0x238a0c5c0fb0316 0x21fc488876182ca)) (q (w 0xe3a3b2c48309ba 0x4443bf46938d26 0x370c48547758ace 0x76c08c87528eef) (w 0x1d1421885108233 0x38403e81188a23 0x1a6c52f81810ea7 0x41c4bd478992f2))))) (q (q (q (q (w 0x14ac4fc8d4f09aa 0x76c09e88c30e26 0x9cc1f947138f12 0x1c4c45b8d77123a) (w 0x107a1f9cd7b0e3e 0x22e4461889b15f2 0x107e4bc89b91916 0x2be4022c3810089)) (q (w 0x7bc3168be516f6 0x1aa442d8c4b1186 0x1c7c4bc89b9027a 0x1c4e25a87b11af6) (w 0x1a6c0c0852b0a21 0x1604389851192f2 0xfcc5098a210be2 0x10b626a842c8e27))) (q (q (w 0x7a40cb8e1f0892 0xaa40f7823513c6 0x228c1bc832315f2 0x21a447988b711fa) (w 0x17c42c083f30e26 0x25e44dc87470d36 0x1ec46bd87030e3e 0x5d20cbc253096a)) (q (w 0x10bc3e981e989ca 0xd0413c852b13f2 0x22e44618c8b15f2 0x25e44dc869b0f8e) (w 0x65c51380951c6e 0x72a11acd7b0dda 0x16cc317836d1252 0x1e3c0ba8be90daa)))) (q (q (q (w 0x7c08881bd0392 0x8475443f384f2 0x2b9439480d107fe 0x861f98263069a) (w 0x4e409a827904ea 0x17941168b6d0736 0x23cc45b88fd15f2 0x289c04a8e37046a)) (q (w 0x26e438f86ed032e 0x35ec3d1869b0e8e 0x17c42c08a1312f2 0x13416a86e4832f) (w 0xbac1e642358ad6 0xddc2d08b33046a 0x217211ac56b03b6 0x19f417588b508b2))) (q (q (w 0x25e44dc813d136e 0x288428881970ad6 0x13445a42d59426 0x16d46d280e113f2) (w 0x25e434d82d5144e 0xad42ff4197832e 0x2f9418c88a305ab 0x1e440f7895d15f2)) (q (w 0x35dc1b989b90e3e 0x22dc47e89791af6 0x65e0cb886911e6 0x165a175c8a51289) (w 0x32cc356437781c2 0xfce4188ec0879b 0xc641f3442f820e 0x1af43858f010896)))))) (q (q (q (q (q (w 0xdcc2d243e78aa6 0x9ac619859088b3 0xa5c0ed829b1b32 0xdcc1bb83e68aa7) (w 0x13405f4377827a 0x164607080fb07cf 0x5ec3c48269144d 0x379c44f4269832e)) (q (w 0x26c22cbc8b311c6 0x165a2d0c8c31896 0x65c1348d7b0e3e 0x238c2178e62832f) (w 0x289c232878884d3 0x78c3a2869b0e8e 0x22fc2238b7f12f2 0x22e442d88b31186))) (q (q (w 0xddc311442f916e 0x1d4c69545a5827a 0x16ce0ed8269129e 0x137402c839705cd) (w 0x174c05f856508ce 0x238c0f18a270b66 0x32a409e85a511be 0x4642528a2a85cf)) (q (w 0xc647028c3e894b 0x9a425285f90132 0x39c2134c1db11c6 0x119c26e8059072e) (w 0x13642b28269017e 0x16647188df04a6 0x1cd4134c3fd08a9 0xdbc1bd868d0a16)))) (q (q (q (w 0x23c198832b065e 0x2d6c58b8b1b0112 0x16451382e507d6 0x237c46c886111c6) (w 0x4f417985810b4a 0x8b43c48a2680b3 0x16602c82e686f7 0x2fc08381db07e5)) (q (w 0x78c7758cad144e 0x23f447c844716fe 0x65c217805911ae 0xb9e2238ce080b3) (w 0x16a1cbc8b3117e 0x189406b848b0952 0x144202dc187099e 0x35e09e89790eaa))) (q (q (w 0x35c4718459113d 0x65c02c8397027a 0x3841b5805a87e7 0x260405f87e70a4a) (w 0x135465689eb15a2 0x84438f828b0e8a 0x111c5bf82a90646 0x23e44518d7b1646)) (q (w 0xfcc46b88b711fa 0x228202cc19700b2 0xc640ed8d9900da 0x1f7c0418169144e) (w 0x16e45f885b1172 0x224474a81b90cb1 0x36d42c885410182 0x22fc46f837b1156))))) (q (q (q (q (w 0x65c691804b11f2 0x15bc300404b80b2 0x15ac2e940c1888e 0x238c2d288c282d3) (w 0x259c3a3846487e7 0x35ec4bc8b7f0e8a 0x22e442d844706f6 0x9a416443fd8b4a)) (q (w 0xcbc1b781a30e52 0xfac5ad80890656 0x129c3c48b1b144e 0x236443088b302f6) (w 0x21aa134c3f307fa 0x18a408387e702ee 0x35b405f8a271606 0x3bac0f184d5195a))) (q (q (w 0xa0447e88d716fe 0x119473c417784d2 0x1dc43a1817f1432 0x111c2c882ff0d7e) (w 0x216c461889b1896 0x22ba0f1c0591172 0x3bac1f342698b22 0x2c5c070844704d2)) (q (w 0x164025817703c6 0x164458b41e3832e 0x78c44f88b304d3 0x65c02c804b02ee) (w 0xc8c1be88b683c7 0x5dc0f188fd1146 0x12e0258059032e 0x1662b985750bf9)))) (q (q (q (w 0x2146848b3b0a95 0x1d1c45987df06f6 0xf3408c408592f2 0x28544c8417783b6) (w 0x109411381990c12 0x1f418c8a2b04de 0x5dc0708711073a 0x820cbcd7b03b6)) (q (w 0x25e43a38139026a 0x35ec3768e370e22 0x1794116827504f2 0x1f8c3f887e915f2) (w 0x289c63583ab04fa 0x1db43d18085032e 0x141c2c084b51426 0x1582010c5f10096))) (q (q (w 0xeca042c4410a6a 0xca434a819786aa 0x2fbc4ed41e3810a 0x9be19683290396) (w 0x26e4042811f0765 0x1b54137891d0e3a 0x39c1f481c901a2 0x78c361411f86e6)) (q (w 0xe5402283908393 0x366418c862d17ca 0x216c2f88581052e 0x185415a81f284df) (w 0x9e413a8be517de 0x289c72e83410bca 0x22cc4618af904de 0x1c7c2f888b910b6))))))) (q (q (q (q (q (q (w 0x12d43d8876d1af6 0xa5c1f18d9884df 0xa946978be68653 0x247408f86c30c6a) (w 0x2541d5827904ea 0x4d41948a270b6a 0x238c1bd81290272 0xbcc2c0890b10fe)) (q (w 0x12d43de8d7b0e3e 0xca208fca130f46 0x95c32743298e3e 0x6ec6c38d7684af) (w 0x25404788d910c2 0x34b420b867686ab 0xdcc316839d97ca 0x38dc1cd827904ea))) (q (q (w 0x35ec376871f06aa 0x35da1aac4b50f7a 0xd540c0837304ae 0x9bc08f8329144e) (w 0x12c0108d7b12ce 0x1c541ce40218be2 0x47e35e8923140a 0x342427482870865)) (q (w 0x22e42d08b230f22 0x312c44d88c310b6 0x158449f865284af 0x13a41bf8433131a) (w 0x95c459426f9282 0x20212bc0210fbe 0x1c3c346869b05c2 0xa1c141850f0636)))) (q (q (q (w 0x84c06886e08103 0x2044f189ad01ee 0xa0c3ac8139026a 0x22bc3f8849b0552) (w 0x10b2040c90b10fe 0x25e44a989670e8e 0x294c4d242139af6 0x2162194c6d915ca)) (q (w 0xf14240849f199a 0xe6e2688b5f099e 0xb74500832b1785 0x33c4070881d0736) (w 0xa0c143811f1736 0x12c42b80770fba 0x95c1b980210be2 0xad419442838c5a))) (q (q (w 0x7d41ee8191045e 0x26b45e184c50ae6 0xa0c15483231252 0x2042c083730c5a) (w 0x7d601082571aee 0xc8c22c817d13c5 0x35dc04081f5091e 0x227a040c02104ae)) (q (w 0x8404088d90e5a 0x20c3f8408184ae 0x8b20fac90b10fe 0x20c3f1428386aa) (w 0x7d414188d910c2 0x2062f882570102 0x112041cb231185 0x2b443d884e906fe))))) (q (q (q (q (w 0x312c42d84b50b42 0x226c04188c30c5a 0x11601085f10b02 0x20e457890b0e59) (w 0xbe4376817919b1 0x16d46bd8ad11512 0x22bc15483730106 0x20e485887f11c6)) (q (w 0x13743be874f004d 0x14c40ff82b5028a 0x26e4429808515f2 0x1c745278a05126a) (w 0x229438a87170e32 0x8e41a740278c5a 0x28cc48e81f1051a 0xdcc316802717ca))) (q (q (w 0x141c2c088a510ae 0x33341a4857e804f 0x15cc08882be828b 0x4d40c880f709d2) (w 0x2f0c49484c50272 0x18b422c89ad13c6 0x9c154832306e6 0x27c02280830506)) (q (w 0x12c2f880210102 0x13a429a8a58804f 0x131409c80f70d0e 0x11644f18a4f1786) (w 0x14fc38a82a906e6 0x21842cb889f1c9a 0x114041802711b2 0x1e5c06040218042)))) (q (q (q (w 0x1160d88ba4804f 0x3082010c0210d05 0xcac16a408186e6 0x335c22283410632) (w 0x16047758d7b05be 0x27e0e58ddc8107 0x8d45138e5d0105 0x17c4461885b1172)) (q (w 0x20c62582de8107 0x17c423480bf116a 0x216c010804b0b02 0x1d244f840839186) (w 0x9fc4b9834107ee 0x111c42d88b91cba 0x164436687f68397 0x19cc44d8c4b017e))) (q (q (w 0x111c0e58a2702d2 0x12c4618083117e 0x2b6a041c0210ad6 0x29fc3f88a6500e2) (w 0x20cc139827d080e 0xf840dc81df13b6 0xeb42dd8b330c26 0x2c344158b650ba2)) (q (w 0xdea038c4690ad6 0xdcc04a80710252 0x2622038c235144e 0x1ddc71b82df0376) (w 0x9e413a87b10dda 0xeac25a8d7b01f2 0x137404a80ef045a 0x16040388235144e)))))) (q (q (q (q (q (w 0x11a405f85f10106 0xe3a038c0210096 0x2443b68247010a 0x1c4407784b514be) (w 0x7fe485887f03eb 0x62c0ff84dd01dd 0x12c23480bf00e2 0x1c634180830042)) (q (w 0xa24045809106e9 0x20e1bc8711050a 0x9e38a86cb004d 0x7b2077c09505c9) (w 0x2fbc3a682b507a6 0xcac3ad853117d2 0x1e443dc8d7712ba 0x7b626e83731dd6))) (q (q (w 0x141c46c886111c6 0x10442fb83c083ff 0x1fdc373845f07b6 0x24d44dc88290cae) (w 0x1c74315863713e6 0x247456c87150e32 0x95e26e83730b02 0x39340ff8235144d)) (q (w 0x12c23480bf04ae 0x8d647188b311b2 0x30ac44a8a7b0639 0x13426384530616) (w 0x7fc51342578ad6 0x8d412b80bf02d2 0x84038804b1166 0x45c10880be82d3)))) (q (q (q (w 0x8d446f8169113e 0x842b5807111c6 0x137458940218096 0x1c617f87188097) (w 0x291a08bc37310a5 0x1b9c46141698792 0x147420184e283ff 0x132c41842118292)) (q (w 0xa0e1c783b2846b 0x2c12109c4490425 0x942143c5730aea 0xeca11cc5310472) (w 0x21457c817509ca 0xa360c98a8884a3 0xb560ed84251c01 0x4bc1b881250f7d))) (q (q (w 0x106216ec4b50e2a 0x31d45888cf10a4a 0x21dc4818009105e 0xb7e04a8063088e) (w 0x66e0cd819d08a5 0x2fa17cc0f70305 0x4a4742430b8af6 0x97443b431d94be)) (q (w 0x1a2c52f4329831e 0x397417243498e22 0xd3e45c885b117e 0x2fa1aac4a11ce5) (w 0x3bac05f439d889e 0xf06115818c8767 0x4f40dd88f30d19 0x3cc2078c028793))))) (q (q (q (q (w 0xf3600c8dfb1dee 0xc121edc08b0301 0x33844fc8af909ca 0x22dc459862d0a56) (w 0x1ef43b688b91186 0x35c47143e1896a 0xcbc33043e391fa 0x2f9433b82470c9e)) (q (w 0x2141288373123a 0x35c43488f30c5a 0x1ef43b687150be2 0x3adc08b43f3896a) (w 0xf8c0c6801507e6 0x12d43de85f107c2 0x35c6f388a2822f 0xf8408b83e30b2e))) (q (q (w 0x8425a87150be2 0x147415681c4822f 0x16d41168129016a 0x42c51384bb0a2a) (w 0xbcc0c683c1000e 0x10840b640078ada 0x1bdc003889b1896 0x1c6c316825117ca)) (q (w 0x216c46188bd1166 0x1ec43b687151172 0x844e987a5096a 0x4c35980be800f) (w 0x242c0708cc503ea 0x3b7a0b6c8e310fe 0xc4414f86170c6a 0x35ec34e89d30f4a)))) (q (q (q (w 0xf0616d8676838b 0x2c7a1f0cedf0c1e 0xa9460d8a89041e 0x5b40e283e1059e) (w 0x15b41298ec91996 0x35ec34e87bd0be2 0x238c042887f1216 0x7c418c83730eda)) (q (w 0x9cc25a8715123a 0x2a2c3d3416d9aee 0x1b0c31a82a517ce 0x8b413a812903c6) (w 0x35dc0f8816d144e 0x242c43f88e3123a 0x12d43de876d0e2a 0x8e433b416d85e6))) (q (q (w 0x2141b98d770cf2 0x1db42f88af90c5a 0xb6a0e2c4b50f7a 0x19e433b832f0a6a) (w 0xdcc48e8d7717ca 0x5b40e288610a7e 0x12d43de87150be2 0x16d40bc8be882db)) (q (w 0xaa4396831b1512 0x21fc457891d1aee 0x5e625a87151216 0x19dc42b832f05b5) (w 0x2141b9891d17ca 0x5e46bb862d1bce 0x17c4003816d0b2e 0x12d43de876d0e2a)))))))) (q (q (q (q (q (q (q (w 0x842b6811716ca 0x13942748304800f 0x1ef42958ce113f2 0x6ec3464117896a) (w 0x2814308844a82db 0x1c5438b8709138e 0x1c341417986e6 0xcac19783c0800f)) (q (w 0x257456887bd0a6a 0x7161b984b51aee 0x15842af83d90609 0x111c2328a188473) (w 0x22bc07d876085b7 0xf661a183148783 0x8de11b817d02c9 0x6321f0ca851165))) (q (q (w 0xfce2bd83e38216 0xcc41ec81031005 0x3ec18543fd8632 0xadc100430b81c2) (w 0x42c0ec8795062a 0xdd2208ca270807 0xde40458289050a 0xf641a1820086eb)) (q (w 0xf6415b831687b3 0x3b240cc43d98686 0x135429288e4882f 0x662210ce791432) (w 0xc64683882d17be 0x289c14b891d0806 0x1f404a849b0e2e 0xdcc47e867f090e)))) (q (q (q (w 0x109634d8312852f 0x1c46182970d05 0x22bc0928ad0852f 0x10b414b88e2885b) (w 0x230c1b988fd027a 0x7c40798484852f 0x297c32787cb15a2 0xbcc14b80bf1aee)) (q (w 0x23f41b9813d085a 0xa5e003890b1186 0x63412880150221 0x4dc22ac76d085f) (w 0x216c45b84b50276 0x12d422a44599172 0x4e409a886911e6 0x11560bd8459027a))) (q (q (w 0x289c0c0807d07b1 0x297c116869b01c2 0x26c51343d992f2 0xa5c22a83d888b3) (w 0x10121ecc021000e 0xf64459846586e6 0xf6614b802108aa 0x21442a864902e1)) (q (w 0xb9c4fc8ce1022e 0x274c34b876d083e 0x216c45c83231646 0x1c543548de7116e) (w 0x1aa46f388bd096a 0x5ee0bd84b50e2a 0xb9e42d841f116d 0x379c327832f05d5))))) (q (q (q (q (w 0xb9c1b98d77123a 0x1c545f2822d0116 0x5ec0c08a5f096a 0xf644bc869b052e) (w 0x12d438a85970042 0x1354221417b87b2 0x230a14bc52b13f2 0x117c1f042e787e6)) (q (w 0x22d40ff85250a3a 0x25e43ad876d117a 0x7fe05f8129096a 0x50429283831db9) (w 0x2d407c851f037a 0x8dc0b283f700ae 0x12d43de87150a0e 0xb9c0ff42378252))) (q (q (w 0x84003817b0252 0xf3c72e841083ff 0x1f423f8abb09a6 0x22cc045842e85cf) (w 0x1db4461885b1172 0xb9c05f80f3096a 0x25e434d818101c2 0x2fbc25742e794be)) (q (w 0x2f9404482c9037a 0xb9a175c4b50e2a 0x840bd800703fe 0x103402b847883ff) (w 0x4a173cc6d087a 0x173408583f3080e 0xd2e094834b0af6 0x5f41ecc0f905cd)))) (q (q (q (w 0x1d1c47187650772 0x141c488887f12f2 0xf861a580bf026a 0x35ac2bb84a10389) (w 0xabc544822f0346 0x1406886df0de6 0xea43b280f9014a 0x274c54a8d7703e2)) (q (w 0x2b441958d7b0d3a 0xff4513400586e6 0x2364430818d03da 0xdcc56882f3000a) (w 0x2fc09a81390a0e 0x19da002c34b07c2 0x120e2c5770aea 0x7fc0bd80070042))) (q (q (w 0x7c411781c8800b 0x1db41a88a3305a2 0x1af4491870b0e2a 0xdcc0bf81850bf6) (w 0xfba0c2c87f1216 0x100c1fb8a27012a 0x29d424f83b11072 0x30c455d8c2f09a6)) (q (w 0xbcc0c280e10af6 0x1f220c2c8e308fe 0x2dc0e4c22f038a 0x193c0f887bd0656) (w 0x12d45688a5f0f96 0xdcc17981851aee 0x3cc16881c8830b 0x1f2c32781f10f7a)))))) (q (q (q (q (q (w 0x35dc25a8ad114be 0xdcc0028185017e 0x1c01082f303fe 0x2ec192400582f6) (w 0x56c0c2c9eb0e22 0x38444d885b0a8a 0x113c55e830f1166 0x141c010847f0af6)) (q (w 0x14625800702f6 0x22d418e415b8252 0x56c0e4c0bf01f6 0x297c002889b02f6) (w 0x20e429e881e82b7 0x13541d78401093a 0x384074879d0ffe 0x226c0bd800702b6))) (q (q (w 0x226c0e480051896 0x4a0adc00502f6 0x23bc2bd81050202 0x379c0928dab0252) (w 0xdcc568802905ba 0x24420e4c4b50e2a 0x2fc283887f0782 0xdcc5688bd30392)) (q (w 0x5ec010800502b6 0xf4c25e4021800e 0x147408e845f057e 0x3bac742852502fa) (w 0x379c42b8a010dce 0x1c5409481390042 0x25e43ad869b0eda 0x2fc25a87bd038a)))) (q (q (q (w 0xdcc5688bd30392 0x1c0bd800502b6 0xcac05b85c48043 0x4943e5864f14be) (w 0x1ef40e28021085a 0x35dc25a8ad103e2 0x1c002815b06e6 0x1e20c8180800b)) (q (w 0xc5415b81cd09fd 0x1a0400240218622 0x1bb471b834082b7 0x1f427d88a082f7) (w 0x323c252827300da 0x76c0bb89af01c2 0x21dc481807e8393 0x1fe1408d2311be))) (q (q (w 0xa1a0e6ca6306a1 0x2b7444441ed965e 0x111c45f837306ee 0xdcc0bc8c2083ff) (w 0x5e646f88b31d6e 0xe520ffc28103fe 0xfa476742af8512 0x235a15bc139048e)) (q (w 0xdcc45b417982f2 0x1c546918c2119c2 0x7fc0bc84b506f6 0x22cc154844a82f3) (w 0x1fc6bd84470d3a 0x2d7203fc63d0502 0x348c45f88ab06e6 0xc9667088b683ff))))) (q (q (q (q (w 0x1db426789c718c9 0x2fc2b080e100ee 0x171c29580b116ba 0xc6c1e440b1827a) (w 0x2b44144828501ee 0x228c5ae83790106 0x7b41b980b110d2 0xdcc058434b864a)) (q (w 0x7fc192834b11ae 0x1fe0ad817900fe 0x3692058ced31165 0x39cc33f41799ade) (w 0x1c5a0ffc377144e 0xdcc610834b890e 0x7fe14080b103fe 0x6841a8c3d51479))) (q (q (w 0x35f461041a18e4a 0x22dc47c837786e6 0x56c03f81ff19c2 0x237c75b811483ff) (w 0x35e14080b101ae 0x3b72157c31f055d 0x6f43c681a3033e 0x4de09b8be70446)) (q (w 0x15320dec09105f1 0xabc0de81370b22 0x259c5208a05078e 0x1de43b9876f0e3e) (w 0x22fc44d852b0ac2 0x160445c885b1166 0x3842e383e6826f 0x191c09b8269074e)))) (q (q (q (w 0x21a404140d781ae 0x164445b88f911e6 0x1fc06b88d71146 0x1fe0ff800502b6) (w 0xb9a06bc33718bd 0x4240f241378e8e 0x9a61e883ce83ff 0xa5a173c9b90d4d)) (q (w 0x56c1cb82f9827a 0x4441c7854e874f 0x6407983cd0776 0x129c58d852700a6) (w 0x4f45968ef7162e 0x25e43aa875b072e 0x119c4e987a51d9a 0x2fc4e987a511ce))) (q (q (w 0xd22029c15b074e 0x13bc16183d503d6 0x1d7c09c813503c6 0x6842028289050a) (w 0xdcc6bb891d010a 0x126447988690c8e 0x25e43a389530e8a 0x12d43b68715040a)) (q (w 0x21a44bc875b0e8e 0xe9e37580be840b 0xa0446b820511f1 0x1fc02988b711ee) (w 0x60a029c15b000a 0x286c3bc896715e2 0x9cc5ef42058eda 0x10c4201806f0f5e))))))) (q (q (q (q (q (q (w 0x4f4654867f00fa 0x121c3b7856080df 0x7fc03783730a56 0x1ebc113816080df) (w 0x1f438b84031466 0x237c1b9867f090e 0x28ca037c1ff00de 0x237c13f83730696)) (q (w 0x1be0378a2702f2 0x1bc09ec5c7017d 0x14c0ad807f072e 0x16bc2dc886a80df) (w 0x19ec13983190bbe 0x1c7c5028a33123a 0xdcc50c87790ede 0x2640b0888082f3))) (q (q (w 0x19ac70285a3044e 0x6c42ac83370042 0x10ec1da81268043 0x1b041ff89bf0e72) (w 0x1672093c1831686 0x49c03e852f1bee 0x23cc5e787e70042 0x1814403402186e6)) (q (w 0x8142e48e790192 0x84070817d092e 0x4e447c88f310d2 0x286c15b82c28193) (w 0x201c3bc876d12ce 0x32426a84f91cf2 0x23e447988690272 0x10940248e048193)))) (q (q (q (w 0x861b9817f0042 0x1724105879504d1 0xc4c26783b10e8e 0x23dc01080e109a2) (w 0x14c429a837311e6 0x8646b81ff02f2 0x135473c82e7129d 0xa0447b80c90042)) (q (w 0x5e4298853506e6 0x8646b88f903fe 0x764201802f1831 0x8433e886b0216) (w 0x5f409b402183fe 0x10141dc80f301f2 0x2fc363837312f2 0x3bc51388b70042))) (q (q (w 0x21a447988d711f2 0x56c029806f11ee 0xc92010c07f000a 0xbe409e40538162) (w 0xdd45f0406f80a6 0x13543a380e11c3e 0x254c4bc808301ee 0xa0446b88a311f2)) (q (w 0x14c037886911e6 0x38d2010c02102b6 0x9245d2406f83be 0x21745518407064e) (w 0x12040ed822b046a 0x135458189ce80ff 0x10e44a1856107ee 0x9fc1a087490ef2))))) (q (q (q (q (w 0x142aa807f144e 0x1fe45f885b1172 0x12945158109082d 0x3974513822b0232) (w 0x2c4459807f00fa 0x36203fc02102b6 0x1d5c74582d5030e 0x289c610833d057a)) (q (w 0x1c5409485251d1e 0x16c3a28953069e 0x1403f84b506f6 0x56c05888bf1166) (w 0x289c44686a480b7 0x15ac57e81cb102e 0x22fc02d82571166 0x16e010800502b6))) (q (q (w 0x32003c007105d 0x58a006c525093e 0x73203fcc751cda 0x60435e870b0cd2) (w 0x1c0453781291606 0x3403f8211028a 0x289a006c3730b7e 0x3403e8095094a)) (q (w 0x2bb428f400d8b2a 0x1ebc2038a7b0193 0x36004800d0c62 0x199416a80451141) (w 0x2202022c5c10456 0x76c02240d984fe 0x3422380d9144e 0x1292006c0050b46)))) (q (q (q (w 0x8ac4d7876b0132 0x248c31583f0808b 0x3841848b810cd6 0x13d41e28ba10b3e) (w 0x333408cc525093e 0x6cc04a880f00fe 0x240c3b58045144e 0x32a422384450012)) (q (w 0x1140e4412780de 0x115c1e88118808b 0x254407807f199a 0x101c0228a270366) (w 0x1bc00489030ed6 0x1f40314045800a 0x26bc51484a5046a 0x1cd40aa406383b6))) (q (q (w 0xf5420783ff0932 0x31f421c89430ac2 0x1ebc3a487790092 0x15542b9848102f6) (w 0x289c04a827f01b2 0x1bc093804500c6 0x16c0028507001a 0x1a006c02102b6)) (q (w 0x240c43b8c751cda 0x30fc0908720800f 0x101c070817d095a 0x23840fa833d0802) (w 0x21dc481804318ea 0x2fc1bd81290012 0x16c0108081000a 0x3425a871502b6)))))) (q (q (q (q (q (w 0x3e41238282801b 0x21dc48181f5010a 0x341bb88de808b 0x1382006c05b02b6) (w 0x77c44a84350066 0x90c20386810f5e 0x15ac57e882b102e 0x360108005001a)) (q (w 0x1012019c55b0609 0x23fc1b981f502fa 0x16e4e98a950752 0x2172031c38f0df1) (w 0x15b4359822b1d92 0x1d1c3ad8a95074e 0x25e44e98a270eda 0x22f445f834f096a))) (q (q (w 0x3b243d7407f8a0e 0x56c359856d0456 0xcfa040c021001a 0x9d4481880f01ce) (w 0x38dc1d5827f04f2 0xf9404a822d0b6a 0x1c543768081144e 0x1fc00284b51af6)) (q (w 0x206010800d02b6 0x36e4bc874701b5 0x18a08cc90f00b6 0x36c07c82471206) (w 0x1a6c2f287110302 0x714031412192f2 0x22c0888373010a 0xee43cf81210122)))) (q (q (q (w 0x1d6c25a87bd0eda 0x2a541d4811912f2 0x1fc04080bf13a6 0x1fe006802102b6) (w 0x15b41158ec910c5 0x38c52f40818d66 0xdb41b7833f0346 0x200c0478089065a)) (q (w 0xf9417283eb16b6 0x840028081144e 0x12d438a886111b2 0x2060ad88df1166) (w 0xedc2d3845107bd 0x14d415f8039071e 0x35dc1f681150512 0x3ac0dd82470d42))) (q (q (w 0x2374388818101f2 0x274c43088b311b2 0xe646f89790d36 0xa140be8d970c75) (w 0xdcc6bb8115080a 0x218446c82530072 0x1d6c45984b50eda 0x237c6bd869d12f2)) (q (w 0x1fc04080bf02b6 0xd541724039801a 0x56c46f8039144e 0x1fc46c88b310c2) (w 0x15ec4778a6e8073 0x764275407f8d02 0x4a40a4870114de 0x1554003837300fe))))) (q (q (q (q (w 0xe4010847f0d02 0x23bc2904007800a 0x15ec55e85450216 0x11fc0ac81ff0a3a) (w 0x1fc094840480ff 0x108445f800706e6 0x8401c8681001a 0x1e00284b50eda)) (q (w 0x1b5c07981eb071d 0x5941488b7e80ff 0x22f445f80b10772 0x1d1c25a876d1172) (w 0x274c54a83a912f2 0x36c02281808103 0x25e434d84b50eda 0x5940be846481c7))) (q (q (w 0x274c54a83a9121e 0xee403f81648233 0x2dfc50c828700b6 0x2040718119088e) (w 0x2a5400380bf0752 0x274c3b687970e8e 0x3428384b512f2 0x1401080390d02)) (q (w 0x155434088be800f 0x8dc116405b88fe 0x216c45e805b017e 0x189a02dc0951172) (w 0x42c0878a250762 0x15ec55e83f701c2 0x3aa203fc47f0a46 0x14f41d8883907ee)))) (q (q (q (w 0x1c04537815d09a6 0x26fc34082df0292 0x1fc09481810d82 0x11fc0ff81590aaa) (w 0x38a03fc05b012a 0x16c03f80bf0d02 0x140038a27012a 0x1e0108039001a)) (q (w 0x38041078b8304d9 0xc6466680cb0cb6 0xa142928e6b144e 0x454250891d04e6) (w 0x56c46f83731aee 0x22cc25a8d7b0e2a 0x8401c800711b2 0x61452f400785e6))) (q (q (w 0x11ac2208412801b 0x6d4045851b0222 0x1d8c0de84db0f3e 0x11dc1dc80fb0f6a) (w 0x216c45e88b31136 0x1a6c25a876d1172 0x7d201cc9790eb6 0x1ef407d8373038a)) (q (w 0xf6c088405b896a 0xe3c3cf80f9048e 0x11dc1dc808503ea 0xea402d88a9114a) (w 0x1d6c34d84b50eda 0x1fe4e98a9512f2 0x12d43cb823b1459 0xa2c27b80268117))))))))) (q (q (q (q (q (q (q (q (w 0x175473a8198804f 0x1f46028271044e 0x15542678b47099a 0x155c10c85ee8197) (w 0xeb42df8a91033a 0x1de4097835281c7 0x109c50c881d0bb6 0x3d644f852501ea)) (q (w 0xc404d8a810bf5 0x4a41cd80c301c2 0x26cc2ef85568063 0x147c018881d02a2) (w 0x11d4071840101ea 0x1f741b980cb0902 0x1dc455863d004e 0x160444d889f10ae))) (q (q (w 0x14c400140318c8e 0x276c2f08a1907ba 0x9fc34c82050786 0xdcc259809501b2) (w 0x127c22e807a8007 0x40428e8abd008e 0x1554267807d018a 0x2abc76487af0902)) (q (w 0xc4023c69f038e 0x9c3ee8003144e 0x215c03b88ab0c7a 0x84323889f1136) (w 0x14003858102b6 0x26d4240819c8007 0x14941398ccd0196 0x28640458a27103e)))) (q (q (q (w 0xd3c3ef80a909aa 0x216c4bf88bf0162 0x12d43b685810c8e 0x170c09640278426) (w 0x133c26680e10b26 0x157c20085688063 0x117c01884d508e2 0xaa430b861b0c56)) (q (w 0x274c3d284b50eda 0x9c45940318aca 0x11c51340278062 0x22fc1a787df09aa) (w 0x840ad802712fe 0xc600180050426 0x127c0a283730e19 0x7b43a54047905e))) (q (q (w 0xb7434f804700f7 0x56c00180270062 0x237a013c0050042 0xc646c88b30e96) (w 0xe0ad8003004e 0x18f40fa80850d25 0x229444d88571332 0x1d1c25a876d113e)) (q (w 0x37341c7402792f2 0x2a4042808b001a 0x22e442d88bf0162 0x3607d84b50eda) (w 0x3437e818f00b5 0x3ec24189d30d2e 0x396400d8096808f 0x1bf41aa813506e6))))) (q (q (q (q (w 0x11c459886111be 0x9c3da8763009e 0x25e44e9869b0d2e 0x191c2c08003017e) (w 0x1c0108507000a 0x4a40a2400382b6 0x13bc15283d10f96 0x1c143af81e30666)) (q (w 0x7c440e8525050a 0x35dc04285310342 0x18f41b980a9022a 0x215c4cc84a31156) (w 0x191c44f88a51136 0x1d1c25a876d0a0e 0xe22023c4b312f2 0x297c2ef80e915f6))) (q (q (w 0x51428c81290bae 0x12cc25a87970e82 0x1b6c1c4405b89aa 0xf4402d409b8932) (w 0x207c29284990136 0x2a404282af1432 0x216c45e897f117e 0x1db438a86471172)) (q (w 0x15b402384b3096a 0xc6c117816c80b7 0x24745448b5d063e 0x21dc481837906e6) (w 0x1a6c0de84b50e2a 0x16c03d82a912f2 0xc60238031008e 0x4d41b98e59012d)))) (q (q (q (w 0x237c00d8d43009e 0x1bf43da876310c2 0x2fc01c802700fe 0x274c34d86970062) (w 0x140ad800312f2 0x82001c0070042 0x6e00180070b9e 0xa32013c027017d)) (q (w 0x11414383750322 0x297c3888091001a 0x12d43cb876d01f6 0x4546e6863a801b) (w 0x218446f812d1aee 0x1d6c00688d91166 0xc7425a89790eda 0x2fc0ad802701f6))) (q (q (w 0x141c32385810036 0x3600280070042 0xa405f818b02c9 0x141c454889f10ae) (w 0x158c4db82808037 0x134423a8662804f 0xe61d78031899e 0xa82022cb870c85)) (q (w 0x11ba023c27b04ee 0x16e30d8617092a 0xc0a03dc29711ad 0x25b203fc5b51a86) (w 0x236446f834d008e 0x16d4047807f11ba 0x4a409c830b0e22 0x35ec37689d30d2e)))))) (q (q (q (q (q (w 0x1cac1d78802808f 0x11fc26a8cd70a4a 0x38407480bf0f3a 0x11c1168a5f0ec6) (w 0x1dd2023c9790d36 0x8b444f4091832a 0x18e08e80628153 0x149445b80810739)) (q (w 0x22cc5bf8a1905b6 0x12d43b6885b1172 0x22fc4bc87470d36 0xb4415840818252) (w 0x70404783030602 0x3446ef404f809e 0x1ba44fd8055045e 0x2c607880f702fa))) (q (q (w 0x1c0c0bf804f0305 0x1f94336404f92ce 0x32e31681168187 0x28641dc82871db1) (w 0x36626d84d7088e 0x8e2071c94d19cd 0x120406e40f589ca 0x108406c80be81bb)) (q (w 0x26e43cb80e319c2 0x25e425a8b7f0e8e 0x212c420884d129a 0x27e421b410180be) (w 0x4663408850821f 0x289a08ec21b144d 0x774513412183b2 0x4b60e78a26824f)))) (q (q (q (w 0x289a097c991144d 0x9c4513413584d6 0x4f60ed8a26826f 0x289a0a2c267144d) (w 0xa4c51340998132 0x54612984608293 0x289a0aacc41144d 0x94c62141598d72)) (q (w 0x57660a8a2682b7 0x289a0b2cb01144d 0x332c513416d9816 0x6163e88a2682f3) (w 0x289a0c5c2531651 0x34c451341959a6a 0x6c658f8a268343 0x289a0d9c73b144d))) (q (q (w 0x94c22d41b58cfa 0x71e2ce8a268377 0x289a0e4cbf9144d 0x17cc51341cb9866) (w 0x73e4ba8a26839b 0x289a0ecc41b144d 0x39fc51341db98f6 0x7ae2a88a2683bb)) (q (w 0x289a0f6c35d144d 0x349c51341f59582 0x8163208a2683ff 0x289a105c295144d) (w 0x245c5134211857a 0x86643e8a268427 0x289a10dcdd9144d 0x4ac513407380e6))))) (q (q (q (q (w 0x8361068a268257 0x289a032c065144d 0x144c51341d183a2 0x8ae1a18a26844f) (w 0x289a117c96f144d 0x1a8c5134217842e 0x8de1cc8a26846b 0x289a11cc2530495)) (q (w 0x1a3c513423b8b06 0x8061008a26848f 0x289a124c4e7144d 0x154c513417782ee) (w 0x94e71e80be8497 0xbcc41e8d9b06f9 0xb642b04257800a 0x25b402884ec84cf))) (q (q (w 0x9a642d88bd13f6 0x9ae2bb85710c2d 0x2d6c157831b04d1 0x22e445f81af04fe) (w 0x35ec37684b50e2a 0x1e9c2d18c1c835f 0x133c1d8845f0b1e 0x1c0c18180e109a2)) (q (w 0x9a64e98a951af6 0x1cb2136c0031079 0xaa44e987a504d6 0x213213bc26d04e3) (w 0xa06001827b8942 0x2fa0d7c277035e 0x20402987630842 0x25e434d89b91166)))) (q (q (q (w 0x14e0d788bf107a 0x17d446e801d0b1d 0xfb41328083012e 0x7146bb89d3152a) (w 0x4e4388831b0f7a 0x12d438a891d024a 0x2446cf401d86e6 0x243c46f81bd0692)) (q (w 0x259c0928139003a 0xbd40c989d3152a 0xc6c76f82a705ee 0x35dc0f88d7b0d3a) (w 0x1ef40e28715123a 0x2fa00ec373096a 0x223c08a84210c76 0xbdc00e884d1082))) (q (q (w 0x7c418d8edf0326 0xdcc6bb891d038a 0x12d43de876d0e2a 0x25e43ad8d7b0d3a) (w 0x7401080e2803b 0x14c0d782570c8e 0x9ec0238020803b 0x6bc179801d00a6)) (q (w 0x131200ec2570d02 0x302440c40478a4a 0x20613f85fc80a7 0x5d2041c00d04f5) (w 0x9c2048c73d06a2 0x1a0400e826d0106 0x177c3c0408384ae 0x20c006805e812f))))))) (q (q (q (q (q (q (w 0x13e406e401d803a 0x3760c883288107 0xc6c1c087970f01 0x9fc1f58b5b096a) (w 0x9e4737411596aa 0x2dec17e830106fe 0x1c0c25a87150722 0x1f4c05541259af6)) (q (w 0x4e60be82c68157 0xe00e80031075 0x24434a86e31b29 0x126429a8289050a) (w 0x35dc67089bf0e16 0x28c450989530e8a 0x21044268373088e 0x9b40038835108e))) (q (q (w 0x3400d40038006 0x3600e883b0042 0xc00680070201 0xc140826c8007) (w 0x1c13d883c8037 0xe001801b001a 0xe3c2d487070665 0x2dfc77c840b0116)) (q (w 0x2d6c16b8c73088e 0x12d43cb805907d6 0x48418a400784fe 0x8ac124400d8206) (w 0x214c15a8bee8037 0x866bb8be506e6 0x6c4238835107a 0x281400e883b031a)))) (q (q (q (w 0x2be425a87151426 0x214400189791372 0x2fa048c0051082 0x10fc2cd8eeb09e6) (w 0x1e0c64341018006 0x38cc048810100ea 0xc0c6803b0206 0x74002883b10a2)) (q (w 0x14125883a80eb 0x82048c003003a 0x26e438a87bd15f2 0x21440488979096a) (w 0x21044238835107a 0x1d402f800500ea 0x3b841be4021800a 0x84002883d00eb))) (q (q (w 0x840c380748043 0x802010c005107a 0x34108881b10ea 0x254c77584d5017e) (w 0x7441d822b031a 0x2104224800510a2 0x14010800d8fb2 0x1d4770891c80eb)) (q (w 0x1441e84b50e2a 0x13a4272823c80eb 0x246195832f06de 0x20f43ec827d1aed) (w 0x1d60108075000a 0x20ec083817700bd 0x40622483b3003a 0x843ec884110a2))))) (q (q (q (q (w 0x20f203ac075000a 0x9041714177923a 0x3b840bb871d1372 0x843ec884100ea) (w 0x2445164075800a 0x21444a98b7b0bca 0x20f42248847106a 0x1d413e8c6b1082)) (q (w 0x8600280210fb2 0x20ec006801b0319 0x140018851003a 0x20f41b88ad11dc2) (w 0x3f4606400d800a 0x1f6200dc003059a 0x20ec428801b0202 0x20f41b88841003a))) (q (q (w 0x140108815001a 0x3b84120849c801b 0x140108815001a 0x335c22081e8801b) (w 0x1a5457c82ed0e8a 0x26e4195832f04ea 0x21444bc8ad1145a 0x20f41b88847106a)) (q (w 0x8440a80051082 0x65a002c005001a 0x1a04002400d810a 0x161a380038006) (w 0x6e001856d0431 0x11641b58e590fc5 0xc0c481c90426 0x4d41398a2c803b)))) (q (q (q (w 0x724109802d06d6 0xc6ba82250312 0x8c1c18a2c8043 0x840d0814b04e6) (w 0x86001801b044a 0xa016c2b30005 0xe1400140758576 0x40610f80028123)) (q (w 0xa0bbc2290005 0x16c4001417d844a 0x53e0a78002830f 0xa0a6c14d0005) (w 0xd7c001414b8296 0x7a61ad8002835f 0xa0a3c1470005 0xd8400141438286))) (q (q (w 0x8461b2800283e3 0xa10fc3670005 0xda4001422586c6 0x85600282148453) (w 0xa115c0050559 0xb14001423d8582 0x9261c380028483 0xa125ca3f0005)) (q (w 0x2de40014257948a 0x5460a8800284cb 0xa136ca830005 0x31540014271982e) (w 0x9ee35b800284ef 0xa0acc1590005 0x385c001416d82da 0xa0e35d80028503)))))) (q (q (q (q (q (w 0xa142cb670005 0x3284001428994aa 0xa3628180028517 0xa148c5170005) (w 0x1dec00142939a0a 0xa863cd8002852b 0x2b9a152c7ad0005 0x1eec00142a7800a)) (q (w 0xab66ba80028553 0xa158c5790005 0x1edc0014185830a 0xade3f780028567) (w 0xa0cac1950005 0x204400142bb8fe6 0x6860d08002857b 0x50215fc5eb0005))) (q (q (w 0x389c0014141800a 0xb0e5ba80028583 0xa162ce490005 0x95400142c79d2e) (w 0xb4675c800284ab 0xa16acab50005 0xfd400142d994e2 0xb76681800285b7)) (q (w 0xa16fce810005 0x209400142e390be 0x7260e4800285cf 0xa176c7eb0005) (w 0x73400142f78b5a 0xbe66d98002839b 0xa0e7c1cf0005 0x76c00141d983b2)))) (q (q (q (w 0xc165e2800283b7 0xa184c98f0005 0x694001430b8c3a 0x7ae0f58002834b) (w 0xa189c9210005 0x7d400141ed83da 0x286050800283eb 0xa102c2050005)) (q (w 0xd64001423f847e 0xc9644b8002863b 0xa193cdf10005 0x1c8c00143299d56) (w 0xcb647d80028657 0xa104c2090005 0x24dc00142138426 0xcfe002841c8667))) (q (q (w 0xa10cc2190005 0x3bec001421b8436 0x1ce03980028687 0xa095c12b0005) (w 0x194001420d841a 0xd1e5f8800280cb 0xa0e8c1d10005 0x1421143498ece)) (q (w 0x85e10b80028697 0xa1a6c5ab0005 0x8dc001434f89fa 0xd466148002846f) (w 0xa178c2f10005 0x81c00140a38146 0x6260c48002840f 0x7821a9c0050c31))))) (q (q (q (q (w 0x3ad400141e1800a 0xd66214800286ab 0xa0afc15f0005 0x1a4001423b8476) (w 0xc1e183800280d3 0xa089c1130005 0xb2c001435b88e6 0x2c600280b08007)) (q (w 0x13a165c00505a5 0x14092404f800a 0xcec61280a0800b 0x8a430381ec824b) (w 0xb4e2b681d903e2 0xe2c0b7816b0159 0x166c29d821a815b 0x9b409a81fd015a))) (q (q (w 0x32cc067820b0022 0x6240e48325068e 0x2b430381a0815b 0x85c2b681d905a6) (w 0x1522056c17d0042 0x61405f8b910ef2 0x9cc166838b0352 0xdac0a5814d03da)) (q (w 0x5ae0f8822903d6 0x59409682ad0425 0x90410584ff026a 0x85c056816b00ea) (w 0x8203ac17d0042 0x8da03ac0750d02 0xbb417182050ada 0x48418640ad82fa)))) (q (q (q (w 0xe2c14581a900e6 0x684355828d03e2 0xbdc056814f029a 0x8403a817d0362) (w 0x1ce0ac816c8043 0x228a03ac28711b1 0x5b2056c63d19c2 0x2c8c41d412194f6)) (q (w 0x1ce0908072825b 0x1e6201ac0350501 0x21450c809b07ba 0x1db446b886911ee) (w 0x1c7c1578a3112aa 0x12d43cb80751af6 0x62404c801c80eb 0xa5c65484470252))) (q (q (w 0x1db4013807519c2 0x12cc10c8565096a 0xd4268401d8226 0x191c00e403590ea) (w 0x1a0c010801b015a 0x7606c8e788037 0x1d605f8d6f06b1 0x6e01080ad0036)) (q (w 0x60c094807d0311 0x6c071409982fe 0x15b4039401b8042 0xc8c38f830880e7) (w 0x5b204dc8fd1af6 0x6cc17640d9836a 0x79401a85c9033a 0x26dc07084d50406)))))))) (q (q (q (q (q (q (w 0x1c7449189b90132 0x14ac19183090e2a 0x4a414b403581b2 0x1d404d803500ca) (w 0x193416d403580e6 0x35ec4fc81170e3e 0xd445288af1146 0x91a01ac17d0be2)) (q (w 0x20ec4288d9b1afa 0x1a04010801b006a 0x15b406c401b8036 0x2cac11a40358042) (w 0xc4415482e90e7e 0x6cc4198c83019a 0xa840518e230d06 0x5f401a823d05c6))) (q (q (w 0x134a039c01b0042 0x6a203ac4d1115a 0x28204cc1470286 0x4740a2857d066e) (w 0x1f40b0409b824a 0xd5c42281810726 0x1de43b7871f12ce 0x4a41b58cb51432)) (q (w 0xbb415080a30046 0x73c11e81a502fa 0x1cc01a80210d02 0x14b46fd401b8036) (w 0xd619183088043 0x2e1409b81f9038d 0x2142039c3470506 0x6f472640d9825a)))) (q (q (q (w 0x3ec381899b06a6 0x6043b1848e823b 0x21445b98c7e828b 0x60400c8a5e82c3) (w 0x18fa00cc9790d36 0x5720b5c2490122 0x14e4589416d8292 0x5be457881d1402)) (q (w 0x1a42025ccb50095 0x1041fc418592c6 0x134c301816f017e 0x57c11381790b32) (w 0x33c063836b09fe 0x7241a3832500fa 0x774032818905da 0x1060be801b0d06))) (q (q (w 0x3ec1398079026d 0xbe40e6816b058a 0x12c05f406586d6 0x13fc12685288097) (w 0x77410883470452 0x6c341804102fa 0x8bc010881c8083 0x8605f8a5f01f6)) (q (w 0x1e60a181470f5d 0x5740a48c890609 0x31406684d2819f 0x50e04e8154818b) (w 0x4dc0178609025d 0x6841668143024e 0x1a0c020814d029e 0x272097c01b02fa))))) (q (q (q (q (w 0x301409b8135059a 0xb640d98153018a 0x12c0e841438242 0xb640ed81f506d6) (w 0x1a0c09781430242 0x38f2025c04102fa 0x2e420a3c185196a 0x51c138876906d6)) (q (w 0x12c13981b302a6 0x4a416c8143017e 0x1a0c020812f0242 0xd441d404b82fa) (w 0x1ea438f8967028a 0x2440f8829f1b3a 0x7442318cd3017e 0x49c7118137044e))) (q (q (w 0x4842b2804b0256 0x7740208129025e 0xd600d817d0d06 0x13242b58c9102c9) (w 0x1040be80350036 0x7fc0ca824e806b 0x5f409a82050d56 0x6c01a8683027a)) (q (w 0x12ac07e866a806b 0x1940e585450b2a 0x27410c816d09fe 0x2af4280865f017e) (w 0x31c49c836b0a3a 0x8a40ac821100e6 0x6c01a8347064a 0x355c1ac404182fa)))) (q (q (q (w 0x119c0988ac48097 0x13fa025c04b1146 0xbb40af83250476 0x38a032c04102fa) (w 0x301426980bf0096 0x309c65a81350372 0x24e4615802300fa 0x6240e48159053e)) (q (w 0x1040be821905da 0x1060be834700ca 0x53c17381a70715 0x6a2025c14b029a) (w 0x12e025814d029e 0x3014062802101c5 0x7a4122813502ca 0x1e417380cf19a6))) (q (q (w 0x12c094801b0432 0x1d2010c17d0082 0x1f41408c05018a 0x297c34d80e10302) (w 0x387a032c12912f2 0x297c0328a2104a6 0x86409480e31426 0x12c0108099196a)) (q (w 0xb9a010c17d0082 0x1b1414e806d048a 0x4dc09a8459005e 0xd40be8021024e) (w 0x1a0400d834f0036 0xa446134021806a 0x4d409282ed0392 0x28419b82010136)))))) (q (q (q (w 0x8400d813d006a 0xbc1a1860c8083 0x24c44f3820d0e6e 0xc64020812900c2) (w 0x26c09a827300fa 0xd405083370402 0x6e00d8021027a 0x97412f896d0a8d)) (q (w 0x2c40c0402184fe 0x2bc15c402f8e22 0xe107825b0006 0xd61188c49054d) (w 0x1061198c490695 0x25e434d8e73005d 0x82025c84d10ee 0xc010ca3113b2))) (q (q (w 0xdac18d82e5011e 0xfac06e82af00b2 0x1e5c38a827f16b6 0xe51889d9096a) (w 0x2294030c61f05c9 0x852001c00310ae 0xdfc34680510dba 0xabc12e82610702)) (q (w 0x20ec0e0827f16b6 0xc41a88471096 0x12d4518871513b2 0xa8c18d82fc8007) (w 0x12e025890e80a3 0xe00d80031156 0x25e434d8e37005d 0x17ca3113b2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8855473083362518974579),(2,282280554168840128482819489826),(3,871546059600852169664498098210),(4,131956093378672),(5,98967590600839),(6,1837662168725184537),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,435608955238972847604334823372807269957642),(12,2080587783),(13,46),(14,911230266709099974319892258895),(16,8486321991164673515562),(17,1277980),(18,1950106471165779999),(19,193530154401880),(20,986406528108871734),(21,131956563484842),(22,12282405043),(23,463901001343295502),(24,8523382169133892862102),(25,940869492838178914576982745160),(26,50180385232885341968731618868463976482),(28,8523382168583398432918),(31,1117019715275235442),(32,32946918167524209728962570),(33,131955757875312),(34,1117019715745267826),(35,121503819989048),(37,1080990361922756655),(38,127008022642802),(39,130870426294833415283007510),(40,1396179110094872614),(41,8523413695427775643762),(44,202317723639856),(45,916177787546131378791088799762),(46,1117024661197668399),(47,15503081502),(48,55010294207015938513190943),(49,389302137499328813848804177324077188497418),(51,819698566112337951),(52,131956898619506),(53,1117024661197955119),(55,1044962121572868231),(56,97024819964834275916177430),(59,119309226369078),(61,981902921501499418),(63,767592344306426179915729854486),(64,1657386792527921199),(65,1121516718168154259),(66,23622967373),(67,9187564043223227007144),(69,36271944012010681358745634),(72,12685058205),(75,61149295034321960945753504327458455586),(79,50184320121860138040179832348880232454),(80,136901547188390),(81,100616723734642),(82,1787947744971800582),(83,14351922699557398528015),(84,819684822149750810),(85,277330306866276256179238010914),(86,131956026556470),(88,31131869208612685564043287),(89,86448526675474818955157523),(95,1753174),(96,8357263916845346266558722807791650),(97,72845861274053081201557618),(100,1080988170081353882),(101,544998784347439195),(104,1823976541990764550),(105,1121496924475826326),(106,856757880895007686586643243027),(107,1121514516997644435),(108,136351656050718),(109,508954591950528526),(110,166042362306595),(111,47832447049742),(113,16107913246),(119,4169414564054959407135),(122,940940819793649641264557817945),(128,1417387),(135,4206308057152865558598),(136,1841990940500246534),(137,131955824672880),(138,4169450605496899067938),(139,544999334103253083),(140,16174219294),(141,9150621008333282427014),(142,8782991535043760475494431181815839),(143,5821351172800628498096732537946146),(145,508955141706547247),(150,100063678693406),(153,136353804386393),(156,2332729671694228797331117218947087),(159,23878351220449002249248790),(160,27202085446041802861789190),(165,14698127515),(166,14698111123),(167,14698111115),(168,8486331036854419079215),(171,117657945448526),(173,8523413684433464639535),(176,1441288232415494174),(177,8855139778501279957006),(179,10552501464050239266842),(180,72846304000435343800205447),(184,2454429083796157685604828032860194),(185,15975704552955713871886),(186,1837523629186318408),(187,1400971),(189,15975330754186642186254),(191,157232243359766),(192,157232243359758),(193,157232243326990),(195,98415552807026),(197,8486331036855090610223),(198,126456119214201),(203,15054128486196712144921),(204,94018043199622),(205,8080642258478279213170),(207,111234457600773039487164461),(209,14905419600110310195234),(210,12281856078),(215,12013887643),(219,23757373539),(221,1035946124077326383),(225,255045873156951779398740230154),(226,25502195772),(233,15089887040847741313058),(235,1040455772226789511),(240,4206249492763375951903),(241,871540013717240372275160825881),(247,175929981108279),(249,66528171884636),(253,3800421135785612533785),(259,828762948227096722),(260,1049439330035351702),(264,12617859226),(266,163830185680906),(270,93468958605373),(271,103366039781530),(272,122414291183444772698447894),(273,14942272545964605792262),(274,12617924762),(276,11946770586),(277,1378131176279400466),(278,43433863667738),(284,8080642278820318175279),(286,12282388594),(287,100615649935474),(289,124258371403944),(292,12684992669),(293,101167351931027),(296,1837662170134642767),(298,1117016964683849842),(299,14765744267),(302,1360149213027319846),(306,12617752715),(307,479164762247000489303128437226339521765402),(308,5050854846392788943917650935169062),(309,203417369485362),(311,1349352994140615009890541276572968751122939938),(315,131956563329178),(317,136904365744242),(322,100616455241875),(324,12416622746),(327,1035946122064060530),(329,14698561675),(330,134155586691186),(331,118203607146522),(332,3247018815222519611406),(333,8892371075658583056529),(338,101167352037490),(342,15436832907),(343,175929444196393),(344,1040432681274671254),(345,103366375350386),(346,222657816272968),(347,124257230577778),(348,411077715827796721407849408258558233034758),(349,120408805367922),(350,124259511984242),(351,13758972077),(352,120406926213198),(353,132502762266769),(355,118209849516179),(356,14942074387581001416719),(357,282280554353289553171869614098),(360,846777345595490438),(362,86322065752142),(366,120960977551517),(367,15168258187),(368,14351814606019314769930),(370,4169414546461900922894),(373,299611714386699474614622478342),(376,136901479989383),(383,127247965455200005283831830),(387,16107978891),(389,824252201572737163),(391,1035948325248606362),(393,136901479964807),(398,846777345394131058),(403,16175087789),(404,100617461899414),(405,109413688991858),(406,124259243548786),(409,120408805302386),(415,16322417255883433553510406),(416,130869909538296972991258638),(417,136904835522726),(418,1117024661197414430),(419,12148097178),(420,101167351783538),(421,163834547757066),(422,136901480063111),(424,100617327558790),(426,846777345796948102),(429,103366442541170),(452,297135835857889432578000748568),(464,130869909677909112067997727),(470,14228750536),(471,119311441690777),(479,12027664488512367419398),(483,1288079526508879883),(492,3724364659445365209114916790816813989285216270),(497,1035946124077359225),(501,7583760431),(509,11437499269896189689875),(522,6715024713830700933145),(533,117659959230487),(537,3689767689093768347682),(553,1017933926738837618),(566,539776617103398464414051065862),(567,12470404365078758055954),(568,136903762043084),(573,120410819158130),(574,351311560481882126),(575,120410953375858),(580,14832836817),(582,1548344),(584,15090877859154511593506),(590,5906038813),(600,124258908258418),(602,413),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,63777848918072),(611,127008022519922),(632,7261870192064704909931283600498710),(633,968391028141899890),(639,98968060395688),(640,8523382168583801094294),(642,74961444141521928932933688),(644,50033617788953),(646,360331405596942367),(660,129757875617906),(665,11843796068308227907606),(667,15089981642829000548386),(671,136347294523470),(673,508966137695428655),(686,544999332492279856),(691,23757471843),(693,15504007282),(694,15436898419),(701,986406526230118514),(702,98967590625448),(703,986399382491603098),(707,134154512908402),(730,43433863667734),(731,891425031574052344718489354278),(741,1117020816129196200),(744,1017933926604423282),(754,5302231054),(756,1116958681439920150),(758,1117016966630621298),(778,33853944681719847509622818),(783,100059182391311),(784,124259109585010),(799,98967590600871),(802,136355885252788),(805,30239791308823),(814,13872496542763753201751),(824,8120893465),(834,8744743097464490475634),(835,1666398390298755122),(836,247614909666638241569009909766),(838,14315123789751604543522),(842,15089887040847405711394),(843,3449143),(845,3514655),(855,3449113),(856,3547417),(858,3416349),(868,270242368001851406),(871,3187043),(872,511804786775564539324742125436405281054754),(873,3186983),(878,3186987),(881,3350827),(884,463901001343385614),(886,3547439),(887,1666395090622799925),(888,3186995),(890,136354072559709),(892,284757342565237719271223869471),(896,1080984316354281584),(904,2080555022),(911,3547457),(915,247603725700723652258024210438),(917,120960977617101),(919,3318099),(921,116010826260627),(930,753744),(931,3514703),(936,1044962121505898610),(938,3514715),(941,3514711),(945,1288077325875011610),(949,1080944184179867760),(961,100616656593031),(962,1080988170014261420),(978,3449203),(979,63779392602162),(983,131951194357894),(986,1288077325875011598),(993,9187464955233519591538),(1001,1842027227269890082),(1010,132505849667754),(1026,118210990121095),(1044,134155922456690),(1049,1116972981198831730),(1063,127243907139973097386860582),(1065,1711434386572542012),(1068,819735405792378934),(1073,80273610948686),(1085,127007687327858),(1090,252227969492369422),(1093,8120918103),(1098,127558852329586),(1139,1666451723256750181),(1167,3383655),(1169,3383583),(1178,3449209),(1182,3383599),(1189,571996609764109550677930729494),(1190,16106790942),(1194,3481959),(1196,1040449172807925874),(1197,270242369075757094),(1202,14020043469356679004211),(1203,3547423),(1211,175929444204591),(1212,428),(1219,1040450275608043655),(1227,1396182408629731366),(1229,11437373169657520111647),(1230,972895730502393991),(1233,1080963976328511545),(1240,66528171720760),(1243,23623065688),(1244,3514721),(1247,3481935),(1248,63777781809200),(1249,544998782937727005),(1257,420),(1260,3481903),(1263,3383607),(1266,247724370334785558),(1270,3449175),(1272,1504264403250921486),(1276,745560),(1280,1117010367546597430),(1282,3416445),(1292,193521630543951),(1302,491568),(1304,424),(1308,2914801762269296582678),(1312,3481969),(1319,3383667),(1327,2080587798),(1332,136349642858551),(1333,118207567044679),(1337,13208332681418425950255),(1341,15167873163),(1354,3449191),(1359,1914056233065988110),(1374,120410617782426),(1380,100954161410866409458188302),(1381,5905973277),(1384,491576),(1393,26106183779),(1404,193522167308361),(1409,1040450275608289415),(1417,544998783005163580),(1425,8120623152),(1426,108202698242195238399959087),(1427,26391433527334),(1432,255041945181199821217651351566),(1443,118761685926023),(1450,66528037232687),(1451,136355885252797),(1453,7583793199),(1455,1040450275608019079),(1458,132506319544525),(1460,23623041053),(1461,63777849147452),(1465,100063678767134),(1469,458800),(1471,7584022607),(1472,1288072927291629590),(1494,15839084643),(1505,544998782736498744),(1513,136351656902713),(1515,136354072821790),(1522,21475827765),(1523,208928684867637),(1524,14315123789751940145186),(1527,14905419600110645796898),(1549,1116991675178483832),(1571,131957301944492),(1588,15168282794),(1589,9664061455),(1593,226506979254320),(1596,132506319167658),(1603,98967590600734),(1612,8043600154838469697559),(1626,14631010397),(1636,132504708554922),(1641,124806650757288),(1643,753752),(1647,14630494238),(1648,745552),(1659,1116992770998689846),(1676,1771099123350428106766),(1678,1441283832623792176),(1696,98967590600782),(1704,1035926881885814886),(1713,175929444237359),(1719,287),(1725,432),(1729,1040432681274515591),(1741,136351656124446),(1754,1117024661197946937),(1761,206716307021912),(1762,175929444130845),(1767,10469621821),(1769,108202661326189092844003375),(1788,1121496924475957398),(1795,131951865233469),(1796,8855419025868774957083),(1804,1288055334031802385),(1810,1441283832623333423),(1814,1121523313090437255),(1819,166029410197518),(1823,131946630225967),(1830,136351656296505),(1837,193521630535759),(1841,136349643120718),(1844,136349911810141),(1845,10469744718),(1846,131951865233501),(1849,131948911910927),(1866,1117024663345430617),(1874,8080646800015419990151),(1876,12322780866295170981919),(1879,129756130787467),(1883,14630494286),(1889,1035883992542601231),(1904,136349642858526),(1909,8120885328),(1916,62129386946608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2552012 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c8c5f482e10601 0x393446c886100a2 0x22404a89d30d2e 0x6c01781c100cb) (w 0x6c017809511c6 0x1ce1ee80aa80db 0x7bc0f389b10ca6 0x24446a8862d0646)) (q (w 0x1ec4036887311fe 0xc9c2f884b50e2a 0x1952036c56d0006 0x1ec40f7865300e6) (w 0x2102039c3230e2a 0x87c10786e9014e 0x265c03ac29f0556 0xdac1bf86970d1a))) (q (q (w 0x2b440f389d304ea 0x2dcc64381c1025a 0x20d4423884b10a2 0xc193801b00da) (w 0x3aa4726406d8ada 0x16142c480570ca6 0x1e645788a50386 0x1e413180550429)) (q (w 0x1b74378822b0c2e 0x5ec05a827517d2 0x229442b87110302 0x25e43a3869b1af6) (w 0x28c44ec84b50f62 0x1e630f89d30f4a 0x33dc25a871517ca 0x1b4454883b115e)))) (q (q (q (w 0x15cc329406d8036 0x2fc23882688133 0xbf4181831901f6 0x6c4e986970382) (w 0xefc0fb899a8137 0x29cc2c685b707ae 0x1a04036409d8382 0x8402540038006)) (q (w 0x6c0018347041e 0xc7c01a825c8097 0xd613f8b5b12ee 0x229441d80611155) (w 0x6c025806190ae 0x1b60e08b268097 0x2372053ca9f1461 0x2ae425801b00ce))) (q (q (w 0x3c417d822300b5 0x96438887b50302 0x25e434d872f037e 0xfea02dc9d30f4a) (w 0x98c04482c905c2 0x274c4ec869700b6 0x2fa436781b71462 0xb3c00d80ab17de)) (q (w 0x212c47f88730006 0x16c107834680b7 0x259404e405b8006 0x4441b587310f1e) (w 0x26c14f82ab043e 0x83c2ec8c690bbe 0x1ef42b6806d0322 0x1a5c5188955096a))))) (q (q (q (q (w 0x22404a808f13a6 0x1b6323801b005e 0xb2417082ab00fd 0x218446c8bef17d2) (w 0x17c400182cf00da 0x2544e986970096 0x6c02d802f0112 0x1b403288e280db)) (q (w 0x16c0e0802f012a 0x1a04025406d8036 0x24403a8be88097 0x21440b080d9132e) (w 0x1b441a88470096 0x1c540e08003059e 0x16c4e98697096a 0xb3c03c405b8036))) (q (q (w 0x12c67b801b1076 0xe02d88a90006 0x281429580f5136d 0x12e491876d0d7a) (w 0x20ea02dc22d11b9 0x18b4039406d8152 0x4a402d801a80e7 0x1a04471405b8006)) (q (w 0x8b446c886105d6 0x297c0788019005e 0xc02d81290036 0x52c340816080b7) (w 0x83c63485dd0812 0x15b40018a7b0dd2 0x6c42584b50e2a 0x13c4261407580b6)))) (q (q (q (w 0xbf415580d080f3 0x1a0406c8d9b17de 0x210403a808d0126 0x7044e9869700a2) (w 0x16c41a88471096 0x4a400d806d0036 0xdfc020405b8006 0x2d6c08a8021055e)) (q (w 0x1c5443988ff121e 0xabc15c4021896a 0x21840288d6304fe 0x840e08e7311b2) (w 0x640c080f10112 0xc094822d14be 0x12d438a89790d36 0x274c34b8a3113b2))) (q (q (w 0xd2001c01b00b6 0x212c42681c100a2 0x1c540018835108e 0x1a5c51889d9096a) (w 0x18400d805b13a6 0x72001c01b00b6 0x663a389b90f2e 0xabc325831b0571)) (q (w 0x237c71f897716b6 0x23c52f80f111b2 0x37425a8715012a 0x68a00ecd7b0dda) (w 0x2c8a010c78d033e 0x254471806504b2 0x14632582608083 0x16e20381770bb5)))))) (q (q (q (q (q (w 0x311c030c1771d5d 0x1b606f80be80cb 0x100415f806504ad 0x13e44c380390ed6) (w 0x14413f8009101e 0x1c4437680e101d2 0x1bba004c01b1af6 0x88c3be8bef036e)) (q (w 0x9fc48188f900cb 0x3dc06e80510302 0x1c4437689670f4a 0x2fc0048d7b13a6) (w 0x2600d858101be 0x37448180731229 0x19c376827f04f2 0x2402e8d7b096a))) (q (q (w 0x2600185810036 0xbd41078bad0c2d 0x177c33780a704c2 0x45413f83eb16b6) (w 0x274c3d28d7b0dda 0x6c0048835109a 0x186a004c0030b02 0x83c22f826305f6)) (q (w 0x2d943f28abd0aca 0x274c3d28d7b0dda 0x29a44d8881280bb 0x174018803909aa) (w 0x23f202ec0e10036 0x1ca032c90b00ca 0x194191862d0132 0x4a402e82790f62)))) (q (q (q (w 0x1e940c080511c6e 0x3a407b869b0dda 0x25e46bd84b513a6 0x17c42c0801b0e22) (w 0x1ca028c68100da 0x373c023405d84f2 0xe8c200857f0a3e 0x14400140478072)) (q (w 0x1a0400440518012 0x20d402e80d880cb 0x17642884b5108e 0x242f8805100ca) (w 0x2600185810036 0xb2417a80bd0f4d 0xc6c33781a3006a 0x1c7c37685e3063e))) (q (q (w 0x7408a83eb16b6 0x23642c08e731af6 0xc340809510c2 0x6c02080090036) (w 0xe04060401d8012 0x16043238d6304fe 0x1e5c00d8841106a 0x35ec38f8e73068a)) (q (w 0x106001801b096a 0x174004801d0d02 0x2400e80410be2 0x2600185810036) (w 0xfdc29282dd1039 0x1d244f88a190a72 0x9fc0bd801d8ef2 0x396c4514041914a))))) (q (q (q (q (w 0x9fc0bd87790082 0x6c44f88ab114a 0x179c03088588083 0x133c5af80310902) (w 0x2be4368403180ee 0x22bc67b8a0117ca 0x1c7c3d880310d02 0x12d403380e11372)) (q (w 0x16042da89791af6 0x17c400d889f10ae 0x32c34088ae8063 0xc445185f1114a) (w 0x2f940e940318082 0x1066bd871f00ce 0xc00d861f0061 0x200a001c0091076))) (q (q (w 0x2618c83311b06 0xd52018c2c105a1 0x384535405185aa 0x111c2da8b7f0a1a) (w 0x8441268c4680bb 0x95c0a7817700b6 0x77c1a1806e80c3 0x1ebc0a6823880cb)) (q (w 0x36a036c01b00ca 0x77c1684073812a 0xc641b5814b0142 0x37141f58b5b1046) (w 0x6c6bd871f00e6 0x38b402140738006 0x1b405f80730e02 0x10e001868300c2)))) (q (q (q (w 0x2d6c1b580511b9d 0x9da030c01b00ba 0x133c0808599019a 0x37e4333801109a2) (w 0x42414282c701ae 0x4603287af06a2 0x1b61b582651b9d 0x186341806500c1)) (q (w 0x19619d81d50141 0x58a030c0610005 0x32d40308e731c12 0x6c00881770616) (w 0xc34180650086 0x23c09c846c8023 0x1c1728c7311ae 0x25e44dc84b504fe))) (q (q (w 0xf1c07c8688800f 0x1c442f280d5004e 0x1c73988df11f2 0x1bb43d280dd11ce) (w 0x1a6c3ad87551372 0x2fc4bc8d7b13a6 0x1a0c32380430022 0xc2c0801b05e6)) (q (w 0x35ec0b985b4800f 0x40431f4011812a 0xc5c114828903aa 0x191c04540278622) (w 0x253434188350b02 0x1c426827f1082 0x3a9420440078036 0x40413b8c6908e2))))))) (q (q (q (q (q (q (w 0xc4c1a682f10486 0x65a021c3070f5e 0x15b402140618fa6 0xc00d80070376) (w 0x3cc52f40438d06 0x84436f8129014a 0x2c9c1078231042a 0xb940dc8089011e)) (q (w 0x4402c80a111aa 0x2d6c13f831906d6 0x19625a879707d6 0x17940c0805700c5) (w 0x237c476890f1592 0x37403289031ce6 0x35ec34d87470dda 0x1c001801b12f2))) (q (q (w 0x1be448740578086 0x240c46f88ed1d2a 0x235429f865c80c7 0x16407788dd11c6) (w 0x12d43d8879704fe 0x35ec37680dd00c6 0x1c021801b00ae 0x16a41ee84328087)) (q (w 0x2d6c5bf8ef90e8a 0x21044238835129a 0x213413f80071096 0x2b42003c01b0086) (w 0x26e404281e300c2 0x78c248404392f2 0x15e006827504f2 0x1a02cc7150eda)))) (q (q (q (w 0x117c28040618d02 0x18e013829f0d0e 0x335c31984450711 0x159473486170e8a) (w 0xa6c60d83270586 0x1fc42f280591026 0x1e94135827d096a 0x35ec3768e3713a6)) (q (w 0x2fa4571861680cb 0x9ac0328be50c5a 0x38dc013829f005a 0x1bb43d280e10252) (w 0x16d411680110e3e 0x16042598d7b13a6 0x12e47544065812a 0x332473483f719ae))) (q (q (w 0xca460d81010586 0x1d1c3f888130536 0x16d407580e112f2 0x4413e8065017e) (w 0x344369809e80e7 0x38dc13c8bef17d2 0x1d426e8dc280eb 0x3cc07c807317ca)) (q (w 0x4438f86ed0f62 0x35ec25a85b5045a 0x16041798065017e 0x1c030801b012a) (w 0x85413140658006 0x1b74000801f00e7 0x9d405a8be900ea 0xc542cc83268003))))) (q (q (q (q (w 0x135418c84d10562 0x18d41bf8b6b098a 0x13a42728032803f 0x24d41c6865504de) (w 0x1af435f811f140a 0x2ec3d286868067 0x23c17589d3017a 0x9e4019818302fe)) (q (w 0xc446b407584ea 0x12c004836b00da 0x23640c1847d0d92 0x19540838e628063) (w 0x1c64527893500c6 0x1b647183950e2a 0x41c01c85e700b5 0x24163880310c6))) (q (q (w 0x18b403683190662 0xdac1aa403991c6 0xe541c980230012 0x235426e85331596) (w 0xda02dc8e30072 0x77c1e5810b007a 0x8941aa802d09fe 0x2fc011836b0586)) (q (w 0x235c44581311382 0x18b403a812900b6 0x160446c886111c6 0xb0201bc01b0be2) (w 0x235c1ca805b0012 0x5fc491804b0e2a 0xc403e8c6b006e 0x16042f8801b00ea)))) (q (q (q (w 0x238c316886111b2 0xc003806500c2 0x19540238e628063 0xb0c735403791c6) (w 0xc641c682b110a6 0x293c3d887bd006e 0x1f8c471862d00c6 0x2c4a01bc01b04fa)) (q (w 0x404161821d1cd6 0x200c14d83291a82 0xf607080eb09ba 0xac427f83391005) (w 0x8c11182c301ce 0x235c00f813117de 0x9c01b802d1d6e 0x2364094803d017e))) (q (q (w 0x1f8c07088e310c2 0x1a1a00fc01b04fa 0xbac3d280b70172 0x7c0c0808f13a6) (w 0x6c13a82790066 0x218446c85810be2 0x218a00fc8e30c5a 0x157418c80090496)) (q (w 0x200c56581410092 0x235407c80eb09ba 0x18b443085070072 0x2d4094801f11c6) (w 0x77c104806e804f 0xdac10883550202 0x4c44e080bf0046 0x4a401388d71116)))))) (q (q (q (q (q (w 0x7c07088e30c5a 0x373c26a8bc2804f 0xb040a58b030012 0xd52016c8e30072) (w 0x240a582b10492 0x2b2c2ae80230632 0x18b401688d509ba 0x2c0c028400991c6)) (q (w 0xac418c850509aa 0x8c1b587e30586 0x270c4e080bf1c32 0x2446b888b0096) (w 0xc4070801f004e 0x18b446c85f10036 0x1c032806111c6 0x2ec34340098006))) (q (q (w 0x1c4404782eb017a 0x7e4e987a514be 0x9e05b80b90f4d 0x2016c08f05d5) (w 0x23fc488834117ca 0x63768e370e3e 0xab41d6899d0025 0x6c0dd830f075e)) (q (w 0x2d41dc83d88027 0x4c02c88128063 0x141c5b2803111e2 0x242c094801b012a) (w 0x2f9c00a87268027 0xf1c48586f50236 0x242c1a0801311fa 0x1c7c4bc87470d36)))) (q (q (q (w 0x1bb471b84b50f7a 0x8b400080b50252 0xbcc6bd80950b6a 0x18540f940138036) (w 0x1a1c237839f0926 0x2fa439786f10456 0xd0413a827917de 0x1c7c5f286ed1c6e)) (q (w 0x194c1c68010802b 0xc400a8573038a 0x1ec44bc874705e6 0x274c3d284b50f7a) (w 0x35ec37680951c6e 0x18b42da822d016a 0x70c36e80728023 0x38dc1a0827517d2))) (q (q (w 0xef419f40318dda 0x15cc2b8826b0b16 0x2f9400883c70062 0x38dc05a80010026) (w 0xbcc04a85b5045a 0x25e434d856d0be2 0x2a546bd86ed0e3e 0x600d89d30f4a)) (q (w 0x185c25b85850ca1 0x54131822b0d0e 0x2fa409d80550de2 0x1a6c0c083410062) (w 0x12d43d886ed12f2 0x1c7c5f289d30f4a 0xb400f80271af6 0x238c29f801f004e))))) (q (q (q (q (w 0x446e88d910c2 0x2400d85f105e6 0x6003800300c2 0x9e4001c69504a1) (w 0x1e423883504ea 0x2dec1c0832f0005 0x1c7c5f28007145a 0x20d44bc8d7b1372)) (q (w 0x214400d8841108e 0x240a000c00100c2 0xe2b985750102 0x1e2004c33d0141) (w 0xcb408640118772 0x60a009c56b009a 0x1d744b3811d0c3e 0x56c0dc83b10982))) (q (q (w 0x6c2b5805f12b2 0x4a00ac0bf0002 0x4a411f4013898e 0x6c5c0818101c2) (w 0x6c04a8001034a 0x50200fc001034a 0x14240b380b3093a 0x1abc430880302ae)) (q (w 0x22404780951246 0x25dc44287150e32 0x9e21580bf04fe 0x1ed4442892300b1) (w 0x203c48188771156 0x2fc0138e7311be 0x25c29440278856 0x83c11882d71482)))) (q (q (q (w 0x346436486c1031e 0x404a8b811472 0xb600d827f0b02 0xc64018321113d) (w 0x9c018802d1345 0x4c215805f0036 0xb632386810002 0xe9400585bd0ea1)) (q (w 0x15ac19385ed007e 0x218400b88028017 0x1c7c4b386b111b2 0xa643ae8089012a) (w 0x9c005845f097e 0xb45e98133002a 0x10ac05f805f0036 0x22aa009c0010026))) (q (q (w 0x1afc13f891505fe 0x6c04a8b81110a 0x1c44bb40158002 0x5446f889f11c6) (w 0x56000805f0036 0x44c00bc3eb0035 0x9fc03340278002 0xc400d80010226)) (q (w 0x1fd4190883a805b 0x9e013802d0067 0x70440688ff00ad 0x1c5404a8885027e) (w 0xb65c089230eda 0xb445280570ff9 0x276438a876d1c6e 0x22145c086c11246)))))))) (q (q (q (q (q (q (w 0xbc406402d812a 0x3262017c01b01d2 0xbc3fe8029082a 0x6c01680950002) (w 0xbe0278d7a8053 0x200c44f88dd01d2 0xa600d80010052 0x279418089df00b1)) (q (w 0x9d413c8042806f 0xe600d8847106a 0x984006808d0221 0x1c5438e893d1372) (w 0x3940768039072a 0x20ec42581c1006e 0x20d442387f51082 0x2f4a006c01b0052))) (q (q (w 0x4c013800d0d02 0xb40f0889e801b 0xda013c01b0002 0x210441d884b0382) (w 0x9c41a88470fea 0x4440640278036 0x27b434b801b0642 0x7ec4544011952a)) (q (w 0x2e0435f80110ffa 0x9c01880330036 0x4c00680bf0856 0x1613a8004801b) (w 0x2d5c0158c79010d 0xd6c10381d505de 0xadc3108733054a 0x8f42b5887b052a)))) (q (q (q (w 0xcac26940118002 0x7e6b7801e8027 0x11fc0c683e30025 0x21343408bd710a2) (w 0x4e0088001002e 0x48c33881191099 0x6c00081a509be 0x5c0098842802f)) (q (w 0x83c4ad40138fea 0x21341c5827f0146 0x6b40d581b906d6 0x544152835b0d02) (w 0x7c00983191dc2 0x34008801b0002 0xeb40eb857c801b 0x174420081010332))) (q (q (w 0x32413b827b057a 0x4e000856b00d2 0x15f41d185c10ea1 0x15ac13d81010f0a) (w 0x5e2b5806900a6 0x3b0a013c0b1052d 0x400d8711009e 0x1409640299af6)) (q (w 0x400d8847106a 0xbc00d40059076 0xa4c0c3402b8002 0x15ac23f8453098e) (w 0x247c00c402d8002 0x9fc1d040198f0e 0x22ac30f889f003a 0x66a00ec857114a))))) (q (q (q (q (w 0x1f0c23f80830526 0xd2017c001001a 0xc64ec87150636 0x39b4703826716d1) (w 0x38940018dc51a3a 0x1c543b680dd0036 0x248c35a8a4113b2 0x6c3b186bd0d82)) (q (w 0x4a40a5801d0046 0x6c000805f0026 0xa2001c02f017e 0x74009c0bf01f6) (w 0x76001802f0036 0x1f4c2a1834b12b5 0x1dfc04682b50dc6 0x2cc42d385a90efa))) (q (q (w 0x374c13f8b250ace 0x21044a681c10032 0x211c41d884b109a 0x2fc001801d106a) (w 0x6c2838001005e 0x3ec2f440038d06 0xec43ae84c08033 0xc8c26e894b004a)) (q (w 0x1a0400d801901f6 0x402f80010ad6 0x66001802d017e 0xeb200ec40705bd) (w 0x2c01d847b02d2 0x11243ee801d1066 0x22bc44f8eeb087e 0xaf45b280bf0032)))) (q (q (q (w 0x42b5802d008a 0x2e0018681001a 0x172c30582731595 0x161c2448645035a) (w 0x52c0d7872b0046 0x1a1406184d5075e 0x2d1c402857b09e6 0x11fc1478833020a)) (q (w 0xab4340800d0002 0x28041dc810e8033 0x4c452889f1152 0x2c0008019017e) (w 0x1200cc0030d02 0x1642588510382 0x2c00c883b1b36 0xe00186810036))) (q (q (w 0x3406981030f5d 0x2e3418001047a 0xcd4669848d0565 0xd243c182550632) (w 0xccc00586811066 0x3400080030576 0xa4058807a8007 0x6c02e886111ba)) (q (w 0x38c05680010226 0x6600980ac8017 0xc200ec0211ac5 0x12d451883eb0382) (w 0x1eba010c84b109a 0x42b584c7065a 0xc0008069002e 0x5c001800a802f)))))) (q (q (q (q (q (w 0x5c00180188017 0x88400e400b8016 0x23fc43988f7121e 0x1c543cb831f0636) (w 0x12d40f0802b0d36 0x6c00080fb12f2 0x211c010883a8033 0x6c00b800b106a)) (q (w 0x36d407d80148017 0x1ac08940159156 0x6a00bc0010036 0x2fc00a800b00d6) (w 0x402f800b002e 0x36d40f080be802b 0x442681131156 0x9c01540178036))) (q (q (w 0x6c488887f11fa 0x8600d8b55003b 0x8405f8b550031 0x14dc0ba40198036) (w 0x13941f58b5b089a 0x22bc4fc8ce109d2 0x6442b88a51146 0x5400b83450036)) (q (w 0x2e001801b0016 0x6b40d580a30715 0x40c18e818b040e 0x34c19e800901fe) (w 0x411e800d0036 0x2600586830022 0x3adc33a400b8d02 0x1bec4df8a051d52)))) (q (q (q (w 0x22540dc83030dfe 0x3c14f85df0b7a 0x12c429483f70c56 0x5dc16f8829007e) (w 0x56c41983b10996 0x134263832d01c2 0x42b583270036 0x235c44588e2801b)) (q (w 0x3405f80fb0b6a 0x2c00480030036 0x192413c8170801b 0x27e403385e50c9a) (w 0x227c30f8ce1022e 0x215c45288a3115e 0x17c4001801b001a 0x942006c00b0012))) (q (q (w 0x23fc43988dd0082 0x15cc0c982ca801f 0x3c0e0884f132e 0x1a5c078827504f2) (w 0xa45918ad11372 0x74191897913a6 0x942007c0010036 0x227c4bc80411372)) (q (w 0x4642b88a5115e 0x6c008800f0025 0x36005800d0006 0x20ec6cd805f0009) (w 0x400d800b001a 0xe52005c01f000b 0x1db431c864d000e 0x12d408b8cd70e2a))))) (q (w 0x211c66f8851108a 0x140d286810016 0x6c00180090be2 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h32 h48 h55 h59 h61 h62 h79 h95 h96 h97 h103 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2552012 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3926,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),(R u117 Z1886 117),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z305,Z4014,Z305,Z305⟩,Z1192,Z2103,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,(R (R Z1366 u31 31) u59 59),(R Z2272 u112 112),Z3578⟩,⟨(R (R Z748 u16 16) u31 31),(R u62 (R u32 Z1515 32) 62),Z2594,Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u117 Z1059 117),(R u98 Z1938 98),Z2958⟩,⟨⟨(R Z377 u16 16),Z4039,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1236,(R u34 Z2137 34),Z3351⟩,⟨Z614,(R u32 Z1400 32),(R Z2327 u125 125),Z3620⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨Z184,(R (R Z3969 u79 79) u103 103),Z184,Z184⟩,(R u82 Z1108 82),(R u48 Z2013 48),Z3001⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R Z2195 u59 59),Z3464⟩,⟨Z643,Z1440,(R (R Z2378 u112 112) u126 126),Z3682⟩,⟨Z935,Z1769,Z2682,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3993 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3112⟩,⟨⟨Z512,(R Z4111 u103 103),Z512,Z512⟩,(R u82 Z1316 82),Z2231,Z3524⟩,⟨(R Z694 u16 16),(R (R Z1495 u95 95) u125 125),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3733⟩,⟨Z964,(R u98 Z1826 98),(R u62 Z2767 62),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R (R Z1900 u97 97) u103 103),(R u128 Z2903 128)⟩,⟨⟨Z314,(R Z4022 u103 103),Z314,Z314⟩,(R u32 Z1200 32),(R Z2114 u97 97),Z3319⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,Z1375,Z2283,Z3589⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z1548 u96 96) u126 126),Z2610,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1069 117),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,Z1248,(R u98 Z2152 98),Z3417⟩,⟨Z618,(R u32 Z1406 32),(R u48 Z2331 48),Z3637⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z2654,Z3841⟩⟩,⟨⟨⟨Z194,(R Z3974 u79 79),Z194,Z194⟩,(R u82 Z1115 82),(R u48 Z2020 48),Z3085⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,Z2205,Z3489⟩,⟨Z653,Z1453,(R u63 (R u48 Z2388 48) 63),Z3688⟩,⟨Z940,Z1782,Z2696,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1176 u95 95),Z2077,Z3117⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R u82 Z1325 82),(R u48 Z2240 48),Z3540⟩,⟨Z705,(R (R Z1499 u95 95) u125 125),(R Z2513 u53 53),Z3741⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),(R u117 Z2783 117),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u34 Z1916 34),Z2922⟩,⟨⟨Z318,Z4027,Z318,Z318⟩,Z1212,(R u34 Z2119 34),Z3325⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z1962,Z2969⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1260,(R u98 Z2163 98),Z3439⟩,⟨Z622,(R u32 Z1413 32),(R u62 (R u48 Z2341 48) 62),Z3651⟩,⟨(R u82 Z910 82),Z1746,Z2665,Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3979 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u48 Z2028 48),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨(R Z665 u79 79),(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3704⟩,⟨Z950,Z1799,(R u117 Z2733 117),Z3885⟩⟩,⟨⟨⟨Z275,Z4004,Z275,Z275⟩,(R (R Z1181 u95 95) u119 119),Z2088,(R u62 Z3196 62)⟩,⟨⟨Z524,Z4122,Z524,Z524⟩,(R u82 Z1334 82),Z2252,Z3553⟩,⟨Z718,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z2859,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,Z1224,(R u34 Z2128 34),Z3335⟩,⟨Z606,Z1394,Z2320,Z3616⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2636,Z3829⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z3963 u79 79),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u18 Z1089 18),(R Z1982 u55 55),(R u62 Z2978 62)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,Z2179,Z3458⟩,⟨Z632,Z1428,(R u62 (R u48 Z2345 48) 62),Z3665⟩,⟨Z917,Z1763,Z2678,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,Z2053,(R u128 Z3108 128)⟩,⟨⟨Z497,(R Z4106 u103 103),Z497,Z497⟩,(R u18 Z1302 18),Z2226,Z3505⟩,⟨(R Z670 u79 79),Z1478,(R u63 Z2402 63),Z3721⟩,⟨Z960,(R u34 Z1810 34),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z293,Z4010,Z293,Z293⟩,(R u32 Z1187 32),Z2094,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1349,Z2259,Z3572⟩,⟨Z722,Z1508,(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R u82 Z997 82),Z1854,Z2878,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3928 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1008 82),Z1887,(R u128 Z2896 128)⟩,⟨⟨Z308,Z4017,Z308,Z308⟩,(R u32 Z1196 32),Z2106,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,(R (R Z1367 u31 31) u59 59),(R Z2274 u112 112),Z3579⟩,⟨(R (R Z749 u16 16) u31 31),(R u62 (R u32 Z1516 32) 62),Z2597,Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3949 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1239,(R u98 Z2145 98),Z3372⟩,⟨Z615,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2647,Z3835⟩⟩,⟨⟨⟨Z185,(R Z3970 u79 79),Z185,Z185⟩,(R u82 Z1109 82),Z2014,(R Z3016 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R Z2196 u59 59),Z3465⟩,⟨Z650,(R Z1441 u96 96),(R (R Z2379 u112 112) u126 126),Z3683⟩,⟨Z936,Z1770,Z2690,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3994 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2067,(R u128 Z3114 128)⟩,⟨⟨Z513,(R Z4112 u103 103),Z513,Z513⟩,(R u82 Z1319 82),Z2233,Z3525⟩,⟨(R Z695 u16 16),(R (R Z1496 u95 95) u125 125),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3735⟩,⟨Z966,(R u98 Z1827 98),(R u62 Z2768 62),(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z1905,(R Z2908 u119 119)⟩,⟨⟨Z315,Z4023,Z315,Z315⟩,(R u32 Z1202 32),(R Z2115 u97 97),Z3321⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,Z1381,Z2285,Z3591⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z1552 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R u98 Z1950 98),Z2965⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,Z1251,(R u98 Z2154 98),Z3424⟩,⟨Z619,(R u32 Z1407 32),(R u62 (R u48 Z2332 48) 62),Z3639⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),Z2655,Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3975 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),Z2021,Z3086⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,Z2211,Z3491⟩,⟨Z654,Z1455,(R u63 (R u48 Z2390 48) 63),Z3691⟩,⟨Z941,Z1792,Z2697,Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),Z2080,(R Z3121 u123 123)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u82 Z1328 82),(R u48 Z2241 48),Z3542⟩,⟨Z713,Z1500,(R u117 Z2525 117),Z3756⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R u117 Z2789 117),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1046 u53 53),(R u34 Z1917 34),Z2932⟩,⟨⟨Z319,Z4028,Z319,Z319⟩,Z1214,(R u34 Z2122 34),Z3327⟩,⟨⟨(R Z588 u16 16),Z4162,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1391 u123 123),(R Z2302 u61 61),Z3613⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2623,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z1965,(R u62 Z2971 62)⟩,⟨⟨(R u1 Z411 1),(R Z4053 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,Z2170,Z3445⟩,⟨Z628,Z1418,(R u48 Z2342 48),Z3654⟩,⟨(R u82 Z912 82),Z1751,Z2670,Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3981,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u48 Z2029 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨(R Z666 u79 79),(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3706⟩,⟨Z951,(R u34 Z1800 34),(R u117 Z2736 117),Z3886⟩⟩,⟨⟨⟨Z283,Z4005,Z283,Z283⟩,Z1182,Z2089,(R u62 Z3197 62)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,Z1341,Z2253,Z3559⟩,⟨Z719,(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),Z2871,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1053 117),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1227,(R u34 Z2131 34),Z3337⟩,⟨Z607,(R u32 Z1395 32),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨Z172,(R Z3964 u79 79),Z172,Z172⟩,(R u18 Z1094 18),(R Z1983 u55 55),Z2989⟩,⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,Z2185,Z3460⟩,⟨Z633,Z1429,Z2362,Z3668⟩,⟨Z924,Z1764,Z2679,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3985,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2056,(R u128 Z3109 128)⟩,⟨⟨Z498,(R Z4107 u103 103),Z498,Z498⟩,(R u18 Z1303 18),(R u48 Z2228 48),Z3506⟩,⟨Z671,Z1479,(R u48 Z2446 48),Z3722⟩,⟨Z961,(R u34 Z1811 34),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1189,Z2096,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1355,Z2265,Z3574⟩,⟨Z723,(R u62 Z1510 62),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u82 Z998 82),Z1867,(R (R Z2880 u55 55) u64 64),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3929,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u117 Z1888 117),Z2898⟩,⟨⟨Z309,Z4018,Z309,Z309⟩,(R u32 Z1197 32),Z2109,Z3317⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,Z1369,(R Z2275 u112 112),Z3582⟩,⟨(R Z750 u31 31),Z1532,Z2598,Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u117 Z1064 117),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,Z1242,(R u98 Z2148 98),Z3385⟩,⟨Z616,Z1403,Z2329,Z3633⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2652,Z3837⟩⟩,⟨⟨⟨Z186,(R Z3971 u79 79),Z186,Z186⟩,(R u82 Z1113 82),(R u48 Z2016 48),(R Z3017 u126 126)⟩,⟨⟨(R u65 Z443 65),(R Z4079 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2198,Z3467⟩,⟨Z651,(R Z1446 u96 96),(R (R Z2381 u112 112) u126 126),Z3684⟩,⟨Z937,Z1780,Z2692,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1161,Z2070,(R u128 Z3115 128)⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u82 Z1322 82),(R u48 Z2235 48),Z3536⟩,⟨(R Z697 u16 16),(R (R Z1497 u95 95) u125 125),Z2488,Z3737⟩,⟨Z967,(R u98 Z1828 98),(R Z2776 u53 53),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u34 Z1906 34),Z2912⟩,⟨⟨Z316,Z4024,Z316,Z316⟩,Z1205,(R Z2116 u97 97),Z3323⟩,⟨⟨(R Z559 u79 79),Z4150,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3593⟩,⟨Z830,(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z1955,(R u62 Z2966 62)⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,Z1256,(R u98 Z2157 98),Z3427⟩,⟨Z620,(R u32 Z1411 32),(R u48 Z2333 48),Z3641⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),Z2656,Z3849⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3977 u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1120 82),(R u48 Z2025 48),Z3087⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z663,Z1464,(R u63 (R u48 Z2392 48) 63),Z3697⟩,⟨Z948,(R (R Z1794 u97 97) u103 103),Z2699,Z3883⟩⟩,⟨⟨⟨Z244,Z4002,Z244,Z244⟩,(R (R Z1179 u95 95) u119 119),Z2083,(R u62 Z3194 62)⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R u82 Z1329 82),(R u48 Z2242 48),Z3543⟩,⟨Z716,(R u32 Z1501 32),(R Z2538 u97 97),Z3758⟩,⟨(R u18 Z973 18),(R u98 Z1838 98),Z2795,Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3940 u79 79),Z88,Z88⟩,(R Z1048 u53 53),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z320,Z4030,Z320,Z320⟩,Z1215,(R u34 Z2125 34),Z3328⟩,⟨⟨(R Z590 u16 16),Z4163,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1392 u95 95) u123 123),Z2307,Z3614⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2624,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3961 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z1971,(R u62 Z2972 62)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1264,Z2172,Z3452⟩,⟨Z630,Z1423,(R u62 (R u48 Z2343 48) 62),Z3661⟩,⟨(R u82 Z914 82),Z1752,Z2671,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3982,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,(R u48 Z2031 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4103 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1297 18),Z2223,Z3500⟩,⟨(R Z667 u79 79),(R Z1472 u61 61),(R u63 Z2399 63),Z3716⟩,⟨Z952,(R u34 Z1801 34),(R u117 Z2745 117),Z3895⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u32 Z1184 32),Z2091,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1343,Z2257,Z3560⟩,⟨Z720,Z1506,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u18 Z983 18),Z1850,Z2872,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3944,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,(R u98 Z1936 98),Z2946⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4036,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1234 u96 96),(R u34 Z2132 34),Z3339⟩,⟨Z612,Z1398,(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨Z173,(R Z3965 u79 79),Z173,Z173⟩,(R u82 Z1103 82),(R Z1984 u55 55),Z2994⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,(R Z2191 u59 59),Z3462⟩,⟨Z634,Z1430,Z2364,Z3670⟩,⟨Z926,Z1765,Z2680,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),(R u128 Z3110 128)⟩,⟨⟨(R Z509 u66 66),(R Z4108 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1305 18),(R u48 Z2229 48),Z3517⟩,⟨Z679,Z1481,(R (R u48 Z2456 48) u64 64),Z3724⟩,⟨Z962,(R u34 Z1813 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,(R u32 Z1190 32),Z2097,(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z536,Z4131,Z536,Z536⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3575⟩,⟨Z735,(R u32 Z1512 32),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u82 Z999 82),(R Z1875 u53 53),(R (R Z2881 u55 55) u64 64),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),(R u117 Z1898 117),(R u128 Z2900 128)⟩,⟨⟨Z310,Z4020,Z310,Z310⟩,(R u32 Z1199 32),(R Z2112 u97 97),Z3318⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,Z1370,Z2276,Z3587⟩,⟨Z814,Z1534,Z2604,Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1065 117),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,Z1247,(R u98 Z2151 98),Z3395⟩,⟨Z617,Z1404,(R u48 Z2330 48),Z3635⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z2653,Z3840⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3973 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R u48 Z2019 48),Z3071⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2200,Z3488⟩,⟨Z652,Z1447,(R u63 (R u48 Z2385 48) 63),Z3686⟩,⟨Z938,Z1781,Z2693,Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2076,(R u128 Z3116 128)⟩,⟨⟨Z517,Z4116,Z517,Z517⟩,(R u82 Z1323 82),(R u48 Z2236 48),Z3539⟩,⟨Z700,(R Z1498 u125 125),(R Z2511 u53 53),Z3739⟩,⟨Z970,(R u98 Z1829 98),(R u117 Z2782 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u34 Z1910 34),Z2921⟩,⟨⟨Z317,Z4026,Z317,Z317⟩,Z1211,Z2117,Z3324⟩,⟨⟨(R Z560 u79 79),Z4154,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z1959,Z2968⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1259,(R u98 Z2160 98),Z3434⟩,⟨Z621,(R u32 Z1412 32),(R u62 Z2339 62),Z3642⟩,⟨(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3978 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),(R u48 Z2026 48),Z3091⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3703⟩,⟨Z949,(R (R Z1795 u97 97) u103 103),(R u117 Z2732 117),Z3884⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4003,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2086,(R u62 Z3195 62)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R u82 Z1332 82),Z2247,Z3546⟩,⟨Z717,(R u32 Z1502 32),Z2541,Z3759⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),(R Z2805 u126 126),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3941,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z323,Z4031,Z323,Z323⟩,Z1218,(R u34 Z2126 34),Z3333⟩,⟨⟨Z596,Z4165,Z596,Z596⟩,(R (R Z1393 u95 95) u123 123),Z2311,Z3615⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),Z2630,Z3826⟩⟩,⟨⟨⟨Z139,(R Z3962 u79 79),Z139,Z139⟩,(R u18 Z1088 18),(R Z1979 u55 55),(R u62 Z2977 62)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2174,Z3456⟩,⟨Z631,Z1424,(R u48 Z2344 48),Z3663⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,Z2673,Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,Z2034,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z486,(R Z4104 u103 103),Z486,Z486⟩,(R u18 Z1299 18),(R u48 Z2224 48),Z3503⟩,⟨(R Z668 u79 79),(R (R Z1473 u31 31) u61 61),(R u63 Z2401 63),Z3719⟩,⟨Z953,(R u34 Z1802 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1186,Z2093,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,Z1344,Z2258,Z3561⟩,⟨Z721,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u18 Z985 18),Z1852,Z2875,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 Z1058 117),(R u98 Z1937 98),Z2948⟩,⟨⟨Z353,(R Z4038 u103 103),Z353,Z353⟩,Z1235,(R u34 Z2134 34),Z3341⟩,⟨Z613,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨(R u18 Z890 18),(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨Z175,(R Z3967 u79 79),Z175,Z175⟩,(R u82 Z1107 82),Z2011,Z2995⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,(R Z2193 u59 59),Z3463⟩,⟨Z637,Z1436,(R (R Z2376 u112 112) u126 126),Z3680⟩,⟨Z934,Z1768,Z2681,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3991,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3111⟩,⟨⟨(R Z510 u66 66),(R Z4110 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1306 18),(R u48 Z2230 48),Z3521⟩,⟨Z690,Z1490,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3726⟩,⟨Z963,Z1824,Z2753,Z3902⟩⟩,⟨⟨⟨Z302,Z4013,Z302,Z302⟩,(R u32 Z1191 32),Z2102,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,(R (R Z1364 u31 31) u59 59),(R Z2270 u112 112),Z3577⟩,⟨(R (R Z747 u16 16) u31 31),(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u82 Z1000 82),(R Z1877 u53 53),(R (R Z2883 u55 55) u64 64),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
