import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2253970 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279034) (lf 90119) (lf 90119)) (lf 7315234859) (lf 1744981) (lf 3416479)) (node (lf 1171471) (lf 101167352135846) (lf 121510733439179) (lf 3162443)) (node (lf 10268893319) (lf 127008023060679) (lf 15504007367) (lf 3424627)) (node (lf 352291) (lf 14832738445) (lf 13577380161132188794928) (lf 15435874332))) (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 1761367) (lf 3195173)) (node (lf 11745222791) (lf 12416639129) (lf 14832853197) (lf 3473751)) (node (lf 84628054144109948558278664) (lf 14027399367) (lf 136905372803303) (lf 3359103)) (node (lf 56628540203047) (lf 13893165199) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 92918464454791) (lf 133055537627226) (lf 92918464454791) (lf 92918464454791)) (lf 63225610018867) (lf 118761685827734) (lf 3522863)) (node (lf 7674638256168252833928) (lf 4228341807) (lf 12987084339227268874272) (lf 3514795)) (node (lf 50029725442059) (lf 50033081278475) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 3288670247) (lf 132505178579089) (lf 13872528070710125199448) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 7852204085) (lf 136903762043081) (lf 3506491)) (node (lf 14161436819) (lf 1745097) (lf 1908965) (lf 3441003)) (node (lf 87971266216078) (lf 1053962173263995018) (lf 1974507) (lf 15369175064)) (node (lf 15637749897) (lf 63228026183699) (lf 1941725) (lf 12214640694)))) (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 5704933397) (lf 3547567)) (node (lf 43431850270727) (lf 100617260679318) (lf 120960977617098) (lf 3408207)) (node (lf 118209782161559) (lf 127008023044231) (lf 1908841) (lf 3178869)) (node (lf 1400995) (lf 44535523139599) (lf 64329148555347) (lf 16643981340))) (node (node (node (lf 13355786375) (lf 14362124374) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 12617996333166656897094) (lf 3162407)) (node (lf 26939175854093) (lf 16711622825) (lf 778319) (lf 3359067)) (node (lf 119307817394327) (lf 14564335817) (lf 136905372803241) (lf 3473791)) (node (lf 88859811120682653817520134) (lf 5436465225) (lf 66528305913909) (lf 15435874339))) (node (node (node (lf 110512261177481) (lf 15704342629) (lf 110512261177481) (lf 110512261177481)) (lf 63225878470707) (lf 5973401673) (lf 3309875)) (node (lf 3422773267) (lf 1515681) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 14698111123) (lf 99740291179273090748661770) (lf 15772442827) (lf 131951059927056)) (node (lf 7046832169) (lf 1080978823360118928) (lf 136905641238745) (lf 11677769774))) (node (node (node (lf 13624254603) (lf 136355548954736) (lf 13624254603) (lf 13624254603)) (lf 31339772796967) (lf 136903761928345) (lf 3547567)) (node (lf 46731190542357) (lf 1876181) (lf 57731273482311) (lf 3244397)) (node (lf 10738647182) (lf 7315497035) (lf 1925351) (lf 133051108442136)) (node (lf 58827026571307) (lf 120410953392339) (lf 778303) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 16241279043) (lf 89070240874630) (lf 89070240874630)) (lf 11142112670088899674126) (lf 14564368595) (lf 3522833)) (node (lf 113809185431691) (lf 31339772715033) (lf 1810525) (lf 3539279)) (node (lf 12282159239) (lf 1646665) (lf 66527500755017) (lf 3252619)) (node (lf 1384611) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 119311441748167) (lf 3326247)) (node (lf 82209907429036952849072136) (lf 34638576115739) (lf 6241853521) (lf 3539291)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 8855486620552901755048) (lf 9663905808)) (node (lf 127004935774343) (lf 7583965261) (lf 136905641320661) (lf 16107044899))) (node (node (node (lf 900812294652559497) (lf 16241279077) (lf 900812294652559497) (lf 900812294652559497)) (lf 92487031301390908245950482) (lf 8120901717) (lf 3473719)) (node (lf 10134659219) (lf 581699) (lf 1089997568963535010) (lf 3457383)) (node (lf 51129237069837) (lf 129207314784459) (lf 62129722712109) (lf 10939990040)) (node (lf 12416524455) (lf 50033618231379) (lf 136905574121656) (lf 131953073193006))) (node (node (lf 11476885643) (lf 11437260579666835947558) (lf 1117012018962432152) (lf 3260741)) (node (lf 47830433718291) (lf 56630151028807) (lf 1612345848116297798) (lf 3375473)) (node (lf 2214830105) (lf 14027432139) (lf 1892527) (lf 12214255644)) (node (lf 58827831894059) (lf 120410953375891) (lf 1056881) (lf 13825065018)))) (node (node (node (node (lf 2617368583) (lf 13825253454) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 16443449557) (lf 3522841)) (node (lf 13892722831) (lf 66524279021593) (lf 6241820701) (lf 3424597)) (node (lf 7896026202252887867526) (lf 7047094345) (lf 66528037642281) (lf 3506553)) (node (lf 30239724216359) (lf 14027448519) (lf 134706483585203) (lf 13825064995))) (node (node (node (lf 1122313) (lf 15369715802) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 118761685926086) (lf 3408175)) (node (lf 7674566190327676371080) (lf 1414164371814563866) (lf 12986931216839938277408) (lf 3375457)) (node (lf 1269787) (lf 58829174317131) (lf 59930565173291) (lf 9664151568)) (node (lf 8486285992611741450374) (lf 132505178595533) (lf 2039929) (lf 16643981347))) (node (node (node (lf 2885804043) (lf 128658296356966) (lf 2885804043) (lf 2885804043)) (lf 133052920774802) (lf 8120901657) (lf 3359035)) (node (lf 12013723795) (lf 630857) (lf 860261) (lf 3309929)) (node (lf 10805797015) (lf 129206509461643) (lf 16175177963) (lf 113259898847256)) (node (lf 11879653513) (lf 63227623530515) (lf 1121530463204868280) (lf 12214362166))) (node (node (lf 15944059559947) (lf 101717107957911) (lf 12765570287955625001034) (lf 3211591)) (node (lf 47832446984211) (lf 56630687883271) (lf 15638257891) (lf 3506545)) (node (lf 1319065) (lf 14832771277) (lf 62129722695761) (lf 14362001436)) (node (lf 95668988559498) (lf 981902380739747986) (lf 3227907) (lf 1876026))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981370) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 5973385299) (lf 3449251)) (node (lf 25839664226315) (lf 101167352135830) (lf 121510733439131) (lf 3244363)) (node (lf 12282175639) (lf 118210990497927) (lf 15504007335) (lf 3473779)) (node (lf 417827) (lf 8707854109071898132620) (lf 13577380161131920359472) (lf 15704342556))) (node (node (node (lf 79187223900077411688054791) (lf 133054732320846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189365777) (lf 48934106587207) (lf 3227941)) (node (lf 13892706439) (lf 16711622839) (lf 121510666338508) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 14564270279) (lf 136904835915945) (lf 3383707)) (node (lf 56628003266567) (lf 936862535504150670) (lf 2007157) (lf 14631067738))) (node (node (node (lf 110510650499207) (lf 136354072559706) (lf 110510650499207) (lf 110510650499207)) (lf 63225878454323) (lf 118211594469526) (lf 3211569)) (node (lf 1204243) (lf 4228309039) (lf 1859683) (lf 3539297)) (node (lf 50031738724379) (lf 58829174300683) (lf 1630362445917274154) (lf 15369109520)) (node (lf 3825541159) (lf 132505178546321) (lf 13872528070710125199416) (lf 113261375242286))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 7852171285) (lf 119311441666201) (lf 3522875)) (node (lf 15944596496403) (lf 1876169) (lf 1941733) (lf 3457387)) (node (lf 87971266216078) (lf 1679437) (lf 1974503) (lf 126454038577176)) (node (lf 8560118009301034123400) (lf 102157552558725185994768402) (lf 16376496348) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 1876035) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 6241853525) (lf 3383707)) (node (lf 43433863553039) (lf 1515577) (lf 120960977617050) (lf 3440975)) (node (lf 12282159251) (lf 1035941177416278150) (lf 66528037642343) (lf 3277173)) (node (lf 1466531) (lf 44535523106831) (lf 64329148555315) (lf 11677319203))) (node (node (node (lf 10134610055) (lf 15369683030) (lf 10134610055) (lf 10134610055)) (lf 62125695639569) (lf 12617996333166656897046) (lf 3211559)) (node (lf 26939175837705) (lf 16711622809) (lf 6376087639) (lf 3391835)) (node (lf 119309428007063) (lf 15638077641) (lf 132506789159081) (lf 3506559)) (node (lf 100617059377319) (lf 7583965263) (lf 13724904574675183108148) (lf 15436374118))) (node (node (node (lf 756688309946753158) (lf 15705350250) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225610002451) (lf 8120901719) (lf 3359031)) (node (lf 5570256915) (lf 1450145) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 14698111115) (lf 99740291233316286277107722) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 7046897705) (lf 1080978823360086160) (lf 136905641107641) (lf 15369355310))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 31339772698647) (lf 1117012018962530504) (lf 3178821)) (node (lf 14228299922) (lf 125358554317000) (lf 57731273482279) (lf 3309933)) (node (lf 10335993998) (lf 6241787981) (lf 1925327) (lf 136349643374616)) (node (lf 58827831877675) (lf 133605092925651) (lf 210015311609918) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 11142112670088899641358) (lf 14832804051) (lf 3522835)) (node (lf 9731956871) (lf 66524279136297) (lf 6241869909) (lf 3162451)) (node (lf 14429642887) (lf 5973286983) (lf 66527500754985) (lf 3375481)) (node (lf 1876137) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 475171))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 16174686383) (lf 119311441748119) (lf 3195179)) (node (lf 82209907429036952849055752) (lf 32439015923739) (lf 6241787937) (lf 3244381)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 100617059360903) (lf 7583965257) (lf 16443662549) (lf 16107462768))) (node (node (node (lf 1138699) (lf 16242221170) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 5973385241) (lf 3506487)) (node (lf 10403094675) (lf 614467) (lf 1089999767986790562) (lf 3506535)) (node (lf 10477894764999764770828) (lf 120410282221707) (lf 59930564993069) (lf 95667712540696)) (node (lf 11342766217) (lf 63227757764691) (lf 136905573990584) (lf 133052584837166))) (node (node (lf 13624369291) (lf 11437260579666835947542) (lf 1117012018828214424) (lf 3293509)) (node (lf 30238247673863) (lf 56630687948871) (lf 1612345848116297766) (lf 3441009)) (node (lf 2214830097) (lf 14832738507) (lf 1695919) (lf 475164)) (node (lf 58827026554891) (lf 133605092909203) (lf 3162371) (lf 14362001466)))) (node (node (node (node (lf 4764852231) (lf 15369617486) (lf 4764852231) (lf 4764852231)) (lf 11879702671) (lf 14564368533) (lf 3490077)) (node (lf 113811198713999) (lf 11511025036863824265240) (lf 6241755165) (lf 3359063)) (node (lf 1253401) (lf 7047159881) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 56628003282983) (lf 14027448463) (lf 134156727894226) (lf 13825761358))) (node (node (node (lf 13745036271623) (lf 126458467762266) (lf 13745036271623) (lf 13745036271623)) (lf 1080961229026295952) (lf 972895731106496662) (lf 3440943)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 12987084340327049003040) (lf 3440993)) (node (lf 32437539397651) (lf 43435877294091) (lf 59930564976683) (lf 9664225296)) (node (lf 8486322021408760414342) (lf 114912858316945) (lf 66528306077785) (lf 16644333688))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 14161207443) (lf 696393) (lf 893029) (lf 3342697)) (node (lf 10805797007) (lf 129207314768011) (lf 15906726093) (lf 117657945423896)) (node (lf 15637815465) (lf 63228026216531) (lf 16443613405) (lf 113261912113206))) (node (node (lf 24740957921293) (lf 101717107859607) (lf 12765570287955625000986) (lf 3293511)) (node (lf 47832446984199) (lf 98530627489893313900199942) (lf 128108608643271) (lf 3539313)) (node (lf 1319057) (lf 15906513101) (lf 62129722695729) (lf 14630469660)) (node (lf 128654538793122) (lf 1089988771796639890) (lf 3293443) (lf 15435874362))))) (node (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (lf 7315234829) (lf 6241820755) (lf 3482023)) (node (lf 43431850270731) (lf 828762948696850582) (lf 121510733373595) (lf 3342667)) (node (lf 14429659287) (lf 127008023109831) (lf 15503777959) (lf 3506547)) (node (lf 811043) (lf 1695823) (lf 1085497268139327664) (lf 16107044892))) (node (node (node (lf 9597689991) (lf 136353267253326) (lf 9597689991) (lf 9597689991)) (lf 62125695688749) (lf 48934106488855) (lf 3309861)) (node (lf 13892968591) (lf 136901614297257) (lf 778331) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 15638012103) (lf 128108608430249) (lf 3408255)) (node (lf 56628540137479) (lf 1712209) (lf 66528306159701) (lf 1335397))) (node (node (node (lf 92919001325703) (lf 15435874405) (lf 92919001325703) (lf 92919001325703)) (lf 63225475784723) (lf 1777753) (lf 3309873)) (node (lf 1812127763) (lf 1432179320012849198) (lf 63229100089443) (lf 3162467)) (node (lf 50031738707987) (lf 58829979607051) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 2751782921) (lf 1080978823360118984) (lf 13872528070710125068344) (lf 117659421818926))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 1499191) (lf 136903762043033) (lf 3162431)) (node (lf 46731190509587) (lf 1745101) (lf 2007269) (lf 3539307)) (node (lf 10738679958) (lf 5436448843) (lf 1974479) (lf 128653061865496)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 1056863) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 15435874371) (lf 1335435) (lf 1335435)) (lf 11142112670088899674150) (lf 7852499029) (lf 3522823)) (node (lf 43433863536651) (lf 31339772813337) (lf 120960977551514) (lf 3457359)) (node (lf 14429642899) (lf 1035945575462789254) (lf 62129454243913) (lf 3309941)) (node (lf 1859747) (lf 43435743043599) (lf 64329148424243) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 12617996333166656798742) (lf 3260711)) (node (lf 44533509398537) (lf 136901614182553) (lf 6376087631) (lf 3473755)) (node (lf 119309428072601) (lf 15638143177) (lf 136904835670185) (lf 3539327)) (node (lf 100616656707719) (lf 5436465169) (lf 13724918087123332661300) (lf 15704342563))) (node (node (node (lf 900803498022609030) (lf 16107044965) (lf 900803498022609030) (lf 900803498022609030)) (lf 63225878437907) (lf 5973401625) (lf 3408183)) (node (lf 5570453523) (lf 12416589985) (lf 133606435250403) (lf 3408231)) (node (lf 119857170497674) (lf 120410416455883) (lf 1941613) (lf 136349106503696)) (node (lf 7046766601) (lf 1080978823225868432) (lf 136904835801273) (lf 126455514972206))) (node (node (lf 11476787339) (lf 34638307680279) (lf 977398781112287384) (lf 3195205)) (node (lf 1237015) (lf 1630279) (lf 57731273252903) (lf 3342701)) (node (lf 1318945) (lf 7315628109) (lf 1925295) (lf 1335324)) (node (lf 58826892337163) (lf 133605361361107) (lf 8658034801) (lf 136351656640566)))) (node (node (node (node (lf 1006706695) (lf 117661569302606) (lf 1006706695) (lf 1006706695)) (lf 11142112669538808283150) (lf 16443416787) (lf 3424537)) (node (lf 113809185431687) (lf 66524279136281) (lf 6241869901) (lf 3277139)) (node (lf 14429905047) (lf 7047028807) (lf 57731273269289) (lf 3424633)) (node (lf 15302197410) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 1335354))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 119311441649815) (lf 3506477)) (node (lf 97316511015049) (lf 1414164371814629418) (lf 5973352481) (lf 3342685)) (node (lf 7969822190145161576584) (lf 1663051) (lf 1925227) (lf 95667175669776)) (node (lf 127005875364007) (lf 5436416017) (lf 16712114389) (lf 16241279011))) (node (node (node (lf 5033271307) (lf 16643981413) (lf 5033271307) (lf 5033271307)) (lf 100067571941522) (lf 8120901705) (lf 3522871)) (node (lf 12013707411) (lf 680003) (lf 1876069) (lf 3539303)) (node (lf 10478164982626875818004) (lf 129207314800843) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 15637749927) (lf 47834460741651) (lf 1121530463204868280) (lf 136351119769646))) (node (node (lf 13624500363) (lf 11437260579666835849238) (lf 1794139) (lf 3342661)) (node (lf 47830433718279) (lf 47834057990151) (lf 1612345848116068390) (lf 3457393)) (node (lf 2214797329) (lf 15906480331) (lf 1080992568866095278) (lf 548892)) (node (lf 58827831861259) (lf 133605361344659) (lf 3187075) (lf 14630469690)))) (node (node (node (node (lf 2617434119) (lf 126457662455886) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 16443482325) (lf 3522845)) (node (lf 11745222795) (lf 11511308765289616048152) (lf 12839352759550854397980) (lf 3408215)) (node (lf 31337759301653) (lf 7047028745) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 56628540153895) (lf 113813078204559) (lf 134156727894194) (lf 14362001443))) (node (node (node (lf 22541666230281) (lf 128657491050586) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 118761685926038) (lf 3457327)) (node (lf 7674638256168252850316) (lf 11584834533905444192282) (lf 12987084340327048937504) (lf 3473761)) (node (lf 50029725442067) (lf 58829979623499) (lf 58830516477995) (lf 113259361976336)) (node (lf 8486322024707295297670) (lf 132505178595529) (lf 66528306077753) (lf 100067235512366))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 7852171315) (lf 136903762043093) (lf 3440955)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 958565) (lf 3359083)) (node (lf 10805764239) (lf 981897982156300426) (lf 16175177933) (lf 119856968712216)) (node (lf 12416524425) (lf 50033618214931) (lf 2007277) (lf 117659958689846))) (node (node (lf 13691363466) (lf 100617327796375) (lf 12765570287955624935450) (lf 3342663)) (node (lf 10268893331) (lf 98531217821732469624815622) (lf 15638257863) (lf 3359091)) (node (lf 10805780625) (lf 14027432077) (lf 13577380161132188991568) (lf 827420)) (node (lf 128654337392778) (lf 1089990970819895442) (lf 3326211) (lf 15704342586))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 11068532859376786292748) (lf 7852433491) (lf 3514795)) (node (lf 25839664226311) (lf 101167352037526) (lf 120410684874907) (lf 3359055)) (node (lf 118207768879239) (lf 118211393151111) (lf 1044962122311188646) (lf 3539315)) (node (lf 1368227) (lf 44535523139655) (lf 1990771) (lf 16241279004))) (node (node (node (lf 10134560903) (lf 119861129461846) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 47834326425623) (lf 3326245)) (node (lf 7600842263877932630150) (lf 12416524441) (lf 778327) (lf 3211609)) (node (lf 101715631349911) (lf 13490512009) (lf 136905372803273) (lf 3441023)) (node (lf 88858040197222780681601030) (lf 5436465229) (lf 66528306159669) (lf 1876131))) (node (node (node (lf 110511187435657) (lf 15436914790) (lf 110511187435657) (lf 110511187435657)) (lf 32439284424723) (lf 5973401685) (lf 3162419)) (node (lf 5570224147) (lf 1515697) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 50031738707979) (lf 99739700883462732043010058) (lf 15906726115) (lf 128652524994576)) (node (lf 3825606697) (lf 941365585509941392) (lf 13872528070709319761976) (lf 119858445107246))) (node (node (node (lf 11476770955) (lf 133057014022256) (lf 11476770955) (lf 11476770955)) (lf 34638441930803) (lf 136903762026649) (lf 3350935)) (node (lf 29139004497941) (lf 1876173) (lf 1892455) (lf 3178861)) (node (lf 10738679950) (lf 6241755211) (lf 1974447) (lf 131951596797976)) (node (lf 32438747504683) (lf 102158438020455122562727954) (lf 1056831) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 11142049619144025096206) (lf 102762974726248130400632852) (lf 3490065)) (node (lf 9731956875) (lf 66524279136309) (lf 120410617757850) (lf 3490127)) (node (lf 118209782145171) (lf 1035945575865442438) (lf 62129454243881) (lf 3342709)) (node (lf 10773348927599370633250) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 12617996332616565440534) (lf 3309863)) (node (lf 82209907429036952849072140) (lf 1116994424628641944) (lf 6376054863) (lf 3490139)) (node (lf 6789122479188201341064) (lf 14564270217) (lf 9150666052579048063144) (lf 83572547584016)) (node (lf 127005875314855) (lf 62127843434513) (lf 16712114419) (lf 15704809578))) (node (node (node (lf 900812294652502150) (lf 16108003440) (lf 900812294652502150) (lf 900812294652502150)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3424567)) (node (lf 82814444134824463330082835) (lf 12349472928) (lf 1053968771944571042) (lf 3424615)) (node (lf 51129237069845) (lf 113813212455051) (lf 62129722712141) (lf 10200776728)) (node (lf 11879653543) (lf 1728595) (lf 136905574121688) (lf 128654538260526))) (node (node (lf 13624270987) (lf 30239992635415) (lf 1117012018962530456) (lf 3227973)) (node (lf 30238247673875) (lf 47834058006599) (lf 56631493189671) (lf 3285391)) (node (lf 18143888220177) (lf 7315496973) (lf 1892559) (lf 11677319196)) (node (lf 32438747488267) (lf 133605361377491) (lf 1056889) (lf 548922)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 14832836821) (lf 3490073)) (node (lf 11745239183) (lf 66524279119897) (lf 6241869853) (lf 3342675)) (node (lf 118209782145159) (lf 5973352521) (lf 66528037642313) (lf 3449251)) (node (lf 1368103) (lf 14027448523) (lf 134706483716275) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 14630559834) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686377) (lf 118211661586583) (lf 3359023)) (node (lf 6493974569610265067656) (lf 1414164371814629402) (lf 12987084340327049003088) (lf 3318163)) (node (lf 7969822190145161560200) (lf 50033081294923) (lf 59930565173323) (lf 100065222246416)) (node (lf 127005875298439) (lf 7583965201) (lf 1117027414004498644) (lf 16241680498))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 133053122240674) (lf 5973286937) (lf 3211577)) (node (lf 10403111059) (lf 811075) (lf 827491) (lf 3211625)) (node (lf 10478164982626875817996) (lf 120410416439435) (lf 13429734148748914294828) (lf 10201022488)) (node (lf 12416589993) (lf 63228026200147) (lf 136904768684216) (lf 12214288438))) (node (node (lf 7453250302387237781643) (lf 11437260579116744491030) (lf 51133398278219) (lf 3162439)) (node (lf 47832447000599) (lf 56630151012359) (lf 1612345298024710182) (lf 3482023)) (node (lf 10805780625) (lf 13758980237) (lf 1974385) (lf 13825064988)) (node (lf 90067113590792198824411146) (lf 1089990970954121427) (lf 3195139) (lf 827450)))) (node (node (node (node (lf 4764917767) (lf 128656685744206) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 14832803989) (lf 3178789)) (node (lf 13892706443) (lf 12416639145) (lf 14832853205) (lf 3424599)) (node (lf 48932092846103) (lf 99135754527527676485877768) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 30239724199943) (lf 13893197967) (lf 134156727763122) (lf 14362632278))) (node (node (node (lf 40133852274697) (lf 131956025983066) (lf 40133852274697) (lf 40133852274697)) (lf 32439284441139) (lf 972895731106496662) (lf 3506479)) (node (lf 7674638256168252850312) (lf 4228341815) (lf 12987084340326780502048) (lf 3490145)) (node (lf 32437539397643) (lf 58829979639883) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 1384489) (lf 114912858284177) (lf 66527500640313) (lf 11677417518))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 3825639445) (lf 119311441764505) (lf 3473723)) (node (lf 14161240211) (lf 1679561) (lf 1876195) (lf 3391851)) (node (lf 10403111055) (lf 1053955576194228362) (lf 1080994218402152652) (lf 10201374744)) (node (lf 15637881001) (lf 63227757748243) (lf 2007261) (lf 119858981978166))) (node (node (lf 13691388045) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3424585)) (node (lf 118207768879251) (lf 118211393167559) (lf 15638257831) (lf 3391859)) (node (lf 319523) (lf 15906611405) (lf 13577380161132188991536) (lf 1875996)) (node (lf 3288703019) (lf 1089990970954113170) (lf 3350935) (lf 16107044922))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1552436c3ef0871 0x12a41c7486f89b6 0x13c2439c3ab10e3 0x13ca43ac2d105ae) (w 0xbaa43bc17f030a 0x1c8c36548798652 0x21f638b863a90f7 0x11643b1487f8d9e)) (q (w 0x21a422c87669103 0x2206440885e9107 0x1bca442c7170e29 0xbaa443c7150e2e) (w 0x1c8c31b488988c6 0x1c5438b86ba8c6f 0x1714446c4bf1117 0x224628585c0911f))) (q (q (w 0x224e30587210bd5 0x1ae244ac7230e25 0x1c8c39048978e46 0x226e2f586b91133) (w 0x21ec389489d897e 0x142c44884f1113f 0x196639186589143 0x228e42d83b70e89)) (q (w 0x63c33986b70c49 0x181436848a585ba 0x1c4a454c4f7114f 0x22ae2f588999132) (w 0x225432548ad9122 0x22be1aa8488912b 0x1bc2458c3ef0911 0x22d639088b38e46)))) (q (q (q (w 0x22de1dd83bf05d5 0x1ba245cc6b9097d 0xb742aa866f0e22 0x183e360860e9177) (w 0x1bc245ec1a10419 0x125c3c248bf8c6e 0x1cac2f548c1907e 0x17ac304872c9187)) (q (w 0xedc0ba84be918b 0x12942538826918f 0x216c0d787e89193 0x23360f882109197) (w 0x94430f871b0c8d 0x4540b54251831e 0xc8419484408c8f 0x22ce45986ca8643))) (q (q (w 0x175a467c5050881 0x16bc2cf48d188ca 0x2356082816891a7 0x59408181050fb9) (w 0x23663cf801091af 0x236e3de80a50fb5 0x1ef43c8809d0021 0x237e36086be91bb)) (q (w 0xb3a346c6f70d19 0x1b0434748e1846e 0x193a471c63f0d1f 0x1c8c35448e58c06) (w 0x1982473c6b90d53 0x1c7c32d46078c0e 0x181e30386ae91d3 0x423d1c7a30021))))) (q (q (q (q (w 0x1c9c2f548eb8f2a 0x231646286548e4f 0x1232476c2a70329 0x2222477c4a1069a) (w 0x27c40b488988be 0x181431e48f18f46 0x4247ac21311e7 0x129c3cf8815013e)) (q (w 0x129c3e248f78952 0x1e9e3d3801091f3 0x129441c48fb85d6 0x138c27285e291fb) (w 0x1a7e38b869e91ff 0x42480c7230d35 0x1bdc39449038f22 0x18f62f5863d120b))) (q (q (w 0x40c09749078426 0x182432049098542 0x242e25082ea8c83 0x24363ee844b0fd9) (w 0x1882487c9010d71 0x24460c786570e3a 0x23b63ca87f911d9 0x1e7e415879f0329)) (q (w 0x652489c66b05b9 0x189a3cac7950ff2 0x12322ffc18f0bfe 0x2740b3462786ae) (w 0x245e07e8164922b 0x65248cc5af0ba5 0x13942ce491b845e 0x5e4484491d89be)))) (q (q (q (w 0x247e25287a29213 0x1f0a490c4a70fe5 0xa22491c09f013a 0x5aa492c1870316) (w 0x2940b54927813a 0x24ae474864c9253 0x1672496c277056e 0x5240b2492f8b5e)) (q (w 0x24ce0a480109263 0x1ae449ac7230d0d 0x1aaa49cc393126f 0x16bc2e746ab8e3e) (w 0x24f62f787ec9277 0x84c43ec87d0c9d 0x61c0c58280927f 0x107e20f80ea9283))) (q (q (w 0x107a48dc9411235 0x1c5c345494181a2 0x25161ab84889287 0x21744a3c3db1075) (w 0x252e28584f49293 0x424a6c8b30b05 0x2494008494f8f1a 0x107e069841e924b)) (q (w 0x217a3cdc79b0021 0x13942cd49518bde 0x61c0dc495389be 0x2556360872a8373) (w 0x255e2f885ef10d1 0x256627084e50ba1 0x1f5237ac6050de9 0x1b724adc7c50896)))))) (q (q (q (q (q (w 0x221c2e346dd8e46 0xcd41e7848e92bb 0x258638b870092bf 0x25962c889638cba) (w 0xd7a37ec7230df9 0x259e245848f06e6 0x20ea4b4c0a30021 0x19324b5c7df0342)) (q (w 0x171a4b6c6ff0e3e 0x434008496f8e26 0x21f413849718226 0x17a412481f1042a) (w 0x25d638d85f292e7 0x25de0c780030c3e 0x17120f4c1e903e6 0x1c7c37f41f388b2))) (q (q (w 0x225644a827092f3 0x9da4bdc1f10429 0x25f62f4859112da 0x25fe37f871f0d99) (w 0x1d6220dc41b01d5 0x17cc001498182f2 0x116426045f38bea 0x1b3647486cc8beb)) (q (w 0xad44c1c92b04ed 0x23cc10649858492 0x1c7c31c49878cbe 0x1f524c5c65b1313) (w 0x208a4c6c80303e2 0x12a43ed498f8952 0x264e25488249323 0x265625284a9102d)))) (q (q (q (w 0xaf21dec3bd05d5 0x8524cbc5e90492 0x182433149998342 0x7ce14a81f28c13) (w 0x13da331c0ed02d5 0x137c268499b8342 0x28c0b444d1831a 0x267e3028650933b)) (q (w 0x171a4d0c4a71029 0x160a4d1c4c11116 0x17944d2c3b7044e 0x26a628585c6934f) (w 0x178a4d5c5a30b21 0x25742c149ad8b46 0x26be495827092bb 0x59a4d8c5590bc5))) (q (q (w 0x242a036c07100da 0x26ce244890b893e 0x26624d0c4a91341 0x36c0b249998bd2) (w 0x26de0d08972936b 0x26b237fc9890dfd 0x242a4dcc58f0a9a 0x26f624489bb85fe)) (q (w 0x1b42371c6f70dc5 0x16dc2f146f7933e 0x13dc3668996933f 0x13140d081f1137f) (w 0x270e12482b69383 0x193438fc71f0dbd 0x271e254879a938b 0xae24e4c41507f5))))) (q (q (q (q (w 0x1b82300c6010cb6 0xad232dc7010e2e 0x242c24647018c12 0x8444c486de9397) (w 0x25a236fc5e90a8a 0x1e463c88991013e 0x23c24b4c4a90fe1 0x26541c280a3094a)) (q (w 0x26260d0827091e3 0x5244e6c4a50fe9 0x2746252883a939f 0x20724e9c4a51079) (w 0x275e4cc89d58952 0x264c14a84a91301 0x1a4e38d869293b3 0x142c4d149db8cd6))) (q (q (w 0x1c6c34049a3876e 0x24ce49988428d03 0x277605180a5129d 0x1bc24efc5e51351) (w 0x8f414149e19202 0x27961f7848e93c7 0x110a4f3c7170d9d 0xbaa4f4c031006a)) (q (w 0x1bfc2ca49eb882e 0x27be0a4816a93db 0x83427985390afd 0x106419782ea93e3) (w 0x27d6183844293e7 0x9d44fbc87d0419 0x27ee11e828893f3 0x227e4ef889f09e5)))) (q (q (q (w 0x14fa495c92b04e5 0x168c2e749b99372 0x27fe28485d693fb 0x1bc431d86d113e1) (w 0x194430586030c0a 0x142c13a864b0c9e 0x6842f485e5052a 0x174c0ef85308c07)) (q (w 0x22cc27a46058b9e 0x175a305c5e50b06 0x7440dc464f83b6 0x374459c2890506) (w 0x1d463a8801093e3 0x17a44cb82491255 0x280637985829257 0x8d4501c04f0171))) (q (q (w 0x19aa502c08f017a 0x19ae16e800312ea 0x3a4071803f0076 0x25d60b78123024a) (w 0x281e2b8856d099d 0x282611f824712ed 0x142c0d0894d09e5 0x644008494d8bca)) (q (w 0x282e28485d08323 0x178a506c98b132d 0x10442444a0f8832 0x284e30482b69423) (w 0x20fc41e86031085 0x28563e3875d1076 0x285e41381430ef1 0x6842f489f704ed))))))) (q (q (q (q (q (q (w 0x133e26f84ce93ef 0x1260c9804905d5 0x1f0a50cc4a9103d 0xedc25f4a1b8952) (w 0x287e04f8168943b 0x1be2510c5990bc5 0xfbc21e4a238d82 0x12841a8848c944b)) (q (w 0x28a620e859a944f 0x28ae29684610b9d 0x28b62e781df0ba5 0x28be24783730915) (w 0x22662f588990b89 0x1c92518c89b0975 0x17ac23c8a338d56 0xcdc1a0866a946b))) (q (q (w 0x1224039835e946f 0xacc2ca4a398916 0x24dc25b4a3b8a8a 0x13a51ec3ab0722) (w 0x12fa51fc029064e 0x19aa520c42d121e 0x171a521c3dd07a2 0x22362858459111a)) (q (w 0x291617583e906b9 0x12ea523c3050885 0x5a2524c47b11ce 0x288c35f4a4b82ee) (w 0x231646282729447 0x293625f8937071d 0x1dba527c3ab0af9 0xea425f4a5182e2)))) (q (q (q (w 0x295622c84ba94a7 0x13c252bc235059d 0x1a8a52cc6c70996 0x17aa4aac5eb12aa) (w 0x19d416e47258e4a 0x17ac48286d08ceb 0x1f4428584f10da3 0x192e44b864a920b)) (q (w 0x12da52dc16d02c9 0x1a8a390c721112e 0x182439646a38d82 0x29762f582bd112f) (w 0x142c44888870af9 0x1efa443c7cd0fa2 0x1ef42f58a5f857e 0x1956334865494c3))) (q (q (w 0x298e21c80330879 0x29962d985470b35 0x221e3e883ab110d 0x5a2533c07d0179) (w 0xa2c1674a6982f6 0x77e0ef82ce94d7 0x10e2536c65504ed 0x1114537ca630616)) (q (w 0x29ce08a844294e3 0xa0414180310371 0x29de2ad82ea94eb 0x12f2532c7cb14ca) (w 0x29ee23d8a7991ce 0xbac20884150c09 0x29f653287cb0ab6 0xbcc2be89e10851))))) (q (q (q (q (w 0x1f0a4f0c5f10756 0x256c4f08a7f8ad6 0x156c17583eb0f8a 0x1f4453e87d50a16) (w 0x29941e7854d0f96 0x27862ac84a50f9a 0x27843e383ed14ed 0x17aa4f0c7cb14ca)) (q (w 0x142c27848b5916a 0x1aec34f842a94cb 0x29f614f828094ef 0x12fa337c66f05b9) (w 0x15a44f04a8182da 0x2a0e151828693c3 0x2982542c5af0b35 0x1afc360872b14e6))) (q (q (w 0x16bc2f18491096e 0x111425289e10616 0x1f443e183ab14de 0x45c5414a738ad6) (w 0x1afc360872b14c2 0x16bc2f18491096e 0x12944f08a7313d2 0x11143e887c30756)) (q (w 0x178a395c56b14de 0x1e344b84a618b5e 0x29ce1a889b292e3 0x1f2c175872b0f8e) (w 0x10fe176843e8e57 0x17ec28686b714b1 0xf7400b80031486 0xe4c214842d0682)))) (q (q (q (w 0x1b4c343869b10e6 0x1afc35c86c10e46 0xeac17984a7096e 0x1a6e0ea85308d0f) (w 0x15ac3e386870f85 0x1814248890b088a 0x1e2c3e085af14c2 0x1f3429a85870f92)) (q (w 0x1f143e582eb06c6 0x27843e885f10e56 0x10b448784b68d0f 0x19ce33982dc8d7f) (w 0x2802395c4c30b35 0x1c542aa87170406 0x1c6c2e088870dce 0x132c2cd86c50b46))) (q (q (w 0x1f243c587c10986 0x142c2f685350b0e 0x15563e883ab0f9a 0x12dc38ac4910bc5) (w 0x168c39186b9110f 0x17b427888a10d96 0xeac25287cd0a16 0x41422148a18fa2)) (q (w 0x11cc2aa88a105da 0x15ac3e18a6f088a 0x1f2c175836313c2 0x2282487c6870faa) (w 0x15ac3e182f30aaa 0xd8c3e689e112b6 0x29cc3e287c70faa 0x29cc3e3890f0f96)))))) (q (q (q (q (q (w 0x155634387cb05d6 0x1702343c2031175 0x3fc3a9488b9116 0x243e2228459087a) (w 0x1552390c7210bd5 0x24dc25e45558ac2 0x125c3b74a018722 0x276e4ed82dc94b3)) (q (w 0x1aba49cc939097d 0x105c24446af8d82 0x225e44b85ea94e7 0x298420b8a2d0329) (w 0x16c44f087cb0f1a 0x22b43e8478d8aaa 0x241648287cc950f 0x1552543ca870f99))) (q (q (w 0x105c2f14a898b66 0x1556544855513c2 0x130c3ea895b1141 0x1f1417985610b36) (w 0x22863e6856b0f86 0x256c545c3ab096d 0x22843e384890922 0x13c436587230d72)) (q (w 0x1f443e2850b05e6 0x15842a487c314de 0x1f543e689e10ad6 0x2a242cd84c30f1a) (w 0x12943e345558aaa 0x15542b58a1a8d97 0x1c8e44b82b68aab 0x12f2367c9430d9d)))) (q (q (q (w 0x17bc2aa48979136 0x11ea2aac78d0faa 0xe3a3c6c5eb1466 0xbcc43948a185e6) (w 0x28ce18284389287 0x5a22aac5690aa9 0x1ef2544c16500d6 0xbb41c94a8d8546)) (q (w 0x2a4615185d2951f 0x133a549c0d501d5 0x62c12c44cf831a 0x6f60c381bc84b3) (w 0x134a2dbc4e50b6d 0x6240fc44d3831a 0x7ee0c481fa83f3 0x6ea0fec18903f9))) (q (q (w 0x62c12b41bb830e 0x9560c5825484af 0x14ba2afc4e30abd 0x1384298452f89c2) (w 0x14ce27085328a63 0x27ca4eec09f13b9 0x63450349f389ca 0x22462f68890940f)) (q (w 0x16aa28dc4d90a35 0xb4417e45ab89ba 0xd2e169834a85fb 0xd1a1a4c2d30691) (w 0x136428e434785a6 0x147e26c851e8a3b 0x93a2d6c4dd0b59 0x5fc0d3424f8306))))) (q (q (q (q (w 0x155e26d8556834f 0xf8a1f3c2d507cd 0xb541f243e385aa 0x7de0c081f687cb) (w 0xbea0d4c17f0351 0x61426442fb85a2 0x131e0c284c68993 0x7ca265c1850995)) (q (w 0x17c446341f38bde 0x24ce3dd8932918f 0x94250ec5f11439 0x17c451e42518306) (w 0x24b615f892c947b 0x29020f4c18103d1 0xb4c51b4a41894e 0x29362548a4c946f))) (q (q (w 0x1afa521c2d51485 0x129452446bf894e 0x22362f7888c9493 0xa4d1c5f11345) (w 0x17f400145fb8bf6 0x17de2fb80028bfb 0x8a001c5f90005 0x184c06740238c1a)) (q (w 0x17e630f818e819f 0x63a306c621031d 0x18940c746138c46 0x81e31a8206831f) (w 0xb72162c6650589 0x19c416e461f8cda 0xc7e33f831e85bb 0x17aa207c699081d)))) (q (q (q (w 0x1ca42f546218e5a 0x185638b86148bd7 0x103a18fc717063d 0x1b0430b440f8e2e) (w 0x186e360861a8c2f 0x1862308c6690c21 0x19a430e46198cd2 0x8e33480228c3b)) (q (w 0x1b12067c669019d 0x1c6c33b46238e36 0x18a638d86288c4b 0x18ca162c71b0589) (w 0x1c742fb46338e3a 0x183638e860c8bef 0xa30fc71d0c3d 0x1c4430940038e22))) (q (q (w 0x18d6388866e8c27 0xb72316c6ef0c59 0x1adc33d42dd8dde 0x17ee35b85fa8ccb) (w 0x18c2334c6b70ce5 0x199c2fe46318cce 0x61e0c380108bfb 0x420c6c18d0021)) (q (w 0x62c00841898312 0x199e3cb80108317 0x42336c7a50021 0x1edc008466f8f56) (w 0x19ce3d980108ce3 0x4233bc76d0021 0x1ebc008467b8f76 0x4639980108cff)))))))) (q (q (q (q (q (q (q (w 0x652004c0090329 0x3c0ca400d801a 0x65616b84c8801f 0x132a263c2d7098d) (w 0x135c0ca44c985ae 0x131e26b84c6832b 0x134a264c4d70991 0x137c50344cb89be)) (q (w 0x1a66163891a89a7 0x228235bc4a91479 0xafc54646c1867e 0xafc08a87bc8d8b) (w 0x1c4613c82548ddf 0x1c5e00680090315 0x1c6e28885131149 0x1c7600380db1165))) (q (q (w 0x1232324c5fb0c91 0x104c514472986a6 0x167420a85a08e5b 0x1db635587248e67) (w 0xfe23cbc0db07f1 0x130c2d047a581c2 0x1ebe2fe86968f57 0x340078009129d)) (q (w 0x8f41e7859e8f67 0x1eae1e787aa8f6f 0x42c14147bb847a 0xf3c21548a184a6) (w 0x281e2d1859a9237 0xe4a514c3090885 0x1eca51ec08905ee 0x29aa546c7cb0552)))) (q (q (q (w 0x1bbc3df4a6b8442 0x1b1636287be8ddf 0x2a56088810b129d 0x15f254bc0f70855) (w 0x163a54cc5e30a9a 0x19a436c4a9b8b46 0x1b6e2fe86da953b 0x5a2375c6690dd5)) (q (w 0x35c4a74a9f8126 0x253a550c43d14c6 0x122424580d700e6 0xfa4551c43d14c6) (w 0xb3c1108582954b 0xb3a2dec28b0b7a 0x16f42e34aa78476 0x1c4c2e086f10e26))) (q (q (w 0x52c0a4894e8b7b 0x2aae2af85e29553 0x10f2556c5b50bc5 0x38438e4aaf879e) (w 0x2ace01784429563 0x1f3a2dbc5b70bc5 0x296425b4ab58ad2 0x1f441d588c311be)) (q (w 0x2ae61e78438956f 0x1f1c55dcab70f85 0x2afe52c87c6957b 0x59c560c0810729) (w 0x4e42b187cd05e6 0x1f1c19f8abf08fa 0x230c34787250d56 0x1f142b087c30f9e))))) (q (q (q (q (w 0x14fc1008556957f 0x15843e74ac38a8a 0x2b1e11c8584958b 0xf923d9c7cb0f65) (w 0xcfc23c43e593b6 0x29bc3e78ac9879e 0x2b2e39285610d56 0x2b363e18a590ac6)) (q (w 0x2afa567c563099d 0x2af63e38abd159a 0x12da51ac33f1469 0x237c2148479070e) (w 0x1c94461869f0d56 0x6c17e4abf8e4e 0xeac1c88873159b 0x2b4e2b187cc95a3))) (q (q (w 0x146a390c3ab0e41 0x162444c85c10396 0x2b0c3938885098a 0x187c31a86d70dd2) (w 0x1c7c19f8a3507ae 0xea41d38ac50e4a 0x1f2446188df096e 0xf6c55f451b8f82)) (q (w 0x6c2fe867c9587 0x2b441f0805d15ab 0x150c23e88730722 0x1c7c355833f146a) (w 0xeac461868f0e4a 0xf8402b8ad495af 0x11f4439839115a2 0x10f256ac3ab08f2)))) (q (q (q (w 0x2b6e1e78ad9820a 0x1b1c2638add8b1e 0x2b5c56a83370cd2 0x1f242be85bb0a16) (w 0x112c22a878b0f82 0x258422c875308a2 0x1a3c39286ab0e4e 0xeac44986f11186)) (q (w 0x4e4040816295af 0xf3c176847b0726 0x2b7e0828ad90882 0x2b7a570cadb1469) (w 0xa9c3d944b5896a 0x884571c2cf15bf 0x2b961d5850b0b06 0x12f2573cadb08f1))) (q (q (w 0x1aac34788df096a 0x2b9a25ac7251186 0x2b9e2b487cf067e 0x1d4c3e383ab0969) (w 0x2b9c5654ae988b2 0x11643a987250d56 0x1f0c57487d10f86 0x29643ea895b0f8e)) (q (w 0x1bb255ec7c7157a 0x111455d4acb8bfe 0x146e2bb851a9577 0x1f52507c417141d) (w 0x14fa573c4450a36 0xcfc392871f0e56 0x1f3c17585b30822 0x1f2c2a689e10aba)))))) (q (q (q (q (q (w 0x58c1768ac08e57 0x11f41e781390886 0x15843e7833f146a 0x230c355868f020a) (w 0x283c239846b0e4a 0x1f0c57387d30e56 0x58e3e38abd1576 0x58a395ca0f0b6d)) (q (w 0x11fa0b1c7c714b2 0x19e45664a3b9476 0x12c430f8391071e 0x71c2e14abb88aa) (w 0x58a55ec5190b06 0x12f20b1c475070a 0x2b5a560c16d14b2 0x2ae42c74ad7888a))) (q (q (w 0x16ec3e684c70602 0x21bc10185830a16 0x18d433486e90d8e 0x111418887c10f92) (w 0x2ba61768ab895cf 0xcdc575c87308f2 0x114422283ab15ce 0x1a3c57087d512b6)) (q (w 0x58c39389610d5e 0xeac46188df1582 0x2b5c22c8753088a 0x17ac37a872112b6) (w 0x63a0b1ca590faa 0x36c1fe4ad78382 0x1f42573c4410872 0x2b843e78aed8ac2)))) (q (q (q (w 0x11144ad84590ea6 0x1f5428d87d502c6 0x11ea0b1c1630fa2 0x58a28dc139079e) (w 0xbcc569416394b2 0x2bc6082844095df 0x2bd64828af385da 0x1f3c2b48ae50f99)) (q (w 0x2b8446f86f51582 0x1d4c22288c30bd6 0x256c3e883ab08b2 0x2b845624ac18faa) (w 0x2b0422284590ea6 0xe3a560c7d512b6 0x1c82562c391159a 0x15741754acd9582))) (q (q (w 0x2b62200c7cb0802 0x1004528875308c6 0x32c1d483a707ca 0x1aac46f847d096e) (w 0x1c944618a31079e 0x15643e7833f146a 0x100621087c10f92 0x2b1a570cacd15d9)) (q (w 0x1cd420385c10a12 0xea41d383ad07ca 0x11f425b80cb074a 0x230c44286ab11be) (w 0xcfc51a87270e4a 0x10842008ae10f9e 0x58c3ea87c10f92 0x100656687d11582))))) (q (q (q (q (w 0x17cc23e80570729 0x10b427b801d146e 0x19a448986c70992 0x1a3c46f84b7074e) (w 0x230c34f89e70d56 0xf441ee87270e4a 0x763e682f3157e 0xbd421680170729)) (q (w 0x1514179819495c3 0x17cc02b805d072a 0x19a448986c715c2 0x11f425b83a9074e) (w 0x1aac38f868f11be 0x1c9c39288c30d3e 0xf442b087cf067e 0x10043e28abf07ba))) (q (q (w 0x58c3c587c10f92 0x296456687d11582 0x171c13085aa82c7 0x16cc1f5859a87a3) (w 0xf461e885c08803 0x16ce214847710e5 0xe142ac855d1471 0x5413581a69583)) (q (w 0xe4c27a85c7038a 0xb741d48511063e 0x279c3e087c90c5a 0x2b043e34015910a) (w 0x1a7c21483cf0922 0xe3a0e2c2f30e4e 0x28e2135c36b06ce 0x18b62db82e50ac2)))) (q (q (q (w 0x17f2560c1a709ed 0xe4c1c7805b002e 0xf9c2c3862c959b 0x71413580150d2a) (w 0x10b41e78405018e 0x230c34f868f0852 0x1f541c282f30e4e 0x1f1424881630f8e)) (q (w 0x31c1f3401592b6 0x2b8a0e2c429085a 0x5b40b987350472 0x2b32570ca510ea6) (w 0xbbc214842d07be 0x127435986b50c6a 0xf9c56686968d6b 0xf9e214842d018e))) (q (q (w 0xf9a00ac01515a5 0x16da34bc3a905de 0x18b4569c5e3082a 0x276e4ed81c48c5b) (w 0xb3c571c2350f65 0x5b40b98ae58e6a 0x2bdc56f875295ef 0x1f2435a8adf82e2)) (q (w 0x1dba35ac78b0f82 0x1a7c35a8af98936 0x237c25f868f0e4e 0x127235ac3ab1186) (w 0x2b7c24ec6350d66 0x1a5c57c87c10f92 0x1a7c3c587c10d6a 0x237c25f868f0e4e))))))) (q (q (q (q (q (q (w 0x543e883ab1186 0x560b187c512b6 0x5434bc4990edd 0x163c06683e2802b) (w 0x16c1a543e38b22 0xda359c393071e 0x44c04983030086 0x1cd427b81971552)) (q (w 0x2b8425f83ad070e 0xcd419c848d093a 0x13142c7853f0b4a 0xbac18885630f9a) (w 0x1f3c51c83cf07d2 0x18b42a685590aba 0xe143e087c90f96 0x279c00a84910faa))) (q (q (w 0x1c9438f872712c2 0x58c3e388c311be 0x2b7c3b740438b0e 0x237c1d584bf0c5b) (w 0x10e02187d11186 0x158451c855d158d 0x19a438683d10a12 0x1f1c24887c10f92)) (q (w 0xeb43e887350d2e 0xe941d483ab074e 0x1f4c1f787d5070a 0x25c422146978f8e) (w 0x1cc34b838f05da 0xfbc244848b066a 0x221434780430fa6 0x5424887271186)))) (q (q (q (w 0x28a2021c1630f8e 0x417e4117822e 0x19e4341834b0d66 0x115430f86351576) (w 0x14d457c84b108a2 0x621087c10f92 0x41422083091551 0x1f2455d8335091a)) (q (w 0x111421084910f82 0x1a3c22c875308a2 0x7da1a5c7cd1186 0x164c319818f0486) (w 0x19e4332805903fe 0x150c1e785bb0a32 0x15f42c08391158a 0xd8c1b683671472))) (q (q (w 0x1f4400087cf0696 0x1e2c3e487cd0ac6 0x12c422a8421070a 0x1c9438f872712c2) (w 0x17ac37a88c30d1e 0x124400a87d50086 0x1a1a000c1630f8e 0x1662be858306da)) (q (w 0x14d457681f78a16 0xd2e3ea87c10f92 0x13c4319c2ed0881 0xf3c2c785bb020a) (w 0x2a942db855d1472 0x13142c384450faa 0xd9c29f46658f9e 0x19943e3469786da))))) (q (q (q (q (w 0x1996393896113ce 0x15f42c1855115ad 0x16ec27986650fa2 0x244c34983e30b4e) (w 0x1f3c26286970cd2 0x1c7c37a80010696 0x1c942f589e712c2 0x1e2c3e087c90e4e)) (q (w 0x542108491070a 0x12c4228845502c6 0x1f5402184590ea6 0xd2e1f78aa28003) (w 0x11141a580010fa5 0x1f1c24880150086 0xf3c503400182c6 0x28c4570876e802b))) (q (q (w 0x10e00087210fa2 0x1eba2edc5db158d 0x163c2c883e3019a 0x13dc02985bb034a) (w 0xbb44a787bd09e2 0x10f421c8a630212 0x11143c587c1121e 0x11643a984510896)) (q (w 0xce42a9853e8ccb 0x17f42f986750bf2 0x253c125819d00a6 0x110408481070f7a) (w 0x13c427982ed05ee 0x163c2ca85bb0b4e 0x1f2433283cf07e2 0x1154222878b0f82)))) (q (q (q (w 0x11643a987c708a2 0x1c7c2b187cd098a 0x1c9c39289e712c2 0x256c3e985610f9e) (w 0x154e0b187d50086 0x11142a983ef15b1 0x1d4c0b187c712b6 0x10e3ea804308b2)) (q (w 0x12f20b1c3011215 0xeac46188df0c5a 0x600080430fa2 0x4ca021c35b0919) (w 0x29dc25d41339526 0x199618484408aa7 0xfea35ac3ab15d9 0xa0a3d7c48d01be))) (q (q (w 0xbcc214490f81ba 0x28a61e78428940f 0x250609a8941026d 0x3aa53bc35f0919) (w 0x34609a813701a2 0xaac09bc239059d 0x5cc0b887350ea6 0x44c3324a9382da)) (q (w 0x2a9608984409547 0xd6c522894f0606 0x1acc3408912948b 0x112417983671577) (w 0x2b1e20583ab1286 0x123451383f11489 0x164a522c7cb0916 0x1a0c2d18003049a)))))) (q (q (q (q (q (w 0xe4c359860500b6 0xf3c176830310e6 0x298c24d87bf0882 0x2aa4009876f0226) (w 0x111456387c5148a 0x1f441d584bd097e 0x258434688df0ac2 0x1f3439385eb1186)) (q (w 0x1f043e487cb0ad2 0x1f1c3e983850f16 0xe31680010a6a 0x1d4c02382ab1281) (w 0x5c4023c4450e6a 0x12f425b816d02e6 0x1dbc46188df0d6a 0x1f2c00184911216))) (q (q (w 0x59a001c7c70002 0x15742f146838102 0x16441e785a31472 0xcd44dc4a458b2a) (w 0x26e6245848d079e 0x9243de811114d1 0x26e455487bf0126 0x1c944b0871f148a)) (q (w 0x158c3e684c50e4e 0xeac1d687d10e6a 0x174a522c7cf070a 0x11344e48753024e) (w 0x244c3128ad10842 0x5ac06d876f0936 0xe44189808102ce 0x122c246833510e6)))) (q (q (q (w 0x111427387c10f92 0x1f1c2b187d10816 0x29a612c8288824f 0x1ef2563c111036e) (w 0x5243df8ac71386 0x12fc09381391552 0x23a434688df097a 0x1f4c39285eb1186)) (q (w 0x1f12093c0010f8e 0xd427b844105e6 0x1ef40888289032e 0x1efc15b823d0492) (w 0x12fc09c8aa9088a 0x23a438f88df1372 0x1c9446189e712c2 0x49c3e684c50e4e))) (q (q (w 0x1f1c3e787d3148a 0x1dba001c0030c5a 0x49e1d587d11526 0x175c522c2ab0ea5) (w 0x149c2ed85ce9527 0xeb422287d10e6a 0x12f451883a50756 0x230c46f80010922)) (q (w 0x5c402384b68a4f 0x149c0b6812702e6 0x242c3b788c311be 0x43e580030922) (w 0x20454740038f8e 0xbaa023c16b0882 0x7e2093c46108ba 0xaac167445d80e2))))) (q (q (q (q (w 0x105c1bc88788a4f 0x1ebe3d784888bb7 0x14242eb82ad0f65 0x1134224875300b2) (w 0x1f2425e84bf0816 0xaac2eb40598f82 0x14242e48a98855b 0x2a3e2b484d090f3)) (q (w 0x163a54cc3350f5d 0x175a568c72712c2 0xaa42eb4ad7854a 0x2b8652c800295bf) (w 0xcdc33a86b51599 0x10bc2248447018a 0xbcc561847b08f2 0x1e2c3e087c907b6))) (q (q (w 0x230c35786a30d1e 0x175a561c7d30006 0x115c3754aed951a 0x1d4c1b1886f08a6) (w 0x15f425a82eb0406 0x1f2c284852d0b06 0x437887c10f92 0xeac25e816d0e42)) (q (w 0x2bb400188930d72 0x12d600085b50f66 0x1bae298832515cd 0x15843e885350969) (w 0x1f345708ac30f8a 0xb8437544b58ad2 0x12d42e78a2d0c0a 0x2b8456187c50ac2)))) (q (q (q (w 0x43e585690f9a 0x2b5225ac00308ea 0x28d439083db0626 0x14843e8887314b2) (w 0x43c587c109ce 0x230c357868f067e 0x1f4c00184b50f9e 0x7d41f085fc8dd7)) (q (w 0x124c33a87bf1476 0x1e2c3e087c9092a 0x2ae451a4a3b8a8a 0xbdc17887c51476) (w 0x131427882ed05e6 0x258438f86eb0f9a 0x1c9c39286af13ce 0x1f3c19f87d31186))) (q (q (w 0x1bae2848003096a 0x2bac561c5630fa1 0x1a3c35783db0f8a 0xcfc3e988c3146a) (w 0x2b8400184b50f9e 0x164415987be95ab 0x11f42a285cf0b46 0x1c9435789610e3e)) (q (w 0x1f3426288c30e4e 0x43758ae115aa 0x12d43e7833f0fa6 0x158c55b42b38006) (w 0x12d615984450006 0x281a375ca510975 0x294425f4a0787b6 0x1d4c44986b90d6a))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c50387c508ca 0x111425a87cd1186 0xacc00087d30006 0x224c35c86ea8d6b) (w 0x2ade23287530dd7 0x230c3518a070f8a 0xc22284b50f9a 0xace00082b30fa6)) (q (w 0xcfc17b82f11475 0x6451d4ad5898a 0xe3c1ca84f70752 0xcfc26282b315aa) (w 0x258438f86b50f9e 0x1c9434786af13ce 0x12d43e688c30e4e 0x592001c7d30006))) (q (q (w 0x255450342b38272 0x1ad64858a60896b 0x15d24f0c7cb13c2 0x122238ac7150aba) (w 0x29821bfc37f06ea 0xfbc093837f0942 0x2bdc46f84be95ab 0xeac43c876f0df2)) (q (w 0x11142e685210fa2 0x17361bc82ea8a43 0x15542b483110039 0x1e2c3e087c90a6a) (w 0x2afc1e780030b0e 0x28a42cd401d888a 0x15563e684cf05e6 0x1d4c53084910dd5)))) (q (q (q (w 0x1f2c09384650ab6 0x21e60018001088a 0x7434786a30b65 0x1f3417984451186) (w 0x16ce43c87c50ad2 0x16cc24889b10fa1 0xc00085af003a 0x174200ec8790f8a)) (q (w 0x278419685b3951a 0x42d7801d0f8e 0x1c84561401d8006 0x26c652c8879888a) (w 0x166c1e787151469 0x1f2c09389b1099e 0xc00085af070a 0x155238ac01d0f9e))) (q (q (w 0x1a8c38a87c51362 0x42d784451186 0x16ca2aac01d0006 0x16bc43c84910a42) (w 0x10a2290c0010006 0x166c1e785b392aa 0x14843e684cf05e6 0x15543e38ad50f8a)) (q (w 0x1f2c22285af003a 0x1eca00ec0010006 0x15562d78521945a 0x60008003003a) (w 0xe2cd87a50b39 0x174200ec1db0a61 0x2640b345318b46 0x1e9620888ae8e2b))))) (q (q (q (q (w 0x2ada43cc00114fd 0x3b41594955888a 0x1abc0b6842b08f6 0xace4618a310d46) (w 0x25543e289b187b6 0x1eba4f0c4450fa6 0x242c1758a29869a 0x1baa233c46908ce)) (q (w 0x25542338753088a 0x1f0c3e589e10f8e 0x131427844678002 0x16d4302446985da) (w 0x1bac549495585c2 0x27860d287bc8dd7 0x14fc1a282a30bfa 0x116c52884bd0af2))) (q (q (w 0x19d430f86a70dd6 0x175c2c783d707c2 0x142428683630b46 0x13c427b82eb0c0a) (w 0x255457382ed05fe 0x1f3c3e687d1098a 0x1c7c2b5856f0aca 0x1c9435c89e712c2)) (q (w 0x1f243e588930e4e 0x43e1878b0f82 0x10843e984750b72 0x2444a746eb88ce) (w 0x1a041a44095812a 0xbe427843499226 0x3242e785f30a12 0x13142c785950b46)))) (q (q (q (w 0x165412e85ac94ff 0x29fc4894a938b1e 0x15bc3e787cd067a 0x11e423d805f0ad6) (w 0x111c35789e712c2 0x26c446187270892 0x1f0c3c587c10f92 0xcf63e983db0002)) (q (w 0x163c2d182ab0ba5 0x1bac19e87c49363 0x113454b433d88ce 0x28a61728a288dd7) (w 0x29fe000856f0f85 0x1ef4029824b0bf9 0x4244b8867d0b2a 0x10e422082fb079e))) (q (q (w 0x13cc17683130042 0x1f143c587c109e2 0x173c2d18adc952f 0x29443a98a970a12) (w 0x2a5e3e284bd096e 0x2541d1835712e1 0xbb421c844107e2 0x1f1400087c309e2)) (q (w 0x10e24b8c72713ce 0xcd42c783cf137a 0x15e42e7853f0b46 0xedc39a89710a12) (w 0x2a5c1d285650fa2 0x1ae44f389610e3e 0x131444987270e4a 0x1f2c3e2856b0f9e)))))) (q (q (q (q (q (w 0x1f4c3e380010f86 0x242c55682ea92e3 0xedc0b984bc937b 0xe8c3b780990e6a) (w 0x224c35c80010f86 0x14b43d94a9785da 0x13c454b834d05d6 0x43e187cb0a12)) (q (w 0x1f4c39389e7098a 0x28c42268a44952f 0x2ab45288a44955b 0x1f444aa8a970bae) (w 0x15ac3e787cb0aca 0x1f0c3e387cd12e2 0x14241564a978002 0x26c4156c42309e2))) (q (q (w 0x12f425b8a510ea6 0x279c4b08a97074a 0x131444987270d72 0x1f344b8856b0f9e) (w 0x43e1833d14fe 0x160219ec4670fa6 0x76406844239446 0x119e0b9873481a3)) (q (w 0x25c617082ff15cd 0xbea3d2c4170f49 0x13cc30f80210cf2 0x142c1d983b10b4a) (w 0x1f243e88905150e 0x279c3e680010f82 0xf3c22149b18e4e 0x12dc2b289b0952f)))) (q (q (q (w 0x1ae426280010f86 0x10843ea87cd1126 0x1f342628af49363 0x11643a984450fa6) (w 0x43e189b10aca 0x15024d8c7d30faa 0x63c2a8857f03fe 0x171c27986690386)) (q (w 0xecc1d885a50b4e 0x1f243e88a870a16 0x1bc4262878b0f82 0x1c9c4f388930e26) (w 0x70e3e687250e3e 0x26c44ad84b70aca 0x224c35c80010f86 0x7fe3e987cf0faa))) (q (q (w 0x7fa2bfc61f0cf1 0x7fe19e887914fe 0x171c1db828b15c9 0x1ae4389816d096e) (w 0x1f4428588931462 0xb84251433d8f9a 0x144c0ce84f29363 0x94612d8250833b)) (q (w 0x29443a984650a41 0x1f542d7889b0976 0xdcc4f5451383fe 0x12042af8a608a43) (w 0xbb42d94a51869a 0xacc3e38a510746 0x16741e780e1012a 0x1cd453f84cf0b36))))) (q (q (q (q (w 0x226c25b83a5076e 0x16bc43c85130f8a 0x7fc00087c30faa 0x3b448d42b38fa2) (w 0x230c357847c8a27 0xacc53f833c8b67 0xfcc087843c8567 0x7fc2aa87d4867b)) (q (w 0xbea2aac2b3088a 0x14dc48284f30042 0x19e456c83cf08f2 0x1f242be854f0c3e) (w 0x1f443e6850b0f82 0x230c35788930de2 0x226e000872713ce 0xcd41d1843702d5))) (q (q (w 0x11ec23c80950272 0x1cd456c83cf07e6 0x112c44d83a5076e 0x115422888790f9e) (w 0x1d4c46186af0fa2 0x11142dc895b08b2 0x25653f80010f86 0x1f2c43689bb0695)) (q (w 0x226c04a87c69137 0x11142aa85b912b6 0x7fc00087c30566 0x7fe208846c812b) (w 0x10f2159c3b90779 0xb9423543b987e6 0x159404a43bd85be 0x171a04ac0010f86)))) (q (q (q (w 0x19a4386446b9156 0x226e11e859c8aab 0x22ae2be8a23097d 0xff248dc1f50a89) (w 0x35c52349bb8822 0x842784a5181be 0x14fc51d857909e6 0x13140e18a9308ee)) (q (w 0x1c7c46186af0f9a 0x1c9c4f3872512f2 0x1f441d986690e1a 0x125424987c10f92) (w 0x21e43e74aad812a 0x224c35c84bf155a 0x1f1c3e98a7f0aca 0x2782556c0010f86))) (q (q (w 0x11dc21e8a3b022a 0x173c2d1858f079e 0x13dc3ea85090636 0x111404a890509e2) (w 0x1c7c46186af098a 0x1c9c4f3872512f2 0x2ae4549431b8f9a 0xbec01084f30a16)) (q (w 0x244c33486250e1a 0x1f4418d82ed0626 0x124c24a87c10f92 0x111400087c5012a) (w 0x279c3928979098a 0x15bc2b287cd0e4e 0x1f0c55688790f9e 0xc6e3e387d30002))))))) (q (q (q (q (q (q (w 0x12fa312ca590129 0x15742db488b9116 0x1bc402c49e185ca 0x15943e888930d72) (w 0x16600087c30a6a 0x131439289791525 0x29fc3e680590f9e 0x256c22486690e1a)) (q (w 0x2ab422284b10896 0x124c18d842107b6 0x1f043e487c7092a 0x277202cc7d3012a) (w 0x7d43df431b8292 0x841f183df0bfa 0x178c27884f30b46 0x151429f854d0af2))) (q (q (w 0x19d448983350d26 0x1f241e784050912 0x11d4248878b0f82 0x2a4a258c4c50d2e) (w 0x12c42c7840d0aaa 0x12fc34b81c30766 0x1ae438f897913ce 0x131444987250e4e)) (q (w 0x15ac2b287cf0fa2 0x16404a87c10f92 0x29fc3e680010f86 0x251455041c38fa6) (w 0x241430287d48963 0xe8c2d182ed05fe 0x12c41e784870b1e 0x241600087c30f96)))) (q (q (q (w 0x1d4c38682ad1525 0x112c224844d0cd2 0x1f043e487c512b6 0x1f343e984c5088a) (w 0x178c1bd855e855b 0x24141e7858f0b46 0x26e418d82ad0962 0x1c7c4bc89e70d2e)) (q (w 0x1f3c26287250e4e 0x1114205856b0aca 0x16453f87cd0386 0x124400087c30fa6) (w 0x2a1c3ea4059812a 0x1f1a0e1c5a30b5e 0x44c4a742ad8c4a 0x110a18dca4714a2))) (q (q (w 0x37417f894f0226 0x133c20085a108e6 0x22bc1a688890636 0x2b5424489450916) (w 0x12443e5834b07de 0x1f0c1568059012a 0x288c2c1431b8002 0x12c61db8a1d0697)) (q (w 0x11342d78a450ba5 0x18963e2844512b6 0x23bc09c87230f7d 0x178c2ce823d0abe) (w 0x15940e180010f86 0x29fc3128879099e 0x1f0c02c82ad0636 0x604a84910002))))) (q (q (q (q (w 0x2bc202cc3db0855 0x18b400040959112 0x70e08581648003 0xa02156c6070571) (w 0x14a43d9431b847a 0x189611b87b28c0f 0x18b654685dd0ba1 0x21e62f185db0b9d)) (q (w 0x125c23e88e70971 0x5b43b787bf0286 0x1f5422285cb059e 0x21e457683a50bde) (w 0x181c312862d0b0a 0x1f442b087cf067e 0x1f2c2f785f10faa 0xae2457c7c30f8e))) (q (q (w 0x22bc00049058c12 0x17c42b287d0915f 0x22be457895b8002 0x181c312862d0b09) (w 0x17c43e885ef0faa 0xbac2088a388c5b 0x284a511c55d0ab2 0x163c3de87070492)) (q (w 0x10cc26282590506 0x1efc09c83cf07e2 0x123424487cd0f9e 0x1f4c2d185cb0f5e) (w 0x178c1b885630ac2 0x288c4de8a0f14c2 0x1f4431683290bb6 0x1f2c2f785f10faa)))) (q (q (q (w 0x18b64ad88af0002 0x2bb2457c5ef0fa9 0x177c2e746078c0e 0x1f44316860692b7) (w 0x445780010be2 0xedc2118a1c8003 0x181e19a89428847 0x171a457c09902d1)) (q (w 0x26f62f385190532 0x5a40ec80b5154d 0x50c23d40b5826a 0x110c1ce848e9447) (w 0x4143aa439d87e2 0x29160b987709477 0x1fb448684591475 0x29661d587e89477))) (q (q (w 0x1f8c007800d1205 0x2a1e1d6873694ff 0x29fa546c4971491 0x10442cd4a7f8012) (w 0x15843f44aa18832 0x123406f8488955b 0xef618283bc956f 0x1e5a55cc8850b81)) (q (w 0x24044b747978822 0x2afe49b839092df 0x11be23782e108e1 0xf9a1e8c55507a1) (w 0x240449a84af0d82 0x12fc18f86ba88e3 0x29fa2aac03f02ea 0xa9c1674a7f8fc6)))))) (q (q (q (q (q (w 0x28fa570c23515bb 0x28fe05c80bd03b2 0xb3a572c1d50375 0x25c5434aeb82f6) (w 0x1f6a543c7bd11b6 0xedc1d587370132 0x1fa4113821095db 0x29fa578c1f10582)) (q (w 0x2bde1678af5854e 0x241438389ad0b1d 0x242c24549ad8bd2 0x1c7c4bc89b895f3) (w 0x25fe4bf858e95f7 0xa2c2c7896d04e9 0x25b62e785d70b46 0x122a4d6c37b1359))) (q (q (w 0x1bdc27b4afd882e 0x180630086388def 0xf1a57fc6410421 0x2bf41754b0186e2) (w 0x10f41918af895fb 0x4344f74b038886 0x26ee4dd844093df 0x1732582c0d90315)) (q (w 0x1736247848d0826 0x271a583c2550b41 0x5a40b381130296 0x2c264d0899513de) (w 0x271c498c10d1261 0x2654584809d0142 0xc8c1854b0b9342 0x2c3e221843d161b)))) (q (q (q (w 0x2840ae89c707e2 0x26844ca8571013a 0x1682588c5731616 0xfbc5834b1387de) (w 0xc0c0968472962b 0x110c21e84190b96 0xa1c12c83ef0b36 0x7f258bc1130512)) (q (w 0x1c1a58cc0050ada 0xf3c2ca8a139426 0x2c6e12485e913d2 0x2c6c58ec2cb043d) (w 0x275450c898f098a 0x15c42b68b19162a 0x5ac09c87f109a6 0x205400380a10226))) (q (q (w 0x2c2c4ca84a70952 0x49c2e94b1984ca 0x27641e785a3145e 0x9cc2ca85910516) (w 0x26542f488e512c2 0x19742f482b69637 0x52c0b580ed1636 0x2c6458889ef0f36)) (q (w 0x15b450c84c5132a 0x2054585857113aa 0x2c7e254881b094e 0x17ec2c18229031d) (w 0x1ddc39e813b076e 0x6942eb850902f6 0xa2c4ec8291051a 0x1c1c32a827304ee))))) (q (q (q (q (w 0x17941e784330b2a 0x1e6440288190bd2 0x2054082875901da 0x2c72590c4a9094e) (w 0x2c7c590848f00ea 0x1bcc02985671042 0x52c0b580ed1636 0x2c6458889ef0f36)) (q (w 0x15b450c84c5132a 0x2054585857113aa 0x924254881b094e 0x2c6e4c784a90fe2) (w 0x2bf258ec3f11605 0x43458e4b1f8646 0x2c2698b14963b 0x110c58f843c9643))) (q (q (w 0x28bc59089c7021a 0x2c6c1f782651036 0x12a440a89951632 0x5244e34b1b894e) (w 0x2bf258fc9950296 0x2c740c34afd945e 0x129c25488151036 0x2c6458f8b1b132a)) (q (w 0x268e22c89a2963b 0x2bec4c989d90922 0x9dc2d1864d0ba2 0x13140e8824912fa) (w 0x2b940dd8821131e 0x15c42b38b1513aa 0x26542f48a1909a6 0x1cf4005826502da)))) (q (q (q (w 0x4143ac87f102f6 0x5ac07684a7102a 0x2c6c0cb8b1d013a 0x12a45858b19163e) (w 0x6cc58b4ae58ada 0x2c444f7816b163e 0x454585899509a6 0x12a440a8ae51322)) (q (w 0x6d41434ae5894e 0x2b962b98ae495f7 0x9da585c5a11081 0x1e8a37bc4c50dee) (w 0x2652588c113021a 0x28c4f84b198ade 0x4540b4816511e2 0x2c64464899515ca))) (q (q (w 0x2c6e1d0844293e3 0x23c4588816501be 0x2c764648995013e 0x7c4590c56b1079) (w 0x194447987f51332 0x5a4076828b04ea 0xae2591c1a10bd2 0x832105c5e90416)) (q (w 0x15ac105883d03e2 0x23cc4748b230bd2 0xa2c13a86510c9a 0x3b43e381a10bd2) (w 0x1fd40b3813902d2 0x2c96300820c9647 0x8842b5883d03e2 0x4e43fa8b23059e)))))))) (q (q (q (q (q (q (q (w 0x1f7c0d08b1d02ce 0x1f1c58c89d113e2 0x27c64ca8ae50bd2 0x5a2105c20b1331) (w 0x12944f84b198226 0x27d4208844093e3 0x17a44fc4b1d860e 0x26be4d782b693f3)) (q (w 0x8424c5c98b0569 0x265a506c5e9141a 0x23aa4c1c2491306 0x2a9c0d0828b12e6) (w 0x644338867f0cde 0x2642b585650ade 0xac040809f13ba 0x21f413b497382ca))) (q (q (w 0x21f62f481a11332 0x842591c8e90569 0x158c41082271316 0x17a40f8887d13aa) (w 0x21f62548ae50f86 0x89c0d0893f04ed 0x15842b4882113aa 0x1fc4124887d1432)) (q (w 0x1e6c4c7808f0e7a 0x4543c889730f86 0x123c06d88f713ca 0x2042548ae50bd2) (w 0x59401580ed13e2 0x205408689c690fb 0xac43e839f00de 0x21f625484a702ca)))) (q (q (q (w 0x89c0d088f50cbd 0x15a441089d5056e 0x2b943e185e90ac2 0x275a47ac4a90e7a) (w 0x197c41088f30ac6 0x7c45068997044e 0x1e4412488f51432 0x110c1f78a69131e)) (q (w 0x24c016802f0e7a 0x20543e18b1f0fe2 0x20425484a715ca 0x57c4f881490272) (w 0x283433848f590fa 0x2c543c881f1044e 0x634492867f0ce6 0x159400888eb11ee))) (q (q (w 0x277404c80a30ad6 0x52c0a4815f11ea 0x2044f8887d0272 0x1d6c08687508f23) (w 0x23d63c8816890fb 0x27e447988e90415 0x9d40f886510c9a 0x20b409c81a11242)) (q (w 0x15ac2b78167105e 0x1f144d087910bd2 0x2c92105c4a715ca 0x20bc41681f10342) (w 0x8842b5856f1242 0xa2c0b382cf0272 0x1f144d087910bd2 0x3b410584a715ca))))) (q (q (q (q (w 0x24fe0a581668417 0x2364088820b0fb9 0x1e4425389f1127e 0x260c338420b91ea) (w 0x6844758b1503e2 0x59c33f866f0272 0x240c0c6856b0ade 0x3b42f4893f129e)) (q (w 0x82c5848113022a 0x1e444f88ae511ea 0x82c0a481668417 0x19ba105c9f10f22) (w 0x13144df47918342 0x6842b5867f03e2 0x25841e7859491eb 0x265c176865d0886))) (q (q (w 0x19bc0f884c511ea 0x9242b5856f0cfe 0x2c5433889251206 0x2aa40c688eb124a) (w 0x23d609c814b0292 0x7444b9c2590505 0x110a4c1ca690372 0x1f7c4e082ed1376)) (q (w 0x15bc41e89d11306 0x1f1c09c85870ad6 0x56447a84a50fea 0x2c924ddcae50416) (w 0xbac1dd8741044e 0x110c1d183eb0642 0x82c0ac81390bd2 0x2b943e381f111fa)))) (q (q (q (w 0xedc113860a937f 0x5ec42187410a16 0xaf411e859d0b5e 0x1f1c0f8820b0bd2) (w 0x1d024ebcae5094a 0x8344f8c22702f6 0xbb44eb865f11e6 0x27440f881a1137e)) (q (w 0x15bc41e84cf107e 0x4e42f4856b0aca 0x2b9425287c70416 0x23d425287f500e6) (w 0x2836572820b02b2 0x1bd40bd89a70e81 0xa2411e82bd0cbe 0x12940ac81390bd2))) (q (q (w 0x275c36684f49613 0x4e41058b09032e 0x2b9425287c703e2 0x166c218860493af) (w 0x275c28588430b5e 0x20fc47e82ed05fe 0x2882218c4a513a2 0x65c175828906f6)) (q (w 0xe8c4df85db0642 0x10c420084430882 0x15bc41e84cf107e 0x28343ef856b0aca) (w 0x12943fa89bb1082 0x23d448f807311fa 0x10c6572820b02b2 0x26ee0d1819b12ed)))))) (q (q (q (q (q (w 0x2c2a4dfc4a51641 0x26fc29a89c1099e 0xbb425287c70fbe 0x37c4e888b30886) (w 0x10c452889cf01ba 0x56409c8ae511ea 0x140a644318416 0x273e21888f5800e)) (q (w 0x7c429c858f1001 0xae44b1858e93af 0x13ac506c7d70fd6 0x13ae2f4820d0342) (w 0x130417d84990afd 0x1c140d088df09ee 0x275c3f787d70ee6 0x229c27581f10a72))) (q (q (w 0x13ae26c85e511e6 0x2004382c4c50b1d 0x275c584c2b91443 0x1434275865f0e06) (w 0x17a42f289a70b02 0x6843eb44eb844e 0x19042f482b9041a 0x7c451049d78c12)) (q (w 0x1bec37886fd13ae 0x164a275c22709d6 0x92415b89d792c6 0x28863f387fd10c6) (w 0x284c2c74b0b8bd2 0x1efc509c4c50492 0x1cda590c7bd0fa6 0x13ac3a587391426)))) (q (q (q (w 0x9641418b0b1642 0x178c4cf85a30b96 0xbac1b183bb06f6 0x11141c285e911fe) (w 0x1ce2275c3a50ad6 0x2b942754a13844e 0x1c09c842102da 0x11041e78b1d0026)) (q (w 0xe8c190848307de 0xc1c4fa89cf090e 0x13ae10581590862 0x1f94585c2490b25) (w 0x96432e828312c2 0x267c2d185cb0572 0xbac0f8837b0bc6 0x211c42e87fb10b2))) (q (q (w 0x2b942f484eb0f9a 0x110458e80070272 0x15ac24183ef079e 0x121c1d183210ade) (w 0x10c418389f5139e 0x26b2275c20b02b2 0x1ffc17581f1098a 0x218442d87d110ce)) (q (w 0xe8c19084eb109e 0x120c2b585650ade 0x2b944e783ef090e 0x27d41e78b1d0272) (w 0x82c0ac8431060e 0x84c04381e88643 0x215a218c5e9041a 0xa544d144eb92b2))))) (q (q (q (q (w 0xb442bf82fa9347 0x142c1a584c08aff 0x89c4ad87ed1476 0xe9419583bf0e6e) (w 0x242c21984370746 0xd5c246848f0922 0x5ac08681131206 0x1f8c3de84a50fbe)) (q (w 0x82c0b68ae50bca 0x200a4d6c3210c8e 0x21ac4c689f70492 0x131444f49cf8c06) (w 0x1d2c285829508b2 0x6844e782270e9a 0x273e262896c913f 0x164a44fc95b113d))) (q (q (w 0x256c4324b1d92f2 0xcac44f87471346 0x5b4572817b079a 0x227e24885770416) (w 0x1cbc3b582271299 0x131419583bf12da 0x1d843b287691216 0x23bc2f481a1113e)) (q (w 0x256c3ea489f874a 0xcac1df87351346 0x227c3e587531216 0x414076816d15ca) (w 0xe8c2b584910416 0x123c1e78433086e 0xc841ab89e5091a 0x27c450a489f935a)))) (q (q (q (w 0x15dc1058ae5094a 0xff24adc53509ce 0x10c24b6c43312aa 0x1b54120824b0c82) (w 0x182c27b897d0a1e 0x10e430282ed0b46 0x684273857712e2 0x7ec03b4431898a)) (q (w 0xd3c1d1837d0c17 0x10c21a7c435024e 0x139c2bb884112da 0x10c6404883701da) (w 0x16bc4b6c2c90ba5 0x1294218497d8416 0x832218c8fd021a 0xedc21849f18c82))) (q (q (w 0x12943a04431935a 0xd3c4be8430942b 0xc84572853512b6 0x285411388fd020a) (w 0x82c4d680ed02f6 0x1b2c44f89bf113e 0x27da1a7cae5113e 0x19fc338824903e2)) (q (w 0x15ac58a88eb044e 0x63448f817b0022 0x434089834f129e 0x191c1058ae501da) (w 0x9c21a7c9ad0642 0xd3c0b544318492 0x15bc423434f8642 0x130422c851c913f))))))) (q (q (q (q (w 0x1bd446f86d7134e 0x1944329813b0bee 0x9cc495819f0332 0x89c2f485e513f2) (w 0x175c42f46d78492 0x1e0247ec28b052a 0x20340b681f10dae 0x1fec3e6885d0f52)) (q (w 0xcac1df874511fa 0xe8c1d285cd0622 0x123c42c8433086e 0x279424684910ad6) (w 0x1f943b1805306ae 0x414089856f0cde 0x2b940b589ef01da 0x227c19086470416))) (q (q (w 0x15bc4e846d7869e 0x1f7a1a7c34f0dae 0x2b9436546d7894a 0x227e252883e8d97) (w 0x25da47ec4a51081 0x227a48fc2d709ae 0x9d2495c34f0aca 0x220c14a84c10c96)) (q (w 0x173419589cf10d2 0x10cc21b83a3074a 0x123c4338491079e 0x6841ab89e5091a) (w 0x1f44339876710c2 0x15943f4884f10b6 0x41407685e90bca 0x191c08681130ade)))) (q (q (q (w 0x5b4190834f0ad6 0x5ac4958ae50416 0x12a440d43218642 0xcb41928440869f) (w 0x1460f080508c97 0x68401b830913a9 0x2b941908a1b032e 0x24ae58a898e806f)) (q (w 0x29ca4a7c5611431 0xa8c23985498a92 0x2c5c181812d099e 0xfbc221843d022e) (w 0x4b61058a69050e 0x224adcae50ae9 0x265409681ad069e 0x4b6190816b163e))) (q (q (w 0x1654262856313a9 0x7c44cb865d12c2 0x253c1248ae51436 0x26541e783ef131e) (w 0x133c4e0892a929f 0xc244ea85611432 0x26544a7844305da 0x12a43f88ae51436)) (w 0x22544ef492b9322 0x82c2f4899313b2 0x112b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,9003105606939157643476),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(10,133605830336595),(14,1080992019110232241),(17,130868802688602808906743815),(27,532359556850436947506920611879),(33,1058466873409224843),(35,827009236169686802115452338255),(36,954875282531164297),(40,1049448674541830281),(44,103367400751576146292432918),(54,11476926603),(74,1026938926232289433),(90,594276507640440773854423621782),(103,130869245464505973024653331),(104,65289816507436877841957017),(139,1040449725516931207),(147,1121521666105204940),(150,7932924192900087136351),(153,65289816507437976279761032),(155,132503500488849),(177,8523422704279586791623),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(202,194621209362531),(206,13208413748962376736809),(211,10846928735012546469894),(212,10847144912192706764806),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981531652230),(225,100616052621459),(226,6937420966373282454330931436748870),(239,128104917180576),(244,2170465435547780508135207559380998),(249,1693419988129865753),(251,4103511361208363789542352484517682080536657986),(252,11678343306),(253,15704899755),(254,15704875146),(255,977398781045178520),(259,15790899342246431506444),(261,1310815),(295,11289668611578937106450),(296,282280554205729115229634494482),(298,12215279762),(299,16241836211),(300,16241811602),(309,12322848430735546228806),(342,1562783159517790234),(345,1085492868750647503),(354,1751934893556154414),(366,14794739153262386675778),(381,12027664488512367419398),(382,12027736550504451858438),(397,101167352037427),(399,127243279833567804797796360),(400,118211392684127),(414,1094493471136735379),(419,12175256455500821782538),(420,2150183031385254387290908018622474),(421,13023977838920633810992),(423,15369617503),(447,130306826453197),(462,66196621656182437750923407),(476,1094493471136465043),(478,9150625511384765014215),(488,511805949951477851509452113648690531991618),(497,916177787583101432530488442964),(498,2312442308819152052944432278290450),(499,31243321877580584061201579937868077580969868541986),(512,133605831139541),(519,127243722573444371188432916),(525,14563844242),(527,14832328853),(529,316946806196381570316330336273),(536,93695994050526330485137446),(543,972895731106103367),(558,11678343323),(563,783705503086944285),(564,13208765036330985783399),(565,38690090808160015501213752),(567,136354006220952),(568,4605259070036403376382635194481843891018940450),(590,247616118703174372530829410332),(600,316946806048807617726653923345),(602,2596433186609757704566984049025086),(611,194620672491619),(612,194621209395299),(613,16242262243),(615,15705358563),(616,16242229475),(617,1859759),(629,15369437304),(649,12618523288958145331287),(653,12766097243746845032539),(654,13282196222757367775272),(655,13282196226605859799080),(656,1026942225639629000),(659,136901010129049),(663,1117024664621465768),(664,136904768422005),(665,1117020816129196200),(676,8670992152169989972178),(681,316941063208415568323806494742),(682,2596405949208588921591292731006993),(683,1639371844329504812),(687,131957302051020),(703,247614002861602096447494873094),(725,1675403390463148084),(726,1675405039931916340),(729,38689094629935189450014746),(731,1117025764334338260),(734,1020110954126849412237810663504),(742,8412701700842472407194),(749,125359158403281),(757,233105055793214),(761,14351864145614343323654),(762,106390195037556374835036185),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,1364624775913488410),(769,20106865613482366968483541731550371862),(770,75264635363109006095352008),(771,12323339334091656585295),(772,3547451),(773,70729613715772592467574923),(774,14499591230488700059682),(775,3514641),(776,3547409),(777,14647165183078376472610),(778,3449113),(779,3514649),(780,3547417),(781,3514653),(782,3547421),(783,14499591248083033849922),(784,237503102304318),(785,3187043),(786,132503030841390),(787,990912328437547147),(788,3186983),(790,977376782959755310),(792,3350823),(793,118761685434439),(794,14647165200672710262850),(795,3383599),(798,166584602312766),(800,3547439),(803,118209782169742),(804,11326598117525976858630),(805,128107534688406),(807,1121515066820534441),(810,3547447),(812,3383611),(813,3039595),(817,10335928343),(818,1040450275608019079),(819,80273610948675),(820,14942313105852063088706),(821,2028448957264014187361744988487686),(822,80273610948709),(823,1035908187906162790),(824,1089951383434608754),(825,1080944184179867760),(826,15052993570294320398402),(827,80273610948636),(829,1116972981198831736),(831,1053922586415644778),(832,3187019),(833,10738679823),(835,269902968788159846498022473777),(838,3481935),(839,3514703),(841,3187027),(843,1630361895557636173),(844,125356607938735),(845,8855486620552901755047),(847,3449175),(849,3514711),(852,3383643),(853,3416411),(855,3514715),(857,6775141880085588885621298107613254),(858,9187573053174482428104),(859,4169378540207890579470),(863,38689020824942297481789462),(864,826976288808761382545797021775),(866,1121498023718281262),(869,14630510638),(870,2941243),(871,2941263),(872,197370927890494),(875,119858982019126),(877,13318846477486608433158),(878,3383659),(879,264948790594866604011866636302),(881,3481963),(885,12617996332616565317657),(887,968369587530227758),(890,3481969),(891,2332742054720771848633199718875158),(894,3383667),(895,3039535),(896,1950092727471718442),(898,13651113095330943262802),(904,101716839293074),(906,113810192154769),(907,125356339429522),(909,20106703344301110340738612848971055138),(910,8486452634045029662867),(911,3416427),(912,38689795615217740363194430),(913,4722789855323438333978),(914,228707009282110),(915,230906032537662),(916,990912328303329419),(917,1117025764334338265),(918,133605831188693),(921,133605831123122),(936,684627416971264024),(950,190773858123838),(966,38689094629935189986885658),(968,69518621698681120282239015),(970,1376314),(971,981904030141407383),(973,927821796849270862),(975,14362673238),(977,981864992377716826),(978,1058466323519676623),(979,125903880405126),(981,133602608963667),(983,8929215044004330766538),(985,11678318638),(987,134156726722611),(989,133597307232307),(1078,1094495120471548102),(1079,1639370194860736556),(1080,1504246261309063238),(1081,1504264403250921542),(1082,196819561537603),(1083,196819561537571),(1084,9187577556774378307793),(1085,3383655),(1086,5608490317826732245016),(1087,2941231),(1088,1117019161626460249),(1089,1117024659184681049),(1090,3449209),(1091,106394475200115224747901008),(1092,1026940026482163865),(1093,316949224343213744051525910560),(1094,299615645461918801333137440793),(1095,316949224343168704756180254752),(1096,13872496542763753201752),(1097,227057741840446),(1098,5030547647157754703094981914411046),(1099,4722789871817522135072),(1100,38690090862203211029659704),(1101,134156727894067),(1102,4722789869618498879520),(1103,131956025983071),(1104,133603012305043),(1105,1080990364070625361),(1106,2028448957264014187371642338213922),(1107,3481959),(1108,1914086473058533414),(1109,316946806196426609613823672352),(1110,316949224343254281396377288766),(1111,113810192122001),(1112,1094495670428688586),(1113,8486326530506415587462),(1114,202868486029374),(1115,1026937277300465809),(1116,15200693629171926695968),(1117,269902968788159846498022473772),(1118,91277699689437103546294314),(1119,3023151),(1120,131956025983069),(1121,235304079048766),(1122,38689094494807957900247062),(1123,12987016786332369494033),(1124,14631485535),(1125,8855198355534348337206),(1126,91277847263391892245962766),(1127,1040450275608158358),(1128,1121523864993988761),(1129,136905506832562),(1130,118208238657678),(1131,720660613042978870),(1132,963850593868234838),(1133,819733752497750062),(1134,6715272446999947296814),(1135,3514721),(1136,132503500562592),(1137,2744623),(1138,3449143),(1139,2892123),(1140,3416379),(1141,80273610948666),(1142,12416393274),(1143,120410416455834),(1144,119856566493279),(1145,3481903),(1146,14631002247),(1147,963850594203779167),(1148,117659421892654),(1149,7822338331537795268742),(1150,133055537627231),(1151,1876188),(1152,3383639),(1153,819735405792378934),(1154,1950092727471652890),(1155,38689094494803559316766734),(1156,100615582810248),(1157,125359158419656),(1158,1117010367546597430),(1159,828762947153215635),(1160,11548112178695171801122),(1161,14315123807345938333762),(1162,96218006110347),(1163,87971266240659),(1164,136905506881720),(1165,13355924648406880313355),(1166,16309330098),(1167,245127845437653925773738852358),(1168,14362075194),(1169,78624410157102),(1170,824241204979908742),(1171,96217603424395),(1172,113811198787734),(1173,4888593090963340286305944472379418),(1174,2176963526167573512214),(1175,136905506963634),(1176,120410952958099),(1177,9150283194377475915866),(1178,3383631),(1179,2892111),(1180,316941063060805582538259300366),(1181,136905507012824),(1182,136351656714294),(1183,120407261823115),(1184,8154433759264942268552),(1185,12322934004626561294410),(1186,990912328639307915),(1187,8486484121853924925523),(1188,8929260079443331440723),(1189,13208413754460270542886),(1190,2454451367624186462040841685172271),(1192,136354877939814),(1193,16309330130),(1194,9187559539077065408725),(1195,16644964481),(1196,16711983288),(1197,1080992568866095199),(1198,316949224232533276310196650032),(1199,120406858686539),(1200,3449203),(1201,3039547),(1202,1418697662014439474),(1203,8634062630277010899082),(1204,13825204282),(1205,8486484158686758821927),(1206,136905573990561),(1207,12655042961844489355320),(1208,8929206035155875651785),(1209,1089972277175566482),(1210,3122240455364105195389349438561857214248787978),(1211,2028404384168011861222355525255174),(1212,3416435),(1213,91277847263391892178780174),(1215,1616856045618741330),(1216,113260502827032),(1217,73148498413213370851410054),(1218,34758904975928346160709654),(1219,11621728016005348016166),(1220,93695551328666912121307183),(1221,1364624775913553962),(1222,1116988373153439787),(1223,133054732320863),(1224,113261912252470),(1225,136353267253343),(1226,14631419999),(1227,94904920018759747295854618),(1228,91277699838055891182370830),(1229,13208332681418425950255),(1230,113810192121991),(1231,9150675061427435962580),(1232,14362984543),(1233,299615645461909780388376682513),(1234,13577380161131920089105),(1235,13577312602189103226897),(1236,113643749955255696299327544),(1237,1666466560019808306),(1239,18740527172059268993302554),(1240,121510666272969),(1241,1026941125658230984),(1242,116009215410323),(1243,2332742054721694172326636405776398),(1244,916185044975410292786373419106),(1245,17115838850114959986196219847254360074),(1246,113643491664796120766554137),(1249,11585073226335566356506),(1250,2974007),(1251,927821796849270879),(1252,1103514963975757970),(1253,1026941125121343642),(1254,14630510650),(1256,126458467762271),(1257,128657491050591),(1258,126457662455903),(1259,1418697662014308402),(1260,9150512890600237768759),(1261,3813582614325309221811945441273082303073534018),(1262,113809252540462),(1264,1117025764669882573),(1265,101167351906355),(1266,1094495120404332698),(1267,3449191),(1268,118211594215559),(1269,1026942225639637192),(1270,1364653915589197874),(1271,120410952851598),(1272,15975159617400802197542),(1273,134704738697353),(1274,968389382498336903),(1275,255044362110371238552971591702),(1276,235225534455054903770786086934),(1277,100616455241779),(1278,136904768684149),(1279,136903694680169),(1280,316941063208379535128204148750),(1281,4219236424356049666835867795292294),(1282,515043508537341656271177212038),(1283,846785747288966696202599587919),(1284,16616688732438838669006218255830958086),(1285,136905573728361),(1286,4908793769320468821007249160093722),(1287,15839469781),(1288,990912329109119178),(1289,648580472641036335),(1290,119856431882256),(1291,981902372282785819),(1292,128656685744223),(1293,113261375381550),(1294,12987016786332369551377),(1295,113810192121995),(1296,599233707889708827524567908378),(1297,104575551798932480008347677),(1298,1094495120471548054),(1299,129207314784410),(1300,8929215044004330725581),(1301,1121530462063894697),(1302,136905573990569),(1303,120410617782426),(1304,4722789871818059005984),(1305,1040450275608510671),(1306,316944992291134308760995618878),(1307,2028466290842674116885172300431366),(1308,8634067138824709456076),(1309,1116992773280178230),(1310,100949106390483070995275783),(1311,62871485144761566481203340),(1312,38688873246482259215908886),(1313,2028466291749516060052333485178886),(1314,100059182276625),(1315,1040449725517127830),(1316,38689020838453646253621274),(1317,84122707042446),(1318,38688873214956512337248288),(1319,13577380161132188991567),(1320,1040449725315375251),(1321,106390194915956985806004256),(1322,106390195037557475151970329),(1323,101166412464273),(1324,1080963971563511862),(1325,10335993889),(1326,38689094494809606832078874),(1327,95661739925550),(1328,136905507045596),(1329,118761685926023),(1330,13208413754460270772294),(1331,62871669684264295661158538),(1332,1089971726278901906),(1333,10737885233),(1334,15975159621249294188566),(1335,8486475169637500305608),(1336,8486470663288825380953),(1337,986407629701660874),(1338,8486331036855090659496),(1339,70730278001249820706291850),(1340,12802616899589953421344),(1341,316941063208429076373775319066),(1342,100617260703910),(1343,12215189558),(1344,12987232977806584119376),(1345,136901479940246),(1346,136905506963666),(1347,819733752699076654),(1348,10738647179),(1349,106390195001528678133465167),(1350,38688983931451398062055450),(1351,16242270435),(1352,136905573990583),(1353,112443752355270242096283730),(1354,824254399454986286),(1355,118210788769875),(1356,8929215044004330766411),(1357,1666466560019808338),(1358,13318999627365622546498),(1359,87970997739655),(1360,133605831155925),(1361,127008090284167),(1362,118761685827719),(1363,8855265913380808163472),(1364,986383986308726830),(1365,1099010266179010764),(1366,129204830994486),(1367,118761685434451),(1368,1035943925054292115),(1369,968389378673074311),(1370,127005270818862),(1371,120960977551507),(1372,15532735037343984844888),(1373,3724368744495445259213762556098501381221564482),(1374,931042135440921994812029796393),(1375,13023824698389683585038),(1376,7261830577983853547571568783458310),(1377,127005270868014),(1378,6775131975356348764950071230414920),(1379,1089998115698786439),(1380,104579868404601372392775759),(1381,13466573562360965169186),(1382,67963555842068352477073370509482319890),(1383,16175153379),(1384,38689906390261073732845630),(1385,1117025764334338259),(1386,9187573048775831920855),(1387,1121523865061089449),(1388,118761685926041),(1389,118761685459027),(1390,96768365953177),(1391,136904768684201),(1392,92919471218833),(1393,97318457188398),(1394,1433695),(1395,8929206035155875692742),(1396,118761684885575),(1397,12349472913),(1398,819733754846781494),(1399,8892114317697224335406),(1400,6125881966531734112003490744246286),(1401,118761685459015),(1402,101717040635958),(1403,819751899943346230),(1404,1026941125658214554),(1405,1040432681274695830),(1406,8412701705241055789210),(1407,15975159617400802197518),(1408,941365585442832528),(1409,8412701704141543784598),(1410,98416425255046),(1411,1094498968359321746),(1412,61483164080865947557274220891713388570),(1413,13651113095329265180727),(1414,1035947225132884102),(1415,8486470663288824971398),(1416,981902926401323098),(1417,1094498968963571890),(1418,8966135553749580955794),(1420,118208238567559),(1421,968389382498336911),(1422,1878064824006098994),(1423,113260100632671),(1425,1878035133433790506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253970,get4 s2253970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc1a881f90a95 0x13441248895024e 0xd3c5728995131e 0xc844ea84450fe2) (w 0x12445308992929f 0x1604260894d0a9a 0x5ec39e8227076e 0x1b4c43d88df0de2)) (q (w 0x253c58a84c309ee 0x11144ea895b006e 0x10f417683090052 0x82c0b685e50886) (w 0x20840a58ae51436 0x265409689911256 0x12a40b58139163e 0x156c2a540298642))) (q (q (w 0x2b9409384c183f2 0x256c243814b069e 0x4e458f812d1256 0xa41f784d102d6) (w 0xbaa369c321132a 0x1b4c22083030982 0xfbc26883e9069e 0x4e458f892b12b6)) (q (w 0x52c0968029090e 0x2b94190899502d6 0x225422c89808983 0x139c0d084c11326) (w 0x20845728a1b0416 0x92409c8b1f1256 0x1fc401483ef131e 0x26444ca816b0952)))) (q (q (q (w 0x2862260c321025a 0x23cc10681f10ad2 0x89c01b82710ca2 0x5ec239873d065e) (w 0x82c2f489d902f2 0x24ac4108ae51436 0x263c12483e90272 0x12a43f8802907de)) (q (w 0x19940968991132a 0x5ac58f84c113aa 0x261c4cb432f8642 0x15a41138a1903e2) (w 0x82c2f4817b0e7a 0x141a369cae51436 0x65c01b84cb00a2 0x11840bd86d30ad2))) (q (q (w 0xc24332832f08ca 0xfbc4c784c113aa 0x264449588210052 0x2c7c25487f1025a) (w 0x2654105816b0272 0xc844ca89ef0642 0x1114180886c8053 0x168c20e85c505d6)) (q (w 0x2764139823d0b3e 0xd3c2f485e51326 0x122c08a899101da 0x5641908995145e) (w 0x167a01bc20b0052 0xc04175841d04aa 0x221401b812710da 0x151437286e10caa))))) (q (q (q (q (w 0xd3c58a84c3099e 0xcd4517848b022a 0x28645728a1b03e2 0x82c0ac848f06b6) (w 0xa40868113138e 0x1d6201bc321132a 0xc0457c40518952 0xa41058159132a)) (q (w 0xc841a781270872 0x27540d086f6825b 0x49c21c82ed025a 0xd3c5728a1b0bd2) (w 0x26444c7824901da 0x4b61908029022a 0x27641398b230c99 0xdc4c78249025a))) (q (q (w 0x2b9450d85e903e2 0x28bc08a899101da 0x564247835b1432 0x43408989c70416) (w 0x25a419089950052 0x128403f40378642 0x23a415a81e500ee 0x25b44ec82730c9a)) (q (w 0x26542f484810bbe 0x26444c7824902f6 0x168c4b6412d8416 0x9cc2c989d9065f) (w 0xad432e88e512c2 0x12341ad8a1903e2 0x265410585e9025a 0x9241e78ae51436)))) (q (q (q (w 0xfbc4b48991131e 0x3b44ca80370866 0x271c08a820b02b2 0xc84014810d0226) (w 0xde25488208053 0x4b62a2895f0b29 0x266431c871f12f2 0xbc5864321898a)) (q (w 0x29a2260c443087a 0x852369c983005a 0x111431946e19316 0xdc285889509ea) (w 0x286432888a70ac2 0x264c4ec89b704e2 0x27540d080810bd2 0x1b4c4c882491436))) (q (q (w 0xfbc4c78ae507e2 0xa4105815d0982 0x27f2319c969132a 0xbac09385930c96) (w 0x28643268a2712f2 0x2042f489b704e2 0xfa41e7834f02b6 0x92450d89d50342)) (q (w 0x2b941f886d31322 0x57426083ef131e 0x25a44ca80290416 0x192c2eb45938c66) (w 0xc82372c2eb024e 0x289c50c832183e2 0x18cc2c9828b0dca 0x25a436989910492)))))) (q (q (q (q (q (w 0x2b9450d815b0102 0xfc41f489d5069e 0x57426083ef131e 0x164e4ca80290416) (w 0x2bf2319c4a90e79 0x1b96221843d0602 0x17d237bc5630b25 0x264c109863f11be)) (q (w 0x254230819700a2 0x192c18084410a0e 0x17a42f2890b0942 0x89c1a7808102da) (w 0x18cc1db8ae51436 0x124437b8037011e 0x164c2b484cb091a 0x26540ad806f13ca))) (q (q (w 0xde105802902ba 0xdd42db85c90bc5 0x192c175890b091a 0xbc01684cb0a0e) (w 0xfc44e385690cca 0xdc37283ef07d2 0x56c4ca834f0b26 0xde105802902ba)) (q (w 0x27b410940518ad6 0x1b5c4e681a10492 0x89c47e88b3098a 0x274c4e883f301c2) (w 0x1b2c44f88f1142a 0x2640408ae50bd2 0xf3c2b785650146 0x57401b83a10886)))) (q (q (q (w 0x23ea1a7c20b0052 0x10441a7839d11de 0x56c1d084430882 0x28c04f820b02ba) (w 0xdd60288029006e 0x1d4433d84911345 0x4433989030cde 0xd3c1ce848d124a)) (q (w 0x5b42b2856f073e 0x27c105815d02b6 0xa401b80a30132 0xbfc04a844108c2) (w 0x1441ba82df05c6 0xdc105802902ba 0xde12483208053 0x1460148ae511f1))) (q (q (w 0x25624781390571 0x16742e8871102d5 0xfec53085af0906 0x52406d816a8643) (w 0xc842088954869f 0x2a144194321869e 0x25419a86df098a 0x142c2a688350642)) (q (w 0x1bc44d385810a12 0x84431c863711d2 0x133c417882d03e2 0x17a42f2856b0ade) (w 0x89c253882b0aee 0x23244d08921076e 0x236204ac0510052 0x20b2190c1110216))))) (q (q (q (q (w 0x15bc38e43758ade 0x56c1cf848f01c2 0xa42b589a0873b 0x20cc01b83748b27) (w 0xde41787dd07ea 0xdc1bac39f091d 0x23dc1ce89210b26 0x2b9404a815b0146)) (q (w 0xa446489a10416 0x1cfa01bc4a700a2 0x82c01b809582f6 0x25201bc4a70052) (w 0xe0403f439d844e 0x1234305820b02f6 0x2684572832106ae 0x5ac01484a71192))) (q (q (w 0x1fe29a80370102 0x27e441a828b1231 0xca441681a10c06 0xe8c2b78379079a) (w 0x104c08c83fb0066 0x2684247848d069e 0x1d6c0bd85771192 0x2040b580ed02f2)) (q (w 0xe7449081f1006e 0x1fc3ee820b00a2 0x268208cc029094e 0x150a1e6c0290ade) (w 0x17ec38f818f0aa2 0x91c11f86390522 0x6844fb820d13f2 0x46419a83cd105a)))) (q (q (q (w 0x17a40f8807f0fba 0x248441488070f3a 0x21c0bc875b073a 0x82c0bd873f0106) (w 0x3b40288029094e 0xde01b808102d6 0xdc03fc56b105d 0xde01484a71342)) (q (w 0x4660f885e90571 0x68441a8a830fb9 0x269c106850b032e 0x46432f86f511e6) (w 0x17a40f8856f105a 0x4e40ac807f094e 0x26840bd873f006e 0x144253839d1242))) (q (q (w 0x96201bc0290416 0x44458240518b5e 0x20c203fc2870502 0x159401b8029094e) (w 0x2be2014c0291342 0xc3201bc2eb07da 0x1ec4bb41198646 0x38c0aa407980f2)) (q (w 0x13142c8407b827a 0x8fe07082548417 0x16bc2ce839d8b36 0x164e1798392879b) (w 0x160a2f2c3ab0e79 0xeac45545f5875e 0x2afc25f46038be2 0x18b2305c5f10756))))))) (q (q (q (q (q (q (w 0xeac1c8462d9312 0x18de2f88a4e8c67 0x1756194832b0ba9 0x11f2325c7010c41) (w 0x17a42f3849714f2 0x3400486708d97 0x8bc00446d790a6 0x1b9611787168dbf)) (q (w 0x1fe4006800911d5 0x1c0615f88ea8def 0x404388c0a102d1 0x1c0638089028e3b) (w 0x20ae3fa82bf0fbd 0x297a44ac149122d 0x15c40dd489f8586 0xf6c52441bb843e))) (q (q (w 0xa840bc8af69157 0x232415f88ec9193 0x104c1fe48c9858e 0xeb436544838906) (w 0x23c60a188ed867e 0x179c1d6833f1401 0x5dc54f48f78bd2 0x23ee20983f891f3)) (q (w 0x23da47ec0dd0511 0x15a42654917892e 0x15b43f344cb8a0e 0x75c0e8821e9243) (w 0xeb41db882083a3 0x45e08b84c09257 0xa240da85730615 0x110c21e832301ba)))) (q (q (q (w 0x253608a892501be 0x179c50e85e5097d 0x141445945e58bd2 0x110c06e8289129a) (w 0x141608a892501be 0x22ce3b781710ea5 0x25363ab81710ee5 0x2a324a7c4d30b39)) (q (w 0xeac412495b8bce 0x1ae427a84bd0a16 0x11ec35686a9114e 0x1d3a356c5e90bce) (w 0x1ab24b4c78908b2 0x11643ae46ad892e 0x25a4356896d9086 0x25f616481688d5b))) (q (q (w 0x141608a850500d6 0x6d44c0c573161d 0x23b43e74987822a 0x1f1c3b787c30e6a) (w 0x262e1d7888c9313 0x17a42f383ad1271 0x110c22282ed1273 0x50c4ad498f887a)) (q (w 0x264e2b88b0e9323 0x1dbc3a984591321 0x264616087d50f8e 0x5924cac3b71119) (w 0x141608a85050592 0x265e28280070ded 0x110c20c830308e5 0x134c1f7859b087a))))) (q (q (q (q (w 0x14050816b029a 0xfbc4c84999800e 0xcd45394991879e 0xeb45268473029a) (w 0x1f0c176830302d6 0x10f44fa8443022e 0x1d4c39a84591322 0x5ec16089990faa)) (q (w 0x23242f3816d132e 0x45414f8a69000a 0x2652181c505000e 0x1f343e8899782ea) (w 0x26663ea87530e6a 0x5324d0c9970ffd 0x59408b89a387de 0x29a4181899d02d2))) (q (q (w 0x4542828007000a 0x45c016897c822f 0x45e1518505022a 0xc0e050809d0e01) (w 0x141637b82bf14fd 0x260237bc1170552 0x1c0b580df0ae2 0x23dc39b497d821a)) (q (w 0x1ce24c0c7e70fb6 0xafc3f887fd11ee 0x125c3b948f79302 0xafc24b87709303) (w 0x1fe247bc8f71302 0x269e0078a7f057e 0x594415816d11ed 0x15b426080df07e2)))) (q (q (q (w 0x20405280970ae2 0x45c37b810d12fa 0x50c24b8a7a8def 0x263c1e783f11056) (w 0x179c0b68771150e 0x236c040810d0bd2 0xb043eb48f7857e 0x45c37b889f0d8a)) (q (w 0x1c40e882ae8def 0x59c08681130e02 0x1ef437b88c902d2 0x1c0615f81170582) (w 0x4340b280df1325 0x1c0405088dd014a 0xafc08b82c10f7a 0x1f944ca87e88e03))) (q (q (w 0x5ec39b85710ace 0xb043de870102da 0x23243aa86f70fda 0x17a41458117057e) (w 0x237619f838e8e03 0x59c0e8807103f9 0x263e1f98b0e92fb 0x15c42b389a10ff5)) (q (w 0x23243ab828b0bd2 0x1f5c44f86f71006 0x6ea37bc1170e02 0x23ac03881bb83a2) (w 0x5a40b3810d0226 0x1ce40bd8231012e 0x1c043eb889f0dee 0x1bf409646f7822e)))))) (q (q (q (q (q (w 0x196c2ca412d8dba 0x122c19a83cf0a8a 0x1ae425e8491091a 0x17a42f384c5025a) (w 0x44c050816a825b 0x1c0608a89248cb7 0x5aa4c9c2a90011 0x29c0b54995805e)) (q (w 0x44c4ca49a1960a 0x2194476874c932b 0x2b3a476c8250f12 0x13143f249ad8ac2) (w 0x2fc1be807c936f 0x270604989bf816e 0x154e2f485e70aa5 0x11409a841b025d))) (q (q (w 0xcdc521441b8202 0x76409743378682 0x245e0b98916938f 0x21ca4e6cb0502c9) (w 0x26d44b349cf8d1a 0xaa416749b58016 0x174c196869a93a3 0xb7c1e5469b8ba2)) (q (w 0xeac25e43c98792 0x16142b185328797 0x274e4b085948a67 0x11f24eac2a90ba1) (w 0xf0c17549d9867e 0x25fe4bf84f08787 0xff457380070615 0x27b60f8854093bf)))) (q (q (q (w 0x2292471c8e30425 0xa0201ec03f007a 0x22a42f549f78546 0x50c2d948a9898a) (w 0x232409845b38582 0x200c227875693f3 0xb3c0ed8a7e93fb 0x11343ee86f70bae)) (q (w 0x69c2794a01888a 0x1c0c17b88a7142b 0x131447883e312fe 0x1f9c34a8629079e) (w 0xb7448987db14de 0x1fac1b185730ada 0x25542d787e505d6 0x6fc29485230a5a))) (q (q (w 0x1f843ec87e314fe 0x168c3b882c10f7a 0x1bdc2e985d70a12 0x115c22982bf0fba) (w 0x5b40bd8737089a 0x25fe15f84451402 0x1d544bf84590fd9 0x85c167497f857e)) (q (w 0x45408b8169050e 0x286615185d69403 0x3c50dc18700fd 0x256416786df001a) (w 0x112c2754a4f8546 0x112c226876a94bf 0x29ee500883494e7 0x2804541c4590eb5))))) (q (q (q (q (w 0x25fc5278a7314f6 0x29ee14f82ce949f 0x25fc5278a87845e 0x42c47e81c2949f) (w 0x2a36070825891fb 0x52c0c345998b32 0xf3c2d04acf8292 0x29cc541883495cb)) (q (w 0x288a57ec2a315ef 0x1e2424b83b714f2 0x1ab253cc5e90bce 0xa1c17683cf032e) (w 0x2a0c08b8441087a 0x29cc440888311da 0x113440a4117888a 0x37438b46ad8eb2))) (q (q (w 0x256414382830356 0x5ec0ac81170546 0x15b42b9813902da 0x293c4bf85710ace) (w 0x10f42cc8282822f 0x209c1518a910b33 0x56422c844d1086 0x25fc22281170eba)) (q (w 0xa8c41a4117949e 0x24940d982870dee 0x23b60ac81490296 0x1d6a541c459089a) (w 0xa1c37b82a314e6 0x5240a587510366 0x10f2539ca8302b2 0x29cc08b4a8381be)))) (q (q (q (w 0x29ba08bca4f12fe 0x13ca527c439064a 0x1d92539c703114e 0x11343b44b0d889a) (w 0x2c7e0068186962f 0x249257ec6f715f9 0x10f4141809d01c2 0x2c8608a86470cb6)) (q (w 0x2c8e0b5821d050d 0x2c7a592c4cf0b41 0x1441408b1f8356 0x2564591810b0222) (w 0x2bf45908af71522 0x146222897f022e 0xa1c14080d904b1 0x2a4408a8598822f))) (q (q (w 0x11343ea87c50d8a 0x25fc028875308b2 0x1eca028c2c1088a 0x40c09a82cf03b2) (w 0x232422287bd02f2 0x1e7c52f86e4826b 0x28044fc828301aa 0xb3c11784450206)) (q (w 0x8bc53f88c902f2 0x4d44648179059e 0x14602882bf0582 0x264c006800f0cfd) (w 0x175a06ac2a91096 0x290209ac439064a 0x175c57b459985e6 0xeac3ed497f888a)))))))) (q (q (q (q (q (q (q (w 0x1a403e49f98fd2 0x280611a8a7e80d3 0x120a3cbc4330f2d 0x454190448381be) (w 0x297e1508af48643 0x1c5a570c17d15c1 0x12ac02c4717801e 0x23e608088f880b3)) (q (w 0x1b02282c9a70a09 0x12b450346c1895a 0x180e2548602934f 0xf2a48fc185123d) (w 0x118409a43cb8be2 0xf9616a83e4826b 0x2b1a4aac2e912a9 0xb4c1a44a07800e))) (q (q (w 0x12d625684b48693 0x23c234dc9590d35 0x5244da48f182e6 0x22b62f688ac936b) (w 0x1c82502c0051409 0x17b455e47218be2 0x108e2f88422957b 0x26ea2aac3b50aa9)) (q (w 0x136438d49bb82fe 0x266601489988e37 0x16f2445c5ef1115 0x129c37545bd8bda) (w 0x25c623089708dd7 0xf2a319c4a90c65 0x12a430543cb8952 0x106e003841a8c17)))) (q (q (q (w 0x1c82502c17b1409 0x12b451a47218952 0x155622b8554946b 0xe4a0fbc5ed03ed) (w 0x129c17983ad0116 0x93c02f8648894f 0x11e406280f504ba 0x1642ca858f08f6)) (q (w 0x3d62f484c507b6 0x93e039848506c1 0x2a0223dc02b1565 0x144242c5e90bce) (w 0x2a060fe821e8c93 0x1cda559c1710ee1 0xb3c1188a45948a 0x12fc55987551192))) (q (q (w 0x17a42f386b90c92 0xafc16087bd00a2 0x2bd61178504958f 0x2bf615f82c10f7a) (w 0xb3c282856d12f9 0xafc16087bd15fa 0x2c8e2b887e49643 0x1bdc3ee8b2785e6)) (q (w 0x2b1c49a85e90726 0x2ca615f82c10f7a 0xb3a595c3db12b5 0xb0446d80811652) (w 0x25da46dc2bf1642 0x1560e68055040a 0xb043de8af511b5 0x15405741cd857e))))) (q (q (q (q (w 0xbd41c940558162 0x198a102c5e90112 0x24e452088db8102 0x2c8c3de4b218bce) (w 0x12442454b238582 0x2cb62b887bc9653 0x1ef2597c2bf0582 0x2cc615f82c10ada)) (q (w 0x244c24c80e902a9 0x17cc59887e70672 0xbcc49c838f010a 0x17a409c8b2f0fca) (w 0x1f843c787d900a2 0x1dc40bc875502da 0x81432486c30c3a 0x24d40e6817b0e6e))) (q (q (w 0x2c8a1c7c2bf158e 0x1441c78b2105e6 0x7340bd873702da 0x2c9c216438f857e) (w 0x1442f4838f01e2 0x2b1c48082c10f7a 0xafc0e681790eaa 0x2c8e19b847c871f)) (q (w 0xb043de88f11241 0x7340bd87370ee2 0x13145604b27857e 0x1acc59787e50a2a) (w 0x1a143158b2707ce 0x2140788acd0bee 0xbbc49c8a41063e 0xe3c16c82db007e)))) (q (q (q (w 0x1442f485e7040a 0x24d43c787d90582 0x5b4563887b1202 0x5ec39b81790eaa) (w 0x73432486bb057e 0x1ef447b8302807f 0xafc0bd87370582 0x4ec071815285b7)) (q (w 0x7f44f4821e863f 0x27bc0a583cf0322 0x131441589b90b1e 0x1fac2b687e711e2) (w 0x168c2d785df0a0a 0x142428587ed0ba2 0x1bf436e82c10f7a 0x1dc40bd8737158e))) (q (q (w 0x1f7416d86f715fa 0xe3e0e682bf007e 0x163c1768159152d 0x131441584f11372) (w 0x1fac2b687e711e2 0xb043de85af0bbe 0x2b1c37e86dd10f6 0x1f743b8817b0e6e)) (q (w 0x17a444587ed007e 0xafc0e6816d00a2 0x23c4485882a87cf 0x28ac2b685e30fce) (w 0x17a444587ed07ce 0x1cdc0b687e300a2 0x1f940e6877102f6 0x1f7416087bd0a0a)))))) (q (q (q (q (q (w 0x55a1f3c2bf007e 0x96c158824d00f2 0x3b43f58975025a 0x1d4415816b13ca) (w 0x23c42a7805300e2 0x1f9c0f281fd0922 0x7542b6821f0bc6 0x1f843c787d900a2)) (q (w 0x1dc40bc875502da 0x1924361861d0c32 0x7340bd8737147a 0x153456389350bd2) (w 0x2bf416087bd0a0a 0x4b615f803f0fba 0x20ac3f589ef1629 0x5ec39b88f1098a))) (q (q (w 0x248426182bf0ee2 0x17e431481a709e6 0x17443f6898b052e 0x1ef41f385a3025a) (w 0x21ec3f0878f0582 0xb6c37b81790eaa 0x17a451e803f0fba 0x8ac1148ac7126a)) (q (w 0x192435e86f50bea 0x15340bd87370bce 0x5b43f2838f0c06 0x15c402882bf039a) (w 0xfe15f82c10f7a 0x1ef401f85670fd1 0x1f6a01fc2bf0582 0xb043de803f0ae6)))) (q (q (q (w 0x50c455403f857e 0x4b20d3c497025b 0x13ca096c0510bce 0x23d40b541cd898a) (w 0x1f6c2b38a5884b7 0xafc16087bd0ae6 0xedc39b403f807e 0x159c3d942b182f6)) (q (w 0xb04167829f05b7 0xeb43e1438f807e 0xf9e2b385650e6a 0x145639883ad0eed) (w 0xe3c160817b07cd 0x18a617984f4871f 0x13dc324c6c90991 0x240443d8acd134e))) (q (q (w 0x12dc35f86b9126a 0x5aa342c5e90bce 0x5244b346bf959e 0x1e04478883a8f7b) (w 0x1eca455c8590e8a 0x23de16788f5853e 0x17a40a184971645 0x1cd45778b209243)) (q (w 0x1f140b3816d02f6 0xe3c02882c10ace 0x1f0a4c5c03f0c8e 0x262e160898b0ace) (w 0xa0c49280e1161d 0x6b43d949ef8dee 0xfc2b089891552 0xb040b6817b0272))))) (q (q (q (q (w 0x296606e82589457 0x3c456684070ce9 0x223c2e385110672 0x1f545268a410852) (w 0x1f3c14582a305e6 0x158451582870f9a 0x24d448088850ac6 0x12fc3a986b90d76)) (q (w 0x179c0b6817902b2 0xe3c01f80510bd2 0x1f0c3e087c90f16 0xfa288c2c10f8a) (w 0x27a2515c2c111ee 0x2c3a4f4caa907de 0x29240028569079e 0x1f1c0a68989092e))) (q (q (w 0xa1c06e825913d2 0x56428886f70506 0x1dbc515816d02f6 0x4e401f80510bce) (w 0x14464c585670582 0x14424c4c53b0575 0x1c0dc45118aca 0x574143498b84b2)) (q (w 0x1bc4f2825893d3 0xbcc05387c50016 0x245c49c802d0f8e 0x57439a82870506) (w 0xb3c0b6817b02b6 0x1f34288808100a2 0x1f0c2b087cf0ac6 0x159c01f876f0aca)))) (q (q (q (w 0x2aa44b3406f8582 0x269c003800b0f8e 0x3b42cd87d30da6 0x10a421685a3079e) (w 0x1a2c442869f0b8a 0x1f143ea82f30726 0x1bc14586f70546 0x15842b287cd0f86)) (q (w 0x2042b18567135a 0xb042f485e70a22 0x1be1c7803f00a2 0xa1a1c7c30b0881) (w 0x16bc2e845118056 0x245e2d7869a8d17 0x2c8249cc1b50d35 0x29641414a2b85e6))) (q (q (w 0x27a252cc16b1493 0x27a601f82a3043a 0x2684262856b0f9d 0x9643e9800b0b22) (w 0x1a6c37e85a30b5e 0x8f40d786b90f9a 0xa0c3d98a1d005a 0x56c0ae8735050e)) (q (w 0x17a44f487d102f6 0xfc15180510582 0x125c09649e982da 0x1f4c3e287c7025b) (w 0x122c58f82c10ede 0x4540ac810b1392 0x45c52c85df0222 0x16e401f82a309d6))))))) (q (q (q (q (q (q (w 0x24ac3a449c982da 0x17a42f384bf0bca 0x27a42d789c8952f 0x45c550846c9393) (w 0x134c49c8287022a 0x11b24f4c5d1065a 0x15f408a854d141e 0x1af40ea86f5050e)) (q (w 0x1cd446383b70f66 0xcb44f487d10ea6 0x272454885d10a12 0x17a42f3817902f6) (w 0xfc15180510582 0xfc03782a3059e 0x24e649c82869393 0x27a6088800d0ce5))) (q (q (w 0xb3c47e829f14d2 0x28ac4184a0f909e 0xfc0288159022a 0x1ef2515c3ad02da) (w 0xa2453480e10016 0x1d24478883f1456 0xfc507817b0f0a 0x15c442d85731042)) (q (w 0x1ef6037856d10c2 0xbcc23884070851 0xa2c37b85c51062 0x1aec1438901110a) (w 0x2a5c1d68a2b0d72 0x179c0b6817b0e92 0x1ec401f80510bd2 0x20844e48869101e)))) (q (q (q (w 0x284339447180de 0xa7c4f481691512 0x161c23882cf11fa 0x213c42d88610f7a) (w 0x15b42b8806f007e 0x1c410f44718ae6 0x10b23dec09d02ce 0x179c179850b12de)) (q (w 0x19ec337896f8bd2 0x3b408883210f36 0x62a4f4c03f00a2 0x27a414481690142) (w 0xb3c47e828b0f7a 0x15cc2b889c9007e 0x237c2f247bd88e2 0x179c28585c70e32))) (q (q (w 0x1c6616487bc8bcb 0x1c64143815d1501 0x1c663de856d007e 0x206c17983b71641) (w 0x1c5c3cf88470e86 0x16662f3859893d3 0x17cc30185510bf1 0x20bc09d850b052e)) (q (w 0x20a43ad8779106a 0x28f42cc879d100e 0x10aa507c0510bd2 0x2054285888b002a) (w 0x240415d8a0f104a 0x1b0c35c8609126a 0x1442f48a971256 0x166200ac9c900de))))) (q (q (q (q (w 0x5439e873f0756 0x12442a9401580a2 0x22ac247848d079e 0x154e028881d105a) (w 0x17941d585991069 0x17944d488248bcb 0x179c54b86bb110a 0x27a40df80148bcb)) (q (w 0xa2c140823d04b2 0x191c07685530bca 0x794038807502d6 0x2c029809d043e) (w 0x5b40bc817b0e32 0xfc02884710f7a 0x15b42b889c900de 0x70a00ac4d30ae6))) (q (q (w 0x20c2238c10b121e 0x154e2f488210b26 0xb3c13d821d02d1 0x1d0210ec03f002a) (w 0x15cc39e427b892e 0x5ec1d583b70bcb 0x15cc4954719843a 0x5ec03787190e92)) (q (w 0xbcc3424719843a 0x125c1e789871062 0x144478814312b6 0x203c3d881b3032e) (w 0x1a1601f81b510b6 0x5ac4f780810aa5 0x2084342883f0292 0x2c061810b0ae6)))) (q (q (q (w 0x540da885b0366 0x5ec3a48785007e 0x1bc25f86b9126a 0x8740b685e700a2) (w 0x5aa2a9c7190bd2 0x20c23decacf1456 0x1a141e783dd130e 0x1ef441f814312b6)) (q (w 0x5b40d980511042 0x1d2401f81b510b6 0x154c339809d0ae6 0x540d9806f0f0a) (w 0x1c6410e817b007e 0x42c00589ee87bb 0x524590881c8aa7 0x10a44a587451292))) (q (q (w 0x12fc35c887b1202 0x272a342c5e90bce 0x5ac0408391066a 0x2174096883b0292) (w 0xfc0858847103a 0x14425f86b9126a 0x178a3dec5e90bce 0x153409688171216)) (q (w 0x168c2be881b1046 0x1ef4448850b05e6 0x221435e86f50d0a 0x179c02884bf0d76) (w 0x24cc59046858bd2 0x1d3443582f3134e 0x2c342885f104a 0x14bc1e4830f0666)))))) (q (q (q (q (q (w 0x6ac0bd804b00de 0x12fc35c890108de 0xf742b981b30aa6 0x65c01f81b502f2) (w 0x179c02889c9002a 0x1c642f4821d02da 0x10a43d584f68d0b 0x17a442f882505e6)) (q (w 0x168c4a747ab80a2 0x94c14587ab111e 0x21ec48086851142 0x6d42b984bf0d72) (w 0x272400a8197007e 0x8740b685e700a2 0x21ba342c7190bd2 0x1bb426283910676))) (q (q (w 0x247c2ff8833010a 0xa2c14b82031142 0x28f427985830afa 0x1cfc4de850b111a) (w 0x1d6c4168815106a 0x2214342879d1052 0x1aec49a887b0dea 0x154c25f86b90d7a)) (q (w 0x1442f485e70186 0x6d40d981971392 0x5e40b6803f002a 0xf7438c821d02f6) (w 0xdbc18f433b8ae6 0x14c2d285fb0cea 0x1a1626e88d91066 0x2741fe8acf0c8d)))) (q (q (q (w 0x2c3c22089ef0822 0x1bb60da81b3022a 0x20541788a3d0d09 0x195c116829b0dda) (w 0x63c2ff860d0c86 0xbb410181c704c2 0x21dc2c1857d0b8e 0x1bd4442894b10ea)) (q (w 0x137430e893510f6 0x1b0c35c86bd0d76 0x17a42f384bf1116 0x65c15f80510582) (w 0xa6e285803f0366 0x191c567856d1155 0x19bc416881d013a 0xfc00a81b50366))) (q (q (w 0xafe2b9821d02f6 0x190e1e78a791085 0x454587864711da 0x19ec41a874d013a) (w 0x6cc4e482bf0536 0x5b401f8015036a 0xf7438c821d02f6 0x210a14dc33b0ae6)) (q (w 0x166409680ed0d7e 0x19ec412886b013a 0x6d40d9805110be 0x3c42154657807e) (w 0x63c2c480530bf6 0x9843ac88230f36 0xbe426e8203038e 0x171c43a887705e6))))) (q (q (q (q (w 0x224427985830afa 0x17a42f3850b1296 0x1bd435c887b1202 0x71e35d88850d7a) (w 0x2b3c0b5851315f1 0x217404e812d1076 0x24040e388470cde 0x17a42f384bf0d72)) (q (w 0x6d40d9819700a2 0x11bc1998657007e 0x14bc14d8421061e 0x12c0b689c9036a) (w 0x540d581790366 0xf241ee8719007e 0x874037817b0ae6 0x1cb4001412d8676))) (q (q (w 0x153440d85e31216 0x15f417985a30986 0x142c4a5889109e6 0x4820e3c4210bce) (w 0x38c18f80f10156 0x984101818f0bf6 0x222c2c1857d0b8e 0x1bd4361861d0c32)) (q (w 0x1aec44289bd0d7a 0x17a42f38051097e 0x125c4908a228157 0x242c39440f18bd2) (w 0x20ec5678037806e 0x1ea4422884701e2 0x145c177855481e3 0x20743a2820501e2)))) (q (q (q (w 0x22140e3866f0ec6 0x24d4354887b0dea 0x12fc35c86bd0d76 0x65c02885e90bce) (w 0xcec1ee871902da 0xf242378333025a 0x12c4e4806f0a5e 0x6ac10e817902f6)) (q (w 0x15cc0da8421061e 0x3c601f80150366 0x3c442b800d0cf5 0x540d981ab1392) (w 0x190a078c33b007e 0x1d3408a8b0f07de 0x320e3c03f106a 0xf3c09c895b1072))) (q (q (w 0x45458783ef0c8e 0x6d40d981ab00a2 0x15cc10e816d002a 0xa6e04e803f025a) (w 0x132405485370721 0x17fc48f86c9063e 0x28f427985830406 0x187449a887b0dea)) (q (w 0x1ae435e8299052e 0x12fc301888d0d86 0x20a43ad88150e7e 0x179c029829b0f3a) (w 0x5e40cb80510bd2 0x71c28585870e32 0x5b40bd8573025a 0x540d981b5043a))))))))) (q (q (q (q (q (q (q (q (w 0x3c415f89c9007e 0x27ba096c3dd0676 0x3c409688d90642 0x540da81b30676) (w 0x2492078c573007e 0x1de408a8553001a 0x1ae443d894b05e6 0x1e243c08777097e)) (q (w 0xf742b980f10efe 0x1442f485e70e32 0x6cc0d581971392 0x5b401f8015036a) (w 0xb2447b4015843a 0x3c6160803f002a 0xa1c01c80ed0249 0x5b43d981af03c6))) (q (q (w 0x18643e680f111ee 0x22142e385090d86 0x5ec39a88c70d76 0x1f442f481790ea6) (w 0x179c4e487d500de 0xfc00a88f700a2 0x1cd41db888d0582 0x5b40bc817b0ea6)) (q (w 0x1f4401f85e911ee 0x272400a87d500de 0x1e405940f18582 0x48429f80e30af6) (w 0x141c19a80390986 0x2ac292848f03c6 0x10ac1768037079e 0x14c59087c7040a)))) (q (q (q (w 0x2a540ac88f10f8a 0x1f0c3e780ed0dde 0x15bc2b48117050e 0x1f243c587cb035e) (w 0x6fc3b7816d0f82 0x3c414b828b0f66 0x18441db89c90faa 0x240449a86c30c32)) (q (w 0x1cd446386b90dba 0x5e43a9805102f6 0x23dc03787d10bd2 0xe600a82c1007e) (w 0x290402982f90155 0x1442f380ed152a 0x5b43e087c90f16 0xedc0bc87530ede))) (q (q (w 0xfc47b817b0e6a 0x1f444e487d50a16 0x2ce160806f002a 0x14e4055813f0575) (w 0x8f44a584f305f2 0x2cc1438283032e 0x5b43e087c90f16 0x1824078828b0ede)) (q (w 0x15f435c887b0d86 0xedc4e487d50a16 0x231c35e86f50bce 0x1d4c028817b0e6a) (w 0x1bc3e885e902f2 0x54160803f11ee 0x110c4c887d28157 0x252c27982ed098a))))) (q (q (q (q (w 0x1f1408a8287032e 0x5b4078828b0156 0x1cd446386b910f6 0x5e43a9805102f6) (w 0x142c01f88f70bd2 0x543e889c90faa 0x17ea055c2c100de 0x182c18f8a3d010a)) (q (w 0x15ac1b4836f0f86 0x1ba405587cf10de 0x160c1018613031e 0xe43e6850b0afa) (w 0x1f043e4878b0bce 0x1ecc0df876f02da 0x27243ea80f1052e 0x24d4361861d076e))) (q (q (w 0x231c35e86f50d72 0x1d4c028817b0e6a 0x1bc3e885e902f2 0x54160803f11ee) (w 0x97c07488a4802b 0x5cc08181550ea6 0x8d40e78735050e 0x1f243c587b30ede)) (q (w 0x15201cc28b0f82 0x4ec39a8205052e 0x248c3a988b30722 0x2043b782350f8a) (w 0x1ecc3778a950206 0xfc2f4816502ce 0x1f243c580150442 0x15609c82c10f82)))) (q (q (q (w 0xec3e180890161 0xa5c2fc85f30ade 0x1d4c39a813b027e 0x5b40bc817b0ede) (w 0x1e2c00a822100aa 0xe416087c10f92 0x184401f854f0aa2 0x145c16086c30c3a)) (q (w 0x1af437a85810a32 0x1ae449a80150442 0x1442f385e9096e 0x1f3a01cc2c1156a) (w 0x16ac2b4825d1312 0x80415d403b8582 0xec2d3858d0bfe 0xda433a86690e1a))) (q (q (w 0x17a4511847d080e 0xb043e087c90f16 0x1d4c02989748077 0xa1c48480ed152a) (w 0x7640e780eb0e6a 0x127c2a78471046a 0x178c3e782cb0f66 0x1f043e4878b0ad2)) (q (w 0xea02ac76f0a9a 0xb1c02a403b8286 0xfc3b7803b0f8e 0x1aa436186090c32) (w 0x22142e285a30d72 0x1af437a85810d76 0x88402885e9096e 0xe416085e7002a)))))) (q (q (q (q (q (w 0x1eca01cc5190a2e 0x17442d78117035e 0xb0401c87d50d8a 0x1cd201cc509007e) (w 0x178a01dc3b715c6 0x153417685070b2e 0x1d4c0ba84231482 0x3b437781030f8a)) (q (w 0x73c08b82870502 0x17a42f388f50476 0xec2bb822100a2 0xb0439a803f002a) (w 0xec01c849115c6 0xe628482c1002a 0x2b0a02ac1cf022d 0x160a01cc2c10072))) (q (q (w 0x5411085e70076 0x119a01cc0390582 0x1be446f84bf15c6 0x179c3e8803b0072) (w 0xb0400a80510bd2 0xe6160876f0ac6 0xee16086250029 0xa2c46482a31331)) (q (w 0x1be01c82c1007e 0x6e4003811112e5 0x16bc08b81cf010b 0x142428587d50ba2) (w 0x287435e86f50b06 0xedc037876f02e6 0x17a42f38ae30e6a 0x54110803f00a2)))) (q (q (q (w 0xec3e880390f9a 0x6cc0c340398582 0x8c42f2403b80fe 0xe400a83b70756) (w 0x226007803a80df 0x21aa055cab90de5 0x2192058c85d0a16 0x265a059c8590a16)) (q (w 0x2ac2c140e9852e 0x5411080510bce 0x3c33740ab80de 0x3c611786df001a) (w 0x88402885e712b9 0x3c2090c06f002a 0x3c33d40f1908e 0x4b642b8009001a))) (q (q (w 0x5401f81d70546 0x6d6085890e8367 0x2220e3c5731049 0x2564044421d90ae) (w 0x8bc0d9803f043a 0x32044c0150072 0xe411781b312b2 0x320d9c089002a)) (q (w 0x8bc04481b310ae 0x221a044c0150072 0x142c2c186f911be 0x17a42f38afb108e) (w 0x1bc110803f00a2 0x3427184e50112 0x6ce01c8015045e 0x2740d982cd02d1))))) (q (q (q (q (w 0x3c204ec0150072 0xa2c090850b0ae2 0x6ce00a80390112 0xec10b81b502d5) (w 0xe401f81b3050e 0x5204ec09d002a 0xa0d9c0390432 0xba43d380038296)) (q (w 0x12140b3869904b2 0x237c140821b09a6 0x48437c85a30516 0x1442f385830156) (w 0x1bc01c80150442 0x454088810b0112 0x1460d9803f013a 0x15c433788470019))) (q (q (w 0xfc04e81110216 0x142c00a8039045e 0xa0a028c08900a2 0x213c34c406f8dee) (w 0x159c0288015007e 0xcc402740158072 0xfe04d80ba8073 0x163a027c1090505)) (q (w 0x3c0c6405187b6 0x22626f8009001a 0x3404dc00f030d 0x2ae28585c2813b) (w 0x55407180e700f1 0xfbc2cd412182ae 0x6ce1f78a6282af 0x152a10bc1ad04fd)))) (q (q (q (w 0x179c52a4219951e 0xc8c4f5421d8bd2 0x144212fc43d0886 0xca42eb4297805a) (w 0x14c42c842998656 0xaee1e78b288537 0x222139c24904e5 0x543ab42bf93aa)) (q (w 0x1084089887c8583 0x42c0888750858f 0x340078750859b 0xc3e3b080090ec2) (w 0x4e41e789d70579 0xc7e00a848d0912 0x3c00680090cfd 0x240c443219096))) (q (q (w 0x243cd4189801e 0xcae40d800f001a 0xcc640e81a10fb5 0xcee0cb856300fe) (w 0x54c07380e312ed 0x186c10a80830152 0xae432f866111e6 0x1612054c223002a)) (q (w 0x15841af855d06e2 0x177c2ea858482a7 0x205c24685e11216 0xcec05481390286) (w 0x1cf44e881790eb2 0x201440c87991036 0x54c15481bf0eee 0x159c3e181f10026))))))) (q (q (q (q (q (q (w 0x8dc2948561103e 0x15fa054c7f10656 0xc541b48427080e 0x150413b85950b22) (w 0x258427b84f30a8a 0x197445386e311ca 0x92426282b50cbe 0x2074267892f1046)) (q (w 0x6b40d887db04aa 0x207c00a8819032e 0x18020a9c0130fe2 0xcec0b5820d0272) (w 0x9401380150152 0x7c40a981e30082 0x207c2b387c30fe2 0x14a415482370ac2))) (q (q (w 0x1cf40b7832b0f36 0x78c02280410eb2 0x159c3e181f102a6 0xaa43bb87f10f36) (w 0x8dc2948561103e 0x2afc25c40258656 0x1efa013c08b067e 0x54e00080a9802a)) (q (w 0x260c094811508d9 0x164437f820c8363 0x13dc1c685448677 0x23cc45386e3042a) (w 0x6840f882b50cbe 0x19bc190832b098a 0x158c2b085650f66 0x1e5412480150ace)))) (q (q (q (w 0x22438b892f0dae 0x13ac007800d0012 0xa0453f435f8b72 0x3c004818706be) (w 0x16e4275800d0e2e 0x78c52c81bc830f 0x1c236804d021a 0xbac1e080a702f2)) (q (w 0x161415985670532 0x17742d785b50ac6 0x1c00585d10bae 0x8dc29489d10326) (w 0x2a7428f404d830e 0x1fc424b80268567 0x1ff43b987f50e72 0x57458740278052))) (q (q (w 0x110a03bc00500ee 0x1dc0c88113132a 0x1de0c985cd07fa 0xff40a68005161d) (w 0x23a44bc8b0886bf 0x6842778a0c86df 0x18e434482150726 0xb0c3eb436f86de)) (q (w 0x22c1b7438d802a 0xf761c687fb0e72 0xdbc04587050e95 0x92418f436f871a) (w 0x25841b787e510ba 0xf3c1ee82b90cba 0xaca18fc38d0912 0xe4c279849905e2))))) (q (q (q (q (w 0x187434688a70242 0x6842c787070e06 0x1d5c3eb84c50116 0x1fbc3b987fb0e72) (w 0x6040f888010fee 0x12241e78029063e 0x94009838d1442 0x12240a583cf0322)) (q (w 0x5640ad8a5906be 0xd8c1be80770272 0x7ec0a983c708da 0xe9414c8b010bae) (w 0x16d42b185850ace 0x17442d185df0bba 0x16e42bb81790aca 0x27440b68561037e))) (q (q (w 0x14a4345804d046e 0xbaa009c029030e 0x16d42c282990782 0x14a411b81930bba) (w 0x14a400985d1030e 0x27141384013830e 0xb6a012c1a113da 0x92026c0130552)) (q (w 0x9612482c3098a 0x1342b1866f0f2a 0x24190892f0ce2 0x2240068717001e) (w 0x138c2a6855914fe 0x4c15482a30516 0xda42038a9c809b 0x164418a81c90a3e)))) (q (q (q (w 0x13cc27b85450b2a 0x13140f88025041a 0x194437188a711e6 0x924138864d12f2) (w 0x352012c2c30342 0x1e5403bc0250ac2 0x199c337892f0dae 0x16e42bb818b0cda)) (q (w 0x2241518a7f0516 0x1b5a06ac0130552 0x1de12a892f00ee 0x29fc14585b90aee) (w 0x4c15480890546 0x135440588470ff2 0x4c15480d50012 0x211c03b879481ab))) (q (q (w 0x35400684d51016 0x29fc14585b90aee 0x4c15480890546 0x128c0ab885280ef) (w 0x158419085e3004a 0x29fc14585b90aee 0x135417380890546 0xba423688471016)) (q (w 0xaac17184e10b9e 0x1dc00784e50f2a 0x158c00982a9009a 0x4e00982a905b6) (w 0x1f9a012c08b1045 0x225a026c7d703e2 0x116451840778bde 0x35601487570bde)))))) (q (q (q (q (q (w 0x48633b81730021 0x56e0b981710e5d 0x10c20c3c5ef1139 0x3400841fb802a) (w 0x3c004866e8567 0x1b5a16dc847001a 0x27c4310431f801e 0x1fc41d6802686bf)) (q (w 0x9e3b9873902e6 0x21b21b7c3ef1605 0x293a192c325065a 0x13ec06c818b06ae) (w 0x1cb40d9886d0b3e 0xc941758521083a 0x122c517836f13ca 0x54391418b87de))) (q (q (w 0xf1e123827686fb 0x2b7a062c015018a 0xa446143dd8a46 0x109e1ed8b0a883b) (w 0x10c627284e10b9d 0xe44179833f10b1 0x68442c44678726 0x84c46687e7090b)) (q (w 0x152c2b6845c89ab 0x13ee00a87f088bb 0x1aea156c2ad08f9 0xa444945118c2a) (w 0x14862d1889a8a27 0x17fa292c45514a5 0x13ca297c293051e 0x13ca298c50b0342)))) (q (q (q (w 0x25c0b345378da2 0x15561b688ba8aa7 0xbf22acc6e30a81 0xf8a17ec5fd0cfa) (w 0x2414310455d8d26 0x17161c384f08afb 0x17362d0873307f1 0x288a2eac0151125)) (q (w 0x101c2d645e5892e 0x182e01487248c03 0x1882308c0150a25 0x544e146158052) (w 0x190e014837c8c4b 0x28c232bc24906f9 0x8bc3cf4667802a 0x19f60bc8adc8cdb))) (q (q (w 0x20b440a83ab1119 0x159c41885710ae6 0x5c441a82950052 0x1f743cf867d0eb6) (w 0x225a342c7790cda 0x9da35fc015092e 0x15c4079882d034a 0x189409f813b0bfa)) (q (w 0x246433a88330492 0x111422b84530936 0x227444b88e911ca 0x20a440387250e4e) (w 0x1cfc1db80150f3a 0xaa40b6817b0eb6 0x1e7c3bc89d10cfa 0xa400988310be2))))) (q (q (q (q (w 0x1fcc342866d0fba 0x176629685d88cdb 0x13cc27b83150a3d 0x91c062837c8a3f) (w 0x31600a86210caa 0xa4e149819904e1 0x7bc0cf81991411 0x115425b468583ce)) (q (w 0x540f8864a8d8b 0x1b4604082128c97 0x67236bc015135d 0x91c50485fd0c92) (w 0x13cc26183cc833b 0x6842d785d10a12 0x543ee872713ce 0x1b7e2b088308c93))) (q (q (w 0x18062c886010b29 0x17fc311870f098e 0x13341e646ed8bf2 0x88c04a81608ddf) (w 0x201c0768017033a 0x20409c879d1052 0x19f43cf401780ae 0x9d414a875b012b)) (q (w 0x85411080170de7 0x68400a82b9041a 0x1b7e28586de802f 0x13ca27ac01f09ea) (w 0x14bc36484c90dbe 0x79c0ce84f504ea 0x201c417801703de 0x68400a879d1052)))) (q (q (q (w 0x20409c8662802f 0x85411086f3033b 0x540f882b9041a 0xa3c27a89768a5f) (w 0x9c413b81ef03ce 0x20a440382b50526 0x9c60d080150f3a 0x20bc1388249002d)) (q (w 0x190432a89e70a5e 0x188439380c511d2 0x5e00a81a10e4a 0x14bc062c569105d) (w 0x195439288e90c82 0x5c41680150c42 0x88404a42718bde 0xa540ce875b0426))) (q (q (w 0x15444f6409584ee 0x1b1c2b181951062 0x1de409f85fb1412 0x20b43ce8829100e) (w 0xae441782470b0e 0x20a440386850ad2 0x67c41680150f3a 0x192c06241958332)) (q (w 0x20b41388195018b 0x1c9438f88e9002e 0x7ea0cac5ef002a 0x25600a8249012a) (w 0x63c26385a70b21 0x4ec3bc41998d8e 0x2540cf81990bf6 0xad414981ef03ce)))))))) (q (q (q (q (q (w 0x20cc12486250c96 0x25e43208655032a 0x5c392862111d2 0x543ce8829100e) (w 0x19b43e287dd0fe6 0x5e41a85ef0052 0x25632482a90f3d 0xcd41aa86331029)) (q (w 0x8642f0848c832b 0x20bc0f28a17032a 0xad413b8139033a 0x20cc12486250c96) (w 0x1a3c4748655012a 0x68446187250c42 0x20c42f887dd002a 0x148c15f40958026))) (q (q (w 0x6662d7879f032b 0x24ba0cec5af073a 0x254416819d0332 0x1fcc33687c50052) (w 0x9240624199802e 0x25441681991066 0x1f1401487dd0fe6 0x4c41885f10cda)) (q (w 0x1a9c22d4017802e 0xf041e140958c3e 0x6660f882b4818b 0xae415a80c904a1) (w 0x13142ca40c9802a 0x1a2c196801c833b 0x65c142401d9232 0x9c6565855684a3)))) (q (q (q (w 0xa1628588b50b05 0x58409c89fb0579 0x23341068081032e 0x190430481f1002a) (w 0xa3e0d5811682c3 0xa4e00b829f0f3d 0xa4c16782350f3d 0xafe1d688b88527)) (q (w 0x266a1cec2ed0745 0x14b42eb43c185e6 0xea452043c385d6 0x1d22177c2ef0892) (w 0x116e495873d0756 0x11b2263c3ad102d 0x174c2e88417065a 0x626006818889eb))) (q (q (w 0x214a297c1a1120d 0xbcc454463392a6 0x214c18f46498342 0x19b622d889c863f) (w 0xd2e1d5834b0795 0x1a9e24d84990ce9 0x1b1e0d088e30b25 0x109e3128963084d)) (q (w 0x1b7e40b81430eed 0x207a379c1af022d 0x170237cc8210ac2 0x11f22e0c4dd09b2) (w 0x1c9444b86ab06ca 0x3c15946ff892a 0x75408b42b38012 0x1c3e4c688648e0b))))) (q (q (q (q (w 0x85238cc0050615 0x129c42f463d8c7a 0x1b161d486c48e47 0x13da314c1a10c51) (w 0x3c33b472985e6 0x2272396c00d0012 0x19ca39ac4490752 0x1d6e0068009001e)) (q (w 0x5160a281470bf5 0xf0a2fdc3a71485 0x244414e43c392aa 0x1d861e9866a853b) (w 0xae22cbc5970ba1 0xc8439681f10286 0x6840e6476f8f2a 0x1e7611a87948f17))) (q (q (w 0x21843d3c01310c9 0x1ece22588988f57 0x1ef63fd84a70e71 0x1fec3ff80ab1005) (w 0x1f0e28586288157 0x1f1614585a30f65 0x21823e3c7170b99 0xa1a3e4c7ff03e2)) (q (w 0x13a3e5c1cf0206 0x4da099c1090266 0x7c4370413782fa 0x1f3650987fe8dc3) (w 0x1f3e41082270e79 0x27b21c6c38d02a5 0x1f763c087d1898a 0x1f1a403c129050d)))) (q (q (q (w 0x1e8a3e3c00f0112 0x1e8e007800d0012 0x6bc291868b022d 0x1d6e427875a9017) (w 0x2092422c2f310b5 0x227242bc75908b2 0x20e43d148778756 0x21f622c88028f47)) (q (w 0xeb43a684590e5d 0x221e25d84bd10ae 0x223e00680090021 0x1cc2159c7430565) (w 0x56e0ad874f02ea 0x1d0e18781710e59 0x1d6a43ec87d0ead 0xeac441489b8472))) (q (w 0x229625d84bd10ae 0x1d8a455c29f11c1 0x22c3a048b3889a 0x89c10948b9902e) (w 0x22ee41f87411172 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,73753441132043380257415307),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(9,2040049),(10,516155),(11,14362787926),(14,9187573055373639614641),(17,130868802688602808906743815),(18,8929151935873978343439),(19,70730204155692638066393135),(20,95),(27,8966144560947828834443),(28,1049431082355728518),(29,828762948495360138),(30,16617053857904990317674203731435069449),(31,62871780364736984255660168),(33,1058466873409224843),(35,827009236169686802115452338255),(36,954875282531164297),(38,1053942371987087403),(39,968375087236792473),(40,13651113095330339184727),(42,1089972277175787689),(44,12618090910408166268950),(52,13691871373),(54,11476926603),(55,968374537145204799),(59,4464535454785588412448),(60,16616688715103144019930474951534026758),(61,85837127803393394184757267),(63,101167352037514),(66,73148498417721919891898535),(68,1859752),(74,2434136767347830231678982132613144),(77,1026913085225517190),(78,125355601223814),(84,11677458478),(85,931005871798895127404382470200),(88,9150675058121249792105),(89,9150639029324163661929),(90,594276507640440773854423621782),(98,1085492868750647441),(100,6368958896100904042723409526079528),(103,130869245464505973024653331),(104,65289816507436877841957017),(106,5608355184544311623712),(116,36574175471425633116168209),(120,126455716896870),(122,18582342366498421890572724843370519975576434993427417890308121),(139,133053256491174),(140,1035947225669755014),(144,657604719695413281),(147,1121521666105204940),(150,16644374648),(153,65289927314005958895804552),(154,1121514518809747640),(155,132503500431505),(162,122407096840672632358789126),(169,11677712430),(171,1099011914909573335),(173,10201727009),(176,1072111388281020389706378379311),(177,8523422704279586791623),(195,4464535452586565156896),(196,15302221992),(197,8966167083895043580058),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(202,1121530463137849513),(204,11585037197538547351599),(206,13651108587333000773682),(211,316947410032075056978011095069),(212,10847144912192706764806),(216,40213812364032602537354169977702334598),(217,1094495120471548039),(218,101167351947411),(220,1035923583082487942),(221,55919534564749182701256838),(222,1035927981531652230),(225,100616052621459),(226,6937420966373282454330931436748870),(227,136351186878542),(230,13208386729564038815782),(232,833262149740863630),(239,128104917180576),(244,2170465435547780508135207559380998),(249,1693419988129865753),(251,500915750973232424705161973518060919259202),(252,11678343306),(253,11437499272096421175334),(254,15704875146),(255,977398781045178520),(258,100948516031621766676881415),(259,15790899342246431506444),(261,13651113095330943262770),(267,6789226075724801294471),(268,1090000867967975594),(270,12987052814028199165977),(287,14161461427),(295,1053963822531436699),(296,828762948696719399),(298,12215279762),(299,16241836211),(300,16241811602),(301,119856834920583),(303,8412710711340798935190),(309,12322848430735546228806),(312,277331515718200797126260490274),(313,93695994050526330485137430),(317,981863889845329936),(322,316949224232528776009104212016),(327,1089972277175771305),(329,117658482778198),(331,101167351849095),(332,136903225057464),(333,111834825837838182355058738),(334,297135834677144667480610062360),(342,232760536037143350028437635098),(344,819743650451431478),(345,11275468816),(349,120406858768467),(351,124524082210176423426261009),(352,10201063448),(354,1751934893556154414),(355,968357492902936600),(358,824242304827080728),(365,15436415078),(366,14794739153262386675778),(375,4722758339472834953238),(381,12027664488512367419398),(382,2069018727022511956627962493747206),(385,819751349247926335),(391,11275534360),(397,101167352037427),(399,16241721458),(400,15704850538),(402,1094502817254269129),(405,13825802318),(407,136903694491765),(408,8486430115490425069607),(411,2028466291749516073564784185065478),(413,2353044269853599608671035514503206),(414,1094493471136735379),(419,12175256455500821782538),(420,262473514573395310948597170186),(421,38689795660253736032665632),(423,120410684416142),(431,38689094494803559316799526),(439,8966144560948835467414),(442,986403781007851663),(446,576512433309761562),(447,130306826453197),(454,100067235840063),(455,69521204589668203077222534),(462,936862535503691847),(476,1094493471136465043),(478,9150625511384765014215),(480,108202661326189092844003375),(481,616566683599825468032627966121),(483,93694038682141518159069203),(484,131955422773392),(485,1585329197416046624),(486,136905506963638),(488,511805949951477851509452113648690531991618),(494,136904701575337),(497,916177787583101432530488442964),(498,282280555275775397087943393298),(499,132500815487022),(512,133605831139541),(519,127243722573444371188432916),(525,828755250907390087),(526,28723642430),(527,14832328853),(529,34156139324219942154534929),(531,35063091929836598069747738),(536,16711983320),(543,972895731106103367),(557,131955220938833),(558,1062978719843958939),(563,6774904233074746505169469876854798),(564,13208765036330985783399),(565,38690090808160015501213752),(567,136354006220952),(568,101167351988371),(573,118211594018951),(577,133055739748507),(578,8634112112688173015079),(590,247616118703174372530829410332),(595,12322888959833657434129),(600,316946806048807617726653923345),(602,316947410474810426097557692478),(608,8486470663288824971407),(611,981897974504890385),(612,194621209395299),(613,1089998668676251814),(615,15705358563),(616,16242229475),(617,1859759),(618,6125867125761139547940346212507662),(629,15369437304),(634,9187577548526832779416),(637,13825065023),(642,12215189567),(648,2892057),(649,27717009470),(650,113259362000924),(653,12766097243746845032539),(654,13282196222757367775272),(655,891425031574052344718489354278),(656,133605830336563),(658,106390195037557474279890976),(659,136901010129049),(663,316943783365179566349508534286),(664,108203325476538538166509615),(665,74962293209714411527602344),(667,38689463614360109174997030),(676,8670992152169989972178),(681,96218006110353),(682,269902968788200383292715319340),(683,1639371844329504812),(684,1914089222441812010),(686,963229180482502800010052812884),(687,131957302051020),(702,4722789855323438268442),(703,247614002861602096447494873094),(713,100949106390486919353589774),(715,9187573050975391776947),(716,255042247670913658701652164630),(725,1675403390463148084),(726,1675405039931916340),(729,316941063208429071974319644701),(731,1117025764334338260),(734,124525262923408076350095440),(736,1693423836756484184),(738,108202698242201285848326219),(742,8966135553199758000274),(746,227057741840443),(748,9187577545777181294761),(749,125359158403281),(754,12765570287405265018909),(757,233105055793214),(761,14351864145614343323654),(762,111225898279992691517685777),(763,14499438098204019736582),(764,14315123789751604543522),(765,16617195862012035748447702737404116998),(766,15089733908562725388294),(767,15089887040847405711394),(768,112443752355270242096021554),(769,4169450606598625550368),(770,75264635363109006095352008),(771,12323339334091656585295),(772,3547451),(773,27918336062),(774,14499591230488700059682),(775,3514641),(776,27717009467),(777,14647165183078376472610),(778,28992077886),(779,3514649),(780,3547417),(781,3514653),(782,3547421),(783,14499591248083033849922),(784,237503102304318),(785,3187043),(786,1414193508872806426),(787,990912328437547147),(788,108202698242195238399959087),(790,6288084295701141292350960977764402),(792,3350823),(793,15369650290),(794,14647165200672710262850),(795,1657386792527921231),(798,38689094494803009225408526),(800,3547439),(801,70372704010266),(803,118209782169742),(804,21269980674613375623865864887892107311),(805,4722848419710780194863),(807,1121515066820534441),(810,3547447),(811,4722884448507799199770),(812,3383611),(813,118209245298823),(817,10335928343),(818,1040450275608019079),(819,4722789871818058981408),(820,14942313105852063088706),(821,2028448957264014187361744988487686),(822,594273483849931491017683877920),(823,1035908187906162790),(824,1089951383434608754),(825,1080944184179867760),(826,15052993570294320398402),(827,80273610948636),(829,1116972981198831736),(830,11812544665),(831,1053922586415644778),(832,3187019),(833,10738679823),(834,2028404386284037923464322595741730),(835,269902968788159846498022473777),(837,136905507012792),(838,3481935),(839,3514703),(841,3187027),(843,1630361895557636173),(844,125356607938735),(845,9187577558973266985127),(847,3449175),(849,3514711),(851,15052993575241854238749),(852,3383643),(853,3416411),(854,963883580156223566),(855,3514715),(857,6775141880085588885621298107613254),(858,9187573053174482428104),(859,4169378540207890579470),(863,38689094625425541501812765),(864,100949254004974105169363023),(866,106390195037557475152355401),(867,17115717207659283387569644421469560846),(869,27506014208585616442236954),(870,2941243),(871,2941263),(872,11142477469355365228582),(873,73148498413213370851410063),(875,2176968032516785356826),(877,13318846477486608433158),(878,3383659),(879,981897973699403803),(880,32341053336696339367772174),(881,3481963),(882,1026919133210861714),(885,1540278906819895321),(886,503637843795665278203456558679590902759458),(887,1121529913650503862),(889,1089998115766198441),(890,3481969),(891,14429921343),(892,113257214722126),(894,3383667),(895,38689094625423892435697690),(896,968374534997622918),(898,1089999215277826217),(903,1117021362126258219),(904,96218006077575),(906,113810192154769),(907,15302287528),(908,1035941177416278155),(909,2454431560583041301546289728946210),(910,96218006102151),(911,3416427),(912,508957341333971006),(913,827018908129492884337182760977),(914,228707009282110),(915,230906032537662),(916,13208332681419566997542),(917,1117025764334338265),(918,15302197276),(921,133605831123122),(922,38689094607410594176286752),(929,125355601100833),(936,684627416971264024),(941,16107503728),(944,156546505898354161178027518096747805097990),(950,190773858123838),(951,94909310942887966409211951),(965,108203104088588605979025455),(966,38689094629935189986885658),(968,69518621698681120282239015),(970,1376314),(971,119861331779735),(973,927821796849270862),(974,11879456826),(975,14362673238),(977,14631108698),(978,1058466323519676623),(979,132506855604330),(981,128650914431082),(983,8929215044004330766538),(985,38690090862203210962550840),(987,134156726722611),(989,133597307232307),(990,100953792088661622880944175),(993,886401642303803698614343491631),(994,74053532323230588550701118),(995,1094500068408082600),(996,1080992560945946667),(997,828762948629766297),(998,1080943079298834479),(999,8855364976073895190575),(1000,109412029912708484048576559),(1006,896338105920480744745296322588),(1027,8006715690937836904601),(1029,1121523313157791913),(1045,119858981978175),(1058,8855473044873370263623),(1067,1117005967486820430),(1078,1094495120471548102),(1079,1639370194860736556),(1080,1504246261309063238),(1081,1504264403250921542),(1082,196819561537603),(1083,38689795615215540735819808),(1084,9187577556774378307793),(1085,3383655),(1086,136349643120698),(1087,2941231),(1088,1117019161626460249),(1089,1117024659184681049),(1090,3449209),(1091,7140022261010161706786314013868064),(1092,1026940026482163865),(1093,36574286156393677350109216),(1094,299615645461918801333137440793),(1095,1026913083816280080),(1096,13872496542763753201752),(1097,227057741840446),(1098,120407261913235),(1099,4722789871817522135072),(1100,38690090862203211029659704),(1101,97318054535280),(1102,4722789869618498879520),(1103,11677458487),(1104,133603012305043),(1105,1080990364070625361),(1106,7140022271288023457899419649409056),(1107,3481959),(1108,316947410622438425180156444710),(1109,132503433453728),(1110,36574286196931022201487422),(1111,113810192122001),(1112,1094495670428688586),(1113,1035911484024758359),(1114,202868486029374),(1115,1026937277300465809),(1116,8043708236831480209423),(1117,6125881977415719326687508350492710),(1118,91277699689437103546294314),(1119,3023151),(1120,131956025983069),(1121,235304079048766),(1122,38689094494807957900247062),(1123,12987016786332369494033),(1124,12416393279),(1125,8855198355534348337206),(1126,91277847263391892245962766),(1127,1040450275608158358),(1128,1121523864993988761),(1129,136905506832562),(1130,118208238657678),(1131,720660613042978870),(1133,10334953487),(1134,100949253964441708053258310),(1135,3514721),(1138,3449143),(1139,2892123),(1140,3416379),(1141,80273610948666),(1143,120410416455834),(1145,3481903),(1146,101717107916846),(1148,10268844167),(1149,995415378779332754),(1150,100616455323795),(1151,1876188),(1152,3383639),(1153,819735405792378934),(1156,100615582810248),(1157,125359158419656),(1158,1117010367546597430),(1161,14315123807345938333762),(1162,96218006110347),(1163,9187573055373639614631),(1164,136905506881720),(1165,13355924648406880313355),(1166,16309330098),(1167,29922832695026112912244742),(1170,824241204979908742),(1171,96217603424395),(1172,113811198787734),(1174,2176963526167573512214),(1175,136905506963634),(1176,120410952958099),(1178,3383631),(1179,2892111),(1180,75264635363083714307678358),(1181,136905507012824),(1182,136351656714294),(1183,120407261823115),(1184,8154433759264942268552),(1185,12322934004626561294410),(1186,990912328639307915),(1187,8486484121853924925523),(1189,13208413754460270542886),(1190,10201022497),(1191,134156727500975),(1192,136354877939814),(1193,16309330130),(1194,1121528264047395029),(1195,16644964481),(1196,16711983288),(1199,120406858686539),(1200,3449203),(1202,1418697662014439474),(1203,8634062630277010899082),(1204,136349643120668),(1205,8486484158686758821927),(1206,1117012564556595289),(1207,2454451367623817491130021256298518),(1208,9187568539678377894089),(1210,3122240455364105195389349438561857214248787978),(1212,3416435),(1213,91277847263391892178780174),(1214,8633909488645743837326),(1215,1044952773643403353),(1216,6241869882),(1217,73148498413213370851410054),(1218,34758904975928346160709654),(1221,8929260058007687200935),(1223,73450730012249808406995078),(1225,136904499994759),(1227,36574175471425633317494801),(1229,13208332681418425950255),(1230,113810192121991),(1231,9150675061427435962580),(1232,62266284428242797739458694),(1233,8966086009751606542474),(1234,13577380161131920089105),(1237,1666466560019808306),(1238,1974499),(1240,121510666272969),(1241,1026941125658230984),(1242,1053962723153674387),(1243,8486321992267675230262),(1244,916185044975410292786373419106),(1245,2089335797133173826439968242941962),(1247,6493974569610265051272),(1248,6493974569609996599431),(1251,55617118610871343442477204),(1254,806232304565436550),(1255,1914091969341636678),(1256,136901010202784),(1257,1896078671618916402),(1260,104576031423286146071388186),(1261,3813582614325309221811945441273082303073534018),(1262,113809252540462),(1263,4908912642396202648349303235002568),(1264,1117025764669882573),(1265,101167351906355),(1266,1094495120404332698),(1267,3449191),(1270,13355929156955920621615),(1273,134704738697353),(1274,968389382498336903),(1275,136901480038566),(1276,1080977172481056822),(1278,1116976276444995642),(1279,136903694680169),(1280,100067437584438),(1281,4219236424356049666835867795292294),(1282,7674746338161263214731),(1283,133056410607751),(1284,16616688732438838669006218255830958086),(1285,136905573728361),(1288,990912329109119178),(1290,7261830578286269596016752739024902),(1292,136904768684215),(1293,828762946549137542),(1294,12987016786332369551377),(1295,113810192121995),(1297,104575551798932480008347677),(1298,1094495120471548054),(1299,129207314784410),(1300,8929215044004330725581),(1302,136905573990569),(1303,120410617782426),(1304,4722789871818059005984),(1305,1040450275608510671),(1306,38689574245281106435366974),(1307,2028466290842674116885172300431366),(1308,8634067138824709456076),(1309,1116992773280178230),(1310,100949106390483070995275783),(1311,62871485144761566481203340),(1313,2028466291749516060052333485178886),(1314,100065222246433),(1315,1040449725517127830),(1316,1089972277175607446),(1317,84122707042446),(1318,38688873214956512337248288),(1319,8597218685024632193230),(1320,1040449725315375251),(1323,101166412464273),(1325,10335993889),(1326,38689094494809606832078874),(1327,12416393270),(1328,136905507045596),(1329,118761685926023),(1330,13208413754460270772294),(1331,62871669684264295661158538),(1332,1089971726278901906),(1333,10737885233),(1334,15975159621249294188566),(1335,8486475169637500305608),(1336,8486470663288825380953),(1337,1670892643272114214),(1338,8486331036855090659496),(1339,70730278001249820706291850),(1341,100617126486176),(1342,100617260703910),(1343,12215189558),(1345,972895727415115923),(1346,136905506963666),(1347,100617059377312),(1348,10738647179),(1349,106390195001528678133465167),(1350,16242073779),(1352,136905573990583),(1353,112443752355270242096283730),(1356,8929215044004330766411),(1357,1666466560019808338),(1359,87970997739655),(1360,133605831155925),(1361,127008090284167),(1362,118761685827719),(1363,8855265913380808163472),(1365,1099010266179010764),(1366,129204830994486),(1367,118761685434451),(1368,1035943925054292115),(1369,100059182276633),(1371,120960977551507),(1373,3724368744495445259213762556098501381221564482),(1374,113652604392412726822567977),(1378,6775131975356348764950071230414920),(1380,104579868404601372392775759),(1382,67963555842068352477073370509482319890),(1383,120407731691654),(1384,38689906390261073732845630),(1385,1117025764334338259),(1386,9187573048775831920855),(1387,1121523865061089449),(1388,118761685926041),(1389,118761685459027),(1390,96768365953177),(1391,136904768684201),(1392,11342651537),(1394,133605830836307),(1395,8929206035155875692742),(1396,118761684885575),(1397,12349472913),(1398,819733754846781494),(1400,6125881966531734112003490744246286),(1401,118761685459015),(1402,100067437830207),(1403,136353804386393),(1404,1026941125658214554),(1407,15975159617400802197518),(1410,98416425255046),(1411,1094498968359321746),(1414,1053925882802675799),(1415,8486470663288824971398),(1416,981902926401323098),(1417,1094498968963571890),(1418,8966135553749580955794),(1419,1089954680358510679),(1420,118208238567559),(1421,968389382498336911),(1422,1878064824006098994),(1426,1094503367748239538),(1429,284753715345052500817749450778),(1430,127005807263790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253970 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23663ac81710eed 0x23863b381710f09 0x1d0c18781710efd 0x1d3439188348e87) (w 0x238e27587168e47 0x23b60448717125d 0x2464550852d08d9 0x22455048f18d16)) (q (w 0x1a2c48c832d08da 0x221420683d091ef 0x142c45683b306d6 0x10360c38a310e4e) (w 0xa1c2218035161d 0x27dc28185a0920b 0x165e27c85968a07 0x13f650c84fd10d9))) (q (q (w 0x172413e84350a0d 0x140c2cb815709fa 0xb9423944fd87de 0x208c1d6874a8a07) (w 0x29a40db89248a0f 0x29a401a89828b2f 0x10f422085c99562 0xc142204907888a)) (q (w 0x34004809a921f 0x166c27e87968137 0x13fc27c88f7050e 0x16bc34589190a46) (w 0x1404200847289fb 0x13fe21e84430646 0x16bc48c87970b35 0x110c19184729223)))) (q (q (q (w 0x21dc3ad4921887a 0x75404249238656 0x1fd2042ca19022e 0x1c142c2492b9302) (w 0x89c45a85f48e0b 0x24ce28589a4916b 0xa1c1f581d30265 0x45a099c109087a)) (q (w 0x1d1a0e9ca751316 0x149a4a4c7390c96 0x246400e8917100e 0x148c47648078542) (w 0x201e150868b100e 0x26e24adc2270961 0x5f452b495d898a 0x1cb63bf872c82fb))) (q (q (w 0x20c24b1c3571435 0x1e124b9c767089a 0x20ba4bbc731076e 0x1ef43f84987961a) (w 0x11343f947bd8fe6 0x11343bc49898eae 0x1b40fc498b8e9e 0x2636047893e80db)) (q (w 0x1fe50d81b700fd 0x23620dbc111153d 0x28c44c8c8e10e42 0x52c4a9836e932b) (w 0x1524550499987de 0x15261f781b31242 0x1e143c4888d0f01 0x294449249a58e9e))))) (q (q (q (q (w 0x23f24d3c06b014e 0x70a47ec0070372 0x5423549a98292 0x1b4c0b449af8a16) (w 0x20924dec11511fa 0x1d2a4e1c74d0116 0x27c0b54025804a 0x93e1b9824e938b)) (q (w 0x1ba01cc1e10071 0x414163406f822a 0xb1e08182cc83c3 0x226a0c5c4e10315) (w 0x5415b42cd846a 0xae600a82b8856f 0xad215ec0150579 0x5416242b5802a))) (q (q (w 0xdce00a88cc858b 0x2372270c4af0b25 0x12942f24593895a 0x14962548524894b) (w 0x24ca2f2c5ef0d89 0x5415646c58bda 0x155626d8554855b 0x14ba342c1830d09)) (q (w 0xa94405452f8586 0x9c626d8270854b 0x1352405c01514b9 0x17c425844d5802a) (w 0x119e25584668963 0x15f20c1c1831411 0x12bc32444ab802a 0xf462e083d0895f)))) (q (q (q (w 0x235207ac01501e9 0x17a41c6457d82f2 0x9ce00a8272871b 0x1792292c5ef0a49) (w 0x12b44ec44a98952 0x66600a8198895b 0x12ba1a5c5f10695 0x156c22e44af8586)) (q (w 0x179616186c688bb 0xe422f4c7231049 0xb9453b4649875a 0x1b1e4b383fb0826) (w 0x23c16381710ced 0x6dc0b381650386 0xb1e006807e8387 0x1c8e3a084970e61))) (q (q (w 0x23044bb83b704f5 0x1e5213dca31113a 0x1e7c18f872d034e 0x1f743c141a78f46) (w 0x1f4441e47dd8f0e 0x1f7424b883b1082 0x1ffc21187388fbb 0x12c628584b08847)) (q (w 0x1fec4018739044e 0x54379889b8ffe 0x1ce2466c27b034e 0x1ffc3fd88030d8a) (w 0x28c435e80150dea 0x157c56948dd8976 0x5444e845b11de 0x2374248848b1136)))))) (q (q (q (q (q (w 0x25de00a87949267 0x15bc37989239246 0x3d2499c8cd1266 0x1ae448086a90dfa) (w 0x1d5c3fa892b043a 0x1fec40087931006 0x543fe87f30fde 0x15343ee40f595ee)) (q (w 0x24ac38f83a50e0a 0x3d45188725113a 0x3d62b18af704ca 0x87649a85650f79) (w 0x12fc1d685650fe1 0x158c39c821d0d72 0x20bc4ae882c843b 0x6b44c180ed0856))) (q (q (w 0x159408b8ab10a0e 0x1c7c24583cf0ac6 0x2274248869f12c2 0x5451887270e4a) (w 0xb2c10480f5043a 0x5ec0bc8af71266 0x1314337421d82da 0x26e4007800d0012)) (q (w 0x12444b0871f11fe 0x158c51887270e4a 0x1e5418f8321002a 0x5b4499821d034e) (w 0x8760bc8af702f6 0x124424683550cd9 0x226c00a827b0cce 0x872333c5610ad2)))) (q (q (q (w 0x5ec0b686670592 0x64210ec17915ee 0x52c0a48259042e 0x29a2382c8cd042f) (w 0x281c3fa81b5159e 0x20043b9889b1656 0x6d609c80150fe6 0x116c12c856f14e9)) (q (w 0x6d413d889d0292 0x5ec0b682090e0a 0x8740ac817915ee 0x1f762b58922836b) (w 0x3d20dac2c90369 0x5e40b68237042e 0x6d42b0821d02b2 0x2bdc0b681a681eb))) (q (q (w 0x2210bc0f502f2 0x28c40dc849111fe 0x1e5412c801504fe 0x1fc449a82be8373) (w 0x158c0dc42bf8f7a 0x2bdc0b682170292 0x82410e815902f2 0x3d616480f5036a)) (q (w 0xb3c4668235034d 0x34c0a641a781ea 0x5940b4813100d6 0x69c2228af70206) (w 0x4440c841a781ea 0x24cc0a581490e0a 0x69c07a82cf046a 0x59c09c84aa834f))))) (q (q (q (q (w 0x1e54190809903e2 0x8240d38aa71246 0x40c05a41a781ea 0x2d6167844515ee) (w 0x59413f80d304b1 0x7640ad89090206 0x6d61678235039e 0x40c00a81610c41)) (q (w 0x6d43a187950642 0xb3c11080b5034e 0x420b0c20901ea 0x3c0068009076e) (w 0x12440d3c8ff0eb6 0x6e64bb8a31113a 0x27b409c858b0579 0x15e40b386090e3e))) (q (q (w 0x2643108725113a 0x543d9846b03e2 0x4b418f83211246 0x6e4149875b0f2a) (w 0xa7c150874315ee 0x58607a81610516 0xb3c0b080550fb9 0x15607a8209016a)) (q (w 0x20411e82510425 0x18840b4837d0c82 0x70c00a81030272 0x6d455387950e86) (w 0x824167822100aa 0x1d0c3ee405581ea 0x15414f82a115ee 0x1a0c1b9405582c2)))) (q (q (q (w 0x188425586410272 0x1e54190801503e2 0x40e1678221046e 0x242a687d10cdd) (w 0x23fc2f1800f001a 0x168c38f84910ac6 0x543d987251462 0x4b43cf831f0642)) (q (w 0x2bdc14f828b0f2a 0x1542b081030542 0xa7c150874301ea 0x3d402a85610206) (w 0x1fd40ac89b880ab 0x163c11e83db0506 0x1ae436e86fd0b22 0x1ce43fd8a1d098a))) (q (q (w 0x1ff43f987ff1002 0x122c558896281eb 0x5413d8acf091a 0x11142ef857501ea) (w 0x1a6c04281ad0b46 0x5ec15186f3022e 0x3c16340f58026 0x22742b7845a82c3)) (q (w 0x6e60b081d2836b 0x15407a82a312b2 0x17543de40f58412 0x111425f86b9126a) (w 0x15a42b5808508b6 0xa8c104817b01ea 0x6e2042c0550026 0x25641678117039e))))))) (q (q (q (q (q (q (w 0x5b404240f58546 0x156104805501ea 0x192c4a48a1d10c1 0x4444b1848c810b) (w 0x8f414185cd02b2 0x237435c8491010a 0x15d426788a11126 0x2bdc44d80150412)) (q (w 0x1540b6817b02f2 0x22c4af839081eb 0x1ce401387f10856 0x24d444e80150fe6) (w 0x44625f86b91202 0x1ce43f8808b0c91 0x3b40ac81108373 0x6bc2b7828708b6))) (q (q (w 0x2bdc0bd816d01ea 0xbb4199411182f2 0xdc28483930096 0x256c04580050296) (w 0x1ffc01387f100fe 0xf2445087f90e72 0x116c25f86b9126a 0xde00a889c800b)) (q (w 0x3d42b7845b000a 0x1540bd816d0222 0x160bc8af708de 0x1ce43ff82270845) (w 0x1616480048097 0x276a03fc2bf0e71 0x1d1439e873505e6 0x22741b5873f0e76)))) (q (q (q (w 0x3d646186a31462 0x1614088c5dd0b39 0xb2c37c864b047a 0x20141e885090aee) (w 0x170407a83ad076a 0x1a3c24b84990bd2 0xe941b585150e26 0x227444988c31462)) (q (w 0x1fc00a816d0b0e 0x5b42b18565135a 0x5e457b805502f6 0x116c01b4005800a) (w 0x15ac2b080379136 0x5b457b80050ad2 0x133a002c17902f6 0x23c453080f58a8e))) (q (q (w 0x13f42d788f709ea 0x1540bc80050546 0x73c18d8084800b 0x1ae40d3829f059e) (w 0x237444e88930922 0x69e002889b002a 0x3941ea85a9081d 0x187c2fb860d0d4e)) (q (w 0x6a431586310ee6 0x14ec0458343041e 0x145c28c854f0aa2 0x6e4102895b044e) (w 0x1ff43ff804b0fe2 0x1e4c3fb87391006 0x1aec00a87f30fde 0x1ae449a86c30c82))))) (q (q (q (q (w 0x116c44e845b097e 0x9940d384e70ade 0x2bdc15080b48097 0x39611a8a7a816b) (w 0x1a8c11e8ae50855 0x7c400a88c31016 0x3b409c87950642 0x15d404c816902ce)) (q (w 0x69e1498209099e 0x6a639c81730ee5 0xb3c55387cb02b5 0x6e4150815a8373) (w 0x1405a804b0373 0xeb4447404b8412 0x124447e832b11fe 0x40c44e8a31053e))) (q (q (w 0x15942b1807f002a 0xa840ad8209000a 0x1e7c09681030896 0x12e002804b1156) (w 0x1c5c0b087c50b39 0xcac390849111fe 0x2243ad81a70ade 0x4b42258795002a)) (q (w 0x14843d9407f8526 0x1fc081828b056a 0x5431081f10c12 0x1e54044812d0642) (w 0x154025829301ca 0x6e401b404b800a 0x158405a85690ad6 0xde10480050096)))) (q (q (q (w 0x142c47f800d0cdd 0x224c39085bd0922 0x23f419580150756 0x394096875b0f2a) (w 0x158405a8037036e 0x82402585690ad6 0x13f400e4037800a 0x4c4ac82cf100e)) (q (w 0x15400280370546 0xb244f18084800b 0x226c00a88930d72 0x140bd811502da) (w 0x38452389a0806f 0x12e12c800b01ba 0x281c025806f0369 0x5ec0b68115006e))) (q (q (w 0x229202ac209000a 0x25b424b84a511ce 0x12c467828880df 0x110421e85c9140e) (w 0x5ec08a8055088a 0x1dba025c209000a 0x233c45d847305c6 0x15bc1438197035e)) (q (w 0xb2427f83eb07de 0x5436186410c12 0xfbc22d8027097e 0x45401b84ff0ade) (w 0x12c0bc817b02da 0x1db42524037800a 0x541e783ef12da 0x11144b4887d087a)))))) (q (q (q (q (q (w 0x1408a804b006e 0xa7c524403782f2 0x15ac0b689230cce 0x1401b811502f6) (w 0x45401b8569120e 0x1e02025c209000a 0x1e143c4877d081a 0xfbc45d84a50eea)) (q (w 0xa1c4828197079e 0x1b0c32080150b0e 0x116c25f86b90d52 0x210c362883e80ab) (w 0x2c3a03fc83b0e82 0x2c3a042c3ef0a92 0x1fa05ac4c104b6 0x1aa437a89a5094a))) (q (q (w 0x15435c86bd0516 0x15622d889b097e 0x1544b4806f10f9 0x12c04280b5079e) (w 0x45401b856b0ad2 0x5e40bd816d000a 0xa0c5468904806f 0x1562b282c90097)) (q (w 0x192c1be81430f05 0x20f445c86e080df 0x1be013801500de 0x50c3588609056d) (w 0x25a443e896d094a 0xa1c11e819700de 0xb241f783cf0506 0x15420085651242)))) (q (q (q (w 0x15840bc817b099e 0x158c0028115006e 0x2c6c4d04037806e 0x2c06e80e10c8e) (w 0xa8c1418259000e 0x245a02ac17b022a 0x4c143805509fa 0x8240bc80370546)) (q (w 0x11c201bc005022a 0x5a44de86d3053e 0xba40074055822a 0x37c07282a11242) (w 0x281c2cb89a708e2 0x5940b4806b00aa 0xa5c4924055822a 0x5940b4806b08e2))) (q (q (w 0x268c23d406f822a 0x5940b4806b124a 0x13fc47e4085822a 0x45402a808507e6) (w 0xa8c03782a1053e 0x824002803700de 0x1f241138746800b 0x15ac1ae403783e2)) (q (w 0x27f43f940558432 0x216179883a80df 0x20ea081c42d00b2 0x1ce20b0c7810286) (w 0x543ff87fb0962 0x6d622587f2834f 0x15fa0d3c015034e 0x29940dbc4f30042))))) (q (q (q (q (w 0x216c11387448373 0x74e00281528387 0x288a102c57308b5 0x196435482b70f6e) (w 0x594544814c841f 0x8762808442842f 0xa3a128c445155d 0x69c4014259853e)) (q (w 0x81444e41a7802a 0x5ec0bc8af712ee 0x8160e9825902da 0x131400a850b0a6d) (w 0x1e543ad812d032e 0x3c408b831f0642 0x74c12c8205059e 0x8ac07485f881e3))) (q (q (w 0x1fec3ab87390452 0x200c3ff87f70f26 0x3a600a82c5034e 0x3c60e9856d01e1) (w 0x3a40bd816d0cd9 0x5b40bd817915ee 0x74c2b9820904ca 0xba4001803a81d3)) (q (w 0x86c34c816709ca 0x228426780e9059e 0xe0e980f10ada 0x4b416d844f135d) (w 0xc3c3cf87950eb6 0xc14582a1053e 0x1e7c225812c8007 0x21a422588308077)))) (q (q (q (w 0x3c60da880281d3 0x16f20d3c22f059d 0x224c19581b58756 0x9644bb42058ae6) (w 0x16940dc421b83a6 0xc842858891098a 0xeac1d982db063e 0x1704518889d06d6)) (q (w 0x6e639389e7110a 0x71a115c4971085 0x71e0b6889d0756 0x5b412c821b0372) (w 0x1d6c00181d30842 0x6e60e9856d04b2 0x166c3fa84911591 0x168c35481570bc6))) (q (q (w 0x12fc445854d0d72 0x1fc428583ab0c06 0x5440187fb0ffa 0x103440e421b899e) (w 0x22142e08877100a 0x86c2c38727038e 0x15b40b681b90ae6 0x116a0dcc00303a6)) (q (w 0x1ffc00a889d02f6 0x74c0b685730372 0x5428582048373 0x1e5416d812d0eb6) (w 0x6e60e981b9150e 0xf3c0cb8a730b29 0x13c21e8287047a 0x131428581090542)))))))) (q (q (q (q (q (q (q (w 0x20043fd87fd0eae 0x1da42348764838f 0x81608a81790882 0xa1c17681971295) (w 0x86e08482a10882 0x1164222850b0409 0xb6c00a872713ce 0x6e42228459038e)) (q (w 0x74c001856d04b2 0x1c2c24d82dc838f 0x114c22b8a93112e 0x1e243b583cf076e) (w 0x5ec0bc843d0e9a 0x204c0b68445022a 0x54392897910aa 0x21ac4328803098a))) (q (q (w 0xc2b681c710be 0x1e520e3c1b903a6 0x8163ab82a10266 0x8b429c8a3d1429) (w 0x19142e18abd0192 0x178c33485a30c5e 0x160c2a6854f0aa2 0x22941d586370922)) (q (w 0x21d43b2875f10ae 0x22144f386f50436 0x17ac34788df0c12 0x5446186210e4e) (w 0x11642288455040a 0x11142b6820904ca 0x142c2b9858702da 0x13c09987168193)))) (q (q (q (w 0x111442388810542 0x1b940f18716809f 0x9f41858325064e 0x21b44a9843d04f2) (w 0xcf41f78b130366 0xeac35f87888267 0x32440188251086 0x12b2064c57302da)) (q (w 0x50c24b83cb11ce 0x13c09980c8840b 0x15b426781c70ae6 0x6e422281d30006) (w 0xa1c0d5875a809f 0x32644181090542 0xc3c39389e70435 0xb6c0968459002a))) (q (q (w 0x3240278a870f2a 0x74c00181b9088a 0xc2b381d28007 0xc2b881d28007) (w 0x13e1d584e08007 0x292a064c3a50739 0x23bc1754109812e 0x524460413385fe)) (q (w 0xb84208838e8373 0xf6c0ce41c787fa 0x74e24b8780833b 0x260a0e3c1c7161d) (w 0x131c3a0421b9562 0x37406f85a0845b 0x9ee1ef876084f3 0x271213ec10f06dd))))) (q (q (q (q (w 0xd4c244427f8296 0xa3e0a586268513 0x2a7a144c2891471 0x4fc2f942978226) (w 0x41408442a18276 0xb941f68a38857b 0xb162278758857f 0x2672163c10d0771)) (q (w 0x52c02142ff8202 0x494073803c8087 0xc1c552403d8246 0x44c051816a860f) (w 0xbc0158440861f 0x191c220830b005f 0x44c582430b822a 0x15143dd84788637))) (q (q (w 0x196419f81f10332 0xc9601486dd0d52 0x28d2193c02f014d 0xcfc1564333879e) (w 0xa40d0863c867b 0xdf6017816886bb 0xcf21c7c3f304a9 0xe7601488610f92)) (q (w 0x16721dcc4310c09 0xf46548859b071e 0xf56154864f13a1 0x421f6c22f13a1) (w 0x146c0b244018116 0xa42be81050982 0x205c1d5883e881f 0x237c20784b70847)))) (q (q (q (w 0x158439288c30d56 0xa9c0d3444f8052 0x10f408a8b06834f 0x1abc2524469858e) (w 0x1c6422044718cc2 0xc2e1858115029a 0x12c646188df1149 0x131e40b84a50eed)) (q (w 0x10f458380d90b41 0x13f616f89b089cb 0x114431b86870b05 0x12a41d587210a16) (w 0x1df43ba87850f02 0x1abc51184c70f12 0x224c46186b90de2 0x952254c029002a))) (q (q (w 0x166c1f9859d0616 0xc2e27e8563099e 0x11a621c850108d1 0x255c22d815b112d) (w 0x4145028029002a 0x1674280818d0882 0x128c1bc838104aa 0x124455184690826)) (q (w 0xa416389570006 0x133c12a859c88d3 0x255c00182c708d2 0x166a185c30b0052) (w 0x15c4267894f071e 0xc2e27e830a871f 0x4b2234c5ef1049 0x17bc38744c78bde)))))) (q (q (q (q (q (w 0x14662f788428a03 0x12a2185c5df0615 0x22fc45d44a992ae 0x2814588407f80fe) (w 0x146e0bd8217020a 0x1f7c41d81a100fe 0xd8c1bc83810952 0xf3c1f984130946)) (q (w 0x158427e856914de 0x54c29a80150922 0x1fe014830b0ada 0x1fc001856112ad) (w 0xf4203fc0290616 0x1fc2d78a2d0112 0x1aac0b6840e80ff 0x1244185c7251462))) (q (q (w 0x158c2398445002a 0xa403f841709fa 0x21940a1833c881f 0x17bc28084690f12) (w 0xa42488567081e 0xfcc10e8278867b 0x876082821702ca 0x872207c7210f09)) (q (w 0xa400a8a3102da 0x255c00a830b12ae 0x13f4239833d0052 0x1fc20b84450922) (w 0x28c40b6844e8617 0x11cc2b0802912ae 0x54248856909fa 0xc2c03f8417088a)))) (q (q (q (w 0x4141f980b48617 0x20fc3a085630a36 0x1244518872102e6 0x17bc2ed8445002a) (w 0x11cc3bd88171086 0x105c251838109fa 0xa403f830b1072 0xc9436f82b8816b)) (q (w 0x7c436186b90c12 0x207c46c84bb0617 0x50c10743258052 0x1ae41858783067b) (w 0xeac470430b8052 0xa419284bb096e 0x1e140a1839c864b 0xc2c19285f11042))) (q (q (w 0x133c48889388617 0x4c1c785710546 0x65426743258b5e 0xc2c1928152871f) (w 0x119422284910026 0xa403f80b50b5e 0x4c390883e8617 0x54248830b102e)) (q (w 0xc2e05a807f088a 0xa436f820f0eed 0xcf6014833c841f 0x1d6c0bd82cd13a1) (w 0x12ec25c85f108b6 0xcf420742cd8052 0x2742107c015041e 0x56c3a1833d846a))))) (q (q (q (q (w 0x83c35c82cd02da 0x11942d784450026 0xbdc1508154841f 0x1a0430986b301ce) (w 0x80c43786e70dd2 0x1bd428486370696 0x1af4345861d126a 0x6fc15486c30d72)) (q (w 0x20fc3d183ab0796 0x1dec41d81710026 0x20dc3d088170eba 0x128c1b1820f1012) (w 0x119420b84910ad2 0xc2c29a807f016a 0x77c2c2407f8052 0x68439b40b58a66))) (q (q (w 0x35440141df8e8a 0x83e083866481ab 0x28c451a844515b5 0xa43f887fd01aa) (w 0xa861e7843e81ab 0xe4c19f83ab10c1 0x29ba166c029072a 0x1fa2185c413082e)) (q (w 0x166a1cac85b0342 0xcce3fe84cf0666 0x5b40b8821d0ead 0x1fd42b8889f01aa) (w 0x1dcc40185ef0fae 0x1c07f8b0e81ab 0x3fe5378b0708e6 0x15f43ff887d1515)))) (q (q (q (w 0x227c18186b90ace 0xfcc23c8a350d52 0x133c18580ff079e 0x1ff419f849101aa) (w 0x17bc3eb87f10fea 0xa427e807f1006 0x173c27c83d081ab 0x5ec3ce80bc81ff)) (q (w 0x1adc01383810102 0x3fc22281270bb6 0xc940a9889f0666 0x1ff419f87f90922) (w 0x17c42d787f10fea 0xa403f80130ffe 0x35603f87d701aa 0x1e5416781dd0181))) (q (q (w 0x3fe11087cd02f6 0x1d5c32086d10af9 0xd2c2c181710df6 0x142c3ff83ab01fe) (w 0xe042b081a10ffe 0x128c0a9889f06f2 0x1fc4248830b0ada 0x1dcc27e88030bde)) (q (w 0xa403f85690ff6 0x3fe03f87d701aa 0x184c0a080e702a9 0x69437386e90be6) (w 0x180c279820310de 0xaa434585090696 0x187443d807b037e 0x1b0c35c808902e2))))))) (q (q (q (q (q (q (w 0x49c25b875706c6 0x1dcc1dc844508ca 0x1e4c3fc849109fa 0x16bc3f787f70fea) (w 0xeac2f887fb0986 0x1bbc01480130ffe 0x35429a80ff079a 0x1ee03f87f10fae)) (q (w 0x2b6206ac0290e4d 0xa425840e7888a 0xa43c640ff92ae 0x75e0eb801c843b) (w 0xa440185ef0005 0x133a185c07f00f6 0x24e42b889110ada 0x1ffc2f8800502a6))) (q (q (w 0xc2c2d782a30026 0x1ee014807f00f6 0x12fa03fc0290851 0xa425d430b8052) (w 0xcce01488c6864b 0x11e21a5c02908f9 0xa425e43798052 0xe7601484b68703)) (q (w 0x10ba1e8c0290859 0xa4215440f8052 0x10ae014847e8853 0xe4a1c8c0290721) (w 0xa451843938052 0x10be0148a1c885b 0x231221fc0291119 0xa444c444f8052)))) (q (q (q (w 0x11e601485ea88e7 0x2b3223ec0291589 0xa4405447f8052 0x71601481c48953) (w 0x9aa258c0291479 0xa4023426b8052 0x12de0148aba808f 0x2272000c0290001)) (q (w 0xa431644b98052 0x12f601485b28977 0x2b4225fc0291151 0xa44cb451b8052) (w 0x14ce01488968a43 0x54a29bc0291159 0xa415641538052 0x61e0148186855b))) (q (q (w 0x192a03bc02900ed 0xa435f45398052 0xd7e014835e8a77 0x1792297c0290a5d) (w 0xa437f45498052 0x12ae01484aa8af3 0x22922c5c029110d 0xa432b45978052)) (q (w 0x1036014840c8b4b 0x22d2002c0290009 0xa408145a98052 0x16ce01486488207) (w 0x2652235c02908d5 0xa400145c38052 0x172601488768007 0x1072014c0290509))))) (q (q (q (q (w 0x4c43342858d5e 0x14a456f45d58be2 0x179635183d08a53 0xab22d8c5b11459) (w 0x119c41742ad8286 0x115c33a4467867e 0xbb41c945e988a6 0xe041b685808bd7)) (q (w 0xdb61d886b90de2 0x17de1d384950701 0x32e20280cb0cd5 0x19c2301c9370701) (w 0xe72302c093011e 0x17bc225841d11be 0x40407e86708c1b 0xe94306886a8c27))) (q (q (w 0xc7a05ec0bd0a4e 0x5405e861d846a 0x210403284971002 0x23c419898d02ce) (w 0x1da43a581050c26 0x5b43c3817102e6 0x184e153831e817b 0x1c82310c0bd14b5)) (q (w 0x4dc0988867088a 0x210400a84970c26 0x208c06981491002 0x5cc3a580990c0a) (w 0x5b431081690f0e 0x5c43c340bd817a 0x84a05ec0bd0ed2 0x190c25586410d0a)))) (q (q (q (w 0x214401286218c2a 0xdec10c46279022 0x18ae1d5882286f7 0x10ea316c1f10951) (w 0x5e40b245eb8bd6 0x17bc2ea886a8c5f 0x18c606d89668bab 0x93e1d1856b049d)) (q (w 0x18f64888ad51231 0x10a2322c3db0439 0x9243ff46478d3e 0x192e2b584ce8c93) (w 0xcea215c3e10855 0xcee2f381a10492 0x19e03380750705 0x173a03ac4f9099d))) (q (q (w 0x277c1fb4383949e 0x1fec29787d687ef 0xf6c20744d589aa 0x193e37a84788b9f) (w 0xe42207c6a3081d 0x2c74305446788ce 0x196617684ca8caf 0xa4a332c355091d)) (q (w 0x5cc3bc429382da 0x11e2149c2930e7e 0x2a842d846678dc6 0xb601681bc8b63) (w 0xc2a0dec3b70701 0x125c1a5466b8756 0x1a0e347841c8cdb 0x1f32343c0150fad)))))) (q (q (q (q (q (w 0xde1098215006e 0x19d21a3c365068d 0x1b021b2c4470892 0x50c33646998d06) (w 0xbcc2f2841c8cdb 0x1ac60508b188bcb 0xa359c0150971 0x199c2a246b792ae)) (q (w 0x68453686148ccf 0x12a612484a88d7f 0x1b0639782950e99 0xbac02483290175) (w 0x218c0f8835e8177 0x18c03e43299002 0xc7a031c0bf0182 0x21f4335407d846e))) (q (q (w 0x10fe1d5843e8183 0xa6a368c9610b21 0x67440a429b92c2 0x205c411881f103a) (w 0x10b415d84288da7 0x173a15dc0d50d3e 0xddc03445cf85e6 0xdc61b8837a80d3)) (q (w 0xff2105c20b1079 0xdc41e2437b882a 0x23d42f7800486e3 0xd221e2c29f025a) (w 0x75c08b43498806 0x4c23446df839e 0x1b961d7839288d3 0xf42379c231059d)))) (q (q (q (w 0x13ea37cc44d01ee 0x5416187bf0ae6 0x1f5c2f3800489f7 0x15cc27d80150152) (w 0x462054c0150fe2 0x6ac4714119886a 0xa8c2dc82870506 0x6ac19544358006)) (q (w 0xf3c32380d489f7 0x16bc40a84450b36 0x15b4267863d1232 0x2a427d8571022e) (w 0x3b400182a312b2 0x27221ac573086a 0x73c553409d81ca 0x5ec45741cf859e))) (q (q (w 0x16e407288e289f7 0x1400040e58546 0x208221ac0a9086a 0x256404e46478be2) (w 0xa0c018817b0546 0x392018c2a313ee 0x10d44ab803102f6 0x18f42d8846c8063)) (q (w 0x148c0c9856b099e 0x24641678129065a 0x10d204ec68b03b6 0x27408b40e58be2) (w 0xab204ec29f050e 0x20fc46083a3066a 0x57414782990646 0x1e143ff8a1b0362))))) (q (q (q (q (w 0x25940cc410b8216 0x13140858283047a 0x168c2ef85b510ce 0x1a6c48b8ad70f92) (w 0x7544658001039e 0x2740d581ad035e 0x20843ff856b10c2 0xc413280a901ca)) (q (w 0x1d6c21a8957053e 0x1d32018c4350be2 0x22ac263409d8bde 0x159401840e58026) (w 0x42c23480048217 0x159c01880a90002 0x43c22140318062 0x28a2085c30507e6))) (q (q (w 0x12844f0410f8942 0x6be225832482bb 0x2be20d8c44b0615 0x6420e7c2e107d2) (w 0x5dc0b2428f8202 0xa661e78a3882ef 0x225447c898d0cfd 0xab616188bc853f)) (q (w 0xf120dec5f10379 0x17c433543058546 0x10d600a86e0878b 0xdb2144c9450511) (w 0xba40e7436d8be2 0x16662cc80a8839f 0x11722d8c96f0151 0x17b4014445d86a2)))) (q (q (q (w 0x32e16a80ca8053 0x9ea05dc1930175 0x54313427b85aa 0xf60b7803c8bdb) (w 0xd7208cc0330231 0x17c42e4435d8586 0x189e15380088b93 0x110c0a483090319)) (q (w 0x19ae1f7899906de 0xa002c00502a5 0x19b43c446e18bde 0x1d32344c6890d56) (w 0xcfc2f785b302f6 0x1bec0bd89c28df7 0xcfc2f783850d12 0x65c11e8a7c8d13))) (q (q (w 0x190430482150332 0x22c42ef81568df7 0xe442538335106a 0x179c09686fb0d22) (w 0x158c267850110be 0x158443286891086 0x270c00180e51006 0xeb41c285670faa)) (q (w 0x1b6a0abc0310e9a 0xae428f84b1027e 0x18fc47489e70d1e 0x85412686390c76) (w 0x13140cb8789086a 0x55c0df886b022e 0x1ee44098305025a 0x158c42f85e70aee))))))))) (q (q (q (q (q (q (q (q (w 0x219400188030a02 0x159c3ea89c30ac2 0xc43a683ad070a 0x1adc00180e502f6) (w 0x21441340038dc2 0x1b7a042c4670726 0xa072c0030546 0x26c1404157854a)) (q (w 0xa8c2dc84eb11c6 0x55c072409b8006 0xa0616780e58136 0x11b2152c08b0e91) (w 0xa1c094832d0c7a 0x133c48c868b1542 0x26c0ab82590356 0xa8c2dc84eb0ada))) (q (q (w 0x18f447841298006 0x1ad403d84f48357 0x15d40d5854714c2 0x16bc48c868b065a) (w 0xc41c28287022e 0xc15185b909d6 0x129c3a4411782ae 0xf44350817b0d1a)) (q (w 0x3b408a883105e6 0x1520d5c4450062 0x37424582df03f2 0x260c10d846d0016) (w 0x15d40d582830096 0x16d42ee85df15ae 0x1a6c48b81ad03aa 0xa8c0188385022e)))) (q (q (q (w 0x216c2f381290002 0x5e4001809b02ae 0xc15182810be2 0x12e2f887848063) (w 0xb3c09480310009 0x4c07280030546 0xa5423940038006 0xc620183e4800b)) (q (w 0x21a202ac2950a41 0x10fa04dc8250b92 0xbcc03f40e5852a 0xe4c367894a80ff) (w 0x4a60ba84b8822f 0x1a8c0abcaf70851 0x6b642288208357 0x1ebc10c855b024d))) (q (q (w 0x1224246841100e2 0x7e410c421b86b6 0x128410d83510ab6 0x86e001801683f3) (w 0x10a43f280f70ec5 0xf3c214425980fe 0xa0e1d587fe8503 0x2c1406b818d0b41)) (q (w 0x298c1ad843d0916 0x12da143c8b107de 0xa8e438836705a6 0xc1606f80dd11a5) (w 0xd46410854910b5 0x94c1f9810b1649 0x1d142a4873c8217 0x89c2a443e58e6e))))) (q (q (q (q (w 0xa14256443f8116 0x119e19f8390850b 0x12611a804900c5 0x12aa031c5af1459) (w 0x23a4312446d83e2 0x13ae03188ec894f 0x20fc430819d10b5 0x13c20cec83110ce)) (q (w 0xc3b841b7836e 0x69427b44f5852a 0x279403d451f85f2 0x1686003898e8a8f) (w 0x12e428a84970459 0x5ec28a422d885a 0x13d627a874e8a2b 0x2360f7808d06b9))) (q (q (w 0x2ba1e3c0f9078d 0x183c46f81bd02a2 0x10c447640af876e 0x133413c406380c6) (w 0xfac22f843c82a3 0x10c6079891e87d7 0x117e3fe84c50ff5 0x12e2266c9b70fcd)) (q (w 0x7c415645b58896 0x11ee1f7847a8c1f 0x18f632186850955 0x15c1ed83e105f9) (w 0x21c425683790036 0xcfc49a86a908ce 0xbf630482b480af 0x160a094c3ad0251)))) (q (q (q (w 0x14441443e18c9e 0x137426b883710a2 0x20b40d8885e80a3 0x135e35184288363) (w 0x19da327c5ef0f55 0x43433d4685931a 0x52458a46918226 0x167a34dc36f0cd6)) (q (w 0x18ba350c2550bbe 0x5d400846b7820a 0x5d6086811303c2 0x44c086814b0319) (w 0x137c1f7869b145e 0x245405088ea8d37 0x19641c946cf82ce 0x96e089825a8cb3))) (q (q (w 0x2a41a081410d95 0xf420481228283 0xd0600a8800807b 0x2172204c0f70b31) (w 0x18f413a45998342 0x88431ec2cf0516 0x188630a86550c42 0x18f630a86550c79)) (q (w 0xedc365c53b0f0d 0x4e430e863c8db7 0x2640b4816701da 0x219c36d874b02f6) (w 0xd0442888110aca 0x200400187eb0fa6 0x208c05e85d51082 0x1b6e24b87868c3b)))))) (q (q (q (q (q (w 0x129421683a90061 0x1abc42884970a76 0xd0420e88df0bee 0x31c0bd86208063) (w 0x129401883890a0e 0x50c24b84bd0a76 0x214440880bd0f0e 0x1abc1c280030fd6)) (q (w 0x17ea018c341083a 0x1a3c3108391028e 0xe2c28a8337083a 0x12e417782f5092e) (w 0x3dc37c86eb085a 0x20443da8769162e 0xe1400187eb10a2 0xc41a0841d0d46))) (q (q (w 0x219c30981368063 0x1b2c1c283ab0a0e 0x175430e80bd0062 0xc640087d31082) (w 0x1d2c01280af0bd9 0xc7c03e823510ce 0x184c16787870442 0x2f42ea80030fd6)) (q (w 0xc7a03ec8010fa6 0x1da422c886b07aa 0xe1425c844500fa 0xd042ea841d017a) (w 0x15844da860480fb 0x8e457581dd017e 0xeac2838867063e 0xe14018807d074a)))) (q (q (q (w 0x20cc0ac844080fb 0x2c5c24882ed091a 0x14cc1c98335088a 0x943b485b30252) (w 0x5ec0bc874b0a0e 0xd0420e868f00fa 0x2f42ea87d3070a 0x15ac41140258062)) (q (w 0x16641944031804a 0xd0411385d50ade 0x219a03ec0030fd6 0x1f4c018807d0aca) (w 0xae203ec0251046 0x59c305813911d2 0xd040bd80990baa 0x1f4c018886303e2))) (q (q (w 0x1d2c01288231002 0x112c1e8402580fa 0x180c1c8403185e6 0x123c24583350922) (w 0x2fe2b6802480fb 0x31e33880d70c61 0x920a3c29504e9 0x175425541598ace)) (q (w 0xbd623b887085df 0x17541a086db0a65 0x79410f4329817a 0x200433882ef006a) (w 0x123409c80250296 0xe4c19a8081156e 0x11e434682ed10e6 0x17541a085330922))))) (q (q (q (q (w 0xd61948841017a 0x9ac34b84e90c6d 0x91c06742ef8a9e 0x14c2f9813b01c6) (w 0x45408987eb018e 0xbdc04a8913093a 0x214440887b50626 0x20cc41188410816)) (q (w 0x31a04ac80101da 0xcd424681130296 0x10e41e7809510e6 0x185441980350882) (w 0x16e424884b9088a 0x21742b9882305de 0x9419488410ae2 0x1b8c05e853310c6))) (q (q (w 0x144c37884790d1a 0x250a01ac3410baa 0x208c01a84211532 0x15c42b9885d12aa) (w 0x111423c868d004a 0xd0429984910972 0x21042bb85d5017a 0xfa44cf40358652)) (q (w 0x153442983350912 0x2545798872812b 0x144c37880b10c6e 0x124422284790d1a) (w 0x20cc19488410a66 0x21ac22c87690896 0x2f42ea83410972 0xd601a80250ae2)))) (q (q (q (w 0x9401a85731045 0x5644334035817e 0x8bc18f4035806a 0x219a01ac035004a) (w 0x942b385730c56 0xf642ca4025806a 0x1ba42f98635048a 0x15ec2ab82710dce)) (q (w 0x16c00d82030392 0x73410a835f062a 0x11e445386150c82 0x199c1b4860b12f2) (w 0x1a0c2c94035898a 0x25617a839c80b7 0x92058c5690ec9 0x2c4c01240bd879a))) (q (q (w 0x1dac0098766817f 0x1d42063c5ef0be2 0x56c4c682971262 0x17c41f040cf82da) (w 0x88411c876701c7 0xe405c80b7074a 0xdc201cc2c10a12 0x31c02d40b98ac2)) (q (w 0x28fc1d280b90eca 0xb0426582ed0602 0x12b405840b98eb2 0x65c13b86530d5e) (w 0xb042b787590172 0x1d540128249092e 0x17c435f40b18006 0x15842b687670ea6))))))) (q (q (q (q (q (q (w 0x182a05cc0030eaa 0x1d9425686ab018e 0x1d5412484970172 0x18b43b241158006) (w 0x1d9c3a985f10172 0x4543ac85650ae6 0x4e416080b10ec6 0x9240b480ed00e2)) (q (w 0x1d5401280390eae 0x23c0b380650006 0x14c43b54039852e 0x134c46987670ea6) (w 0x2c1c12a84c3135a 0x35410e89e7079e 0xc3b182c10eaa 0x1d92038c1670272))) (q (q (w 0x15bc2b48759050a 0x31c160803900e2 0x59c09c875d092e 0xe614b8751011e) (w 0x12f419f85610ec9 0x1a3c22285ea80e3 0x1d9c1d5841d0b86 0x37c3a9875900e2)) (q (w 0x59404080970132 0xe4086875702d2 0x5b4160874f092e 0xe6067875d018e) (w 0x20fa038c5f10fd1 0x3dc3f440b18be2 0x1b143b140b98ece 0xc92067c76b0e5e)))) (q (q (q (w 0x1f2208ac42f0e46 0x54c28080130be2 0x7262f8864e82b3 0xd420acc20902b1) (w 0xe143f487490116 0x91e46d8276848b 0x9c6156887f0f15 0x200a142c56312a1)) (q (w 0x65404442ef8bde 0x16bc54284cf032b 0x255c12a825701c2 0x91c21a42578006) (w 0x23942b189510342 0xbbc06e82b50cba 0x179c0098255127a 0x72412b823d0006))) (q (q (w 0x29ac0fd424782b2 0x197447988e5055a 0x68412482b50cbe 0x73436682b4855b) (w 0x159423442f58492 0xcd44f2851885ef 0xe442338139002e 0x23a434782b909c2)) (q (w 0x22c10a86390c7e 0x179c1d280c5013a 0xc4e001893d0342 0x5c0c586890a31) (w 0x279c15c86290272 0x24f431c863b11d2 0x2720c5c5090006 0x85404ec08b02f6))))) (q (q (q (q (w 0x161429580b50316 0x91c2f387330626 0x68426782370326 0xc49e856312a2) (w 0x56417b81c905de 0x27421a40b58026 0x24f40d082ad0492 0x2d4012409d8006)) (q (w 0xbbc2b18951013a 0x4c0ac82f70392 0x2741238110813b 0x4c14284e7099e) (w 0x15042628284816b 0x92415a865f0dc6 0xc009893d05de 0x2742a680b5004a))) (q (q (w 0x4c26381c902b2 0x2d62f887fe813b 0x1a2a088c09d12ad 0x1d6a03ac92f00ea) (w 0x19643e7418b8be2 0x70c2b7852308b6 0x1a34108822115d6 0x197c0cb81a111e6)) (q (w 0x9412482b5086a 0x2d40c582a900ea 0xc2f381c900e2 0x255c04e824702b2) (w 0x8d40c54075813a 0x8564e8818a8423 0x1972142c17b0422 0xbd415a85090536)))) (q (q (q (w 0x85416480b50492 0xc1ca807102b2 0x133c4978025098a 0x15bc42d81c9048e) (w 0xa143a4808b1042 0x17c404e80750222 0x168c19d87fe8537 0x153417683a310f2)) (q (w 0x15142a084f7066a 0x18ec284871f13ce 0x88410682710c72 0x24bc01284c50536) (w 0x15bc267839510b6 0x213c3a4808b1042 0x72403882850be2 0x179c03a80810222))) (q (q (w 0x27412381590006 0x2762f8885a80eb 0x24bc2d7838f11d9 0x566012891d0223) (w 0x62a106c243056d 0x234c01242478a5a 0xa6e154818a84e3 0x198430d849702a9)) (q (w 0x24b436b82b7023a 0x5b4124804b0286 0x2c414d82cf016a 0x1d42b4809d0342) (w 0x476001801300e2 0xfda03dc07b14c1 0x11945278955048e 0x47406382ab11a2)))))) (q (q (q (q (q (w 0x15a42b5807b004a 0x174a08ec0750026 0x156c14d81270bba 0x4c03a811d09c6) (w 0x175c0ed818a823b 0x156c14d812702ab 0x91e009807509c6 0x1b420aac29b02a9)) (q (w 0x3bc146865d123e 0xadc0f381ef01e6 0x924156892d0dae 0xb2c02580b50286) (w 0xc00980710342 0x6fc0ed85d10b46 0x554232818b018e 0x1ec01280130536))) (q (q (w 0x15a404e811d048e 0x4c05880750ad6 0x47622e8a2680f7 0x5564ac81270785) (w 0x156c08e86b509a1 0x62c4ac815505be 0x1d42b480130536 0x914410407b80f6)) (q (w 0x162122c45b0be2 0x94253869d12fe 0x50c0ed80f70d16 0x5e4025823b018e) (w 0x5c038820902f6 0xa6c03d80b50006 0x1bbc00e41db8026 0x79c0df829c803b)))) (q (q (q (w 0x3dc26e82610302 0x1b5c21382ad0316 0x76c0258143125a 0x92400b85b90342) (w 0x1d414d801d004a 0x4c038807b016a 0x15a404e401d8006 0x760098075003a)) (q (w 0x1c41ed84710c49 0x12c0a18003002e 0x4c058807b016a 0x5e40ff859e83b7) (w 0x1b5430482b7047a 0x142419681a109e6 0x13ac345809d0986 0x9437783cd0b5e))) (q (q (w 0x62c0a1819303b6 0x2c400e82cf0096 0x2d4001807500e2 0x76009829b00f6) (w 0x137c19680f50d69 0x1bbc1e689190d16 0x4c14d800300ea 0x15ac122401d803a)) (q (w 0x1d416782210422 0xa6c03d8003002e 0x15ac0d641db8026 0x1a8c03a85f10df2) (w 0x31c07b82770ca6 0x179c00b81db02f2 0x2d400e80250492 0x1c404e81a100f6))))) (q (q (q (q (w 0x1d42b480030026 0x255c2b08074803b 0x159c4ab401d803a 0x1d62f3801d0002) (w 0x261203dc67d018d 0x15b400040c78bce 0x62a0edc5e7003a 0x740008233045e)) (q (w 0xa342d641ff8bce 0x3b433482730e1a 0xbb4323844305e2 0xd8c28484f10ae6) (w 0x229c2dc81550ba2 0xb541e788e50cbe 0x1ec2ca840709ba 0x19744b085910b46))) (q (q (w 0x15c404e84c50492 0x44401286250392 0x40ed82570326 0x62c14d85e7003a) (w 0x8460ff80750026 0x15142b983430c8d 0x180438485f303ea 0x24b4139817f051a)) (q (w 0x5c28f83df01ee 0x165416a807b0422 0x229c37188e512c2 0xc312865f0cba) (w 0x131412481ff0b72 0x740008571013a 0x44401281c90bce 0x4c12b818b0326)))) (q (q (q (w 0x1c1a108c1db00ea 0x17e430081eb05fa 0x5fc0d285f30e12 0x131412481bf0b72) (w 0x740008571013a 0x44401281c90bce 0x76c12b818b0326 0x12c108813b027e)) (q (w 0x17ca119c0750026 0x7ac36a85f90a3e 0x9dc06386550302 0x131412481bf0466) (w 0x740008571013a 0x44401281c90bce 0x4fc0ed82570326 0x84403d80f70276))) (q (q (w 0x1d4009818b0096 0x17c440740c783fe 0x242c22285d88277 0x185c4bc89b90246) (w 0x1944329864d0dc6 0x31c130826304e6 0x8540b6829b09ba 0x42b8809d098a)) (q (w 0x940e485e7003a 0x76c12b81930222 0x4ec0a180b10272 0x12c108807b01ee) (w 0x7fc03a80130316 0x206422d84e08303 0x87c06385730102 0xad40cb828d03ca)))))))) (q (q (q (q (q (q (q (w 0x1824346827704e6 0x92438387030caa 0x4442b8809d004a 0xa140ed82570326) (w 0x4ec2f3801d0002 0x4c0c5807b01ee 0x60203dc1ff00ea 0x92403d85910b46)) (q (w 0x42b8809d098a 0x940e485e7003a 0x95c0c581930222 0x1ee0ed80750026) (w 0x12341f883530321 0x55432d84a1145e 0x50c058807b002e 0x62c2b882110272))) (q (q (w 0x1d4009829b0096 0x179c00e80010006 0x24f40098070803b 0x2d200ec01d0006) (w 0x74177801d0026 0x12e0a58914803b 0x1852038c3af087d 0x16840124075803a)) (q (w 0x22c0bd873880f7 0x10043cd409d8fe2 0x77c04583308163 0x31e1528820816b) (w 0x92088c3ef0049 0x166c012413b8b3a 0x62e2cf80248303 0xc2a0e4c58707f9)))) (q (q (q (w 0x7419241db803a 0x8462d7802483ff 0xfea10ac01d0b8d 0x161c1ff42338b0e) (w 0x91e1fa8024848b 0x160212bc3f30049 0x741c04261803a 0xa1600e839c84c7)) (q (w 0x160a129c2530049 0x2794012429b803a 0xa962c384d0853b 0x2932156c01d0859) (w 0x7422742b7803a 0xb2e53080248593 0x2b9a16ac5870b6d 0x7428942ef8b0e))) (q (q (w 0xbde00e847285eb 0x182a06ac01d01a9 0x7420e42fd803a 0xc4e00e84788617) (w 0x9218fc7330049 0x161c3d7432590da 0xcee00e84b48653 0x18421a0c5870e55)) (q (w 0x161c4b84351803a 0xda658a802486a7 0x120a1b8c01d0971 0x7425e43818b0e) (w 0xe3e00e84be8713 0x17d21cec01d0a35 0x24bc01243c3803a 0xf664a78024879b))))) (q (q (q (q (w 0x14ca0d9c1b30049 0x2c1c01243db803a 0xfbe00e864287c3 0x8621b7c36f0049) (w 0x7429c42198b0e 0xfd648c802487e7 0x14ea1fbc5cd0049 0x741af43fb803a)) (q (w 0xff600e85c086bf 0x15e21ffc01d0a5d 0x742574401803a 0x107600e858a880f) (w 0x2aa213c01d0b2d 0x742d240ab803a 0x103600e840c885b 0x11aa21ac01d0b51))) (q (q (w 0x13fc012443f803a 0x5762c3815c889f 0x920e3c587038d 0x9e4012427d84fa) (w 0xd7600e835c84f3 0x9222ec4e50049 0x22c401242bf857e 0x87600e821c88d3)) (q (w 0x92163c2c70049 0x7432241d783ae 0x11c62c384ca88d7 0x92239c5870d8d) (w 0x7426a44778f8e 0x120e542802488f3 0x12a224ec93b0049 0x7406044a7803a)))) (q (q (q (w 0x12a600e85e48183 0x1aca255c01d0ccd 0x161c51444af803a 0x12e600e8698896b) (w 0xaea0d7c01d035d 0x161c36942bb803a 0x43e2c3810e897b 0x195a25fc66b0049)) (q (w 0x247401244c7803a 0xdee2c3837a8997 0x920cec5870339 0x741164305860a) (w 0xa1e1438024845b 0x18b2268c5470049 0x7400244d5803a 0x42e0858024800b))) (q (q (w 0x2320fcc58703f1 0x7431e408d803a 0x11b600e846c89bb 0x920a8c1510049) (w 0x740d844e58d42 0x1462c380508363 0x92031c0630049 0xfac01244e9944a)) (q (w 0x13ae00e862087d7 0x4a203ec01d00f9 0x1a6c0124129803a 0x9623d802489ff) (w 0xd223dc01d0b69 0x7402d4035803a 0x25600e809480b7 0x96a00ec01d0229)))))) (q (q (q (q (q (w 0x8ac3c440a18142 0x96e3808902822b 0x140618984c50ab1 0x141e3fe838f0ff5) (w 0x1d430482430331 0x145625287888a27 0x1f5a28cc50b0399 0x146e3fe87fb0f16)) (q (w 0xada28fc92b0559 0x1ff43ff833f0756 0x1fc2291c0150152 0x1352295c7ff0b92) (w 0x5c4156452d8492 0x118c3aa87710a5f 0x118e22284910d0e 0x1f9a298c7e31215))) (q (q (w 0x1abc3f484ad0ac2 0x1f6c09c830b0e42 0x14c43ef84450922 0x118c1c0843d0d0e) (w 0xb3a231c381087a 0x1fa439b823914be 0x11bc156872102e6 0x1dc422284910d0e)) (q (w 0xb3a231c7db08c6 0x1d5439b82390256 0x1c840b881730fd2 0x118c2228687055a) (w 0x4ae24887710fb6 0x57c127856f0231 0x29942c485368233 0x15943ef87e9043a)))) (q (q (q (w 0x1f8c17683231216 0x279c3f684450922 0x86a231c7e501aa 0x5243ef846b0886) (w 0x287c12780a31206 0xe0409c84910d0e 0x93e3f185db0232 0xc8c23183bd05d5)) (q (w 0x1f8c09c812b049e 0x11aa095c687082e 0x235c3aa424f8286 0x124409582ad02e2) (w 0x1dc43438421088a 0x119429787548257 0x1a1c22284910256 0x15bc3ed412b8ee2))) (q (q (w 0x158c3f443238b92 0xb7c28143818646 0xd1c38d85c4877b 0x14fc0fa81eb0b4e) (w 0x1f94266850107c6 0x3544b089e70f1e 0xb7434a83130dc6 0x1f643f089130d02)) (q (w 0x17243f441f58a6a 0xe040fa43478fb6 0xc4422283710842 0x15842b583468703) (w 0xe0622283810fce 0x11143d28561068d 0x14fc2b184cc882f 0xcd420b87e71556))))) (q (q (q (q (w 0xbac20c83e91366 0xd042a683bd0702 0x125c24d84990fbe 0xc4c15686e30922) (w 0x1a1c22287e30fda 0x1dc40b8811b0fae 0xef61e78a928703 0x15bc24481f9099a)) (q (w 0xb741a685730e16 0x1fa42e483b30fb6 0x125c24c80130fbe 0xab41b889610922) (w 0x11143ec87e101aa 0x16e43b881710d0e 0x1f8c1c0812706c6 0x4ac0b681fe83f3))) (q (q (w 0xd4435c84450922 0x4dc3f4412b8fae 0x1cdc2be8a5f15da 0x4de0ff828502e6) (w 0x1cdc130822115d5 0x7d21c0c1730966 0xe041b883230766 0x15342ad87e714be)) (q (w 0x1f7c0ae87e90682 0x4ac09b84970932 0x1fb41a886b90de2 0x1d54444846506c6) (w 0x1f8c21087d703f2 0x4ae3438771088a 0x78c01f802d0175 0x15bc2e58a7f1402)))) (q (q (q (w 0x27cc2af806905aa 0x2aac20c82eb065a 0x2aac20c83290fc6 0x1f6c39b84b50ad6) (w 0x1a1c2bb85c9085e 0x1dc424b87df0922 0x4ac22281db074a 0x13342b88000805b)) (q (w 0xcd42a1853f009a 0xca201fc54d0fce 0xc4c371803f1422 0x4c1a0812b0d0e) (w 0x124401687e90ac2 0xb63b884970fbe 0xb401fc2f50d71 0x2634481402d8d0e))) (q (q (w 0x1d5439b88f9112a 0x1a60b6817102e6 0x1dc424b87df005a 0x111403482ac805b) (w 0x1a601686870ee2 0x1a43ef824f0fad 0x5c3438771005a 0x1a7c06a402d8256)) (q (w 0x2804575406980b2 0x2acc3aa40bb94be 0xa1205dca450176 0x24c481412b8d72) (w 0x8f40c54093811e 0x78e2a68584826f 0xf6a0fac92b07b5 0x229c18941f9874a))))))) (q (q (w 0xc8e1d2860c85ab 0x217a194c08b07fd 0x13ca196c8030c1e 0x1454421434185aa) (w 0xf6c23d81148703 0x1e240a18842822b 0xfd614583f4882f 0x1fea09ec13d0855)) (q (w 0xa9c0064419802a 0x22dc0628990801b 0x1dcc00a87430092 0x5c43bf816d1316) (w 0x62c2e105be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,183),(2,4464634531777159290905),(4,15302197383),(6,125356741959819),(7,15302197395),(8,657604719695413264),(9,2040049),(10,516155),(11,14362787926),(14,12987489691782712328224),(17,130868802688602808906743815),(18,986406525491798130),(19,70730204155692638066393135),(20,4464621029225822404656),(22,119309226369078),(23,118761685377159),(24,12618117938602933084182),(26,1282441229808002139230268479771888431241936930),(27,747788327911271342719979798542),(28,968357492499423256),(29,136353804517465),(30,209530010094337335607088938098977896168170038042476561),(31,2891838),(33,129207382007947),(35,100953275899619970961244239),(36,7822356348136871690385),(37,120408268603531),(38,1053942371987087403),(39,12322934004626561294350),(40,1666451723256750181),(42,4464621029224144379921),(43,562165579976300144974562315531499812175906),(44,12618090910408166268950),(45,3948013103325702045758),(49,16711876722),(51,8707854109071897878667),(52,4243161012903638188054),(54,11678343328),(55,1117010365533331514),(56,34155954825249060334985233),(58,3539006),(59,544986137815924768),(60,16616688715103144019930474951534026758),(61,8486470661086043594866),(62,66196436950010233708871694),(63,12618036865563303231567),(66,827014676889565655717609332750),(68,1859752),(70,3800385095994014294027),(73,819735406262214710),(74,871610736320549318882520326214),(77,74962256181069889258635296),(78,927830037817057295),(80,119861197267079),(84,639039),(85,113648177709826064551198776),(87,1062186707632291951346557526030),(88,62265066808017147323080719),(89,9150639029324163661929),(90,69520835506133846053937167),(92,8855256894083166822423),(93,12214255649),(94,136904365752434),(95,1017933926738837618),(96,106394622395757198381105184),(98,64684947625127156214145049),(99,8855364976076176875535),(100,932356183070220359),(101,2028471242300489109506482273075206),(103,911198830801042889556762157080),(104,65289816507436877841957017),(106,3440702),(113,508963937866727472),(114,36574175471417386913234969),(115,118211594100825),(116,1117024663345430617),(120,136353803870266),(122,15906685155),(127,74962256181087481713115168),(129,846820508149126327687409426454),(132,96217536315537),(133,8634044614227690414194),(135,986405980031524979),(136,120410953375858),(138,9150566893112829394976),(139,299615645461855750389538013198),(140,8154438276061863305367),(142,129207784661197),(144,657604719695413281),(147,1121521666105204940),(148,396360202078855185),(149,226505570058320),(150,16644374648),(153,68916852360328629752225946),(154,1121514518809747640),(155,134154512384051),(157,134155586650226),(158,12765664862996902682643),(160,3357667744022092029963),(162,122407096840672632358789126),(163,93696215411453014768295958),(168,1058472916428152946),(169,1425454),(170,75264487744112172197150889),(171,103372308125965243355119638),(172,136904902590578),(173,10201727009),(174,1117025213437550707),(176,1035947767908229147),(177,8523422704279586791623),(186,968356942677360673),(187,84672664223889),(190,101166412406929),(192,134155586912370),(193,2028404386284037923462673126735878),(195,544983938792669216),(196,15302221992),(197,134154512908402),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(202,136905574113507),(204,1414189110826254383),(206,7505085835300621971024521898885170),(211,96218610139289),(212,9664151585),(213,129666444702583427904978966),(214,8855473096552094556231),(215,1585333595462623264),(216,106394622747093496196890656),(217,986407080079450226),(218,124525262923408076350095439),(219,59485062437019639940397353020015870024),(220,1080949132585992285),(221,55919534564749182701256838),(222,1585329197415661585),(225,8855473062466562695215),(226,846853145309220565352855535686),(227,569518312461471699435135221875),(228,981901281160478835),(230,13208386729564038815782),(231,120410953392282),(232,833262149740863630),(233,126450683060315),(235,9187559539073642471538),(237,193519952724000),(239,8486322008206566809616),(240,118207634554904),(241,1085495067505197165),(244,2170465435547780508135207559380998),(249,1693419988129865753),(250,981828703393103904),(251,500915750973232424705161973518060919259202),(252,114905139626016),(253,11437499272096421175334),(254,15704875146),(255,193520221224992),(258,34156102417216048789192733),(259,15790899342246431506444),(261,916146359274931756155043266610),(262,1414193508872790042),(263,1040450275608043655),(264,16712114290),(266,1693419987324829752),(267,119857506074770),(268,1062978718233084019),(269,1753174),(270,414381199000584218),(277,1117012562409136157),(278,8043708236831346114592),(281,963886882650996851),(287,14161461427),(290,981902380672106611),(291,120410684416114),(295,34760011924705550338056221),(296,118207567044691),(297,100617327632498),(298,12215279762),(299,118211661160562),(300,846820506821127387566534443087),(301,968354193495605302),(303,8412710711340798935190),(304,1657386792527724592),(305,193520221159456),(309,1504253408134668358),(312,136903291977842),(313,11437499272096421175318),(316,124255217016946),(317,2332724718724998253256490438705158),(318,68916852360312683276427378),(319,120410416005259),(320,1540347076943732758),(321,131946831798330),(322,193520221225040),(323,8670960626972531286130),(324,1053963273782313099),(327,761192459799773322),(329,14362001441),(331,118208238592135),(332,8634067138824441004115),(333,1657386792259289136),(334,986406529451376754),(335,8634062602785663361130),(336,972895727079022663),(337,55497419007054343473973257905663180870),(338,15436898419),(342,50583440965664),(344,819743650451431478),(345,11275468816),(346,172627285393450),(347,3246987288378746650656),(348,172627285327898),(349,66194370617440249982484502),(350,118209245290641),(351,8634067138824910782578),(352,10201063448),(354,7600743172038122463310),(355,118761685409906),(356,279253966913945622),(357,136905037152370),(358,100954161428869262558674958),(362,2940990),(365,15436415078),(366,14794739153262386675778),(375,8043753311868605218931),(378,3383358),(379,544999332492329016),(381,12027664488512367419398),(382,3407934),(383,113810192146567),(385,819751349247926335),(386,136899600736370),(387,118761685901447),(389,3506238),(391,118211392782471),(393,3473470),(397,118209513709706),(399,124259109585010),(400,15704850538),(401,941318848748642366),(402,986407080079966322),(403,65289927286978860956115082),(404,3800385093794521276433),(405,13825802318),(406,747790745615228557737144483887),(407,136903694491765),(408,8486430115490425069607),(409,1585329197147168785),(411,2028466291749516073564784185065478),(413,34760417753075723381891134),(414,136900540366993),(416,468430992672538662),(419,72543150055139633671880736),(420,2150183032896596138257680794451978),(421,1558296054712582170),(423,120410684416142),(424,3383355),(425,9187460451637516640371),(430,463901001343385614),(431,279249568330498086),(434,15052993573043837698114),(436,8338914727844826464370),(438,1855545174051389472),(439,8412701704137785655410),(440,48383880839200),(441,11142315338119512449038),(442,986403781007851663),(444,1558296054712647754),(445,1103501769634365555),(446,972895727750660231),(447,130306826453197),(448,12766263911569418764347),(449,75264635318065312367788238),(452,3394610777814538248221),(454,12215238719),(455,4243233078742872473638),(456,1504246261309063182),(457,1504246261309030414),(458,8855473083357954695207),(462,522480785270915134),(476,9187577558973267247304),(478,112443752765100558107033684),(480,108202661326189092844003375),(481,13577312602188029493265),(482,1585329197147611168),(483,93694961032858202682998803),(484,131955422773392),(485,1585329197416046624),(486,136904365719666),(488,1540279456911376406),(490,136903694557344),(492,134152365400178),(493,50582904094752),(494,136904701575337),(496,1017928976721657970),(497,916177787583101432530488442964),(498,38219483505848382429570116017480400910),(499,132500815487022),(501,968391028141899890),(502,136900943093920),(503,3959832602),(505,58827831918639),(506,136903694106681),(507,8338910223695174844530),(509,409871550515511325),(510,206716307021912),(511,463901001410535438),(512,409869901449396250),(515,34760565381070958293868591),(516,255042247670913649905022271513),(518,2454453846526764071801098437378080),(519,1932092074401251350),(523,1117012562408857627),(524,15435874367),(525,828755250907390087),(526,106394622638973023098208288),(527,14832328853),(529,1080983771161509969),(531,106394622792125097779626016),(532,1540279456911474710),(534,63225878470682),(535,1585329197147226129),(536,2008094739883495912427413026521098),(538,4169432578454475628561),(543,544992735422562360),(551,74961924180258441451978866),(557,131955220938833),(558,8338901217047823695986),(559,1053968764360220730),(563,12322906976431257542670),(564,990912328974811250),(565,4243165518152533000218),(566,58827831894042),(568,1044962120431878259),(569,579422134970316159343226077299),(571,1026940576170573938),(572,91282533493058971835424782),(573,544983389036855328),(574,827042477460455760500823244872),(575,8296332496021207130562548075782162),(577,136904365981810),(578,8634112112688173015079),(590,136904768684146),(594,1558295504352665629),(595,517946396431958042),(596,3800425643785434152982),(597,481939041164967978),(598,12765628834750780792858),(599,48383880814624),(600,12322888955985366491143),(603,454634856505781752285016908601761049657410),(604,32342566113845914806902846),(605,767588415002580706571346960434),(606,7505070978810781986970028349177906),(607,69823878820479972760797298),(608,8486470663288824971407),(611,522480784197009458),(612,194621209395299),(613,15369388146),(614,8634112154473641828406),(615,15705358563),(616,8154429267762761384050),(617,1859759),(618,481917599077490714),(619,1932092624492707862),(622,29246261340412690891913291005304193046),(624,12322888959833724805134),(626,995410978584805490),(628,986407080079573106),(629,26586588320085508337956283487128567822),(634,83571004350492),(637,13892763793),(638,14832845001),(639,69823841890960828628648050),(640,4243237584543737692202),(642,12215189567),(643,70730646467682157329858598),(648,2892057),(649,4243233056202145833007),(652,108203325485551235583762470),(653,886435798775101724901966823471),(654,13282196222757367775272),(655,981833101439615008),(656,4464621029224211488785),(657,72544182662980195853000736),(658,1585333594590093344),(659,136901010129049),(660,136905372663977),(661,8855364945286495944736),(662,4243233054552609906714),(676,255041945181199821217651351566),(681,96218006110353),(682,32947139713123221101887532),(686,963229180482502800010052812884),(702,14429659278),(703,247614002861602096447494873094),(713,12322906976431257542726),(725,1675403390463148084),(726,1675405039931916340),(728,299615645461891783584133873686),(734,124525262923408076350095440),(740,508955141706596384),(743,103367400792108542871592982),(749,125359158403281),(756,15052993573043099418649),(761,14351864145614343323654),(766,15089733908562725388294),(767,15089887040847405711394),(771,12323339334091656585295),(772,3547451),(774,544986138285834302),(775,91277847448039477437923375),(779,3514649),(780,3547417),(783,14499591248083033849922),(785,3187043),(786,1414193508872806426),(787,125356741959815),(788,108202698242195238399959087),(791,10336018582),(793,15369650290),(795,1657386792527921231),(800,3547439),(804,1080927140004159539),(805,15436898511),(810,3547447),(817,10335928343),(818,1058466323049865370),(820,14942313105852063088706),(822,1558295503815794717),(823,1035908187906162790),(825,1080944184179867760),(826,15052993570294320398402),(827,80273610948636),(829,1116972981198831736),(830,11812544665),(831,1053922586415644778),(834,8080394560499243597852),(838,3481935),(839,3514703),(840,1117010915222438008),(841,3187027),(843,1630361895557636173),(847,3449175),(849,3514711),(851,15052993575241854238749),(852,3383643),(853,3416411),(854,963883580156223566),(855,3514715),(856,118209245347975),(859,14429667481),(864,9150269686871960772624),(866,13577348635934461386769),(871,788217906056020026),(878,3383659),(882,12322933991431280402446),(885,1540278906819895321),(886,503637843795665278203456558679590902759458),(889,101166815117457),(890,3481969),(891,14429921343),(892,1540278906014588953),(894,3383667),(903,1117021362126258219),(904,96218006077575),(906,113810192154769),(910,96218006102151),(911,3416427),(912,508957341333971006),(913,119856431865872),(916,13208332681419566997542),(918,1376284),(929,11275534369),(936,684627416971264024),(941,16107503728),(965,108203104088588605979025455),(968,69518621698681120282239015),(970,1376314),(971,119861331779735),(973,927821796849270862),(974,11879456826),(975,14362673238),(977,14631108698),(979,132506855604330),(981,128650914431082),(993,886401642303803698614343491631),(996,1080992560945946667),(998,1080943079298834479),(999,8855364976073895190575),(1045,119858981978175),(1067,1117005967486820430),(1081,1504264403250921542),(1086,136349643120698),(1088,1117019161626460249),(1089,1117024659184681049),(1090,3449209),(1096,13872496542763753201752),(1098,120407261913235),(1105,1080990364070625361),(1107,3481959),(1113,1035911484024758359),(1115,1026937277300465809),(1116,8043708236831480209423),(1120,131956025983069),(1124,12416393279),(1130,118208238657678),(1135,3514721),(1136,131951596797985),(1138,3449143),(1139,2892123),(1140,3416379),(1141,80273610948666),(1143,120410416455834),(1148,10268844167),(1149,995415378779332754),(1151,1876188),(1153,819735405792378934),(1157,125359158419656),(1158,1117010367546597430),(1159,1040450275608486038),(1161,14315123807345938333762),(1162,96218006110347),(1165,13355924648406880313355),(1171,96217603424395),(1172,113811198787734),(1173,14630494266),(1176,120410952958099),(1178,3383631),(1183,120407261823115),(1184,8154433759264942268552),(1185,12322934004626561294410),(1187,8486484121853924925523),(1189,13208413754460270542886),(1190,10201022497),(1194,1121528264047395029),(1200,3449203),(1203,8634062630277010899082),(1204,136349643120668),(1205,8486484158686758821927),(1206,1117012564556595289),(1209,1080981568514555993),(1210,3122240455364105195389349438561857214248787978),(1212,3416435),(1213,91277847263391892178780174),(1214,8633909488645743837326),(1216,6241869882),(1219,1053959970750283865),(1220,117657945448506),(1221,117657945448476),(1222,120407261847691),(1225,136904499994759),(1229,13208332681418425950255),(1230,113810192121991),(1236,120408805474451),(1237,1666466560019808306),(1238,1974499),(1242,1053962723153674387),(1245,2089335797133173826439968242941962),(1247,6493974569610265051272),(1248,6493974569609996599431),(1249,9150512881256066572303),(1251,55617118610871343442477204),(1254,806232304565436550),(1255,1914091969341636678),(1256,136901010202784),(1257,1896078671618916402),(1262,113809252540462),(1267,3449191),(1270,13355929156955920621615),(1274,968389382498336903),(1276,1080977172481056822),(1279,136903694680169),(1281,4219236424356049666835867795292294),(1285,136905573728361),(1302,136905573990569),(1305,1040450275608510671),(1307,2028466290842674116885172300431366),(1308,8634067138824709456076),(1309,1116992773280178230),(1313,2028466291749516060052333485178886),(1315,1040449725517127830),(1319,8597218685024632193230),(1320,1040449725315375251),(1331,62871669684264295661158538),(1335,8486475169637500305608),(1336,8486470663288825380953),(1343,12215189558),(1345,972895727415115923),(1348,10738647179),(1353,112443752355270242096283730),(1357,1666466560019808338),(1361,127008090284167),(1362,118761685827719),(1365,1099010266179010764),(1366,129204830994486),(1371,120960977551507),(1388,118761685926041),(1390,96768365953177),(1392,11342651537),(1396,118761684885575),(1397,12349472913),(1400,6125881966531734112003490744246286),(1402,100067437830207),(1403,136353804386393),(1404,1026941125658214554),(1407,15975159617400802197518),(1410,98416425255046),(1420,118208238567559),(1430,127005807263790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253970 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31414b89310ced 0x12440b684fd131a 0x4e41f740c582e2 0x118e0b2842b8492) (w 0x5c40b6810d0ee6 0x2dc0ee8aea88cb 0x59c0328743046a 0xa5c2328677011e)) (q (w 0x5c400180bb02da 0x8d41458aea80cb 0x1a9432a874304e6 0x262c07b877300b2) (w 0x242c3bd80650526 0x2ec0b8877f018a 0xb0412740598006 0x124191876a80cb))) (q (q (w 0x12843a1823513a2 0x1d5c032875d093e 0x1d3c16080390526 0x56c248816d00b2) (w 0xacc0b9872c8093 0x464216802680b3 0x52c03985db0432 0x107c09780fd0242)) (q (w 0x11140a9816d0272 0x116c01f8284804f 0x59c07e8121013e 0x250422280270c5e) (w 0x76411b838d00da 0x1640c9841b034e 0x12440b682cf0bc2 0x9e00180bb0092)))) (q (q (q (w 0x12401382a700b1 0x62c06c84e4804f 0x15a43f288910b46 0x44412f85610fd2) (w 0x1aec44287e30942 0x1fb405d849103fe 0x9e406c836e807f 0x1f8c024c369017e)) (q (w 0xadc1d58aac80cb 0xbb418487db099e 0x44405d844313ea 0x1114234833500ca) (w 0x240a036c1130366 0x122c039806d0292 0x4da036c11108d2 0x242c03640b78b46))) (q (q (w 0x7c459640c58fc6 0xfc3f384cf0a8a 0x1ae436e80650986 0x2ec22287db078a) (w 0x1f5c03680c508c2 0x52c12d403f8fd2 0xcd426880d70226 0x31416f825f007e)) (q (w 0x26b43f1806d0222 0x4340c6403f80ca 0xfc2b7864a818b 0x52c481403f80ca) (w 0xfc27481b301ae 0xd6c062806481b3 0x6cc27480d9053a 0x58c26740c5807e))))) (q (q (q (q (w 0x1b403287e3018a 0xd1a01fc03f064a 0x125c12740658176 0x1b63a7875d0eae) (w 0x98a022c045025d 0x262429540c591ce 0x5240a588ea81b3 0x132c11f86328233)) (q (w 0x212c1f98000825f 0x64c282856b0ae6 0xc3f1812f0492 0x154c01341378ff2) (w 0x159c42783cb02da 0x181c16d40278922 0x15842b4854b109e 0x9c00083f31096))) (q (q (w 0xad40f281371036 0x1ae4304868d0272 0xd4403a831307de 0x137c09788ff0492) (w 0x14143fc87e309c6 0x58e0c9879f0006 0x213c2408a710e41 0x212c2b085690a96)) (q (w 0x206c013800107e6 0x4e415a81e5026e 0x1d421686b90c12 0x138c17184df06a2) (w 0x1f8c09782490a0a 0x12440c987f90006 0xb9c17488ff0946 0xc481402782c6)))) (q (q (q (w 0x27c015808106ba 0x15bc16d412f93ba 0x15ac33f81f1025e 0x27c4ee81910f2a) (w 0xe8a015c0db0056 0x2aaa048c091116e 0x55a097c4150826 0xe1405480d50d3e)) (q (w 0x2460138090826f 0x2aaa0abc40f0615 0x64e17281638ad6 0x131406a824913a5) (w 0x6ce33f866f11d6 0xee20ecc06315ed 0x255411941e5882a 0xb941a683f88433))) (q (q (w 0xc2c1dc81aa849f 0x104420a85650ade 0x3b41c280a905c2 0x6ae0018017079e) (w 0x5c1e780ed026d 0x111403141378006 0xc2c351842904b7 0x5c0d58233026e)) (q (w 0xf3c07683850152 0x240a09bc00301b6 0x4441ab856f0366 0x36c1e783850152) (w 0x4b20d5c1130006 0x354442806303e6 0x6440c6813b0b46 0x2a418d81e11206)))))) (q (q (q (q (q (w 0x44c00180db070a 0xe0440142338866 0x7cc067876684bf 0x4ec2d1806304be) (w 0x221418586af099e 0x33e17a86f101aa 0x25ac0d081d306f1 0x1abc067823d04ee)) (q (w 0x33e06a88e50616 0x1f7c3b884970379 0x237c06787e90e6e 0x2a42b9830b0002) (w 0x59c0bd856f070a 0x1594119809f00e6 0xcd400183cf01da 0x6ac219843705de))) (q (q (w 0x159455540cf826e 0x33c17284150826 0x64423b40cf8ad6 0x36c1aa8359048a) (w 0x9c06781050202 0x27c0bc8166826f 0x414127836100e6 0x6ae09b80db019e)) (q (w 0x23ac1b982210a4d 0x15cc00081670102 0xec0bc83850152 0x64424380ed0576) (w 0x4dc33f80750c82 0x36c08081ab06ae 0xc0678105002e 0xe8a067c3850152)))) (q (q (q (w 0xe14054843703f2 0xf6a09bc491019e 0xe1405481570192 0xf3c0768137002e) (w 0x33c24684910006 0x84401d40c98056 0x14b41b880bf0276 0x240c08c81910cfe)) (q (w 0x409c80db160a 0x52c2b983850152 0x15ac26783a3074a 0x3240af80cf0ade) (w 0x11140ec40c98006 0x2a418586a30852 0x2bdc10c83cf070a 0xc2c3518429088a))) (q (q (w 0x3240898101002e 0xe1405485650ade 0xc06d83cf01da 0x10dc0ab80168193) (w 0x2a4064813785da 0xc1e780ed070a 0xb842b7830c8193 0x10dc06d80c907f2)) (q (w 0xfd4348415f8066 0x221447281f304ea 0x4ec0f085a301aa 0x63433781a107ee) (w 0x36c0768b051206 0x406487970006 0x15bc1c280a90ae6 0xb3c0bc86c08357))))) (q (q (q (q (w 0x22da0ecc28b15d6 0x9d411e81df063e 0x88411381d90592 0x354472856b099e) (w 0x76601383850152 0x16fc055816108d9 0x178c19685a30052 0x984071854d0166)) (q (w 0x22141d2856b03b2 0x190417a86f101aa 0x41c280a900ea 0xe941ed849106e2) (w 0x3a2014c3850152 0x28ec0148883020a 0xe14054837100c6 0x15941d183a50f2e))) (q (q (w 0x57c2b9856f013e 0x3b400180c9019e 0xfe420a81928053 0x44c031c56511f6) (w 0x32406d80290356 0xdec2b281628053 0xa40e4841305ca 0x59a014c0db0192)) (q (w 0x5b449f40ab890e 0x280a04fc09f0052 0x41408981750322 0xd8416f8377049e) (w 0x36c1cf816700e6 0x1ce2b5802902da 0xcc18682e107f1 0xe8a059c0db086e)))) (q (q (q (w 0x15bc03980b30056 0xac09b83a280e7 0xf3c07683850152 0xe7c055402b8006) (w 0xa40b680730056 0xc7c45b81208057 0xe140548b050366 0x15bc26780bb079e)) (q (w 0xa4015856b013e 0x1ce01380db0006 0x9c1df81e5116d 0x10a42228af702b6) (w 0x40408983cf002e 0x2a418586a300e6 0x15bc00180ed070a 0x1ce014802b0aca))) (q (q (w 0xeec0a6812f0121 0x15ac06d810502b6 0x59c1cc83970aca 0xa40b6802b0736) (w 0x36c039806300e6 0x19fc0d0838e8053 0x2bfa015c9030cde 0x18e1af8075016a)) (q (w 0x3a039c02705d5 0x9c004400f804e 0x24601381268013 0x264a04fc02715f1) (w 0x9c1b740ab804e 0x2d601381888167 0x4ca064c02704f9 0x9c23b40cf804e))))))) (q (q (q (q (q (q (w 0x4be01384be824f 0x32099c0270c4d 0x9c024400d804e 0x12612483f2804f) (w 0x11b209bc0f7028d 0x3ec1e841478272 0x8741a58337070e 0x1abc35184b30752)) (q (w 0xa4487415f8616 0xb5427b41639466 0x159c3e082c30342 0xb5c1688563101a) (w 0xb5c168899a82eb 0xc4a0c4c2c305aa 0x15bc4028193939e 0xb4c1688189101a))) (q (q (w 0x6260ba880f0586 0x64e16982d10325 0x6262b981890f81 0x540c481931009) (w 0x5d63f78175101e 0x5d60ba80030fb1 0x62627882a10b29 0x64e2b481550011)) (q (w 0x1ffa0d5c4590559 0x1d5c40187fb01ca 0x72600a80a90fae 0xab41b884970845) (w 0xc2b3838c83b3 0x796001838c83bf 0x7ce0018af5059d 0x15342ee8a0b0c6d)))) (q (q (q (w 0x15440f6820683f3 0x1e401e89750452 0x334133826d0482 0x178c2d1858f0b22) (w 0xd8c25084b103f2 0x186449a86fd0dea 0x1ae435e88df0122 0x1f5c22283c50d86)) (q (w 0x10643b987f70f26 0x1ce405487ff0756 0x117c3fe875702f6 0x7242b68505037e) (w 0x5b400a81df02f2 0x794001857103e6 0x7f201ec1750dee 0xfc4181821f00ce))) (q (q (w 0x17742ef81d5149e 0x28b42eb8155045e 0x7242b68505007a 0x5b40bd81790792) (w 0x2a41c2857103e6 0x1bdc00181e503be 0x1ff418a8056807b 0x3942b48523042a)) (q (w 0x200c0e4887d052a 0x5ec22d87930fae 0x1ae40bc8757070a 0x26041e586bb110a) (w 0x1ffc0b680a91056 0x1bdc01e81f303be 0x5d400a8003071a 0x244c178841880af))))) (q (q (q (q (w 0x10e404883630ae2 0xbb41e783d70be6 0x164c00d8379027a 0x15b43fe8467067e) (w 0x1ae449a86a900ae 0x116c4c081410796 0x7cc3b9816d02f6 0x1e4c3fb86f71056)) (q (w 0xe1400a838d0ffe 0xf40ef80030152 0x1134204403d82ea 0xe3202bc75708b6) (w 0x1062033c00315ea 0x19f40b6817b00ae 0x2a41c289d10ae2 0x1f5c1c6801703be))) (q (q (w 0x106202bc003002a 0x15c28240798ae2 0x15e01e80670006 0xa5407b85b100f1) (w 0x141433e875700de 0x5c03380571006 0x1f5c0ef87ff071a 0xf60018015007a)) (q (w 0xe34464817903e5 0x1bc2d840578006 0xf6411f818080cf 0x15c40e4821109a6) (w 0x15c01e838d03be 0x200a01ec00302da 0xa2c0ef87ff00ce 0x7cc37b801701ee)))) (q (q (q (w 0x15c3ab87d7007a 0xe342b88419002a 0xaa428240158006 0xe3401e81f3002a) (w 0x142c10a40158006 0x15e2d1813a807b 0x5fc0c287290f51 0x1e6459882c80cf)) (q (w 0x2092054c0150681 0xc2a066c01508f6 0x5403a413d802a 0x55600a82f48283) (w 0x11340ed41818d72 0x72600a8370837f 0x2ce0a4810d0165 0x52405c89730575))) (q (q (w 0x75600a80b31062 0x1f2425584c30905 0x199449488610002 0x5dc22d41df802a) (w 0xcd407e83db03be 0x7542458491091e 0x5de00a82470292 0x1c10889cd0315)) (q (w 0x5b40a482470016 0x6040d7417782ee 0x91c0a4848b0922 0x5dc05988691062) (w 0x5b444a88e08167 0x3a415640b38166 0x122c248827102ef 0x2cc12981490192)))))) (q (q (q (q (q (w 0x26a2064c015048e 0x2ce05980c902da 0x24a2064c0150591 0xd3a0eac0db0292) (w 0x15bc42d41df8102 0x1fa42b587c906ba 0x75400081df0006 0x1243f441d5802a)) (q (w 0x218405980010006 0x1ffc0a481d50cca 0x1fa2024c573002a 0x3f431741d58006) (w 0x1d6a0f2c14903bf 0xb2414582cf045e 0x9240a4816501da 0x2cc3ff80030fd2))) (q (q (w 0x4d404f41ed802a 0x21a4094897307e2 0x20840a4828b052a 0x1fa40f287670092) (w 0x27e00a87490006 0x20422d83f100f9 0x9cc05c86631062 0x1244108149013e)) (q (w 0x2cc06a88e50ffe 0x5400187e903ca 0x1d2203ec1ed02f6 0x1f40b6816f0aa6) (w 0x7943b381490f0a 0x198c04f82c880fb 0x5240058007014e 0xc3f482490092)))) (q (q (q (w 0x5403e80b30ffe 0xe542b48966813f 0x59407680db04ee 0x1240a4800b02f6) (w 0x1fa412480d511ca 0x405987ff0006 0x12600a809f00fa 0x77a03ec18104c5)) (q (w 0x13ec3a4409f8372 0xd2206dc78502e6 0xab403081f1076a 0xd7410e83db0802) (w 0x20405280010712 0x213427d857d0e92 0x18600a885b070a 0x20fa052c0150559))) (q (q (w 0x1243ff813900c2 0x3f406d809f0f0a 0x1fa441881df14a2 0xc140bb40618006) (w 0x184210846b002a 0x4e407e883f01b6 0x5404f81df0092 0x3a4155813080c3)) (q (w 0x5423540db888a 0xbd40af812a81d3 0x1ec421080db03b2 0x1e1409c883f109a) (w 0xb3206dc0151042 0x54418582ed0d1e 0x37c41f807b0886 0x10b400a88210092))))) (q (q (q (q (w 0x5a404080db1062 0x34c09c80fd02f2 0x1fa40ef80490ffe 0x186030809f0006) (w 0x1ee46088e103fd 0xe540fd8277023e 0x1843b380010ade 0x195417a86b90492)) (q (w 0x5402487e900ea 0x42a04fc0030ae6 0x7bc21840db8ad6 0xd7413b84f703ce) (w 0x2041ca8291051a 0x24a40b580010976 0x1d9c061823d01ba 0xbb442d82c700c2))) (q (q (w 0x1d432a87e90886 0x291c06d8313114e 0x37600a809f04ae 0x168c002821110d1) (w 0x1843b380dd0316 0x36c3f482c7088a 0x27e00a809f04ae 0x20c04382230305)) (q (w 0x15ac43080370c1e 0x9dc14884fb0e92 0x216c426839504ea 0x540ba80f704ca) (w 0x20c2b980008107 0x190441880610ece 0x5404f80750caa 0x1ea000c56f03aa)))) (q (q (q (w 0x1ae4030807592e6 0x124000810d05ea 0x9442524001802a 0x1e1441f807500f6) (w 0x544b981d880eb 0x1ae435780748107 0x43400a82f50616 0x43c288e10106)) (q (w 0x63ff80610092 0x18600a81a1026d 0x9d203ac0150425 0x5413b4083802a) (w 0x27e0ba81e8810f 0x1c8206dc01505ed 0x5406a40dd802a 0x42e00a82fc81ab))) (q (q (w 0x7da095c1750bf9 0x5d416e413182ea 0x5460ba8668826b 0x19d20b5c1751225) (w 0x5d430f416f82ea 0x6060ba85f282ef 0x12da0c1c17508fd 0x5419d418b82ea)) (q (w 0x7560ba89ba8373 0xe720efc015071d 0x540c341e5802a 0x1de00a8076830f) (w 0xd7a0f4c1750aa9 0x5d435341ed802a 0x5160ba814483e7 0x7de0ba80150819)))))))) (q (q (q (q (q (q (q (w 0x10fa0fcc0150869 0x542e441ff802a 0x84e00a860c840f 0xda10ac1750bd1) (w 0x542544037802a 0x8760ba83648433 0x12e210fc0150955 0x5415d4223802a)) (q (w 0x8be00a84c68453 0x26a116c0150459 0x5407f409b802a 0x1600a800481ff) (w 0x1372119c015078d 0x38a11ec175002a 0x5427540e3802a 0x54094423f82ea))) (q (q (w 0x5d400a80348253 0x16e00a805a806b 0xaa0bac01508f5 0x5408a402b802a) (w 0x18e00a8062822b 0x6ca06cc01501b1 0x540ab41b3802a 0x1a600a806882af)) (q (w 0x14aa122c0150a3d 0x540364247802a 0x93e00a850080db 0x141a128c01512f5) (w 0x542894253802a 0x19600a806484bf 0x4da0fac01503e9 0x540af4137802a)))) (q (q (q (w 0x6ae00a81aa82bf 0x1ea00ac01503b1 0x2dc06441d99106 0xc12a40b781b6) (w 0x99600182b084c7 0x1352057c173015d 0xa42474267849a 0x9b61ab814b04fe)) (q (w 0x9c63f481bd0e6d 0x5aa13ac1110915 0x9ac10e42778302 0x87607c84250306) (w 0x153c28e81510db1 0x72e14d82610396 0x32409e858d09ad 0x9f614a80f7000a))) (q (q (w 0x1d6213fc3431235 0x2b7214ec825052a 0xd41274237846e 0xa8632487e8806b) (w 0x1f2154c4450391 0x1a3c1d3839106ce 0x24c434242ad827a 0x4e411e42b1852e)) (q (w 0xf64076816702a6 0x19dc1318217011e 0x1302047c7730efa 0x43412b89bf089e) (w 0xb3c0ee808f0016 0x143a185a3046a 0x25a43c482970562 0x2ec0b8816d02b6))))) (q (q (q (q (w 0x3b4231400b8006 0x19543b98273011f 0x2c3c482950282 0xc05d817102da) (w 0x19540d080828017 0x54c2b781410f02 0x13ec14a80ed0ae6 0x2ec0b8815b0f12)) (q (w 0x54a005c00b0006 0xcf439641dd8de6 0x56c0b8816d0016 0x2c01c815a8017) (w 0xdc0d081c28017 0x4cc02280088073 0x237c1424045820e 0x1ce1808072820f))) (q (q (w 0xe8400882570885 0x4608288d505fe 0x8f60b681a700b1 0x1e00380eb0089) (w 0x19bc339822707fd 0x15bc00884cf04f2 0x1c05385650ad6 0x2ec1f5823d02a6)) (q (w 0x1ac04081050006 0x2c35b816d11aa 0x4621688ea800f 0x3c33e82a7138d) (w 0xbfc008400f81a6 0x1adc09c88d500d6 0x4cc20d80088023 0x4140078011014e)))) (q (q (q (w 0x2ec35b88d500d6 0x1c0b6800b0006 0x1c740078120800f 0x23540358105000e) (w 0x1e0b6800b0d6e 0x95421680bf0299 0xa5c007818d11d6 0x41400180bb000e)) (q (w 0x4e40b688d500d6 0x11e2003c00b0d6e 0x168c06d40098442 0x3e09c84a68017) (w 0x36006817d0641 0x5cc3a381710eca 0x57c08340118f06 0x59440f8139027a))) (q (q (w 0x4433f80fd09f6 0xa4c42487ad11f2 0x125c00380030fce 0x5c43b2829f107a) (w 0x1e0c0b681730e8e 0x11619e83208023 0x1d1c008844b10ca 0x1c149878302e6)) (q (w 0x125c03e801182da 0x3ec41740a7907a 0x54c51b823f15b2 0x5a4084881f0102) (w 0x19fc06180fd09f6 0x12941e78403001a 0xc5c09e86af0cda 0x1f9c42487ad014e)))))) (q (q (q (q (q (w 0x50c22288f90006 0x5e414f883d0ffa 0x1e0c24b80a50f06 0x5e4008829f107a) (w 0x5e411b8320801b 0x440e483b710c2 0xa6a006c00d0e8e 0xaac293822113fe)) (q (w 0x30e1ea8320817f 0x1ae03580df0cfd 0x1aa061c1790185 0x235456c86b7005e) (w 0x30c432844b105e 0x4c2017c44502f2 0xbc006406b88aa 0xbe09c8228801b))) (q (q (w 0xcd404384ef10e5 0xf3c24680ed0b2a 0x30e144814b124e 0x1e0c176849b0315) (w 0x11d442481130882 0xfc4086843c81a7 0x30c069867f01b7 0x4f434787fd0492)) (q (w 0x50432a810b12f2 0xeac008807d0922 0x2164430881f004e 0x15c42b3857309a6) (w 0x114c22280030fce 0x343b2898708ae 0x81c00988608187 0x81c2b3886081a7)))) (q (q (q (w 0x207c061801101bf 0x15cc40f40c38ae6 0x1e0a06fc01101be 0x218440f83ab014e) (w 0x343b284590f4e 0x29e2b980c301be 0x7a2022c17b0089 0x7b413087fd03ce)) (q (w 0x6f4113845308ae 0x1143a383b70666 0x218400687650022 0x54c42c81a10aca) (w 0x1bc435c87e7014e 0x116001856f02aa 0x34008898701a5 0x1eaa061c045103e))) (q (q (w 0x7ec043811f040e 0x216401381a10492 0xc3f38011099e 0x207c2dc800d0eca) (w 0x50432a87fd0186 0x34e0538153008a 0x142407182250dd9 0xa2c148828d0bae)) (q (w 0x9d4076824904e6 0x2a8c33f814b008e 0xf2c222849101b6 0x4c43083c50756) (w 0x25e432a80d309ce 0x42c0a086b90d1e 0x21243d68155027a 0x1d9400187e70022))))) (q (q (q (q (w 0x11440f85b9001a 0x1ff406180a702a6 0x11142948860808f 0x207c00880a50796) (w 0x11602281550d72 0xc8402284970f05 0xae2022c047107a 0x4ac3fe813f03de)) (q (w 0x42c18c81f311d2 0x1eb40c381ff014a 0x29c0a980111092 0x1144328459052a) (w 0x1f9c07780f30f06 0x11e00687650006 0x1c342d5825d0191 0x144409240a782a2))) (q (q (w 0x29c18c831d03b6 0x116414a80a783fe 0x1d940228865008e 0x4400187e7001a) (w 0x1e0c24d84991092 0x1144328459000a 0xc3f3800d0eca 0x1144328459014a)) (q (w 0x30e008800d0eca 0x1d9402281ab10c9 0x1892064c011001a 0x185c4748123029e) (w 0x1ff413986530c9a 0x1e0c02380c30192 0x114432829508b2 0xc3f3800d0eca)))) (q (q (q (w 0x6c0ef400d8022 0x17c10f40118032 0x124403e401980ba 0x714349816a8037) (w 0x11e34f80d4808b 0x17640e820710b5 0x42c4bc82a10339 0x30e1d981c880bf)) (q (w 0xce40c1850d02dd 0xeac27883df07a6 0xbcc03f81031286 0x4f4351868f00ce) (w 0x32626280d513ce 0x91a069c90d00c9 0x9ec0ab40df81e2 0x3be22581f681d7))) (q (q (w 0x1f943f081f70fd9 0x21941d5822281e7 0x2094421886910be 0x1fc179809481fb) (w 0x210c434885f0756 0x6bc4124095904a 0x4ac36441038796 0xff442a41078992)) (q (w 0x48e5748592823f 0x21a2092c56d02a5 0x18da081c1af0206 0x54a095c4d909b6) (w 0x114403541338ae2 0x1144098406b8de2 0xeac10383cb0a4a 0x80c2a0413f8256))))))) (q (q (q (q (q (q (w 0x1244143414f83d6 0x55e1e283cb088a 0x112c01883c510b5 0x81c035807682bf) (w 0xdac098406b82aa 0x16c195407785b2 0x1bc202dc3210f46 0x1fc2098c12b06a2)) (q (w 0x2554177416f8506 0x60e12d820682fb 0x29bc1dc83cf1535 0x2aac1bf85e2830f) (w 0x16442ca85a3079e 0x11041f48072831b 0xb144124073887a 0x6ae13e8756833b))) (q (q (w 0x65c28482ed08e1 0x1ce403a83c30dca 0xb6a0cbc7ff0f9a 0x69c19541c5834e) (w 0xec403b807c83b7 0x1fa448680f280ef 0x41e0c2810683bf 0x9c2061c4550185)) (q (w 0xc5417d41858922 0x1ff43fd8253039a 0xd417c809e839b 0x94c287824b0482) (w 0x1fdc0d0851b010e 0x1ff43eb87fb0f26 0xd606a89e711ca 0x1de0aa86f100ed)))) (q (q (q (w 0x209414e819d0079 0x1fc201ec821103a 0x11c3fd87f50b9e 0x1d5c09b8802808f) (w 0x4e438a409f8342 0x6763ce8aea826f 0x1fea0f5c57302a5 0xa2c04181a10ade)) (q (w 0x7ac0a08655033a 0x7ac23684fb01da 0x20e2b5800d026e 0x5940b3802906e9) (w 0x7ce2b287fe826f 0x26740898989085e 0x11b439c811905fe 0x15cc0a9813d11be))) (q (q (w 0x3404181370272 0x9240cc41378ad6 0x7fe54181648333 0x23e124808f010d) (w 0x1fec401851903e5 0x15fc076803483e7 0x204008849302d2 0x1ffc01b81bd06da)) (q (w 0xc540f980130f9a 0x146c3fd899b09da 0x5541c2800308be 0x279c320813d11be) (w 0x1ce43fa87f701aa 0x50430481530332 0x15ac2b9800d0ade 0xf8209bc1370106))))) (q (q (q (q (w 0x59c0b482790052 0x20401c84788053 0x15cc0a985650052 0x5043208003099e) (w 0xe609b856b0106 0xf3424180e104c5 0xe62b780388107 0x944040814702cd)) (q (w 0x612070c1410c82 0xc0a48ab70e2a 0x86c1d281be826f 0xcc08987550746) (w 0x240c17f899d0146 0xce1368003026e 0x133401f808303bd 0x237c0198335043e))) (q (q (w 0x13400684cf027a 0xc2b5857302a6 0xce01c85650ade 0x63c0ea814504cd) (w 0x15142a8834504be 0x1e3c3f084cd049e 0x68c0cd810b0e3e 0x13ec39b40a38fca)) (q (w 0x3cc3f68a3b0d8a 0xc3f287e90106 0x54c02680e10146 0x15ac00684cf0ae6) (w 0x1f7c3eb81550de2 0x15942b780030fd2 0x1e52019c0390066 0x1ac222880307aa)))) (q (q (q (w 0x1fec3ff824702de 0x116a01cc7f70fe2 0x28e07f807d057a 0x3ce34887110cf5) (w 0xf2c179812b0545 0x3fe22484470756 0x124339871d0ecd 0x19bc089837c8093)) (q (w 0x4de10384451262 0xaac337841b05b5 0x4dc0d88079112a 0xeac1e584910086) (w 0xcc41ca81a1040e 0xe4047856d02a6 0x4f40a088df0caa 0xe601985350006))) (q (q (w 0x10c00dc45b0035 0x158401c4137931a 0x51643e82468073 0x1fc43ff892b0795) (w 0x5260d08160828f 0x54c0a3808f085a 0x195409e88df0ada 0xe601980390282)) (q (w 0xc3fa896b011d 0xe20a3c1410caa 0x1c4408c40398ac2 0x15a401c416182ca) (w 0x6840b081528073 0x200c0a28519020a 0x1d420c2c7fb0ffe 0xf3c072820701ce)))))) (q (q (q (q (q (w 0x6cc33786730f36 0x54c02580f30d62 0x50430481850332 0xe400680d513ce) (w 0x10ac23940e78066 0x37c2ba804b01e7 0xcc01c89b501ce 0x119c04088d481cf)) (q (w 0x1fd43f8816f028a 0x124c06181b6830b 0x2094262850b092a 0x207440c88171042) (w 0x7820cdc0d513ce 0x71c337867b01ca 0x39408681fe81cb 0x3960508207088a))) (q (q (w 0x28407280010ce5 0x39621589148143 0x54c051819b0142 0x1a3c21081850332) (w 0x340a08609027a 0x12f4064805c8143 0x14407e82490896 0x28410d805f01be)) (q (w 0x2584006800301ce 0x14601c803301aa 0x10b41d980190195 0x2440e480a506c6) (w 0x168c1e78383088a 0x13140d285910b2a 0x1e644108249011e 0x19543f8881d1032)))) (q (q (q (w 0x6606a89610282 0x2862dc83bd0705 0x168c0f2812307c5 0x4d4349870b0142) (w 0x1a5c0c3831102d6 0x5bc1e584450816 0x1fdc3ff845f048e 0x258409e88df0d1e)) (q (w 0x1084085871f01aa 0x13144d583828143 0x12c0d9866f079e 0x16a051c6b11262) (w 0x28c4aa82ef05da 0x81c1d5844507aa 0x19ca02dc0d512c2 0x1ac402d800101ca))) (q (q (w 0x284124819902a6 0x1440a086090032 0x660198039001a 0x54c02589b501e5) (w 0x9240cc84bd00b7 0x25840a086090fe2 0x4407540a381aa 0x112410e826b0686)) (q (w 0xbcc4a1804f0796 0x1fec3ff824702de 0x4f446f868f0fee 0x4606a89e700ce) (w 0x88404084e10395 0xa2c09c82cf02ce 0x112410e8273085a 0xeac09583cb0816))))) (q (q (q (q (w 0x4f446f868f040e 0x55437881410caa 0x1be402580488193 0x54c06481ad00be) (w 0x28c03380110332 0x1442dc80190436 0x4f4351800d0006 0x3544f381410c12)) (q (w 0x462008c0390066 0x61422286b7041e 0x66123814501be 0x1824028c1990265) (w 0x4400c80a38282 0xe4006813d0d1e 0x65c0a940198066 0x59c367898d0102))) (q (q (w 0x7d4498811911d6 0x190409e868f1546 0x1fc40aa86f10282 0x32405f80d88193) (w 0x1ffc123816f088a 0x3205fc1550de2 0x2fc0a0860900a2 0x4401c80330032)) (q (w 0x662b381528023 0x24c436786b10231 0x124414c81e480a3 0x2fe0e4807d0b76) (w 0x16ec34b855d02d5 0x25840e4807d0816 0x326085871f01aa 0x1ce429f823903c5)))) (q (q (q (w 0x3241d283ad070e 0x54c28d899b0a12 0x279c001847500a2 0x1fdc085871f01aa) (w 0x237c292845f0ff6 0x1612028c421027a 0x7d41d2838b0012 0x54c28d899b0a12)) (q (w 0xcfc29f854d0ace 0x3400180510fea 0x3544f381410c82 0x1fec3f8810b0e3e) (w 0x1fd2004c80308be 0x6e40a980ed02c2 0x86c07884070062 0x1fc43fd88030012))) (q (q (w 0x2609e86a3001a 0x3400481990031 0x158c00981410c12 0x2600880390066) (w 0x460ab80ff0435 0x7dc228807702d5 0x13cc26486230186 0x142c2b681530342)) (q (w 0x207440c8821104a 0x279c29a80090066 0x42405c403181aa 0x57c103845b01da) (w 0x237c351844b02ea 0x9458c4039827a 0x4dc0ab80b30ce6 0x85a012c13d11be))))))))) (q (q (q (q (q (q (q (q (w 0x7640008051820a 0x2354544832680ef 0x220416d8ae1020a 0x1dc103813f088a) (w 0x237c29a8033004a 0x15b40aa86f1027a 0x10140468276804b 0x5bc1d380f901f6)) (q (w 0x19c02e811f00fe 0x112c0ba810302be 0x279c0aa87130d46 0x4f446f852501aa) (w 0x174012821a80bb 0x24019856d02a6 0x4411540258062 0x1bc4347853507f6))) (q (q (w 0xf2c1d5880302aa 0x21a43c4813d11be 0xc4012809b10be 0x2742008c0090066) (w 0x96041808903ae 0x15842b480090022 0x28e424884268023 0x133c09784ff020a)) (q (w 0x2092018c0270222 0x207440c882101de 0xe402e815280cf 0x1c3c11080628073) (w 0x69c33e8ae102a6 0x26c0968af70006 0x86c00180670072 0x1407b80a68073)))) (q (q (q (w 0x1ddc3ac829d0932 0x112c22d83b115c2 0x208441280cd0656 0x4f446f81031032) (w 0x23e44c6867280bb 0x342033c45b0756 0x111401d867d054e 0x11b2033c0670392)) (q (w 0x81c3ff80b9005e 0x54c02e806715ee 0x124415f80390ae2 0x237c018821b0206) (w 0x26d40068003027a 0xcc4da826302b2 0x215a017c0090022 0xfec00a845b15c2))) (q (q (w 0x1fc440b832b0eee 0x3041028968802b 0x1114163805112da 0x3403b8015040e) (w 0x45201cc13d11be 0x40c00a88c10756 0x4f446f80390436 0x8440ca8024802b)) (q (w 0xbc00a40518106 0x2400880510066 0xbe02089c0802b 0x159c3ac806102a5) (w 0x209440e832b046e 0x9c0a086550436 0x4c2b184cf0006 0x1760d080e08083))))) (q (q (q (q (w 0x159c3ca82db02a6 0xf3c1f04067846e 0x1040338af704b2 0x86c4da813d0d46) (w 0x4c0068003004e 0x382020c563099e 0x1de00187f10662 0x11b203fc87d0489)) (q (w 0x54c03f80e10292 0x158c03380130ace 0x4400a800d0082 0x64a004c0090066) (w 0x1ac08e87ed0156 0x24c43f282a51206 0x1fa429a87e10ad2 0x15a43f240118006))) (q (q (w 0x1bc4008821b01fe 0x55409b868f11be 0x14d43ed8065027a 0x2401989f90fd2) (w 0x1dc2008c4750006 0x1f5c00887df07f6 0xc004803313f2 0x60c03587ec8023)) (q (w 0x1f943f480158fc2 0x27e400885690006 0xc00480330fb6 0x63a008c5610a6a) (w 0x54412181c1029e 0x30c28c818901c6 0x1fb40698a3b0a16 0x1fa4016878f0fc2)))) (q (q (q (w 0x102c06a896113ce 0x42c38f869700ca 0x29fa020c9f900fa 0x1f94266804107aa) (w 0x106001802d001a 0x28ec5518a891205 0x196001806501a6 0x10403283dd14fd)) (q (w 0x106001802d136a 0x1043ef82050ee1 0x1fa400687db0fae 0x9340c040418006) (w 0x13c40b581890042 0x1a5c4868a3b09e6 0x1f40e480bf0816 0x279c016878f0fc2))) (q (q (w 0x237c29280d512c2 0x9fc3f287ed027a 0x1f6c085871f099a 0x26340498a668043) (w 0xe941d687370472 0x28ec03940658006 0x1940e48021121a 0x343ed89b502ba)) (q (w 0x860018013005a 0x1f7c19f866d0ee1 0x4f43578021005b 0x343ed87d70082) (w 0xc01980090022 0x86c01f80388043 0x27e402887ed02ea 0x126c02240398006)))))) (q (q (q (q (q (w 0x1dc417981af0932 0x11d401f821b121a 0x149435187e50fc2 0x1fb42b1813d11be) (w 0xc3ed80390026 0x1f5c09e86af005a 0x84001800d0fb6 0x2601980090022)) (q (w 0x1b2008c01d00f5 0x220200ec21b089a 0x10ba010c44502c6 0xb63ff873910fa) (w 0x27b43c5857b0c1d 0x1904262857302a6 0x1c7c06a89e70282 0x228c0e440338216))) (q (q (w 0x27d2010c0210073 0x433983cf0226 0x8426280330b2a 0x3544b0800d0ade) (w 0x237c016824904da 0x5e40bd856b027a 0x15bc45140218012 0x2aac2d18591098a)) (q (w 0x2bdc0e480a50922 0xb41248021021e 0x240bd8179001a 0x3544b0813d11be) (w 0x7c04340218ad6 0x6844cd81cd0b1a 0x1c2c33c8a9307c6 0x1fec22f81eb0d2a)))) (q (q (q (w 0x115c0b1813502ee 0x102c24d84451312 0xedc0de842f037e 0x1ffc3ab87390ee6) (w 0x4f446f83850fee 0x25844f381410caa 0x7e2dc847501aa 0x36c21c83cf0365)) (q (w 0x73c1878091019e 0x15bc296813911de 0xe2020c26d03d6 0x1244555403980f2) (w 0x16444b985a3014a 0x15bc01c84c50066 0x7c1248041021e 0x5ec0bc800d0042))) (q (q (w 0x15ac06a89610012 0x50c29681ea803f 0x8603f896d12d2 0x1ffc49581bd0e71) (w 0x1e0445183fa8067 0x168c2c884c51076 0x25841a981630772 0xcc124801d01aa)) (q (w 0x7c00884450042 0x15ac006813d11be 0x46004817b02f2 0x16b4277828d03f5) (w 0x10ec1e7822f0b2a 0x62c09a82ed0e16 0x4fc3b5869108ae 0x4c44b688810086))))) (q (q (q (q (w 0x9241fd849b0ad2 0xb44b48af71106 0x237c347853510ae 0x1bc40a08655027a) (w 0x124406a896102aa 0x724222807d0816 0x2a94475401d88b6 0x126c0c580db05da)) (q (w 0x260406c804308ae 0x1fc449587570ee6 0x102c24885350fee 0x68403a401f888a) (w 0x1cc43c0808b044e 0x7a2010c7770f0a 0x115c13080630402 0x55437887590f9e))) (q (q (w 0x1e44043402d8816 0x8ba019c0ed0226 0xcc21e83cf065e 0x19542b680db02a6) (w 0xce02185690282 0x1ab44b980ff0071 0x14d423a80330436 0x12440aa86f111be)) (q (w 0x7c1248569088a 0x72409e868f003a 0x5e40bd845b00fa 0xe4a00fc0110012) (w 0xbbc01682ed0116 0xc2b6895502a6 0x111409e868f0a6a 0x86c0df806c805b)))) (q (q (q (w 0x7c4608723005a 0x72446f801d0ad2 0x116c0bc813d00fa 0x76008800902f6) (w 0x15c400fc3f302a5 0x6342628881005b 0x220c124820512da 0x5e40a2896910ae)) (q (w 0x72406a8961001a 0x116c00e807d0922 0xce008800902f6 0x634262802d1039) (w 0x1ddc12483fb102e 0x3544b0800d0fe2 0x116c00e807d0922 0xb6008800902f6))) (q (q (w 0x123201cc0a101b1 0x11f419a853d001e 0x126c22b81770cf2 0x131445987810ec6) (w 0x258409e868f031a 0x924205849101aa 0x164c176817c801f 0x106222877b1316)) (q (w 0x16542d183cf0705 0x6fc262820b0436 0x104102875d1076 0x1a3c01c8249001e) (w 0x3544b0813d11be 0x4ac0e4844500fa 0x65a01cc1550de2 0x1a3c2b88153013a))))))) (q (q (q (q (q (q (w 0x1bc40a08641027a 0x5e401c80a302aa 0x5ec22d801d001a 0xb401980110012) (w 0x2304051800e8067 0xb401987ff109a 0x1f40e4800d02f2 0x240bd845b003a)) (q (w 0x1543fd400f8022 0x463ab87391006 0x1e043c484f50a41 0x25b200ec7310e9e) (w 0x237c42b8af702ae 0x741fd813d0392 0x5ec22d81790022 0xb6007856b0012))) (q (q (w 0x1d9c3a488830251 0x5e40bd802d1042 0xb2a016c56b0012 0x2f407a817b0036) (w 0xc2b58569005a 0x129200dc00f0012 0x9c22e896d079e 0x1d32016c44515ee)) (q (w 0x10bc08f88a303ee 0x237c389802d0392 0x7409e81550d5e 0x6c26780030022) (w 0x3c004817b02f2 0x95402b80048023 0x43b3888310d2 0x133c00780030022)))) (q (q (q (w 0x600481790036 0x25a4102803112d9 0x215c43e8af71106 0x116c09e81c911be) (w 0xc0bc817b0ade 0x6c006800f0012 0xaa424e40018002 0x15bc0bd845b09f2)) (q (w 0x2400180bd099e 0x600780010036 0x159400040058ac2 0x1fc443e8128801f) (w 0x1dda008c7570e72 0x1d3c39889690252 0x9242b3801e8037 0x40098011001a))) (q (q (w 0x14004817902f6 0x9643ac401d801e 0x11b41f3401f8dd6 0x7c1e7848b0272) (w 0x72411680270436 0x4400d801d005a 0x1abc46f841d0922 0x34001813d0d46)) (q (w 0x5e4002800f099e 0x4009800902f6 0x23a000c0010ac6 0x182432a8199090a) (w 0x142c28d40058282 0x143ff87fb1006 0x1606a89e70006 0xacc3d183af0445))))) (q (q (q (q (w 0x7140ed83210eb6 0x1f0c3f8400f834e 0x463ff87fb1006 0x1f3c08381ef00c5) (w 0x252c31480a905f2 0x8cc06a89e70a16 0x6e0a086550342 0x41c05680fb0045)) (q (w 0x2341e084e107fe 0x20840d680c70e92 0x7632a81a10466 0x6c41280710e99) (w 0x4f43478141003a 0x41a00dc0d513ce 0x2341e0821901f6 0x1842858766803b))) (q (q (w 0x8e1188152803f 0x1fc439c87cd0651 0xb60d0808f004f 0x86403380f70ead) (w 0x1d92018c7f10ffa 0x27c070886500c2 0xce0a086550342 0x200a01cc281016d)) (q (w 0x10610d806f0356 0x8ea021c09702a5 0x25f40a940458412 0x15e0dd815280ab) (w 0x54a030c1d102a5 0x1240a94065834e 0x1ae0e281528093 0x54a025c04b02a5)))) (q (q (q (w 0xfb40a9400f801e 0x1be003829280db 0x1e0202cc67d00b1 0x19ca038c74502e6) (w 0x2b84195867b0f86 0x1ce4c6889511f2 0x1cc57b801d0079 0x279c008808f0466)) (q (w 0x50406a87130caa 0x1bc003816d02aa 0x6a00ec1a10002 0x5040138655011e) (w 0x1dda00dc1a10006 0x1ce39e802782e6 0x2c433981170cf5 0x204110854880eb))) (q (q (w 0x1d4080816900b2 0x684037807305e6 0xf92039c16d112a 0x2041108549004e) (w 0x1cc0a5816700b2 0x56c037816d0006 0x14d4000801d08b6 0x19ba00ec1250ad6)) (q (w 0x9e4c6889511f2 0x1ce3b181710f01 0x74039802700e1 0x6d200ec00102da) (w 0x1d6c195850b02aa 0x5b4570803b025a 0x18a203ac001000e 0x1a3c04a803d003e)))))) (q (q (q (q (q (w 0x1c4c32a869f13ce 0x50406a813d0d72 0x6a00fcaf702aa 0x1c0b6801f00ea) (w 0x37200dc00100de 0x20ec40e844b03a6 0x7400d885f10b6 0x14d4000806f024a)) (q (w 0x1e5200dc5610ad6 0x50432a8025011e 0x6c0b681a10026 0x9c039401d8002) (w 0xcf4092801d003f 0x9e00d800102da 0xf60b6806d0655 0xb2012c0130049))) (q (q (w 0x82016c1410caa 0x94016874502e6 0x19040b68027024a 0x4009856b0282) (w 0x7416d40278036 0x6c092816d067a 0x1294010401d8002 0x51c01689470ff6)) (q (w 0x9c092801d004a 0x50408586410d56 0x1bc0b680130ad6 0x46200dc01b0002) (w 0x59c0b487570202 0x13c17980810df2 0x763fd87ff0fe2 0x5a40308101055d)))) (q (q (q (w 0x8c02181dd00ae 0x142c03540218006 0x124096803b0b7a 0x56c22d811b00ca) (w 0x640fe81550042 0x12c00d81eb000e 0x142011c00102da 0x740f5801900b6)) (q (w 0x4f400c869f0d1e 0x1bc003802301aa 0x6c000816d03d6 0x15405a80208047) (w 0x56a010c04303ba 0x7ac0378021001e 0x40b680190046 0x10b4023400f8036))) (q (q (w 0x59c0b4813901da 0x17c1d580850102 0x640078051007a 0x8c09e868f000e) (w 0x40b681eb00de 0xa2007c01b0006 0x8604c80198006 0x133c01085650009)) (q (w 0x3402e801e8043 0x400d816d001e 0x3c401887fa803f 0x3544f3801f0022) (w 0x1bc003816d0042 0x7e00d800f0002 0x182420381990ff5 0xbfc09040218282))))) (q (q (q (q (w 0x5b4136815b112a 0x1ca011c01f0002 0x18a012c0670066 0x740f8805d0386) (w 0x1a7c347815b00ce 0xc01180d5027a 0x3c000806f02da 0x7600f801b001a)) (q (w 0x6604c84cf0031 0x66400280670081 0x6a2002c1410c12 0x64038816d00ba) (w 0x6c006800f000a 0x16000816d000e 0x25ac19f866d0f01 0xc00880e100ba))) (q (q (w 0x42c35580d513ce 0x3c0b6800500ee 0x74006800100de 0x1bc0b680250036) (w 0x6c006800f0002 0x13ec0408036800b 0x68401a80ed02d2 0x843fd87ff0fe2)) (q (w 0xc00980510332 0x140a086090c82 0x1bc00d800d001e 0x15a4002c00102da) (w 0x460998004801f 0x6a44c688f911d5 0x3a200cc16d112a 0x3b40b281391256)))) (q (q (q (w 0x1bc0b687f500d2 0x66407880410032 0x3400381410c12 0x6e0008011001e) (w 0x2a00cc0191299 0x2241f9813b04d2 0x2e003812d0076 0x2c11a802f0321)) (q (w 0xa3a005c16d131a 0x59c0b480450296 0x16411083730102 0x64070800b02b6) (w 0x26d412a81410c82 0x4008800d02da 0x142b180030ade 0x84a005c01b001e))) (q (q (w 0x1bc401816f1256 0x105c1378038803b 0xb3c145846d07e6 0x49c570823515ee) (w 0x7e07080d50d3e 0x153c0298a430851 0x53407684d90a2e 0xa6c130844b01ae)) (q (w 0x22e44e1816702d2 0x8841b98081018e 0x1bc0b6815b00b2 0x5fc0cf801f08b6) (w 0x190434f801d01c2 0x5540a080d50de2 0x5b42b785630016 0x3c006806f000e)))))))) (q (q (q (q (w 0x1400d80010022 0x6e2b780048017 0x3402881990031 0x18240b680050ac6) (w 0x44007800b0282 0xaac4c440198002 0x7e0cc8050803b 0x24ac0ce801d01b9)) (q (w 0x1c3ff87f10352 0x400580050ac6 0x182400f801b0032 0x3400585630282) (w 0x40b68011001e 0x11642574001800a 0xeb40bc87550fae 0x5ec39b856b0fb6))) (q (q (w 0xc00080bb0012 0x182410685fe800b 0x5410a80af03ce 0xab409e80630282) (w 0x7e428782270392 0x15a400987e50fd2 0xeb404580050fda 0x1f5c092856b0fb6)) (q (w 0x1cdc3b887e10f1e 0x240bc875502f6 0x400187e70176 0x36c183802a800b) (w 0x7b400b808309da 0x6fc3f684450536 0x994362842f044e 0x15940f587e9009a)))) (q (q (q (w 0x9b40aa86b90de2 0x5e43aa817b0e6e 0x43f280bb0012 0x1429a84cf0006) (w 0x1fa400987ec800f 0xfec05283b708b2 0x1f7c24b80030176 0x5ec39b8771000e)) (q (w 0x2ec00481790eaa 0x15bc00180010fae 0x6342c683e2800f 0x1c3434984cd1526) (w 0x5440b5803f0026 0x124424d80170fda 0x114c22b844d08b2 0x354094807d12c2))) (q (q (w 0x5e43aa87710fc2 0x1f6c1d680050a6a 0x240bd8737000e 0x11d400180010176) (w 0x158c0458af08017 0xc0a086410266 0x1f6c00287d70016 0x240bd8737000e)) (q (w 0x2e00180010176 0x50c24b80c50959 0x1f6c1d6800b0fbe 0x1dc439b8005000e) (w 0x1f5c05d800902f6 0x30002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h79 h94 h95 h96 h97 h111 h112 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2253970 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4062 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),Z2117,Z3331⟩,⟨Z300,(R (R Z1389 u95 95) u123 123),Z2307,Z3661⟩,⟨(R u79 Z543 79),Z1780,(R u119 Z2632 119),Z3837⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R Z2883 u55 55),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2170,Z3489⟩,⟨(R u79 Z343 79),(R u96 Z1426 96),(R u126 Z2363 126),Z3721⟩,⟨Z587,(R u98 Z1826 98),Z2678,Z3880⟩,⟨Z935,(R u119 Z2003 119),(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z173,Z4130,Z173,Z173⟩,Z1239,(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨Z405,(R u63 Z1568 63),(R u48 Z2461 48),Z3763⟩,⟨Z627,Z1867,(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨(R u18 Z971 18),Z2053,(R Z3092 u59 59),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1303 18),Z2257,Z3595⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1903 u97 97),(R u127 (R u119 Z2834 119) 127),Z3933⟩,⟨(R u82 Z1012 82),Z2083,(R u126 (R u94 Z3223 94) 126),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u34 Z2126 34),Z3339⟩,⟨Z307,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3682⟩,⟨Z548,Z1792,Z2647,Z3842⟩,⟨(R u82 (R u65 Z862 65) 82),Z1962,Z2920,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R Z2191 u59 59),Z3498⟩,⟨Z356,(R u96 Z1438 96),(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨Z598,(R u98 Z1836 98),Z2691,Z3884⟩,⟨Z941,(R u48 Z2016 48),Z2981,Z4005⟩⟩,⟨⟨⟨Z186,Z4143,Z186,Z186⟩,Z1248,(R u48 Z2228 48),Z3560⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1644 94) 96),Z2512,Z3774⟩,⟨(R u79 Z657 79),Z1875,(R u119 Z2738 119),Z3914⟩,⟨(R u18 Z983 18),(R Z2061 u112 112),Z3111,Z4026⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1343,Z2269,Z3620⟩,⟨Z472,(R u98 Z1742 98),Z2597,Z3813⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1911 34),(R u127 (R u119 Z2843 119) 127),Z3937⟩,⟨Z1027,Z2091,(R u63 Z3246 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4097,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1153 u55 55),(R u98 Z2145 98),Z3399⟩,⟨Z330,Z1402,Z2329,Z3688⟩,⟨(R u79 Z555 79),Z1799,Z2655,Z3854⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1216 96),Z2198,Z3506⟩,⟨Z378,Z1459,(R u48 Z2446 48),Z3741⟩,⟨Z614,(R u98 Z1841 98),Z2696,(R Z3896 u78 78)⟩,⟨Z953,(R u48 Z2025 48),Z2994,Z4009⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4147,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1259,(R u48 Z2235 48),Z3577⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1663 1) 34),(R Z2538 u97 97),Z3789⟩,⟨Z680,Z1886,Z2757,Z3921⟩,⟨(R u82 Z998 82),Z2065,(R (R Z3119 u123 123) u128 128),Z4030⟩⟩,⟨⟨(R u65 Z237 65),(R Z1363 u59 59),(R Z2274 u112 112),Z3637⟩,⟨Z516,Z1752,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u48 Z790 48),(R u98 Z1932 98),(R u127 (R u119 Z2850 119) 127),(R Z3944 u78 78)⟩,⟨Z1038,Z2103,(R u63 (R u48 Z3272 48) 63),(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4106,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1162 119),(R u98 Z2157 98),Z3439⟩,⟨(R u79 Z335 79),Z1414,(R u48 Z2342 48),Z3710⟩,⟨Z562,(R u34 Z1811 34),Z2665,Z3863⟩,⟨Z922,(R u119 Z1990 119),Z2948,Z3993⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u96 Z1228 96),(R (R Z2217 u111 111) u123 123),Z3538⟩,⟨Z401,(R (R Z1471 u30 30) u61 61),(R u48 Z2457 48),Z3758⟩,⟨Z618,Z1855,Z2707,(R Z3902 u93 93)⟩,⟨Z966,Z2040,Z3071,Z4013⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4153,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1286 u90 90) u93 93),(R u48 Z2242 48),Z3589⟩,⟨(R u65 Z446 65),(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u79 Z751 79),Z1894,(R u126 Z2781 126),Z3928⟩,⟨(R u82 Z1008 82),Z2074,(R Z3123 u128 128),Z4036⟩⟩,⟨⟨Z249,Z1370,(R Z2297 u61 61),Z3644⟩,⟨Z528,Z1766,(R u119 Z2621 119),Z3831⟩,⟨(R u96 (R u79 Z809 79) 96),(R u98 Z1942 98),Z2871,(R Z3950 u78 78)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z2112 u97 97),Z3321,(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4063 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R u34 Z2119 34),Z3333⟩,⟨Z303,(R (R Z1390 u95 95) u123 123),Z2309,Z3665⟩,⟨(R u79 Z544 79),Z1781,(R u119 Z2633 119),Z3839⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R Z2884 u55 55),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z113,Z4111,Z113,Z113⟩,Z1185,Z2172,Z3491⟩,⟨(R u79 Z344 79),(R u96 Z1427 96),(R (R Z2377 u78 78) u112 112),Z3722⟩,⟨Z588,(R u98 Z1827 98),Z2682,Z3881⟩,⟨Z936,(R Z2006 u111 111),Z2965,Z3998⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z406,(R u63 Z1571 63),Z2488,Z3764⟩,⟨Z628,Z1868,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u18 Z972 18),Z2056,(R Z3093 u59 59),Z4022⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1308 18),Z2258,Z3596⟩,⟨Z460,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R (R u79 Z772 79) u111 111),Z1905,(R u127 (R u119 Z2837 119) 127),Z3934⟩,⟨Z1021,Z2086,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,(R u34 Z2128 34),Z3341⟩,⟨Z310,Z1394,(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨(R u79 Z550 79),(R Z1795 u97 97),Z2652,Z3847⟩,⟨(R u82 (R u65 Z864 65) 82),Z1965,Z2921,Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,(R Z2193 u59 59),Z3500⟩,⟨Z365,(R u96 Z1439 96),(R u63 Z2394 63),Z3735⟩,⟨Z601,(R u98 Z1837 98),Z2692,Z3885⟩,⟨Z948,(R u48 Z2019 48),(R Z2990 u62 62),Z4006⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4144,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1251,(R u48 Z2229 48),Z3572⟩,⟨(R u1 Z424 1),(R u96 (R u94 Z1646 94) 96),Z2513,Z3784⟩,⟨(R u79 Z659 79),Z1877,(R Z2751 u125 125),Z3915⟩,⟨(R u18 Z985 18),(R Z2062 u112 112),Z3113,Z4027⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1349,(R Z2270 u112 112),Z3632⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3816⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1916 34),(R u127 (R u119 Z2846 119) 127),Z3938⟩,⟨Z1032,Z2093,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R Z1154 u55 55),(R u98 Z2148 98),Z3410⟩,⟨(R u79 Z331 79),Z1403,(R u48 Z2330 48),Z3697⟩,⟨(R u79 Z556 79),(R u34 Z1801 34),Z2656,Z3858⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1217 96),Z2200,Z3519⟩,⟨Z379,Z1464,(R u48 Z2450 48),Z3745⟩,⟨Z615,Z1850,Z2697,Z3899⟩,⟨Z960,(R u48 Z2028 48),(R u126 Z2997 126),Z4010⟩⟩,⟨⟨⟨Z194,Z4148,Z194,Z194⟩,Z1277,(R u48 Z2236 48),Z3578⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),(R Z2539 u97 97),Z3791⟩,⟨(R Z692 u30 30),Z1887,Z2763,Z3922⟩,⟨(R u82 Z999 82),Z2067,(R (R Z3120 u123 123) u128 128),Z4031⟩⟩,⟨⟨(R u65 Z238 65),(R Z1364 u59 59),(R Z2275 u112 112),Z3639⟩,⟨Z520,Z1763,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u48 Z792 48),(R u98 Z1936 98),(R u127 (R u119 Z2852 119) 127),(R (R Z3945 u78 78) u93 93)⟩,⟨Z1039,Z2106,Z3317,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4107,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1165 119),(R u98 Z2158 98),Z3456⟩,⟨Z336,(R Z1415 u32 32),(R u48 Z2344 48),Z3716⟩,⟨Z565,(R u34 Z1813 34),Z2670,Z3866⟩,⟨Z924,(R u119 Z1994 119),(R (R Z2959 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z146,Z4127,Z146,Z146⟩,(R Z1231 u86 86),(R Z2218 u111 111),Z3539⟩,⟨Z402,(R (R Z1472 u30 30) u61 61),(R u48 Z2458 48),Z3760⟩,⟨Z624,Z1856,Z2710,Z3904⟩,⟨Z967,Z2041,Z3085,Z4014⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),Z2247,Z3591⟩,⟨(R u65 Z447 65),(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R u79 Z752 79),Z1898,(R u126 Z2787 126),Z3929⟩,⟨(R u82 Z1009 82),Z2076,(R u126 Z3220 126),Z4038⟩⟩,⟨⟨Z261,Z1375,(R Z2299 u61 61),Z3649⟩,⟨Z532,Z1768,Z2623,Z3832⟩,⟨(R u96 (R u79 Z811 79) 96),(R u98 Z1943 98),Z2872,(R Z3951 u78 78)⟩,⟨(R (R Z1071 u86 86) u93 93),(R Z2114 u97 97),Z3325,(R Z4059 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1095 18),(R u34 Z2122 34),Z3335⟩,⟨Z304,(R Z1391 u123 123),Z2311,Z3670⟩,⟨(R u79 Z545 79),Z1789,(R u119 Z2639 119),Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R Z2911 u128 128),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1186,Z2179,Z3495⟩,⟨(R u79 Z346 79),Z1429,(R u63 (R u48 Z2385 48) 63),Z3724⟩,⟨Z590,(R u98 Z1828 98),Z2683,Z3882⟩,⟨Z937,Z2011,Z2968,Z4003⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,Z1245,Z2223,Z3550⟩,⟨(R u1 Z417 1),(R (R Z1574 u15 15) u32 32),Z2499,Z3765⟩,⟨Z637,Z1872,(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R u18 Z973 18),(R Z2058 u112 112),(R Z3094 u59 59),Z4023⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,Z2259,Z3606⟩,⟨Z466,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1906 34),(R u127 (R u119 Z2840 119) 127),Z3935⟩,⟨Z1023,Z2088,(R u63 Z3235 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1151 u55 55),(R u34 Z2134 34),Z3349⟩,⟨Z316,Z1397,(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨(R u79 Z551 79),(R Z1796 u97 97),Z2653,Z3848⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,Z2922,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u32 32),(R Z2195 u59 59),Z3503⟩,⟨Z372,Z1440,(R u63 Z2396 63),Z3738⟩,⟨Z610,(R u98 Z1839 98),Z2693,Z3886⟩,⟨Z951,(R u48 Z2020 48),(R Z2991 u62 62),Z4007⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4145,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1254,(R u48 Z2230 48),Z3574⟩,⟨(R u1 Z426 1),(R u96 Z1649 96),Z2525,Z3786⟩,⟨(R (R Z669 u78 78) u93 93),Z1880,Z2753,Z3916⟩,⟨(R u18 Z986 18),(R Z2063 u112 112),Z3117,Z4028⟩⟩,⟨⟨(R u65 Z232 65),Z1353,(R Z2271 u112 112),Z3633⟩,⟨Z512,Z1746,Z2604,Z3817⟩,⟨Z777,(R u34 Z1922 34),(R u127 (R u119 Z2847 119) 127),(R Z3942 u78 78)⟩,⟨Z1033,Z2096,(R u63 Z3269 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4103,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1155 u55 55),(R u98 Z2151 98),Z3434⟩,⟨Z333,Z1404,(R u48 Z2331 48),Z3703⟩,⟨(R u79 Z557 79),(R u34 Z1802 34),Z2657,Z3860⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1225 96),Z2205,Z3533⟩,⟨Z385,(R (R Z1469 u30 30) u61 61),(R u48 Z2453 48),Z3749⟩,⟨Z616,Z1852,Z2700,Z3900⟩,⟨Z961,(R u48 Z2029 48),(R u126 Z3003 126),Z4011⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4149,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1282 u90 90) u93 93),(R u48 Z2240 48),Z3579⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),Z2541,Z3792⟩,⟨(R Z694 u30 30),Z1892,(R Z2778 u62 62),Z3923⟩,⟨(R u82 Z1000 82),Z2068,(R Z3121 u123 123),Z4032⟩⟩,⟨⟨(R u65 Z239 65),(R Z1366 u59 59),Z2276,Z3641⟩,⟨Z521,Z1764,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u48 Z795 48),(R u98 Z1937 98),(R u119 Z2855 119),(R Z3947 u78 78)⟩,⟨Z1043,Z2109,Z3318,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u119 Z1174 119),(R u98 Z2160 98),Z3458⟩,⟨(R u79 Z340 79),(R Z1420 u32 32),(R Z2354 u62 62),Z3718⟩,⟨Z568,(R u34 Z1815 34),Z2671,Z3868⟩,⟨Z926,Z1997,(R (R Z2960 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z403,(R Z1473 u61 61),(R u48 Z2459 48),Z3761⟩,⟨Z625,Z1860,Z2719,Z3906⟩,⟨Z969,Z2043,Z3086,Z4017⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1297 18),Z2252,Z3593⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u79 Z755 79),(R Z1900 u97 97),(R u126 Z2793 126),Z3930⟩,⟨(R u82 Z1010 82),Z2077,(R u126 (R u94 Z3221 94) 126),Z4039⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1381,(R Z2300 u61 61),Z3651⟩,⟨(R u79 Z539 79),Z1770,(R u119 Z2626 119),Z3833⟩,⟨(R u96 Z820 96),(R u98 Z1944 98),(R Z2880 u55 55),(R Z3953 u78 78)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z2115 u97 97),Z3327,(R Z4060 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1100 u30 30),(R u34 Z2125 34),Z3337⟩,⟨Z306,(R (R Z1392 u95 95) u123 123),Z2320,Z3680⟩,⟨Z547,Z1790,(R Z2644 u123 123),Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,Z2912,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2185,Z3496⟩,⟨Z349,(R u96 Z1437 96),(R u63 (R u48 Z2388 48) 63),Z3726⟩,⟨Z597,(R u98 Z1829 98),Z2690,Z3883⟩,⟨Z938,(R u48 Z2013 48),Z2969,Z4004⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,Z1247,(R u48 Z2224 48),Z3553⟩,⟨(R u1 Z421 1),(R u96 (R u94 Z1643 94) 96),Z2511,Z3773⟩,⟨Z638,Z1874,(R u119 Z2727 119),Z3913⟩,⟨(R u18 Z981 18),(R Z2059 u112 112),(R Z3096 u59 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1342,Z2265,Z3613⟩,⟨Z471,(R u98 Z1740 98),Z2594,Z3810⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1910 34),(R u127 (R u119 Z2841 119) 127),Z3936⟩,⟨Z1025,Z2089,(R u63 Z3236 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1152 u55 55),Z2140,Z3397⟩,⟨(R u79 Z328 79),Z1398,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z554,(R Z1798 u97 97),Z2654,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1213 96),(R Z2196 u59 59),Z3505⟩,⟨Z377,(R Z1444 u90 90),(R u63 Z2399 63),Z3739⟩,⟨Z612,(R u98 Z1840 98),Z2695,Z3895⟩,⟨Z952,Z2021,(R u126 Z2992 126),Z4008⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4146,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1256,Z2233,Z3575⟩,⟨Z429,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z2537 u97 97),Z3787⟩,⟨Z678,Z1882,Z2756,(R Z3918 u78 78)⟩,⟨(R u82 Z997 82),Z2064,(R (R Z3118 u123 123) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z233 65),Z1355,(R Z2272 u112 112),Z3635⟩,⟨Z515,Z1751,Z2610,Z3823⟩,⟨Z788,(R u34 Z1924 34),(R u127 (R u119 Z2849 119) 127),(R Z3943 u78 78)⟩,⟨Z1037,Z2102,(R u63 (R u48 Z3270 48) 63),(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,(R u98 Z2154 98),Z3437⟩,⟨(R u79 Z334 79),Z1410,(R u48 Z2333 48),Z3706⟩,⟨Z558,(R u34 Z1810 34),Z2664,Z3861⟩,⟨Z917,(R u119 Z1987 119),Z2947,Z3991⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,(R u96 Z1226 96),Z2211,Z3536⟩,⟨Z400,(R (R Z1470 u30 30) u61 61),(R u48 Z2456 48),Z3756⟩,⟨Z617,Z1854,Z2706,Z3901⟩,⟨Z963,(R u48 Z2031 48),(R Z3015 u90 90),Z4012⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1283 u90 90) u93 93),(R u48 Z2241 48),Z3582⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R Z695 u30 30),Z1893,(R Z2779 u62 62),(R Z3924 u93 93)⟩,⟨(R u82 Z1007 82),Z2070,(R (R Z3122 u123 123) u128 128),(R Z4034 u93 93)⟩⟩,⟨⟨Z244,(R Z1367 u59 59),Z2281,Z3642⟩,⟨Z522,Z1765,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u79 Z808 79),(R u98 Z1938 98),Z2859,(R Z3949 u78 78)⟩,⟨Z1044,(R Z2111 u97 97),Z3319,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4109,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u98 Z2161 98),Z3488⟩,⟨(R u79 Z341 79),(R u96 Z1425 96),(R u126 Z2361 126),Z3719⟩,⟨Z575,Z1824,Z2673,Z3875⟩,⟨Z934,(R u119 Z2000 119),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1236,(R Z2220 u123 123),Z3542⟩,⟨Z404,(R u63 Z1566 63),(R u48 Z2460 48),Z3762⟩,⟨Z626,Z1866,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z970,Z2044,Z3091,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1302 18),Z2253,Z3594⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨(R u79 Z761 79),(R Z1901 u97 97),(R Z2802 u86 86),Z3932⟩,⟨(R u82 Z1011 82),Z2080,(R u126 (R u94 Z3222 94) 126),Z4040⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R Z1388 u95 95),(R Z2302 u61 61),Z3654⟩,⟨Z542,Z1777,(R u119 Z2627 119),Z3835⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R Z2881 u55 55),(R Z3954 u78 78)⟩,⟨(R u18 Z1077 18),(R Z2116 u97 97),Z3328,(R Z4061 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
