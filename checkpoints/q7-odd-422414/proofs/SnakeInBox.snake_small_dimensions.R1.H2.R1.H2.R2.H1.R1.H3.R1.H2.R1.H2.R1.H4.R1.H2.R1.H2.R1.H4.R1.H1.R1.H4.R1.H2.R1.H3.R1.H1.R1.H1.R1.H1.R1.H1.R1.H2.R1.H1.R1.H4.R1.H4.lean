import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1319548 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416622745) (lf 127558852821158) (lf 16241279006)) (node (lf 12013756563) (lf 13490512009) (lf 1693419988130267224) (lf 128656685744206)) (node (lf 18144022470673) (lf 8855446076609772716176) (lf 3195205) (lf 18144022470673)) (node (lf 96218677297294) (lf 9150562459341049888920) (lf 3375485) (lf 96218677297294))) (node (node (lf 13355901063) (lf 12685107381) (lf 9150666052579048063144) (lf 16241680498)) (node (lf 100615582834823) (lf 129206375243915) (lf 1925307) (lf 131956025983066)) (node (lf 352291) (lf 981902380739747986) (lf 3473751) (lf 352291)) (node (lf 92484965266054652776169490) (lf 6510321755) (lf 119856431841296) (lf 92484965266054652776169490))) (node (node (lf 13624500363) (lf 614467) (lf 7584194637) (lf 102266795671606)) (node (lf 119307817394327) (lf 1695823) (lf 3383707) (lf 136354877866086)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3342691) (lf 100617059377319)) (node (lf 12685090997) (lf 1585320401323098192) (lf 123155503644696) (lf 12685090997))) (node (node (lf 783705509597364358) (lf 98531217821732469624815622) (lf 16443662547) (lf 119859250413626)) (node (lf 981886983818403986) (lf 62128917192781) (lf 3522847) (lf 981886983818403986)) (node (lf 10994520700901422022666) (lf 66526963769417) (lf 3539313) (lf 10994520700901422022666)) (node (lf 101167352135830) (lf 1089997568963535010) (lf 136349911810076) (lf 101167352135830)))) (node (node (node (lf 1335431) (lf 1531963) (lf 1908841) (lf 12214255651)) (node (lf 29139004497941) (lf 15638143177) (lf 136905641238745) (lf 119861129461846)) (node (lf 53328528793617) (lf 63228026200147) (lf 3211591) (lf 53328528793617)) (node (lf 1433769) (lf 50033349713947) (lf 3473789) (lf 1433769))) (node (node (lf 900812294115631238) (lf 12685058205) (lf 59930565173323) (lf 1425475)) (node (lf 819738705199775878) (lf 1053962173398221003) (lf 208914994790492) (lf 128657893703776)) (node (lf 1400995) (lf 14564368595) (lf 3440987) (lf 1400995)) (node (lf 102816485367955) (lf 6510321749) (lf 128652524994576) (lf 102816485367955))) (node (node (lf 24740957921293) (lf 1679561) (lf 1657386792527921232) (lf 119858981978166)) (node (lf 7969822190145161560200) (lf 1504246261309030414) (lf 3490065) (lf 133057014022256)) (node (lf 127005875364007) (lf 118761685926086) (lf 3457383) (lf 127005875364007)) (node (lf 16443220149) (lf 123709890961617) (lf 10469228572) (lf 16443220149))) (node (node (lf 44531361898509) (lf 118211393151111) (lf 1099011914909499570) (lf 126456320278586)) (node (lf 51131384569877) (lf 62128917192721) (lf 3309861) (lf 51131384569877)) (node (lf 129204361715851) (lf 123709622509781) (lf 3473779) (lf 129204361715851)) (node (lf 31339772813337) (lf 1876195) (lf 12214255646) (lf 31339772813337)))) (node (node (node (lf 89070240874630) (lf 12685107379) (lf 66528037642313) (lf 13825761358)) (node (lf 954848893111279762) (lf 58829979623499) (lf 136905573990584) (lf 128657222615126)) (node (lf 53328528744465) (lf 63227757748243) (lf 3359055) (lf 53328528744465)) (node (lf 1417361) (lf 1558295504352788506) (lf 83572547584016) (lf 1417361))) (node (node (lf 9597722763) (lf 483359) (lf 1630361895557480490) (lf 15033811040)) (node (lf 48929945329673) (lf 100344827939109294114947084) (lf 3162371) (lf 15436914790)) (node (lf 1417385) (lf 14832836821) (lf 3318163) (lf 1417385)) (node (lf 8929061900174174208146) (lf 123709890978005) (lf 10200793112) (lf 8929061900174174208146))) (node (node (lf 17043571204103) (lf 1630279) (lf 16175145169) (lf 126456051843126)) (node (lf 50031738724379) (lf 114363102478534) (lf 3244315) (lf 50031738724379)) (node (lf 3825541159) (lf 1777753) (lf 3506539) (lf 3825541159)) (node (lf 3825655859) (lf 123709823844512) (lf 102265050841116) (lf 3825655859))) (node (node (lf 10035389081661512728584) (lf 1035945575462789254) (lf 8121131061) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 132506252353741) (lf 3162419) (lf 6936696433977169445004)) (node (lf 4094009387) (lf 136903762043081) (lf 3408249) (lf 4094009387)) (node (lf 66524279021593) (lf 1892455) (lf 14362001438) (lf 66524279021593)))) (node (node (node (lf 10134610055) (lf 4094124061) (lf 132506789404873) (lf 15436374118)) (node (lf 47830836387863) (lf 99740291179273090748661770) (lf 1990891) (lf 123159932829786)) (node (lf 10805780625) (lf 120410953392339) (lf 3277139) (lf 10805780625)) (node (lf 1974417) (lf 14832853147) (lf 100065222246416) (lf 1974417))) (node (node (lf 11476787339) (lf 1548449) (lf 1062978719843958954) (lf 15704899690)) (node (lf 84628054144109948558278664) (lf 14832771277) (lf 3350935) (lf 16644874360)) (node (lf 1876149) (lf 1761367) (lf 3473761) (lf 1876149)) (node (lf 12416622771) (lf 1008927827197329564) (lf 102264782405656) (lf 12416622771))) (node (node (lf 96216999387275) (lf 56630687948871) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 102814874558603) (lf 1712209) (lf 3359007) (lf 102814874558603)) (node (lf 1908905) (lf 66526426882073) (lf 3441009) (lf 1908905)) (node (lf 101717107859607) (lf 63229100089443) (lf 123155772080156) (lf 101717107859607))) (node (node (lf 12013707411) (lf 7047094345) (lf 1117027414004498644) (lf 123159127523406)) (node (lf 2080595983) (lf 132506252353681) (lf 3309887) (lf 2080595983)) (node (lf 1941677) (lf 136904298930377) (lf 3506553) (lf 1941677)) (node (lf 12416639145) (lf 1612345848116068390) (lf 1875998) (lf 12416639145))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711622837) (lf 1044962122311188646) (lf 16643981342)) (node (lf 14161240211) (lf 14564335817) (lf 1693419988130267192) (lf 131955220676686)) (node (lf 53328528793629) (lf 1728595) (lf 3260741) (lf 53328528793629)) (node (lf 1433773) (lf 9150593986187708924056) (lf 3391869) (lf 1433773))) (node (node (lf 13356032135) (lf 12685107373) (lf 8855486620552901755048) (lf 16644333688)) (node (lf 118209782161559) (lf 129207314800843) (lf 1794235) (lf 136354072559706)) (node (lf 417827) (lf 1089990970819895442) (lf 3490135) (lf 417827)) (node (lf 102816619602099) (lf 53332555816989) (lf 123154966773776) (lf 102816619602099))) (node (node (lf 7453250302387237781643) (lf 680003) (lf 7584194605) (lf 12214362166)) (node (lf 6789122479188201341064) (lf 1504246261309063238) (lf 3408135) (lf 131957099724906)) (node (lf 100616656707719) (lf 119311441748119) (lf 3359079) (lf 100616656707719)) (node (lf 12416622741) (lf 1585320401323098144) (lf 15369175064) (lf 12416622741))) (node (node (lf 927820697673220230) (lf 118211393167559) (lf 16443662515) (lf 123157785346106)) (node (lf 981886983818403978) (lf 62127843418129) (lf 3178789) (lf 981886983818403978)) (node (lf 102816082665643) (lf 53332287234073) (lf 3359091) (lf 102816082665643)) (node (lf 101167352037526) (lf 1089999767986790562) (lf 286750) (lf 101167352037526)))) (node (node (node (lf 1204363) (lf 4094124083) (lf 66528037642343) (lf 12215148598)) (node (lf 46731190542357) (lf 14564270217) (lf 136904835801273) (lf 123159664394326)) (node (lf 18143888220177) (lf 63227623530515) (lf 3162443) (lf 18143888220177)) (node (lf 16174669993) (lf 1558296054712647754) (lf 3506557) (lf 16174669993))) (node (node (lf 1138699) (lf 12684992669) (lf 1630362445917470794) (lf 13825851470)) (node (lf 963853893275631750) (lf 1053962173263995018) (lf 208914994790460) (lf 131956428636256)) (node (lf 1466531) (lf 14832804051) (lf 3473755) (lf 1466531)) (node (lf 102816619585683) (lf 6510321693) (lf 131951059927056) (lf 102816619585683))) (node (node (lf 42333143965709) (lf 1745097) (lf 202317723697256) (lf 123157516910646)) (node (lf 1269787) (lf 1504245711217672206) (lf 3522833) (lf 136355548954736)) (node (lf 8486285992611741450374) (lf 118761685926038) (lf 3539303) (lf 8486285992611741450374)) (node (lf 16443154581) (lf 123709890896033) (lf 10940022812) (lf 16443154581))) (node (node (lf 44531361882121) (lf 127007486173319) (lf 2007157) (lf 128655343566906)) (node (lf 85837127663781805736280084) (lf 123709085573325) (lf 3326245) (lf 85837127663781805736280084)) (node (lf 8633859947400709554314) (lf 136903762043093) (lf 3506547) (lf 8633859947400709554314)) (node (lf 31339772715033) (lf 1908965) (lf 12482723870) (lf 31339772715033)))) (node (node (node (lf 4764852231) (lf 12685107371) (lf 66528037642281) (lf 14362632278)) (node (lf 954862087519248530) (lf 58829979639883) (lf 1121530463204868280) (lf 131955757547606)) (node (lf 10805813401) (lf 63228026183699) (lf 3408207) (lf 10805813401)) (node (lf 1974445) (lf 14832853203) (lf 85771570872336) (lf 1974445))) (node (node (lf 11476770955) (lf 450591) (lf 15906726115) (lf 1425509)) (node (lf 48932092846101) (lf 14027432139) (lf 3195139) (lf 15705350250)) (node (lf 1482921) (lf 16443449557) (lf 3375457) (lf 1482921)) (node (lf 1482805) (lf 123709890977997) (lf 10939990040) (lf 1482805))) (node (node (lf 43432789811215) (lf 47834058006599) (lf 132506990739664) (lf 128655075131446)) (node (lf 50031738740763) (lf 114363102478478) (lf 3277083) (lf 50031738740763)) (node (lf 1384615) (lf 48934106603545) (lf 3285391) (lf 1384615)) (node (lf 3691405335) (lf 123709823778976) (lf 113260167282716) (lf 3691405335))) (node (node (lf 14027071633) (lf 7047028807) (lf 136905641320629) (lf 16107044931)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 3277107) (lf 8117414157133615939732)) (node (lf 3020251149) (lf 136904298930389) (lf 3424633) (lf 3020251149)) (node (lf 12416639157) (lf 57731273482311) (lf 14630469662) (lf 12416639157)))) (node (node (node (lf 11208351879) (lf 4094074909) (lf 136904835915977) (lf 15704809578)) (node (lf 30238247673863) (lf 129206509478091) (lf 1990875) (lf 15369715802)) (node (lf 15100813465) (lf 133605092925651) (lf 3359063) (lf 15100813465)) (node (lf 1080959579624636560) (lf 14698569883) (lf 102264245534736) (lf 1080959579624636560))) (node (node (lf 13624270987) (lf 1515681) (lf 1941613) (lf 16107552880)) (node (lf 84628054252200188107210772) (lf 15906611405) (lf 3449251) (lf 128658296356966)) (node (lf 1026919682631073954) (lf 1540279456911474758) (lf 3490145) (lf 1026919682631073954)) (node (lf 12685058227) (lf 1008927827197264028) (lf 113259898847256) (lf 12685058227))) (node (node (lf 113811198713999) (lf 47834057990151) (lf 1666395641519816754) (lf 12482797626)) (node (lf 120407060603019) (lf 62128917192783) (lf 3408159) (lf 120407060603019)) (node (lf 15637881001) (lf 66526963769429) (lf 3457393) (lf 15637881001)) (node (lf 100617327796375) (lf 106993846205060452603936802) (lf 15369207836) (lf 100617327796375))) (node (node (lf 10403111059) (lf 14027399367) (lf 1103514964915290292) (lf 13825253454)) (node (lf 10551681742394114621454) (lf 8855378520966094717072) (lf 3350935) (lf 10551681742394114621454)) (node (lf 11745452199) (lf 136904298930329) (lf 3539321) (lf 11745452199)) (node (lf 12416639129) (lf 1612345298024710182) (lf 15435874334) (lf 12416639129))))) (node (node (node (node (lf 1138823) (lf 12416524441) (lf 127558852591782) (lf 1425443)) (node (lf 14161436819) (lf 15638077641) (lf 1693419988130136120) (lf 133054732320846)) (node (lf 18144022437905) (lf 50033618231379) (lf 3293509) (lf 18144022437905)) (node (lf 11745468561) (lf 1794139) (lf 3416479) (lf 11745468561))) (node (node (lf 13745036271623) (lf 12685107357) (lf 9150634525732254580904) (lf 12215238710)) (node (lf 118209782145171) (lf 120410416439435) (lf 133056612221114) (lf 15369764960)) (node (lf 811043) (lf 1744981) (lf 3359067) (lf 811043)) (node (lf 100617462112403) (lf 6241869901) (lf 15369109520) (lf 100617462112403))) (node (node (lf 1155085) (lf 811075) (lf 1067481769849749676) (lf 113261912113206)) (node (lf 7969822190145161576596) (lf 12322785372643846045710) (lf 3211535) (lf 133056611369066)) (node (lf 127005875314855) (lf 119311441649815) (lf 3408231) (lf 127005875314855)) (node (lf 16443187381) (lf 1585320401323032608) (lf 128653061865496) (lf 16443187381))) (node (node (lf 927837190414786698) (lf 127008023060679) (lf 134706483585203) (lf 12483076154)) (node (lf 1286173) (lf 62128917192777) (lf 3227941) (lf 1286173)) (node (lf 102816082649227) (lf 66526963769369) (lf 3391859) (lf 102816082649227)) (node (lf 100617260679318) (lf 827491) (lf 1335326) (lf 100617260679318)))) (node (node (node (lf 1335435) (lf 3959840811) (lf 62129454243913) (lf 12482723875)) (node (lf 99516339658901) (lf 15638012041) (lf 136905574121688) (lf 15369683030)) (node (lf 53328528777241) (lf 63228026216531) (lf 3342667) (lf 53328528777241)) (node (lf 1433745) (lf 1558296054712647706) (lf 3539325) (lf 1433745))) (node (node (lf 5033385995) (lf 851282596235411612) (lf 1630362445917470762) (lf 14362722390)) (node (lf 1253401) (lf 1679437) (lf 208914994659388) (lf 133055940280416)) (node (lf 1859747) (lf 16443416787) (lf 3490139) (lf 1859747)) (node (lf 133603213631667) (lf 6241820701) (lf 133050571571216) (lf 133603213631667))) (node (node (lf 918828891648401546) (lf 1745101) (lf 202317723697232) (lf 12214640694)) (node (lf 50029859676187) (lf 114912858300615) (lf 3490073) (lf 136355683172466)) (node (lf 8486322021408760414342) (lf 118761685827734) (lf 3359083) (lf 8486322021408760414342)) (node (lf 9002857885867424759956) (lf 123709622460577) (lf 11678220316) (lf 9002857885867424759956))) (node (node (lf 10035172900632860393480) (lf 963883583378350214) (lf 8121131123) (lf 131953878499386)) (node (lf 85837127663781805736280076) (lf 123709085573321) (lf 3162411) (lf 85837127663781805736280076)) (node (lf 8633913990596238000266) (lf 123709622509769) (lf 3252619) (lf 8633913990596238000266)) (node (lf 66524279136281) (lf 1941733) (lf 548894) (lf 66524279136281)))) (node (node (node (lf 79187223900077411688054791) (lf 846779546229620890) (lf 62129453998121) (lf 14631067738)) (node (lf 1237015) (lf 58829979607051) (lf 136904768684216) (lf 133055269191766)) (node (lf 10805813393) (lf 102157552558725185994768402) (lf 3440975) (lf 10805813393)) (node (lf 1384593) (lf 121510733439131) (lf 9663922192) (lf 1384593))) (node (node (lf 13624254603) (lf 174826241572894) (lf 15772442827) (lf 1876142)) (node (lf 48932092846089) (lf 14832738507) (lf 3260675) (lf 16108003440)) (node (lf 1876137) (lf 16443482325) (lf 3408225) (lf 1876137)) (node (lf 4094107701) (lf 123709890928797) (lf 11678187544) (lf 4094107701))) (node (node (lf 43432789794827) (lf 56630151028807) (lf 1990771) (lf 131953610063926)) (node (lf 85232590957989897410068490) (lf 114363102445710) (lf 3490077) (lf 85232590957989897410068490)) (node (lf 15637749927) (lf 66526963769431) (lf 3375473) (lf 15637749927)) (node (lf 101717107957927) (lf 123709555343520) (lf 117658213859356) (lf 101717107957927))) (node (node (lf 1812127763) (lf 4899528713) (lf 134706483601589) (lf 117661569302606)) (node (lf 8117414155484147122316) (lf 132506252353737) (lf 3522869) (lf 8117414155484147122316)) (node (lf 1417387) (lf 123709622493337) (lf 3449251) (lf 1417387)) (node (lf 101717107974297) (lf 1612345848116297798) (lf 15033171998) (lf 101717107974297)))) (node (node (node (lf 13355835527) (lf 4094009373) (lf 136904835915945) (lf 16107044899)) (node (lf 47832447000599) (lf 113813212455051) (lf 1990843) (lf 126458467762266)) (node (lf 15100813457) (lf 133605361377491) (lf 3408215) (lf 15100813457)) (node (lf 1466419) (lf 990912328639266970) (lf 113259361976336) (lf 1466419))) (node (node (lf 11476885643) (lf 12617973920) (lf 7584194667) (lf 16241770610)) (node (lf 84628054252200188107210760) (lf 14832738445) (lf 3482023) (lf 131956831289446)) (node (lf 1368103) (lf 1540279456911474710) (lf 3514795) (lf 1368103)) (node (lf 12148170901) (lf 995415378645057692) (lf 117657945423896) (lf 12148170901))) (node (node (lf 113811198697611) (lf 56630687883271) (lf 1666395641519685682) (lf 113262180548666)) (node (lf 837755303000948874) (lf 53331750412305) (lf 3440927) (lf 837755303000948874)) (node (lf 1400875) (lf 53332287332377) (lf 3482023) (lf 1400875)) (node (lf 828762948696850582) (lf 106994141352965631956762658) (lf 126454307012636) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 14564270279) (lf 2039929) (lf 15369617486)) (node (lf 1318945) (lf 8855446076609906966672) (lf 3547567) (lf 1318945)) (node (lf 11745452175) (lf 136903761928345) (lf 3187075) (lf 11745452175)) (node (lf 16711622839) (lf 128108608413863) (lf 15704342558) (lf 16711622839))))) (node (node (node (node (lf 1204359) (lf 16711622809) (lf 127008761233574) (lf 1425571)) (node (lf 15944596496403) (lf 14027399305) (lf 1693419987324829752) (lf 136353267253326)) (node (lf 53328528793625) (lf 63227757764691) (lf 3342661) (lf 53328528793625)) (node (lf 16174669997) (lf 51133398278219) (lf 3441021) (lf 16174669997))) (node (node (lf 40133852274697) (lf 103916399665309) (lf 9150666052578913616040) (lf 12483674170)) (node (lf 118209782145159) (lf 129206509461643) (lf 7852630077) (lf 126458870415456)) (node (lf 1368227) (lf 5704933397) (lf 3391835) (lf 1368227)) (node (lf 133602945179827) (lf 6241869853) (lf 126453501706256) (lf 133602945179827))) (node (node (lf 15944059559947) (lf 11953940565911115726914) (lf 1974385) (lf 117659958689846)) (node (lf 7969822186296669536392) (lf 1504246261309063182) (lf 3375377) (lf 136355146301546)) (node (lf 100617059360903) (lf 118211661586583) (lf 3424615) (lf 100617059360903)) (node (lf 12685058197) (lf 1585320401054597152) (lf 136349643374616) (lf 12685058197))) (node (node (lf 927837190414786694) (lf 127008023109831) (lf 16309313715) (lf 15369453626)) (node (lf 15944730714125) (lf 62127843385361) (lf 3260709) (lf 15944730714125)) (node (lf 129205167055019) (lf 66526426767385) (lf 3424627) (lf 129205167055019)) (node (lf 1515577) (lf 893029) (lf 1425438) (lf 1515577)))) (node (node (node (lf 1335443) (lf 3959775259) (lf 62129454243881) (lf 12483584058)) (node (lf 117110136348821) (lf 1663051) (lf 136905574121656) (lf 126458199326806)) (node (lf 53328528777233) (lf 50033618214931) (lf 3457357) (lf 53328528777233)) (node (lf 1974447) (lf 1558296054712582170) (lf 3383707) (lf 1974447))) (node (node (lf 5033517067) (lf 483383) (lf 1630362445917274154) (lf 14631157850)) (node (lf 48929945346069) (lf 7315628109) (lf 208914457788476) (lf 136354475212896)) (node (lf 10773348927599370633250) (lf 14295916693) (lf 3539291) (lf 10773348927599370633250)) (node (lf 8929043885775664726162) (lf 6241755165) (lf 136349106503696) (lf 8929043885775664726162))) (node (node (lf 1171471) (lf 125358554317000) (lf 202317723664464) (lf 15369420854)) (node (lf 50029725442067) (lf 114912858267791) (lf 3522841) (lf 50029725442067)) (node (lf 1384489) (lf 118211594469526) (lf 3391851) (lf 1384489)) (node (lf 1499191) (lf 123709823844560) (lf 100066027552796) (lf 1499191))) (node (node (lf 10035389081661512728588) (lf 1035941177416278150) (lf 8121131093) (lf 133053390143546)) (node (lf 85837127663781805736230924) (lf 132506252353743) (lf 3326251) (lf 85837127663781805736230924)) (node (lf 1417261) (lf 136904298930391) (lf 3375481) (lf 1417261)) (node (lf 66524279119897) (lf 2007269) (lf 13825064990) (lf 66524279119897)))) (node (node (node (lf 11208302727) (lf 1548349) (lf 136905372803303) (lf 15033720928)) (node (lf 17044108140551) (lf 99739700883462732043010058) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 15100813469) (lf 102158438002440724053245970) (lf 3457359) (lf 15100813469)) (node (lf 1974441) (lf 14832853195) (lf 11678122000) (lf 1974441))) (node (node (lf 10403045515) (lf 1548473) (lf 15772442795) (lf 15436464230)) (node (lf 84626873552489231146975240) (lf 13758980237) (lf 3326211) (lf 16242221170)) (node (lf 1482925) (lf 16443416725) (lf 3440993) (lf 1482925)) (node (lf 93091568025198314593337364) (lf 123709890863261) (lf 100065759117336) (lf 93091568025198314593337364))) (node (node (lf 9961593097067773902854) (lf 56630687899719) (lf 64329148555347) (lf 133053121708086)) (node (lf 102814874558611) (lf 113813011087502) (lf 3522845) (lf 102814874558611)) (node (lf 1515689) (lf 53332287348761) (lf 3408241) (lf 1515689)) (node (lf 101717107957911) (lf 1859683) (lf 119857237147676) (lf 101717107957911))) (node (node (lf 5570453523) (lf 5973352521) (lf 136905641074869) (lf 119860592590926)) (node (lf 8117414157133615890572) (lf 123709085524113) (lf 3277117) (lf 8117414157133615890572)) (node (lf 1548461) (lf 136903762026649) (lf 3473785) (lf 1548461)) (node (lf 136901614297269) (lf 1612345848116297766) (lf 827422) (lf 136901614297269)))) (node (node (node (lf 11208417415) (lf 11658617006051033448476) (lf 136905372803241) (lf 16107462768)) (node (lf 100615582834835) (lf 120410282221707) (lf 1925339) (lf 128657491050586)) (node (lf 1008894837687255184) (lf 120410953375891) (lf 3424599) (lf 1008894837687255184)) (node (lf 63225878454323) (lf 1810525) (lf 117657408552976) (lf 63225878454323))) (node (node (lf 13624369291) (lf 581699) (lf 7315742797) (lf 16644423800)) (node (lf 88520954929289) (lf 8707854109071898132620) (lf 3547567) (lf 133056342933606)) (node (lf 30239321546759) (lf 1540279456911376406) (lf 3162467) (lf 30239321546759)) (node (lf 16443154611) (lf 1843297) (lf 119856968712216) (lf 16443154611))) (node (node (lf 113811198697607) (lf 98530627489893313900199942) (lf 1666395090623021106) (lf 117660227125306)) (node (lf 981870491076804746) (lf 62127843434513) (lf 3473695) (lf 981870491076804746)) (node (lf 58827831877675) (lf 66526426865689) (lf 3506545) (lf 58827831877675)) (node (lf 101167352135846) (lf 1053968771944571042) (lf 131951865233436) (lf 101167352135846))) (node (node (lf 14161207443) (lf 15638012103) (lf 66528306077785) (lf 126457662455886)) (node (lf 18144022470681) (lf 8855446076609906933904) (lf 3178821) (lf 18144022470681)) (node (lf 11745419407) (lf 8265118743802991411352) (lf 3219847) (lf 11745419407)) (node (lf 136901614297257) (lf 127558852821190) (lf 16107044894) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a367c31d0691 0x9ec16946d18506 0x163c2a146d385ae 0x13662c784d88dab) (w 0x15da36bc03900c1 0x1b662a48483097a 0x156236dc5750ae5 0x113c36ec5730aea)) (q (w 0x15cc2ba85368dbf 0x1202371c3c70dc3 0x136429946e58816 0x12ec2b9848489b3) (w 0x141429884e88977 0x1522274c247025e 0x1b641fb4549897a 0x1b660aa84268ae7))) (q (q (w 0x1b42373c01905a9 0x1552368c2d50566 0x12fc27046e98b1e 0x132629e84c8897f) (w 0xb5a270c6df0dc9 0x4441e346df84a2 0x1b4416b46eb85d2 0x1a24133869c8da3)) (q (w 0x13c62be84f08d13 0x1bb613d82830699 0x11242a1c6e90a85 0x10f420583f90ddf) (w 0x1bce36e844a8de3 0x1bd621e840b090e 0x14d237bc1490801 0x160237cc5830b0a)))) (q (q (q (w 0x14f429d44c18982 0x145e2ae85168df7 0x1ae4103837b092d 0xf1237ec3eb07de) (w 0x17aa26cc0fb09b2 0x163c292422f845e 0x4237fc5330a4b 0x14942c046158c2a)) (q (w 0x185e30b80108e03 0xb42307c60f0021 0x2c070470384ce 0xbac12740e181c6) (w 0x147e2ba851e81c7 0x163c28d470589ba 0x42383c56f0a37 0x146c29947098c16))) (q (q (w 0x160e2c285828e17 0x1c3611081890275 0x1904327860b0c4a 0x1c34316460b82ee) (w 0x5dc32f868d0c26 0x1c3e0c1813a8e1b 0x184e34686130275 0x179a346c4ff048d)) (q (w 0x1c4e31287118466 0x12e609784b909d5 0x1442275c1890e1d 0x163c288470f8982) (w 0xb2438bc5330e2b 0x1c6e2c285268e33 0xc342f9471d8a3a 0x1524290471f8c02))))) (q (q (q (q (w 0x4ea2a4c33f07f2 0x124424a81c902b2 0x4ac0ef472182ee 0x1bf43908723824e) (w 0x46c11e847d06f6 0xec03046fd83f6 0x77a030c2d505a2 0x8c431347218376)) (q (w 0x1c8427547258bce 0x1012391c7230292 0x5240c044058292 0xb4c13880410e4f) (w 0x1c7a394c05d05aa 0xfe238fc4a3093a 0x17ec2ff872b8816 0x1cbe2a1844e8e5b))) (q (q (w 0x17ec2ff840b0e5a 0x181e30380108e5b 0x17f2308c6110021 0x24a398c60107b2) (w 0x1cb43014093837a 0x52e093814a8e5b 0x1cce0df84630361 0x1cd61f583ef091d)) (q (w 0xb5c14182b30601 0x12f42ad430185aa 0x17641d38698897b 0x1a662c7854c8ab7) (w 0x159a135c26b05a9 0x1ba42a645678aea 0x163e2c785628a9b 0x13042b147378aaa)))) (q (q (q (w 0x11342a6842e8983 0x158e1f684448a9b 0x138c258c57d0961 0x121239cc12f0006) (w 0x11b4301473b86ca 0x1cfe2c285648e7b 0x15962b285850a89 0x9c2145c28b0051)) (q (w 0x12ec2c3474184f6 0x1d0e2c185568977 0xb4a3a2c02105a9 0x5b23a0c2d70e82) (w 0x6020b6c18102ea 0x5b60b681270252 0x1cea3a3c46d0959 0xfa41f0473b83da))) (q (q (w 0xeac25443e1825a 0x144637485108e93 0x153a374c18f0bfd 0x15f4285454f8b0a) (w 0x1d2e17783ce8a17 0x93a3a6c43d095d 0xd3c1a5826306d2 0xdb4131834c8e9f)) (q (w 0xf3c166834c8ea3 0x1d3c12783290656 0x10f422647518ea2 0x151e2ba85468ea7) (w 0x93a2bac26705ad 0xec41e747558766 0x564212475786d2 0xdb4127475988a6)))))) (q (q (q (q (q (w 0x9a41a7436d86d2 0x1d761bc824e8eb7 0x123424a81c508f5 0x1d561d88754838b) (w 0x1d7e204846b0919 0x1234248815b0845 0x1d8e0ac84948ec3 0x38a3b2c1690301)) (q (w 0x16cc00840e385da 0xc25884fe85db 0x9c01284b1848e 0x2ec05e808b010e) (w 0xbd4127410b8216 0xf5415c83d085eb 0x92412683810573 0xf4c14183d08703))) (q (q (w 0xf7e1f483de89ff 0xeea2d9c27d04d9 0xf1a1dcc3b9049a 0x14f42af43bb85d2) (w 0x1da60f984ea8ecf 0x1da43b5c1a503c1 0x161426d44eb89d6 0x56c0fe84268b0b)) (q (w 0x10040ef840704fe 0xaec222415b8292 0xb1c38b83c08577 0x10f4215444585b6) (w 0xcfc38583c68ed3 0x1dbe089823c8edb 0x12c2293c5850a4d 0x1d72182c30f060a)))) (q (q (q (w 0xbc417a430f86e6 0xa4c066838e85e3 0x114c0bc82ba85eb 0xd9437184868b0b) (w 0x54c0c046e38816 0xb5400d80608ebb 0xe3437f83c280c3 0x1d9e3b3853a8ee3)) (q (w 0x1dba3b9c1530295 0x141c1234775844a 0x1bbe37783f48a0f 0x179a291c53d0a45) (w 0x3342f347778206 0xd24010834a8ef3 0xb4c00e82d08ef7 0x9a400c82d68efb))) (q (q (w 0x46c11e475b8eb6 0x14f42c584ae8eff 0x9bc1a4453b8a76 0xdbc3b047818ef6) (w 0x1e161b783ce8f07 0x77c0f0801f0295 0x8cc0d686248f0f 0x102c1fa47898e4a)) (q (w 0x14dc28f833c8f17 0x1e3e3a184a88f1b 0x8c13647918892 0xf1a136c3ff0802) (w 0x1b64203479381fa 0x102422446d987fe 0x1e5e08d85b48f2b 0xf123ccc1fd03c5))))) (q (q (q (q (w 0x554211479b8a66 0x12a23cfc4950f3b 0x1c2c1e047a188d6 0x28c1c147a3867e) (w 0x91a1a7c349069e 0x1b8424043838a0a 0x1e9608183c28a0b 0xf123d3c36f0f01)) (q (w 0x1ea602982c70e2e 0x14b238cc719078d 0xd643cb452d8a7a 0x1e263c485e68f2f) (w 0x1eae31b878b0c75 0xd223d6c2590585 0x4f41fb47af84ce 0x1c440fe86248f63))) (q (q (w 0x1ece08e85968e23 0x12423dac0530b2d 0x1e404947b783fa 0x24e09683de80f3) (w 0x11e20d8c12b0361 0xfbc23d43df87de 0xf8e09683e288f3 0x5aa0d7c12b035d)) (q (w 0x49c0a6416b8252 0x10861f58420829b 0x109a211c3eb0845 0xfac212442787d6) (w 0x11ee0958732884b 0xa62130c23f04c1 0x90414b42998482 0x48e09181a0852f)))) (q (q (q (w 0xc5a0d0c2430629 0x4840b043158486 0x97e11f825e82c3 0xf6a18bc12507b9) (w 0x8dc3914125824a 0xf7600784ea87b7 0xa182c2430609 0x12cc00144b7896e)) (q (w 0xe25a80028967 0x4ba00ac4c30029 0x139409744b589c6 0x4be273812e8987) (w 0x8d20dbc4f5036d 0x1404123423589f2 0x91e281824689c7 0xac62ae850f0561))) (q (q (w 0x1352266c53d0999 0x13f426544d58a7a 0x133e27e84ce8997 0x6da26bc4fd09ad) (w 0x15f429f41b789fa 0x139e2be84ec89cb 0x138a259c57f0965 0x15b426144e38afe)) (q (w 0xe2a980028987 0x91a097c553025d 0x14c41c142478aa6 0x13ae27d84ee8707) (w 0x4225bc4fb096d 0x4b40084127824e 0x4a60948010825b 0x42095c12b0021))))))) (q (q (q (q (q (q (w 0x186400844ed8bca 0x13d6310801089df 0x4227cc61f0021 0x188c00844fb8b96) (w 0x4630d801089fb 0x4ea004c0090275 0x3c09d400d801a 0x4ee1228316801f)) (q (w 0x4ea092c2450249 0xf94092413b87ca 0x9161f483e2824b 0x1eb218bc0050e51) (w 0x1c6c28943e38526 0xbbc1f1862a8a03 0x5e42b143e385b2 0x140e24e872482f3))) (q (q (w 0x143e00680090255 0xcf2298c23b0921 0x114a29ec4850e0e 0x1c041c7417982f2) (w 0x8641d380d1095e 0x154e12886d88a7f 0xc122aec2310bcd 0xc161c78391074a)) (q (w 0xe96209841109d1 0x158e1e982d90899 0x94c02a80f90609 0x15616182c704b6) (w 0xb6417c87b5058d 0x96e1d382f481f3 0x12aa182c07f0641 0x15f6226856d8e86)))) (q (q (q (w 0xa3c14987030c55 0x3c00486068aff 0x105c2c245cb801a 0x29405386068b0b) (w 0xd040e9845c8bcb 0x116426084a883a7 0x130623683d9087a 0x16d230cc5670a29)) (q (w 0x14041c5461b83f6 0x18ac149830d07c6 0x160c2a243e385de 0xf6421e87ab0952) (w 0x1886380838c8c3f 0x188e1c6871d0679 0x1c0618683590132 0x1c1e18687790719))) (q (q (w 0xa4c254870f0585 0x27429e470f887a 0x162425e844e8a7b 0x12843138219095a) (w 0x102c3c8843d0c72 0x1c8e31d846d0c6e 0x18e412285530e1d 0x18f431f846d0c6a)) (q (w 0x188425645538c76 0x1c1a387c21901a2 0x10f425485810a4a 0x1c3c31384a10c72) (w 0x18ec31f846d061a 0x1ca625087248e0f 0x18b43d7862b0aa6 0xe7c16c87230e0e))))) (q (q (q (q (w 0x1c1e281863d0c7e 0x1c8e31c84a10c4d 0x130623684c10e1e 0x18dc31d846d0c3d) (w 0x1cce39486388c3f 0x18b41a482510c3e 0x18ec31b84c1061a 0x146c3cb833a8983)) (q (w 0x1b6425482510b02 0x128431c8245087a 0x18d4186870f0c4e 0x140c31e863f08da) (w 0xb7c2cb47798c76 0x1c942508553023a 0x1c8a2a9c63b0a06 0x12b42548219087a))) (q (q (w 0x1ebc2a9862a8e47 0xf5426087790c5a 0x140c31e863f0e0e 0x17341958331073e) (w 0x93c1d8862f076a 0x161c25444c18c6a 0x11643ac85670876 0x128431c83d907c6)) (q (w 0x18d4186870f0c4e 0x140c31e863f08da 0x4c421243e38c6e 0x1ca43ac81790576) (w 0xf8c316878105de 0x17341958331073e 0x93c1d8862f076a 0x8d215dc4c10c6a)))) (q (q (q (w 0x94c0e8843f0706 0x3e422e84830952 0x159c36d85810586 0x14ac29485250a2e) (w 0x9b414984090716 0x18cc16c82ef0c56 0x18b4186870f0c52 0x140c31e839f08da)) (q (w 0x116421484a8846b 0x163c129c5830716 0x11b42b785710a4a 0x9b43cb848084db) (w 0x8d41ea81790812 0x189c2508639048a 0xc94316830d0e1e 0xed42e68331073e))) (q (q (w 0x18fc23683b10c5e 0x18d412785030c7a 0x179a11ac2bb0982 0xb0c289871b04b6) (w 0xb2a136c29305b2 0x165c29580530a2e 0xa4c2f3811d04b6 0x128431c826d07aa)) (q (w 0xd2431582510e4a 0xcc415d82350f5e 0x18bc1da85cd0656 0x8d631a824f0762) (w 0x1242136c27105a9 0xcc419a82350e22 0x1c0211ac635049e 0x1c1407d42bb819a)))))) (q (q (q (q (q (w 0x104c27442cb867a 0xe0e2aa844c864b 0xaea1f1c1ed0a79 0x17342f38425874e) (w 0x10a608d85b5022e 0x26402980cd0595 0x4742e685e70b2e 0x181a165c0fd022e)) (q (w 0xd64165443f8076 0xb2e186811b0b6a 0x145c16282930e65 0x14c06680fb09be) (w 0x45c2cb85cd0bce 0x94404a80fd023a 0xb2c31683490696 0xe9c30f42c58c56))) (q (q (w 0x173439284a10c72 0xd2412887af022e 0xb143a584290c5a 0xb161e782d907a2) (w 0xa4c12d850101f1 0x179c39284a10c72 0x47408b82fb0b9a 0x8d41e783d101f3)) (q (w 0x188439142cb8c56 0x179c066846d074e 0x1d2c31d81170b9a 0x18fc16283030596) (w 0x8d41e885030c7a 0xb2e2518724858b 0xb16162845d8c5e 0xa4c28b871b00a9)))) (q (q (q (w 0xcf431c85210a3a 0x179c39280990942 0x1c3a02ac6050c66 0xd4402a44c1874e) (w 0xf4c16c83750b6a 0xda4316830d046a 0x18f431a824f058a 0x158a02ac62b0a06)) (q (w 0x18e4290843d097a 0x1c9404c84a1067a 0xbbc31d830d0bce 0x110427442ef87a6) (w 0xd4417744df8886 0xda431683750b6a 0x18f431a824f058a 0x15611a80550a06))) (q (q (w 0xbbe11e81770335 0x18ba02ac05508b9 0x1c9421483758946 0xb141b4862d00aa) (w 0x18f431f8635049e 0x149c07d40558a06 0x3e431542c584b6 0x93c1b983d1079e)) (q (w 0x3e602a82350c6a 0xda6204846b0f21 0x173424a8491074e 0x18e421e811703fa) (w 0xb6439287130942 0x3e43a583730c76 0xdcc11a83cf07a2 0x117402a8635049e))))) (q (q (q (q (w 0x3e60fe849480ab 0x8d606683a70719 0x8941b9c1fb0edd 0x10a611987250c4a) (w 0x113a28bc6350b95 0x10f425445278826 0x94418183488a7b 0xc8a2b1c38b0aa7)) (q (w 0x172e1a6834900fe 0x1066132841907fd 0x145a18ac5190629 0x1dc0d0461f8402) (w 0xf0a0d0c45b08b2 0x14f2310c4ad0df2 0x9fc200453d88da 0x1e341e146f9880e))) (q (q (w 0x179c1d587a48e0b 0x128431c47078b9a 0x92c13d85ca8e1f 0x92c13285ca8e97) (w 0x1de60d681de8eb3 0x123a3c6c3ab0789 0x12f4226479788d6 0x78c0dc81b08f4b)) (q (w 0xd4424847ab83ca 0xdc41b5824e8f5b 0xdf41bb824e86d7 0xdf619a81c486ef) (w 0x5823dac4790921 0x792273c4b509ce 0x1d7c22447b98356 0x160c29c84bd0952)))) (q (q (q (w 0x7dc248475f8a6a 0x92c12680548f77 0xacc15a87848f7b 0x108c09984788f7f) (w 0xf0c37f838e8f83 0x1eee23987ba8dff 0x1e1a3e1c7670789 0x99c1ff47c5835a)) (q (w 0x9a4373834c8f8f 0x1b9e3e3863684d3 0xa66346850b0531 0x142e20f84170295) (w 0x1b7e1a0804f0dbd 0x1f26174810f0789 0x1c0c134843f05a9 0x1d9c226443f84ce))) (q (q (w 0xd323e6c3c50f97 0x1ebc133843f00fe 0x92c13185ca887f 0xe601c82d28f9f) (w 0x1422370c6e10785 0x102422544e389c6 0x7f411e4509891e 0x15fe16c857e8fa3)) (q (w 0x145a3e9c5550895 0xa3c16b47d5832e 0x13ce27981228faf 0xc8a30fc1910c3d) (w 0x1fc3d747d98652 0x1b623edc267069a 0xf1a3eec3ff0512 0xb9420885058a0a)))))))) (q (q (q (q (q (q (q (w 0x15ae291856a8fbf 0x113a3f0c4bd0891 0xba41dd87e38ece 0x1f9e186833c8fcb) (w 0xcea30fc61f0b69 0x127431e47e9861a 0x11b418683e28fd7 0x1f560c987d487c7)) (q (w 0x1c923f6c2eb061d 0x5dc3f7c5170442 0x122c11e81590fe3 0x1cce21e87328fe7) (w 0xf0c29a8583095e 0x1fd61a8863b0742 0x165c39181150b99 0x113c22582e9094e))) (q (q (w 0x12f42c187f5094f 0xe841e185390a6a 0xd4431d82cb0c5e 0x1c92165c0fd0812) (w 0x14ec1e147f5844a 0xb2c3f9453b8756 0x56421342cb8c62 0x1c8a165c2cb0512)) (q (w 0x11e2391c48f08d6 0x1fde24787f38666 0x1e2411981df0c49 0x4dc3fb47f98bce) (w 0x1fee11e81150336 0x18e421e87970951 0xf0c29a85830e52 0x18ec3fd85cd0756)))) (q (q (q (w 0x1e5e11e80fd06a2 0x14e425e87330899 0x6542cb82e90776 0x3f41a8863b0f2e) (w 0x1f2c1dd4797847a 0x64428b47fb85d2 0x10f43fd8597032a 0x123c23984990c72)) (q (w 0x3f41a8863b0f2e 0x1e5e1658631047a 0x123a3fec1c9091d 0x160c39147ff88f2) (w 0xeac08783c30a6a 0x1c942cb82250b9a 0x18ec0bb8517032a 0x1882391c7fd06a2))) (q (q (w 0x1e5a310c3ab021e 0x1c4416586310e46 0x11bc10e84e88597 0x12bc17082e50826) (w 0x160c226844b0952 0xf0c29c8535097a 0x173428b83ab0366 0x165c0ca81150322)) (q (w 0x181431486330ff6 0x18c411e873301fa 0x1fba391c63f06a2 0x1884399c597032a) (w 0x18f423687f50b9a 0xd4424c8177042e 0x138620584e08c43 0x162c37d87770785))))) (q (q (q (q (w 0x1fd42e683ab095e 0xd443108639087a 0x18fc3188723042e 0xea410f84ac895f) (w 0x7bc09784df09ee 0x160c36d84850a4e 0x14e429a8537097a 0x179c17483bb0462)) (q (w 0x45408985970b6a 0x1814314863301ca 0x3f423687df0886 0xc2c0e88122825f) (w 0x13c4092845908b6 0x137c25c84b50a82 0x121410d82190826 0x1b6c25684810dca))) (q (q (w 0x14d429b858f0b06 0x17341d583c30a66 0x18cc23687df025e 0x10f407e86050c52) (w 0x12bc31d41238886 0x145c0c88596824b 0x18942da81f30dd6 0x179c0ab82330852)) (q (w 0x1bec3838351025f 0xd4423684850af2 0x57c31341d183ce 0x12e409d849d085a) (w 0x11bc346850709ca 0x104c20882e108e2 0x1b6c225844d090a 0x14e429b8699097a)))) (q (q (q (w 0x181431486330a66 0x4ee31e86f5087a 0xd4424c8639025e 0x57e0e8863d03ce) (w 0x43c086861f0b2d 0x126431c813b0786 0x18f40af85cd0756 0x79c1a8815703a2)) (q (w 0x74623687ea82bf 0xb2c31f815f0249 0x137a092c6310c76 0x1320afc47108de) (w 0x48c254421f856e 0x7c4243412388da 0x186c31242b78826 0x18f2083c233020e))) (q (q (w 0x125c31f846d0ff2 0x88428b815902a6 0x11ac11e81770e4a 0xb94208844e8597) (w 0x160c16584ac85c3 0xb2e11e82170a6a 0xb2c1e082e90e65 0x1732165c23d02ee)) (q (w 0x18fa172c3ab0fea 0x12b423f846b0922 0x14d425e8583089e 0x165c17483c50a72) (w 0x145c2e681950206 0x179c3928221044a 0xb94165821702ee 0x12b2165c63b047a)))))) (q (q (q (q (q (w 0x102423582e5894e 0x14e425e84950922 0x3f41e185350b06 0x18fc09187ea8617) (w 0x14d42c187250616 0xb2c31d80fd0786 0xe32091c631024a 0x160c172430b81a2)) (q (w 0xb9629c8535097a 0x77c053843f0295 0xd5c0d1862d03c2 0x4640c885b50a2e) (w 0xb6c174862b0b2e 0x11ac17283c505b2 0x1254248840902b2 0x179c39282330c4a))) (q (q (w 0x86c25642e581fa 0x1134209847f09be 0x14d425e8583089e 0x165c17483c50a72) (w 0x16d43b781190b9a 0x18fc1ad836106ca 0x1814314863305ca 0x8440ef42e581fa)) (q (w 0x48c11c82e48423 0x18c409282cb0c76 0x48c1d0845c8247 0x57c3fd41238c62) (w 0xadc17084850b2e 0x16d425e86db0322 0x7ec29c85370a2e 0x41c31283c303e6)))) (q (q (q (w 0x181431486330466 0x18e2083c15703ce 0x11b431e84990276 0x49629b86db090a) (w 0x1c4431f81070bcd 0x18fc092812e820f 0x41c1d585cd0e22 0x1c4a083c1e70c76)) (q (w 0x18fc1b285b503f6 0x18c409181070e22 0x7c03f8126820f 0xedc1da824e8247) (w 0x3c0068708824b 0xe8c3b8412f8c9e 0x4be004812e8277 0xc82165c05d05ad))) (q (q (w 0x5340c042e18652 0xca4182414d8eba 0xe4438e833a85cb 0x4be327812e860b) (w 0xca611482010479 0x60219dc6db0dc9 0x43c2e4435b827a 0xdf61be848c86c3)) (q (w 0xea60e287c10ec1 0xfec1ddc56508b1 0x101c24f82448823 0x117625186628853) (w 0x4aa237c56508b5 0x1040c0447180fa 0x51c0b6447f8076 0x125e0a481e2890f))))) (q (q (q (q (w 0x129e09481270301 0xb4c13380410299 0x99c20344af85aa 0x13962b6844a896b) (w 0x1254248840908d6 0x13de39a86b889e3 0x8fe11f84e304bd 0xfa41f587c70d61)) (q (w 0x149e14e82d284bf 0x15122a0c28f0861 0x10c61fd84310a9e 0x7600d801d080d) (w 0x9c225dc4bb0a79 0x9f4138456584fe 0x129623484a48af3 0x186e02380490e71))) (q (q (w 0x33e067808701d5 0x113a30fc3d908b5 0xa14249462185be 0x1bf433844938506) (w 0x18962dc86410cc6 0x1adc006800909e9 0x6240c1800889eb 0x6240c1850e8c4f)) (q (w 0x1c1e2fc800e8d1b 0x199c00680090c1d 0x3400484ec8e23 0x8cc383c7070bf2) (w 0x8bc2f4471d825e 0xe3c28082c6845f 0x1c8e1aa87708a03 0x190611982310c81)))) (q (q (q (w 0x8ba388c00f0e21 0x3c27646418c82 0x8cc2fc8627001a 0x8040fd8183025e) (w 0x12740d7412f840a 0x4bc38941af842a 0xcac191412f83f6 0x14441634201872a)) (q (w 0xb7c1498753040b 0x51c05081e48a23 0x96418684108e67 0x1b8637084848823) (w 0x1c8a274c21b09d1 0xba43414723861a 0x51c0c0476185ba 0x1dde3e1844e8ee3))) (q (q (w 0x1e5e2dc810d0ba1 0x16fe35183650b7d 0xd9438cc2dd0e31 0x44417486e28f83) (w 0x1f7e14982c28dc7 0x1f1a3f7c14703c9 0x175a245c7db0916 0x5aa2ebc3a10756)) (q (w 0xd641f147f58942 0xe9c186862287c7 0xb24139844e8ff3 0x131c26487150abe) (w 0x9e16f802700e2 0x8f2139c2210479 0x16dc09784c78c16 0x1ff613987068c17))))))) (q (q (q (q (q (q (w 0x16c409781890306 0x8cc30548018e26 0x852305c2091002 0x62400782210352) (w 0x13b2400c17d0306 0x132384c7090466 0x13607880f3057a 0x3c614982df0a99)) (q (w 0xaf6124824b0779 0x13fa1dec5d70ab5 0x8cc325454d857a 0x8cc2ff455b8bea) (w 0x128c32445d78caa 0x2c06b804c8cab 0x200e25085fc809b 0x17f42f983a70a79))) (q (q (w 0x15c42c184a10946 0xbec251874a900b 0x17ec3ed83d50572 0xd441ac840b0be2) (w 0x1cec24284830bea 0x1cf402685c9100a 0x70c301849d0c02 0x60c0c681e70406)) (q (w 0x182c11e8221031e 0x1c74110818f0bae 0x1c4c2f481830312 0xd443d786508e77) (w 0x121418186450816 0x1b6c11a825b0896 0x16242c38525097a 0x1c0425486470b02)))) (q (q (q (w 0x192421e80cd074e 0x11b425084a30ca6 0x127402686570b9e 0x79c10181c30cb2) (w 0x8cc11085d70c16 0x63c0c4871d0e76 0x131c389818d0306 0x136104873b0466)) (q (w 0x70e1198209098d 0x12ea263c3650ff5 0xf541e98351073e 0xd441e844bb88da) (w 0x1b6c29e8485073e 0x11342ab85590b06 0x131c32584bb05b2 0x194c32b843d08da))) (q (q (w 0x79c30584a1093a 0x6342cc82030cb2 0x414389818f0bae 0x182c389818d0b32) (w 0x1c720e1c1c30466 0x1c4c0e181830312 0xb7c3be85ee8387 0x10bc226828f05b2)) (q (w 0x16042c48699097a 0x113436e8484898f 0x12ec1e882d906a2 0x4443fd464b887a) (w 0xe7c32546dd86ca 0x1274300873d0a7a 0x5740b28129098e 0x1b742fa81e7009a))))) (q (q (q (q (w 0x80c30185fd087a 0x62438e8221047a 0x16540c785d70306 0x70c3058713031a) (w 0xd2c3bd80a8898f 0xf242f882010e77 0x1cf425d83e30c96 0x128c24e85f30c02)) (q (w 0x1b742fa84c7042a 0x182c05685fd087a 0x6342ca85e9009a 0x6e40f3818f0bae) (w 0x88411e82030c06 0x1c4c0c181890e3a 0x1002026c4a10386 0x6e6250849d048a))) (q (q (w 0x93a0e1c7531005 0x1c1a179c2f305ee 0xf8217bc18b030e 0x1e721e4c4390932) (w 0x131e24784910512 0x11e4199824b0f3d 0x92417f460b898e 0x5ec0ef42fd85fa)) (q (w 0x1d2e16d83c485ff 0xb6c3bec7a50b11 0x1e96205844a8f3f 0xf3a3edc2b3049d) (w 0xd242f8480585e2 0x68c0c78712900f 0x146c2c781d29013 0xfd20e9c4a90b02)))) (q (q (q (w 0x1c13743bb8776 0x1c1a137c3230b96 0x128c2f543f582ee 0x17241d385f30432) (w 0xe7c16c83d3022e 0x16c16943d389ca 0xd5424a860280b7 0x7f40ef44e586a2)) (q (w 0x203609780c49017 0x203e33883590b71 0x1902408c285084d 0x4f439048138412) (w 0x5dc1ed872d0e0e 0x1c862fc823d031e 0x1c840f981830e0d 0xd642f8834904a2))) (q (q (w 0xcd419587b70c06 0x8c42fc85b1049e 0xb641e882b91026 0x201a390c35107aa) (w 0x180c15e83590726 0x7cc11e84950452 0xd442d881830e0e 0xf44390828504f6)) (q (w 0x204c118835107aa 0x8f40e483f48e43 0x17021fac1fd0922 0x1aba2e0c35506b2) (w 0x17062e085c706ae 0x16f634583650b79 0x180c2fa83650b61 0x8c41a8872107ea)))))) (q (q (q (q (q (w 0x6c21fac1891026 0x2160df8465010a 0x1e72232c1db0301 0x171e1e78805050a) (w 0x114614284510845 0xf3c125824d05f5 0x1a5a0e2c37d038a 0x1f0a1bec5c10b7a)) (q (w 0x3e4204844f0742 0x17d41b282e90c06 0x16c407085ff022e 0xfd40c780fd06a2) (w 0x38610482311026 0x3842dec18d0b29 0x6fc0ef40e18462 0xd2c04281e08d17))) (q (q (w 0x8c407085f28e43 0x36c0c6811e81c3 0x1c8405380a509da 0x180c2f881fd0f6e) (w 0x17d41a8836506ae 0x20423d47c38b62 0x1406e408183c2 0x1edc040807b0156)) (q (w 0x17c41ac860303fa 0x93a040c5b106a2 0xe541d9834904fe 0x11421cac3cf0eae) (w 0xdc1ca87270312 0x29c05284ed007a 0x7f43db80f90e42 0xb6437743958bf2)))) (q (q (q (w 0xd241e7843d04a2 0xe6c1cc87310bfa 0x17fc205849b093e 0x1cc41fb4399831e) (w 0x9442aa86cf0daa 0x17f421e86f10892 0xe642fd439b8816 0x180c01e80370e4e)) (q (w 0x294041834a8733 0x2041ca839901ba 0xd4407087c3022e 0xfd440982310412) (w 0x1dec05284ec8103 0x29c3d540dd8696 0xc7418f84ed028e 0x102c2ff40dd81ba))) (q (q (w 0x1cf439888050776 0x5242fd849f0726 0x17e41a687ab04a2 0xc0c06e800b0c06) (w 0x38618e86010632 0x201416c839b0bfd 0x17e424f8393079e 0x4f40a485fb0632)) (q (w 0x102c21e87e0863f 0x116416c85ff0ad2 0x17f439883cf100a 0x17e424f83930e7a) (w 0x8c430083030c06 0xe5421485fa872b 0xc640708347063e 0x8241188603063a))))) (q (q (q (q (w 0xecc14f839c81c3 0x10f416f86ee853f 0x17bc2ff87310816 0x9fc13181790bf6) (w 0x17f4128827b04ca 0xec423f839c82f3 0x126c24f8179049e 0x1654301829f0bf2)) (q (w 0xa941ce431d823a 0x5e412787810762 0xc740a4849b093e 0x3740708349053e) (w 0x17c42fa811d0b2a 0xd44301835906ca 0x2041fa88130412 0x38611885b10bf2))) (q (q (w 0x10401d87270f4d 0xec41e7839d059a 0xd2414f827f049e 0xe4c2e3403b81f2) (w 0xc6404281df0292 0x7f42fc80dd0076 0x2aa01dc0f90f6e 0x77c03f80dd828e)) (q (w 0x1cc2042c08503c2 0x5e61fb849f0936 0xe7c10685410739 0x1cc410c84ad08b6) (w 0x126c24f86010bfa 0x153c39f85830462 0x5242fd81790a8a 0x11ea0bcc231027a)))) (q (q (q (w 0x5e40f181df00fa 0x45c2e4803b010a 0x11ac0fe82310412 0x21607c84090f6e) (w 0x5e61a4827f0f01 0x10b425682af048d 0x684106820b0a32 0x153c39f858308b6)) (q (w 0x17ec39883f70a8a 0x17f40ef813d0292 0x126c24f847b0c02 0xd742f88721014a) (w 0x2142fa836306ae 0x1edc07c846b0812 0x17dc2d880e103fa 0x8c410483510bda))) (q (q (w 0xe1404083f51026 0x1aa41ab85c48103 0x16541748776810b 0x3860c785ff031a) (w 0x17d420480fd0742 0x17d41b2860301f2 0x6862f985b106a2 0x9dc14c843d09e1)) (q (w 0x12f41a88621089e 0xc9c37484ad0b12 0xc2c1c7804b008e 0x135c29280ed01d6) (w 0x864256858d0b02 0x3442fb85ed074e 0x102423582310b92 0x77c03e81b08417))))))))) (q (q (q (q (q (q (q (q (w 0x82c07c420d83c6 0x17cc07e83510f6e 0x68408e8595022e 0x8c41fa88130102) (w 0x12419284828417 0x3ac07680b30096 0x16342c384d70db6 0x17b42f1873d0e8e)) (q (w 0x180c1af83670bee 0x33c18a830a84ef 0xa4426b8525048e 0x1d3429f858d0b02) (w 0x180424c85fd087a 0xe9c11885f70bda 0x67c0db42478432 0x9dc2c681ef0112))) (q (q (w 0x344123873d0e8e 0x180c1af836706b2 0x1ba41188219074e 0x16542d880fd0416) (w 0x68408b85c9023a 0x8c42f983f51026 0x2061fa823b0102 0x149416185530721)) (q (w 0x20439240d18e2a 0xa1c01440818412 0xa414383d4833f 0x71c40680c90142) (w 0x6240c1818d0e0e 0x686097811b047a 0xa341aa80f90c05 0x28405180290be2)))) (q (q (q (w 0x1c1c0e3880d0192 0x8f40c48183031a 0xd440d085f5025e 0xd541a685f0836f) (w 0xa3414080f90c06 0x2fc1a881a10bea 0x8241178725036e 0xa20f7c0810462)) (q (w 0x7bc0f18141028e 0x6dc08c812f017e 0x82411780810e4a 0xd2c2f840bf8462) (w 0xcdc3db860306aa 0x7840638079065e 0xeac070407986a2 0x28c2f884e50812))) (q (q (w 0x44c2e480bf00f2 0x6842fa81b701fa 0x8bc040812f06a2 0x1e610487250462) (w 0x16542e482e90f19 0x20607e81190226 0x2fe11582290e0d 0x832063c05d095d)) (q (w 0x15ac22f40e18422 0xb520dbc30d0fce 0x1b4a0f7c56508a2 0x17f2105c2490556) (w 0x81c3bf42118466 0xd2413f8494840f 0x91e12c876c845f 0x80213bc34305c9))))) (q (q (q (q (w 0xd410f42018106 0x87e1f5879c806b 0x143a140c1130651 0x29c3f74287801e) (w 0x8be1b8822e851b 0x131a063c005018d 0xf9c26f42998e6a 0x57e1f3815e853f)) (q (w 0x196032800500cd 0x7ba033c3710f9d 0x199c38841ef8eba 0x4ee186813a855f) (w 0x145a161c30f0f6d 0x52a166c1f903e6 0x78a0d8c1b1000e 0x52410f42e58032))) (q (q (w 0x6ec247849303be 0x160c3a6430b8392 0xc560a48298861f 0xc6618183d708d1) (w 0x109a18ec31503c5 0x101218fc4010df2 0x1652194c40904a2 0xb6c16f85f5023a)) (q (w 0xcde39e8600865f 0x93419582fb079d 0x127c2f9424d8496 0xd76166823c8687) (w 0x3ba1b1c15301c1 0x6940ee43718c36 0xe561d186fe870b 0x157411882e90b79)))) (q (q (q (w 0x168c16f86788733 0xc1618683048737 0xa94151848709d9 0x174276439d85a6) (w 0x1bcc37243b180be 0x180c39e83b38816 0x112a1ddc0790462 0x10f41e983e78f1e)) (q (w 0xe642fa849f0bfa 0x5fc13643d38462 0xde40f081df003e 0x7cc24780f9037e) (w 0x92423582c284db 0x9b4204842307a6 0x111c40983f10776 0x60c38385f905b2))) (q (q (w 0x10f424d86010312 0xe642fa849f0bfa 0x6342ca82df0bde 0x11c2124c2310aba) (w 0x101c0f183170042 0x17ec0a4815b0df2 0x127c24d82450492 0x7cc2fc82d9088e)) (q (w 0x204c0c481830e0e 0x6342ca82df0bde 0x9aa0adc2310aba 0x69408d80ab0762) (w 0xf6c0ef81e3047a 0x1c1c0f985f90292 0x1d12124c1890306 0x45c15e405f80be)))))) (q (q (q (q (q (w 0x9c413e83d5079e 0x17423881de84d7 0x17c13582d502fe 0x6240c1870703e6) (w 0x8c4409855d0492 0x1cc4107843084d7 0x94414783050bfa 0xb541698601054e)) (q (w 0x5fc0a381a709da 0x78c0f083dd027a 0x17cc12485fb04d6 0xb6403c833902b6) (w 0x60c38381f30bf2 0xb7c2f788130312 0x17d42ae818d0b2a 0x1d420adc2310732))) (q (q (w 0x51c27682d3053a 0x17e40f183dd02fe 0x6240c1870703e6 0xcd40ed84a484db) (w 0x24c1278181079e 0xd1c1318267068a 0xe74153829d0082 0xec427682d505a6)) (q (w 0x17c413680a500be 0x165416f85ef02b6 0xe642fc85f5031a 0x204c118820905b2) (w 0xd6c396415b8aba 0x13b421180f90082 0x2941318267068a 0x56c22388130462)))) (q (q (q (w 0x93e128855d0312 0x9c41cb827d079d 0x204c118824904d6 0xb4c127855d00be) (w 0x9262ae805f05aa 0x5fc1d881a503bd 0x1c1c0f9824904c7 0x8c42ae81890306)) (q (w 0x7cc13142499026 0x15740c481830e0e 0x3da131c8130462 0x17242d880bf011a) (w 0x3f40878111073e 0x93c2f8876d0f46 0xb541698251006a 0x17c12485f504c6))) (q (q (w 0x16540ad8079012a 0x6240c18707031a 0x78201ac55d0462 0x1cb207bc48f037e) (w 0x78409e81bf0532 0x125c0ad844703c6 0x6240c1870703e6 0x926409855d0462)) (q (w 0x93e01a82d504a2 0x93c0bf83850761 0x60c38381f3006a 0x204c118855d0312) (w 0x172405f823c806b 0xf041e383a301fa 0x60c38381f300f2 0x204c118855d0312))))) (q (q (q (q (w 0x96420285fa849f 0x254124426b84a2 0x9c6135826d867e 0x146c25e844f0812) (w 0x8c412785330a72 0x56c2ae881300f2 0xa763c9823c84fb 0x96412442c38df6)) (q (w 0x1c1c0f984970bf6 0x8c42ae81890306 0x36c27642499026 0x234079809f0142) (w 0xe7c2e485b1017e 0x1e8c07e810f0222 0x165440980790eda 0x6240c18707031a))) (q (q (w 0x23604a82310aba 0xf6c22782c30abd 0x96413585fb0812 0x9f42f98249011a) (w 0x7cc2fc815b00f2 0x15740c481830e0e 0x10e2046c8130462 0x77c2fe817b0542)) (q (w 0x6fc1b5843d07c2 0x180c24780f908e6 0x102420285fb0816 0x1fec25e843b089e) (w 0x16c437581110a72 0x29c05280a309da 0x16542fc815b00f2 0x60c38381f3031a)))) (q (q (q (w 0x204c118855d0312 0x102c2478602817f 0xd0c39840f38812 0x1b5437d83f7049e) (w 0x92622785550abe 0x69c0df813d01e6 0x125c0f081e30bf6 0x60c38381f302b6)) (q (w 0x204c118855d0312 0x1d940d38244849f 0x17ec0a4840103be 0x102407c86030816) (w 0x1c6425e804f089e 0xd1437581110a72 0x2fc27685b104a2 0x93c05380a50146))) (q (q (w 0x56c03c808d0be2 0x1c1c0f9818d0b2a 0x8c42ae81890306 0x8643a3408d9026) (w 0xb241cf85130b06 0x180c1a2804f079e 0x123c05585c90eca 0x45c2768601048a)) (q (w 0x69c0df81a50236 0x77c11e82510042 0xf6c2008497080a 0x1c1c0f985f90292) (w 0x8c42ae81890306 0x13042f9424f9026 0xa7c2fe8307093e 0x6cc2f185ed087a))))))) (q (q (q (q (q (q (w 0x15740c481830e0e 0x172410c857d0462 0x8f41b781170be2 0x11cc0e480f90c02) (w 0x1034079860308d6 0x93c2fd840b081e 0x60c38381f302b6 0x17d4409855d0312)) (q (w 0x8c401a85ef011a 0x1e413840f38812 0xd42f7855d1026 0x113c2aa851b0462) (w 0x77a10cc15b01e6 0xfe409e8337034e 0x6240c1870703e6 0x93e40982310aba))) (q (q (w 0xa4c078820f0721 0x17cc2fe815f0606 0xf5c24d849908d2 0x4f42d883f7056e) (w 0x69c0f081df0146 0x6342ca85e30bda 0x204c0c1870703e6 0x93c12a846b0a4a)) (q (w 0x111c21082190be2 0x1b941f8855d0312 0x1e42ac86db0c06 0x56c22785550daa) (w 0x8c401a85ef01e6 0x1e430186e5066e 0x3cc22785590db6 0xea0afc15b0462)))) (q (q (q (w 0x8bc13f85cb0402 0x1edc3dd842308ee 0x7cc3c2836f01f2 0x17c412c826c8077) (w 0x8241f8815f0076 0x1c1c223881300f2 0x17d42ae81890306 0x8c401a85ef011a)) (q (w 0x3cc22785550a36 0x127c0b6403b82b6 0x1f9c00280190be6 0x1edc1b785f10156) (w 0x1cf4240415f812a 0x46c300815f0c06 0x8f40d381bf034a 0x5241ed849703be))) (q (q (w 0x146c36d803b0bf6 0x3cc22785550ab2 0xd42f7808d0bea 0x17e40ad80790412) (w 0x6240c1870703e6 0xd640982310aba 0x13c22d86190591 0x99c3b2873d0bde)) (q (w 0x2ac2388601048a 0x6740d381a50236 0x8f41eb82510042 0x125c18f840503be) (w 0x17e40ad814907b6 0x8c40c1870703e6 0xd422388111026 0x34201dc55d0312))))) (q (q (q (q (w 0x17bc14980f1041e 0x684055831b01c6 0x17e40ad827700fe 0x51c01a818d0b2a) (w 0x1c1c0f981a703be 0x157440981890306 0x10f40f082310be6 0x11a424d84990bfa)) (q (w 0x77c09e83f707ae 0x11ac39e8601034e 0x156436a86db0902 0x17ec205844f0aaa) (w 0x7cc0ad80790076 0x15740c481830e0e 0xee11886031026 0x1b5419e831907ed))) (q (q (w 0x113c2f885550a36 0x17ec128840b017e 0x25409e81490e5a 0x1e40d381e103be) (w 0x1c1c0f9815b088e 0x204c2ae81890306 0x8c401d85f50c06 0xfdc22b8480811b)) (q (w 0x146c36a86db067a 0x113c2f885550ab2 0x17ec128840b017e 0x1e409e81490e5a) (w 0x56c223855d1026 0x34604a82310c06 0x7cc0ad80790539 0x204c0c481830e0e)))) (q (q (q (w 0x3c62ae82310bea 0x914010876509d9 0x102c2fd831f080a 0x3c429c84bd089e) (w 0x3440ef81bb034a 0x1c1c0f9815b04c6 0x204430188130306 0xec17e85f50312)) (q (w 0x157401a8447031a 0x922068c2310c02 0x78c2fd813d0816 0x7cc0ad80d1092e) (w 0x204c0c481830e0e 0xec11885f50c06 0x13842fd403b8aba 0x2340ef846b0292))) (q (q (w 0x1e4301803b034e 0x60c38381f302b6 0x204c118855d0312 0xdfc1a280be8077) (w 0xf3414180c10bea 0xc54228847701f2 0x8f40f081df0292 0x111c01d80350616)) (q (w 0x6240c1870703e6 0x1e640982310aba 0xf34227876701e1 0x6fc24787b70812) (w 0xec185823d00f2 0x1c1c0f9815b088e 0x8c42ae81890306 0x129a01ac0351026)))))) (q (q (q (q (q (w 0x624313800d001e 0x3c277403b8306 0x6240c18627001a 0x23635881f300f3) (w 0x24006800f09f9 0x7cc0fe80bf8d72 0x1fea068c1570306 0x11b434a40f1887a)) (q (w 0x157401a86e881e7 0x1ec06f40358462 0x20240cb828682b7 0x1c4c0c981fd0e6a) (w 0x11e20afc18f0e4a 0x1f520d0c333093a 0x1fd410a41a5831e 0x912107c00b00f6))) (q (q (w 0x2ac1a283ff0942 0x11cc11e80c1041e 0x65c0a581a50442 0x7c28580f9091e) (w 0x64c0af81e103be 0x63c389872503fa 0xcd407a811e82bf 0x72e0e583df0f7a)) (q (w 0x23e3de808f023d 0xd3c31882510f81 0x23c0488323022e 0x18ac02981cb039a) (w 0x1c4c2da85970c7e 0xcc2ba85e701fa 0x106436b8041007a 0x4dc10780ab048a)))) (q (q (q (w 0x78400f814b0e4a 0xce099871303be 0x1ef404883df0399 0xcc10a80d9023e) (w 0x7843928137041e 0x1ca424e84a30e26 0x181c0cc823d02be 0x78410781df003e)) (q (w 0x2024110871303e6 0xce0c78725026e 0x18b401ec0cd0e45 0x18fc31785cd0c62) (w 0xd54382408f8c7a 0x17cc2fa85f1061a 0xef404786010c06 0x28c089849d0946))) (q (q (w 0x78404a80330236 0x8f407e880902be 0x1c4c0f987250442 0x28c0f04033831e) (w 0xce01981a4811f 0x1b82048c5e503c5 0x1b9a0a5c3650756 0x120c31584090816)) (q (w 0x161c29286db05ea 0x1c04254862d0b02 0x18bc21e83a7019a 0x12842518639048a) (w 0x14c280415f88aa 0x72e16f81a58526 0x121424183670649 0xcc0af863a839b))))) (q (q (q (q (w 0x45c2e687250bce 0x1d4a0afc7250fd6 0x18f410cc4bb05b2 0x12f4250849d0c72) (w 0x1c94019863b0aee 0x1bb40ec81b88493 0x18dc1ea82b900aa 0xd64204840b0c5a)) (q (w 0x924242848306a2 0xcc31d872502be 0x1de4070415f8e26 0x5dc110851702a6) (w 0x1c94124c23d01c3 0x10f4387424f8e26 0x12a407484aa84ab 0xc1c13a8089053e))) (q (q (w 0xcfc19e80bd0176 0x110422640bb8132 0xac04a810b05c6 0x2ec316809103c6) (w 0x53c0a987790c7a 0x18cc302863b0336 0x15ec26785970c52 0x15c42c1856f0a36)) (q (w 0x2462428577097a 0xeb41d7821b0749 0x95425484ab0896 0x160c25e809102de) (w 0x1c9424285710aee 0x179c019863b0e26 0x24631486330c0a 0x102c315843f0c6d)))) (q (q (q (w 0x1d4c22582d905be 0x2ee3948639087a 0x2f631a80e3087d 0x94130804b09c5) (w 0x14c03882c900de 0x18dc05e862b05be 0x1c5436d84830816 0x15842aa85590996)) (q (w 0x18a431985e70176 0xd9c1af862d0f7a 0x165c048835106b2 0x93c08b811d0b9a) (w 0x2460af80330c76 0x4bc05dc11b0491 0x8f40c882cc817b 0x3fc2cb85cd044a))) (q (q (w 0x16d404880fd020a 0x179c3898725017a 0xe9c20483e68123 0x11e4317843d091e) (w 0x128424e84a30c72 0x88c11e81170b9a 0x7f43de863b026e 0x5643bc87fe817b)) (q (w 0x8f2074c13302a6 0x145c0cd8221023a 0x7f43de80bd01d2 0x18bc06687f8817b) (w 0xd6412c8548820b 0x1c4c0708724829f 0xe3c2bf844c81c3 0x16243168525097a)))))))) (q (q (q (q (q (q (w 0xe9c25487010b02 0x18f4317843d019a 0x128424e84a30c72 0x38411e81170b9a) (w 0x179c019863b0e4a 0x2ec2da40e18c7e 0x2ee389872501c2 0x3863e281530ef1)) (q (w 0x57e22c83870a79 0x1a642c785830856 0xf6422585550aae 0x128c31c862f087a) (w 0x38431e840b0942 0x2440f380bb0c6e 0x1c4c39280bd0c7e 0x9ca048c0330c76))) (q (q (w 0x6540c88517059a 0x74431f40bb823a 0x11b431e40bd83fa 0x54c07487790c7e) (w 0x41205ec0bd05de 0xdbc31680990946 0x11b431f87b706a2 0x16d408b85cd08d6)) (q (w 0x1ef405d80bd0236 0x1c4c2f380910fd6 0x1ada048c0330e4a 0x13d205dc6b908da) (w 0x3400784fd08da 0x60c05ec0bb0012 0x7cc0fe81f9093a 0x60c04840e98122)))) (q (q (q (w 0x7cc0bf803a820b 0x102c1ec857282df 0x1ad435b86b10d66 0x3440f3813d02de) (w 0x160c0af876882df 0x15bc2b886990b1e 0x1acc20583d90906 0x1ad435b869b0d62)) (q (w 0xd44100834882bf 0x192c16780ab042a 0x4409486f50976 0x1e40f284f509f2) (w 0x3c11d82370076 0x57c0048287001a 0x79c01984a102de 0x7cc074849d025e))) (q (q (w 0x24408280d103f2 0x57e250815e82df 0x340c680630075 0xcc068815f0012) (w 0x5bc0fc81f303ce 0x4140748091093a 0x34007812c80c7 0x18a074c3e90012)) (q (w 0x52418f40638946 0x244019806302bf 0x7e408280e903fa 0x68c143406383e6) (w 0x41600781268123 0xcb423c416f801a 0x79623686c883a3 0x1d3407684d70b19))))) (q (q (q (q (w 0x194a11bc21d0092 0xf8c30142118422 0x8cc2f985b10c02 0x116c39b844a8493) (w 0x139a127c3d90816 0x8cc2e7417182e2 0x128c2f942558b92 0x1bec1e282618742)) (q (w 0x1654174844d0abe 0x45401985d701fa 0x190402681170ab6 0xf141d0865484c7) (w 0x11342af86fb04d7 0x98c119859905d2 0x95408a81170ab6 0x13407e8443043a))) (q (q (w 0x9b601985d70c82 0xba402680fd04d5 0x12843a9865284d7 0x9ac29c84bd05d2) (w 0x45401985d70b32 0x13412a81170ab6 0x12f40e1426b8c82 0xba407e83c50a72)) (q (w 0x45413582330b2a 0x13412a81170ab6 0x98401985d70c82 0x45c2ad826b0466) (w 0x986320804d04aa 0x9ae2f982330c91 0x9ce1d382718946 0x9de13082758c82)))) (q (q (q (w 0x9f632b846d0cb1 0x9f613e8233066d 0x1c7c13e87bf0be1 0xe3c1c584a9019a) (w 0x154434c852d0b02 0x5740b2842f0556 0xa3c13b82610e26 0x10f4251826b093a)) (q (w 0x175c32084a10422 0x1c7c2f8429d8066 0xa861c7838b019a 0x18042f8809d0fcd) (w 0x1f9a15bc5b10bd2 0x16dc32b86470132 0x14a428f82b70466 0x128c135849d0542))) (q (q (w 0x7b40e642b78c82 0x17a430086030612 0x90c09083e50b62 0xe2c2178769019a) (w 0x149434c86db071e 0x9f425485810b0e 0xf3c1a882b70f7e 0x9b415682b3056a)) (q (w 0x46c13b82610436 0x128c135849d051e 0x1342508211087a 0x90e01985d70c82) (w 0x1604248827d0951 0xa8415b852506a2 0x85409c81bf0ea2 0xfc05481af0476)))))) (q (q (q (q (q (w 0xaa415580050016 0x9ac21e829d0486 0x128424e84a30422 0x85c01985d7051e) (w 0x13408d827704c2 0x8cc2f740a98c82 0x9242f841af8c8a 0xaec32342438466)) (q (w 0x17a42db86570cb2 0x128c135849d0486 0x14439c42498c82 0x2540e680fb03e2) (w 0xc243a78291052a 0x19641818313071e 0x16dc32786570c8a 0x190c304864d0b32))) (q (q (w 0x8cc11a80cd05ea 0x1604292858d097e 0x10f425485870db6 0x12c14882b0852b) (w 0x12141af81cd05c6 0x16542f4860303da 0x17b42f185f70b62 0x46c08e80330bae)) (q (w 0x1e2a0e6c641009a 0x1c0c128865107b2 0x191432c82eb05a2 0x8cc17a82950cae) (w 0x1b5436d8249039a 0x16042c485870a4a 0x9b407e827d0952 0x47413b82610436)))) (q (q (q (w 0x9ac24e80a90236 0x1284108843d0946 0xcc2eb8641009a 0x15d400e8708839b) (w 0xcc24887830916 0x58c38e401d86de 0x1ec1d4821508ee 0x1cec1a587af08e2)) (q (w 0x149411a83030eb6 0x7423584a90b02 0x10f412280a90236 0x193c38982170312) (w 0x72c0d7806706de 0x33408e82330b32 0x1284108826b04c2 0xcc2eb8277009a))) (q (q (w 0x190424e84a3039a 0x1742ba814c8437 0x1c4c10d800502ca 0x16640e581af0152) (w 0x984066811d0466 0x128410884a304d6 0x175c13b8641009a 0x1b7c07d414d8066)) (q (w 0x14bc29484bf0a3e 0x191c04c830d071a 0x195c0e581af029a 0x8cc06685990b6e) (w 0x98401985d701fa 0x2a408d811d04ee 0x1342508211093a 0x53632084a304d6))))) (q (q (q (w 0x11ac25e87950919 0xf341a081d30a42 0xb5c169825105b2 0xe3406588008397) (w 0x2741a0851d0e36 0x124423b871c83a7 0xf34071823b0306 0xec40e9825105a2)) (q (w 0x9dc38f809d0396 0x10f4251826b0152 0xcc2eb84a10422 0x17e438981cd0312) (w 0x17a4026811b0b62 0x190424e814d0c02 0x53416c81c28397 0x70e32080330bae))) (q (q (w 0x1c0c3c283350751 0x12a42c484bd0386 0x10f4054827708d6 0xcc2eb84a10422) (w 0x17c4033836f0bf2 0x128c0e6814d0396 0x15d20e1c641093a 0x70c3c1801d00ba)) (w 0x1c4c0e585f100ce 0x91425180a90066 0x73432084a1093a 0xec14d0bf2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,125730867955240634914242567),(14,123708951150653),(19,34155069318457286956556302),(25,241),(26,59),(28,936862535503929483),(29,125356406595726),(30,2454456317570733495200561242562589),(38,12550848672),(42,123708749971630),(45,936862535503962257),(47,936862533691826311),(48,7674777888649368625296),(49,123707608998071),(50,113261375783055),(51,9187568539678377894089),(60,1035953270701809766),(64,12987232991551754608670),(66,8634085116382599127127),(70,1035929631403139174),(71,968375087236792473),(72,8412557571359201657000),(73,15705358563),(93,136355684065397),(94,9150675030637351862389),(95,1116991675178483832),(99,7933036814229268979851),(103,703177750965524787600633831443),(104,101717107925112),(110,64684283645935392755212434),(112,8966153550553824026798),(113,1026944424327389391),(116,124806650757288),(120,4169446099150707097617),(121,1089988765688963158),(123,9187523484988258820246),(124,136904768684215),(130,68915413320611904489603206),(131,16107962542),(133,3122240455364105195389349438561857214248787978),(145,116009685147786),(146,1026944424931295389),(147,91819019944070),(148,94018043199622),(149,98416089710726),(150,124804368777350),(151,1515673),(157,284755528844466903997535723546),(165,36574286124847585479073817),(166,123707272437791),(167,299612925378793142669138927638),(173,981870491076845706),(175,74962256293718160435437736),(176,1342104577746755594),(181,1053937981860438154),(182,8633913992245169733770),(183,8412526040113757872262),(184,247606446115881701447854997514),(188,8597218685024632193230),(207,941344690761965702),(208,134704738558132),(210,264946977058590268117548744721),(215,13825917006),(216,599232499111751435999570624679),(219,34760233285634986286137366),(220,127558852501670),(226,5050919226832389552688293056462992),(230,136354542829629),(232,134706416476340),(242,1090003059340124272),(247,576949579437753854169768378502),(256,133055739748507),(258,1661872248267030542),(259,136904298692761),(261,8634058125027780444298),(262,8929061902373466046630),(263,56826413405907541311021203),(264,15704965226),(268,911191876894896307588303773752),(271,1080992019110232231),(279,1121514518809747640),(282,1558295504352436253),(283,279806791038574222597547048977),(287,247614002861602096447494873094),(289,9150675051530891231287),(290,16242262243),(291,255044967790932805512935505942),(294,72543851184605551442641040),(295,299616552599090953863553671218),(297,8458680984928181307452740560707666),(298,12215091228),(301,12765628834200219279389),(303,125908511481958),(304,1490972),(305,100066095104030),(308,972895730972352647),(309,14631223386),(311,4908912642396202648349303235002568),(312,12550848602),(313,102816551772189),(314,12214575133),(315,1491037),(320,12147990681),(323,1026919683100868776),(325,977373487780929670),(326,968374537145409671),(331,12175256455500821782538),(332,9187577558973266985127),(335,279807395206457740615961870370),(336,104579979445352685260849181),(343,837768498281513018),(347,64684246648823217924947997),(348,123709555318944),(350,121510666248348),(354,2170443156555344343209564252061710),(357,932356186829086859),(368,981904030141407378),(370,828762947891355783),(374,684627416971264024),(375,8855265913380808163472),(376,1085492869623087313),(377,1026944424327389329),(378,104576031414278396255133725),(379,132503232176158),(382,1080987069898670224),(383,828762948696924331),(384,72543814295617704243101838),(391,1878063174201868348),(394,75264635363083714307678375),(398,75264635363083714307678358),(399,9150666051479267508390),(404,1040432130981437511),(407,725141667850084382),(413,15532703509397612847192),(430,846777346937946272),(432,702614870398582801),(433,8929075413172348158121),(436,9039953996960513097808),(437,1121521666105204940),(438,1026944424662982860),(440,212523165492169373320940722182550256189169956884193286),(441,103366375219353),(442,12550783066),(443,1121521666105114777),(446,1117015867252736089),(448,9150598488137598763160),(449,226506979508304),(458,29319808829433623911571482),(461,8265069165717538734161),(468,616567288431679170618536394952),(472,932341339932188702),(473,4464634545524142039128),(476,123160135155868),(478,123159933321309),(484,1062978720112394410),(493,1040456870933225647),(520,287236849531992826346637746214),(529,1080992019110232232),(530,36574249204354882658869273),(546,34155733486843123370377230),(558,123159999938618),(562,6752314571529672384654),(567,1616856045618741298),(568,98416425255046),(572,134706416484532),(573,134702658117778),(587,1040432681274695830),(600,2028448957264014187361744988487686),(601,14499438098204019736582),(602,1040455773166624934),(603,15089733908562725388294),(604,15089887040847405711394),(606,3481969),(607,3547423),(609,14647165183078376472610),(612,3514641),(613,3547409),(614,3514649),(618,3514653),(619,3547421),(620,240188175866838093827227697166),(628,16617053857906804222989026431294783517),(629,3350827),(630,80273610948638),(631,1035908187906162790),(632,9187451427389522673724),(633,14757656497436332810258),(634,8929034874177625145458),(635,15369437304),(636,1080944184179867760),(637,702641815480746012),(638,1116972981198831736),(639,123709823721632),(641,1990830),(642,36574286156395326617550880),(643,15052993570294320398402),(644,13577925168710212788332),(648,4169446095851568111630),(653,3383639),(655,3449175),(657,3514711),(658,3383643),(659,936862535705018507),(664,136905573990561),(669,3984933617467656503325),(670,14020070494803673833564),(673,3023207),(675,3449191),(676,31435871735624143372337174),(678,1013429776415981724),(685,15033876576),(689,104580053358429769665429575),(691,3449203),(694,202867680837692),(700,1035947225669755014),(702,522479686430359612),(705,3416445),(706,75264524655623515829674192),(711,3383667),(729,977398780709625990),(735,9150566928848098377817),(736,1117015863091470423),(747,16107618416),(771,95667310641286),(773,616567288431679170616388649127),(775,837749804301860922),(776,927821796849270862),(777,963869287847886934),(778,981864992377716826),(779,1008886590141939808),(781,16616688715103144019930474951534026758),(783,13651113095330943262770),(784,1657386792259280913),(785,27808651554922487624187926),(786,6862729280155688550424),(787,125356406595719),(800,1523894),(836,8043712770668483002454),(837,1103483076057931942),(838,1026919683100893330),(844,3383659),(872,8412692695292820635790),(873,113813011112078),(874,3383655),(876,74962256293719262832951494),(877,3449209),(878,4464621031975742021649),(881,36574175471427282584936465),(882,13872496542763753201752),(888,36574175489444981240283174),(890,4464621031426389377080),(891,1044962122311065775),(893,3514721),(894,136904298651801),(897,1040449725382910154),(899,98967590600734),(900,100065357152390),(901,2892119),(902,117660428451898),(905,1491118),(906,3383631),(907,2892111),(909,3416411),(910,100067639132328),(911,102810176348190),(913,299616249703458678613349761050),(914,1523886),(915,1040432130981970062),(916,1925294),(917,13208413754460270542886),(919,197369921339472),(920,1089999759597133854),(921,824256600088977543),(922,16711983288),(926,136347294523422),(927,3416435),(928,8486466158039661658246),(929,3121521),(931,1711434386572542012),(932,1711431637323751453),(933,12987016787981905813536),(934,1711429987989159996),(936,68917073721254765286482070),(937,202317723689040),(938,1026944424931451080),(940,8929264583050610270409),(943,106696891032379381192032336),(944,1080977166776803345),(945,136903694680233),(946,1058442130840731787),(947,3023201),(949,828762948898046099),(951,103366442328217),(952,824254950485901447),(953,126455515504774),(954,102816686514329),(956,1094477526137757862),(958,209464549277776),(960,8486475169637500305608),(962,1121520017039089872),(963,8486331036855090659496),(964,16308920494),(968,4280153591239116816464),(970,1657452763561164880),(971,6862891440531216744481),(972,136901479940246),(973,1855536378965262368),(975,1715933587683680335),(976,208923651833948),(978,1657391190910009447),(980,240188175867049786649616834577),(982,136905573728345),(983,1040450275608510671),(984,1612380482799722594),(985,123706736386064),(986,9187568538578664751284),(987,136905573990583),(988,842273746773524627),(990,15101239470),(995,1044962122311327951),(996,12987016787981905403921),(997,194071386488912),(998,4169450602750603296800),(1000,136901815623840),(1001,226506979508328),(1003,113812742193227),(1004,1089990971155439762),(1005,1026937277300433096),(1006,74962256293719262833090758),(1007,12322906976431257542726),(1009,194071386456144),(1010,4169432588351824986129),(1011,12618090910408166268950),(1012,12618090910408166268998),(1014,9187505493132019638479),(1016,12685000872),(1017,134706416525492),(1019,9187568547375093317812),(1021,4169450602750334468113),(1022,6899911040468084064286),(1025,12550225950),(1029,136901480038566),(1031,9150422813659485626426),(1032,1117024664621293736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1319548,get4 s1319548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1319548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1904026836f0a61 0x12f43ca81c48153 0xa8415b852b06a2 0x46c08e80330bae) (w 0x128c135849d009a 0xda40e241c38c82 0xa4c0e1836f0152 0x165400e85ef05be)) (q (w 0x10f40e6814d0bf2 0x1274251821104d6 0x98401985d70942 0x1904026811d04ee) (w 0xb7c1198598803b 0x175c320804d065e 0x8cc32840a98066 0x102c241414d8bf6))) (q (q (w 0x20417487ca8387 0x1c4c0c6811f0b2a 0xcc2eb8641009a 0x742ad826101ca) (w 0x166417487cc838b 0x3f40e28233031a 0xcc2eb8641009a 0x1c4c00e855b04ee)) (q (w 0x10f42508210803b 0x175c320801d038b 0x714320401d8066 0x156a0e2c0330bae) (w 0x13416d80a9023a 0x2a601985d70c82 0x195a0e5c4a10c81 0x84439883d90466)))) (q (q (q (w 0x5842758506839b 0x3ac1c68173064e 0xbc120803501da 0xd44278865882c3) (w 0x16642db87fb06ca 0x45c131855b0466 0xcc2eb80fd0226 0x8ec0c681c5003a)) (q (w 0x5ce320804d0e26 0x12e43e3840f0299 0xc2411b86470a0e 0x9ac11a80cd061a) (w 0x127425182450cae 0x190c320804d01fa 0x1494119864d0c12 0x74108874d0b02))) (q (q (w 0xb8c20480330bae 0x12f4226844b04f2 0x84400e874d0b12 0x60c38e81b30396) (w 0x9540c685990312 0xcc2eb81c502e6 0x190413982330e26 0x1c220e9c17304aa)) (q (w 0xec40c082d50046 0x1cc40a640238e26 0x5842f88703085a 0xe341c7871f051e) (w 0x17dc108804d01fa 0x1904251826b093a 0x123c063824282c3 0x8540d481bf0046))))) (q (q (q (q (w 0x127425181610196 0xb8c204855b0236 0x112c16c827905d2 0x149434c84bd089a) (w 0x16342c0858909ae 0x17a42ca82770e9a 0x1c740b9825503a6 0x8ec0c181890472)) (q (w 0x19040268713031a 0x71400e80330bae 0x1d32011c1cb0422 0xcc2eb83a70efa) (w 0x6bc05481c5003a 0x31e0e582110046 0x156c1d0879f0e99 0x9ac0638255022e))) (q (q (w 0x175c320804d0946 0x8440e2801d0066 0x8e01181af0396 0x3ac04380890c35) (w 0xc26940c781da 0x16c2cc41a981aa 0xa3c0d782d905d2 0x1bec217874b078a)) (q (w 0x1d342c0858b0d32 0xcc2eb804d01fa 0x8440ae81c5003a 0x1c4c320802302ce) (w 0x74e1d082708397 0x12da0e5c6410396 0x22c07d8507012e 0x3ac0348047010e)))) (q (q (q (w 0x163425f84d701da 0x21e17182e70e9a 0x45c04bc27304a9 0x156c320821b809a) (w 0x33413842418396 0x175c07e8241010e 0x59c108801d0066 0x190c2f487130046)) (q (w 0x45c12a864d0c12 0x46c2db811d0b32 0x190402681cb0ab6 0xc341338646810f) (w 0xa4c11a83ff035e 0x195c0e6826b0ca2 0xf5c204849d0946 0x12f4216842f0892))) (q (q (w 0x16042c485250d32 0x7401985d70e9a 0x59c108815d038a 0x9542f487130046) (w 0x1340e5855b022e 0x95413980870c82 0x1340e5855b022e 0x74c2ad40878c82)) (q (w 0x175a0e6c1170397 0x74e0e280330efa 0x25c32081cd0099 0x7401985d70e9a) (w 0x190401181670422 0x9d40b040978e26 0x6bc2ad811704aa 0xcbc17482e705c6)))))) (q (q (q (q (q (w 0x135c292869905b2 0x25c2c6858103a6 0x7401985d7009a 0x19040118167038a) (w 0x58604382330e26 0x2bc2c684d701d5 0x16c41d5853b0e9a 0x45408c855b04aa)) (q (w 0x3f40b08595023a 0x7401985d7009a 0x8c0b38211038a 0x21c11987130c82) (w 0x53424e8730815f 0x17c432082d90e06 0xcc2eb844d029b 0x26c0d48293035e))) (q (q (w 0x178c2f68035013a 0x12f4043823300ea 0xb4147842d0b12 0x25c2c08699085e) (w 0x59c10881c502ba 0x2bc38986410046 0x46c040855a80eb 0xcc2eb8641009a)) (q (w 0x16c204dc0870466 0x162c37d809b00ea 0x1d60438233012e 0x7b4301836f09e1) (w 0xcf408585f103ce 0x71400e80330bae 0x1d42fb85e30bda 0x8cc2ca8523099a)))) (q (q (q (w 0x394056811f010e 0xdc204bc641009a 0x2760f481eb0166 0x2dc077806b0899) (w 0x1b2035c4d5099a 0x27403580e70162 0x13407e8389012e 0x135426480750bee)) (q (w 0xa442ca8589097a 0x1a64217829300ae 0x175c00e874d0b02 0x8440e2815d0066) (w 0x1c4c320802302ce 0x178c2f684b3098a 0x112a02bc0870466 0x31c0458507082a))) (q (q (w 0x3f4148805701d6 0x12f426a85f7009a 0x160434c842f0b12 0xcc2eb801d0e9a) (w 0x59c10881c502ba 0x165438986410046 0x8cc2f685e3096e 0x2a43a94057810e)) (q (w 0x6a4076804b052e 0xd425b850d00ae 0x178c2f6804d01fa 0x10bc2c484bd09aa) (w 0x743a685810d32 0x7140ae80330bae 0x190401181670422 0x21c11985950e26))))) (q (q (q (q (w 0x15c067827080af 0x13400e84d501fa 0x11c07640578c82 0x4fc00a402d805a) (w 0x141c16884b904a2 0xcbc1738069035e 0x22c044875305b2 0x3b407582370096)) (q (w 0x1d42fb85e30bda 0xa3c2c484bd0b06 0x10bc0168057004a 0x175c3a685810d32) (w 0x8440e2815d0066 0x1354389802302ce 0x190402680fd003a 0x5604382330b2a))) (q (q (w 0xb9c0a683530a0d 0x17dc2f680330bae 0x35414981af089a 0x7ac26184b909a2) (w 0x12c03580b903d2 0x175c01a80e70092 0x17dc2f182110066 0xb414784cd0466)) (q (w 0x190402680fd09aa 0x6ba000c0250002 0xb64197804f05a6 0x54000875300da) (w 0x16540168057004a 0x21c119804d01fa 0x12f426a84c900ea 0x10bc147842d0b12)))) (q (q (q (w 0x743a685810d32 0x7140ae80330bae 0x190401181670422 0x16c0d740018e26) (w 0x156c1e2874b05b2 0x13407e8713023a 0x5601985d70c82 0x45c2ad82e90789)) (q (w 0x542ca800104aa 0x160434c842f051e 0x175c02680fd0e9a 0x5740e2801d0066) (w 0x190401181670422 0x9cc04382330e26 0x60b982550c82 0x42c582730e99))) (q (q (w 0xcc2eb817304aa 0x8c0b38211003a 0x1d32000c7130c82 0x429a85830436) (w 0x190401181670422 0xcc2eb801d0e26 0x14d42c1874d0396 0x7401985d70002)) (q (w 0x190401181670422 0xeac18740018e26 0x26c2ad82550a6a 0x42d8811b0226) (w 0x59c10880870466 0xcc2eb801d0046 0x63208713009a 0x8f200ac2e90899))))))) (q (q (q (q (q (q (w 0x85c00a85950232 0x14d425e85830e9a 0x5621e812f0a72 0x760ca81910ff9) (w 0x4bc01a85eb0102 0x5600a87c90b2a 0x3f4087801d0b29 0x17ac00a8802803b)) (q (w 0x562d885f5006a 0x54011c0330bfd 0x963a18752802b 0x4bc01a87750bd5) (w 0x89c0d18214805b 0x172401685b0808f 0x6540484015802a 0x7c0f0402d8322))) (q (q (w 0x782024c1ad0ef2 0x12e00f81430122 0x17aa026c7670ea5 0x77a02bc0350942) (w 0x17e4383809103ee 0x1ee403d821480b7 0x6040bb83b10356 0x14442f9406982c6)) (q (w 0x13c25084a30bfa 0x1a42f785950302 0xd14055406982c6 0x17ac0c2806880d7) (w 0x1a62ff85e7006a 0x17242fa81170431 0x12f429e83a70742 0x17fc2b885770b06)))) (q (q (q (w 0x474126406d8066 0x20c100832307a2 0x7540ec82150696 0x17d42fd87c7063e) (w 0xd94204840b0be2 0x1214241835106b2 0x91439e85f300da 0x180425084a30bfa)) (q (w 0x4bc2d881e7093a 0x7f430180330bfe 0x17ac0f987070446 0x58c2f3406d806a) (w 0x17ac0f9870700da 0x1b600081f9006a 0x125200dc01b05c9 0x2aa03ac2850506))) (q (q (w 0x1fca040c36f06f6 0x2ac0f080f7035a 0x20e1b7837b091e 0x21e0d681a308f1) (w 0x22601a81a10bd5 0xa4c1a286d10bdd 0x7405683950156 0xdc1d085c9002a)) (q (w 0x17f42f980cb01b2 0x72425084a3042a 0xccc04381e10112 0x13b41a885f9091e) (w 0x1b400080830bea 0x77a00ac0350bd6 0x1fcc04381370096 0x54024848f0666))))) (q (q (q (q (w 0x1b401a85eb0bf2 0x56421140158002 0x1c1a024c289003b 0xbdc0348049083a) (w 0x1b40ef81a3002a 0x179c01a85eb0002 0x11e06c80468093 0x122403680330629)) (q (w 0x12400080150bce 0x12623783f6802b 0x4036801b0ee1 0x17bc288859480d3) (w 0x1c9c02783b100b2 0x11e42f9824b0846 0xd42f5849d0946 0xcc03484ed0bfe))) (q (q (w 0x402b85fd026e 0x12440368015092a 0x124202bc06d002a 0x10442f7405980da) (w 0x9fc11782d10be2 0x12542f9803f00ea 0x18041d487310646 0x11cc25084a3042a)) (q (w 0x16423581c908ee 0x24409e81490bf6 0x13b402b870700b6 0x17ac2fc803300d2) (w 0x54000806d006a 0x1b400a876280af 0x1c1a00ac5e700ae 0x88c110860b028a)))) (q (q (q (w 0xd42f585f90066 0x127410a800100da 0x6ac0ef81e100f6 0x1b401a85eb002a) (w 0x1ec0f040158002 0x93a02bc1ab042a 0x102c0114059887a 0x1f4a011c0150c06)) (q (w 0x4f421e83f70daa 0x12840ef85fd0e62 0x17ac000849d00da 0x1642fe405b806a) (w 0x180400a86030942 0x67401a85eb093a 0x8c01985ff00b6 0x16e0ac831e8047))) (q (q (w 0x179c034c1490dee 0x8c2fd8015088e 0x17ac000849d048a 0xcc2ff84a1006a) (w 0x180439e80350bd6 0xd42f58015093a 0x8e05281e0802b 0x5aa041c14903bd)) (q (w 0x17ac250817502f6 0x1b40ef8015006a 0x17e4346406d8002 0x403681ab0346) (w 0x1b62f380350bd6 0x7840f181450121 0x1b40b285e68113 0x5601a85eb002a)))))) (q (q (q (q (q (w 0x1eda036c7f701f1 0x1fcc24a408b88d6 0xbb204dc48f012f 0x242e1800d001e) (w 0x24008409d8b86 0x46359800f001a 0x2a600780090251 0x3c00680090c21)) (q (w 0x159c26e40af8cfa 0x3c00486168163 0x26432f40b3801a 0x2ca05bc5b90bd6) (w 0x2427740b38d4a 0x2e6358800d001e 0x1232063c00f09e9 0xb22067c3ef07d6))) (q (q (w 0xe841e240d584b2 0x39e19482c881cb 0x123a075c2a50245 0xdec24840ed882e) (w 0x3de08b823c81df 0x42e23982030921 0xa2a072c2e901c9 0x71c06280c3002e)) (q (w 0x6fc30540178382 0x7040ef40c38532 0x50410640c58376 0x4cc00b81dc821f) (w 0xb6c2d540178376 0x1b2a08cc7610b3a 0xf141e182e906aa 0xe8416e86768247)))) (q (q (q (w 0x2a2094c3c3078e 0x1adc06340a9801a 0x4be09381de818f 0x4fe16d87e30e95) (w 0x8320a1c3a10b41 0x2443c3414d828a 0x1400380de82c3 0xa601480c882cf)) (q (w 0x23a097c12b025d 0x12420b5c1f5034e 0x10f43414173810e 0x3c27d41858d02) (w 0x13e20c8c00d0012 0x6860068009001e 0x123a0d4c3a10d3d 0x70c33841af88e6))) (q (q (w 0x164a0e1c6690cda 0x66a081c1030212 0x16520e2c133026e 0x1762081c10306c2) (w 0x2430a41018202 0x6820e5c00f001a 0xd9434341a18d6a 0x1a6c0e541cd8b76)) (q (w 0x16bc1b285908397 0xf0c1e281cd05ba 0x74e1d585e0839b 0x1b20eac3a10399) (w 0x4cc0a981590ef2 0x31410641dd83f2 0x19dc09d868483d3 0xa1a09dc6750ba6))))) (q (q (q (q (w 0x8c432e41eb89ee 0x50c2df812883db 0xd32094c1cd03aa 0x29c09641438fba) (w 0xd4338412d814a 0x99c12f8142839b 0x1d6407587028287 0x1f7436c88110f5e)) (q (w 0xfc4133825f0f8e 0xfc40a140eb863e 0x536099814c8287 0x7f439a819302c1) (w 0x92c14487b482c3 0x1e1c0d1806d0846 0x1b9435841d583fa 0x68405f8091017a))) (q (q (w 0x2408242018346 0x1b8c2cd4105801a 0x84633886690cda 0x8660ef81530f0d) (w 0x160c254846b0a11 0x86e29c8535097a 0x89e01083450b65 0x832118c09f0ed5)) (q (w 0x832119c7350c16 0x187a0d8c7870362 0x8de36486c303ca 0x4ba0c8c5db0321) (w 0x2143484241854e 0x16e41ab865e810b 0x84610885b88487 0x52a124c0350c1d)))) (q (q (q (w 0x19bc33885d108da 0xd43cb80350b72 0x1e63588078849b 0x5c2107c07d041d) (w 0x4340a541218242 0x5e0e08016821b 0x182a036c1fd00d9 0x1cd4061414b8e6a)) (q (w 0x5c616e82c68187 0x2f40c8843d0e91 0x1af212ac0110342 0xd8a11bc6cb046e) (w 0x97e11e82ef0442 0x167c2d087230b5d 0x1fec2cd42618b5a 0x102c3f242638cda))) (q (q (w 0x166c08885b884cf 0x9ae21e86a88223 0x94e38d873f04a5 0x1fa424083f308b1) (w 0x161c28d858f0db6 0x14f2136c30d0b02 0x203c32f4025804a 0x9ce25e87a484e3)) (q (w 0x9d633083a70ba1 0x2fa13bc035055d 0x202a13cc2230442 0x24006800f024e) (w 0x11f411081dd03d6 0x260bb81fd0e6a 0x36099815900d9 0x18da0eec2df01a9)))))))) (q (q (q (q (q (q (q (w 0x2ac12780210806 0x78c08d81ab033a 0x18e4236843d03be 0x18ec39281070c7e) (w 0x6240a981590c7a 0x1ca213ec24503f2 0x4aa13ec27d0312 0xd54136412b8356)) (q (w 0x2f406381cb04aa 0x1a940c180790c26 0x72e0c180910346 0x14c33a83550275) (w 0x4ee130811909b2 0x1aac354839b0049 0x1d0404a813b0d5a 0x59c01f81e1006e))) (q (q (w 0x15c10a80cb01be 0xef40c681cb05fe 0xba4026413b802a 0x1b2c36385af0246) (w 0x19ba026c6af0d2e 0x1744330865f007a 0xd400a813b0cc6 0x3f40c683bd009a)) (q (w 0x3740f0403d8476 0x37617f805703be 0xf0c29b86db0402 0x164358412386fa) (w 0x24405d86b70d6a 0x6a406e8059833a 0x11b41d940bb8246 0x1aac35486a7087a)))) (q (q (q (w 0xdf405d81238d5a 0x19ac21e866c8177 0x2ec01a813b84c6 0x16ba05dc37d0246) (w 0x1abc36586c701e2 0xf4089837d0176 0x3f40c1823b031a 0x1aca01ec10704fa)) (q (w 0x4ea02cc09100b2 0x48c01a80bb8946 0x3c60c680fd06fa 0x1e4205dc18d0175) (w 0x10f420583ab05d2 0x1a4434785d50b3e 0x2ec1aa80f30d26 0x41c22e876f031a))) (q (q (w 0xf407e80f1006a 0x44c2e040bb820e 0x13421e81d30ff6 0x1a5c36586c70b5e) (w 0x3f40c680bb0d5e 0x128c108404d820e 0x64205dc1e7006a 0x3c605e809d021a)) (q (w 0x7ec0f384a30499 0x2ee0fd80bb022a 0x13405d803508b9 0x9f4122815f007a) (w 0x99c331403d820e 0xd433686690b36 0x197c1aa8662809b 0x3f4026c035009a))))) (q (q (q (q (w 0x63425081cd0177 0x6da079c107007a 0x19bc331866106aa 0x6740e680350cbe) (w 0x8ec24b81df012a 0x52418f849f07ae 0x41c01e80f30942 0xd641d9403d84fa)) (q (w 0x16d4079c46d087a 0x18fc31c862d0c6e 0x13ca086c63d0c76 0x16406e40038006) (w 0x9f408680630306 0x372091c03d0236 0x8ec35c81830122 0x46c13e810d0246))) (q (q (w 0x3cc33440dd807a 0x16e432f866f0cda 0x734079c0350cd6 0x37601e811b01ba) (w 0x146c3f3849f0cc1 0xd6423686e50ade 0x19bc3368669016e 0xd433885b90cbe)) (q (w 0x46c06e810d8942 0x10941ba40dd807a 0x1c942f3863d0b9a 0x57c31685b50c7e) (w 0x1f40554123848a 0x8ec24b81df0036 0x5240af84370e4e 0x37409184a10e4a)))) (q (q (q (w 0x9f401e81170236 0x1b6c37280b8807b 0x10f41ac84ab0b0e 0x184c05e81a1013a) (w 0x85c11082230022 0x73206ec0f30173 0xa7a06ec0dd04f2 0x43406e40f386ce)) (q (w 0xf611c803c81bb 0xf2086c18f0e49 0x3c4059403d8066 0x8f40f381f301a2) (w 0x9e2078c1830312 0x3c405cc4a10172 0xd5419d40f18312 0x2fc05e80790b0e))) (q (q (w 0x1c340d080b304aa 0x60c0c482210942 0x41c07881fb047a 0x16c0dc40f18412) (w 0x16e2508149048a 0x12840d086f50021 0x3440c1808d06fa 0xdcc0f381f302ae)) (q (w 0x16c0788225047a 0x9da078c107007a 0x48e0c1818903e6 0x3a41ed81f30479) (w 0x60c0c4815f07d2 0x168c08085f481d3 0x3a40e6804d0206 0x8a413b404d831a)))))) (q (q (q (q (q (w 0x134091823d0203 0x41c07881830312 0x85c3a3404d807a 0x15c40318583047a) (w 0xd6427f86e5073e 0x18dc2da805508da 0x18f431d863f0c5a 0x3c601e804d0702)) (q (w 0x68430983590de9 0x3440468011013a 0x8f425081e703e6 0x62405c81830312) (w 0x153205cc03d01e2 0x2e402d80550946 0x2e6026803d0702 0x8f43f8819504bd))) (q (q (w 0x1e92078c03d03f6 0x1284008843d0ada 0x6240d0821700f2 0x16c03cc1770442) (w 0x3c40c48279017a 0x7ec11e81770442 0x8f202dc03d0172 0xf402d822500c6)) (q (w 0x62406e405b809a 0x1c940748123047a 0x12c205cc03d00b6 0xc4412e8257075e) (w 0xcf419f8747060e 0x15bc2b8851b0b06 0x183c236802b0dca 0x199432d860d0ba2)))) (q (q (q (w 0xd432f866f0cda 0xf540cf80c881bb 0x3c601a86688193 0x284064835101ba) (w 0x71c00b8095013e 0x60c0c68189045a 0x4040fd823d042e 0x3a40c18189009a)) (q (w 0x7ec11e805b0e4a 0x189200bc03d0172 0x2e40568017006a 0x16c02683bf039e) (w 0x63c3f8835c802f 0xf400b8193032e 0xb5423a87da802f 0x24c234820b0e82))) (q (q (w 0x2c03f865d04a2 0x53c2a4849b0932 0x4f40bf81470156 0x69c20581df03c2) (w 0x19a42dc80b7101e 0x199c32f866d055e 0x8ec0e6803d806a 0x127439281830312)) (q (w 0x63405d404d802e 0x46c00b849d0e4a 0x5c24e81cd009a 0x52423381de809b) (w 0x8ec0c4804d02be 0x13600b849d0e4a 0xf202dc18d0b35 0x1bd40f381890306))))) (q (q (q (q (w 0x19ac138866d0ce2 0x1c9401a86690932 0x1c940748017093a 0xf60268017093a) (w 0xc84170824b0051 0x8c439984690936 0x8f40e481a7038e 0x9dc0fd818d0312)) (q (w 0x24c01e81890306 0x1c9424c804d01d2 0x432014c017093a 0x5c014803d893a) (w 0x1b543d881de802f 0x112c1278555033a 0x102c23683d9087a 0xbc0da81208053))) (q (q (w 0x10b4255848302a2 0x160c36d83f70856 0x155c2ac86d50d32 0xf64236844b0aaa) (w 0x18f431c840b087a 0x18ec319863f0c6e 0x1202026c209005f 0x1b6c0388483016a)) (q (w 0x18842b085590996 0x1fe029807185be 0x13624e84a10099 0x5ec10a80d9025d) (w 0x24e146802303be 0x24c0d1805903d5 0x6240c68239023e 0x14c28840938306)))) (q (q (q (w 0x2b61398588813f 0x24e0268093002d 0x1a242ee83a70049 0x2d612886f10d7e) (w 0x1aec205872f0e55 0xb5c16c8251016a 0x14c34240b585a6 0x3ec1fb83d90b5a)) (q (w 0x15842aa84bf0daa 0x1a7205bc40b0f4a 0x2dc33f85a7013e 0x102c03f40b7887a) (w 0x171434085a908da 0x2d405b86c50d76 0x1dc028800280ff 0x1cfc12980fb046e))) (q (q (w 0x1b242a58545097e 0xe36186730c3a 0xb5c34180530589 0xe9c00183fb04a2) (w 0x68435083d90366 0x1b0c35e85df0b56 0xfc03f86c903ca 0x85406580df0056)) (q (w 0x25409e817f02f6 0x1640f0802303be 0x541048339039e 0x1d4c2a183fa8007) (w 0xb4c16b82d904a2 0xac04f86868057 0x5fc0bd8215007e 0x8c0ef84fd027a))))))) (q (q (q (q (q (q (w 0x1a8c1ec8091051a 0x1b2c36086c70b5e 0x128c00186cd0d72 0x5400b81890472) (w 0x47407e804d0306 0x1e2001c093022e 0x8840c48279017a 0x1340c18003047a)) (q (w 0x2cc1b286f48007 0x34400881a1013a 0x7cc0f38183011a 0x134001806303f2) (w 0xba001c4a1093a 0x7ec0478209035a 0x122015c0170006 0x244358840b07b2))) (q (q (w 0x4406381a1017a 0xac0c18141017e 0x78c09e81a3033a 0x7ec04781ad0146) (w 0xe25080170006 0x4610681530361 0x60c015c18904ed 0x19ac0148668805f)) (q (w 0xc01a866f0cda 0x1c92014c003039a 0x7cc024c003005e 0x1972014c029009b) (w 0x33412d838f0fae 0x14633085d104ea 0x944028822901ed 0x149436a866307f2)))) (q (q (q (w 0x1e942cd85550dba 0x10f4205818d02fe 0x126c0ef8015027a 0xa42dc8049034e) (w 0xc39280350cd6 0x1240b5802e8093 0xa400180170e4a 0x19b2014c00301e2)) (q (w 0xc014802f806a 0xa600181cd009a 0x166c17487e301c9 0x1c9424f8661031a) (w 0x5f416940498816 0x29412040518792 0xa6c1b6875104d2 0x188416c865d00a2))) (q (q (w 0x3ca028c667089e 0x70c372830903e2 0x156429286db046a 0x196c21d80510aaa) (w 0x19a4205846d0c1a 0x14624f86610cda 0x6cc02880ad0951 0x19b40c18189055e)) (q (w 0x14613a846d0cd2 0x17ac2cd8725093e 0x198c08d811d0b72 0xa400b80fd0092) (w 0x19a4336866f0ba2 0x14433140598006 0x3fc2cd8049093e 0x23c3c385b9031a))))) (q (q (q (q (w 0x5dc0a9822d0376 0x16411e85eb03d2 0x19bc33686690ba2 0x1260018029002e) (w 0x122028c2fb07a9 0x1340148499006a 0xd9417485048093 0x198c2cd846d0816)) (q (w 0x16633786690b72 0x16203bc133021d 0x45c08a8113006a 0xac008405981fa) (w 0x16411e822b0452 0x4602680030092 0x12640088003005d 0xc0e640118052))) (q (q (w 0x55407540038022 0x463e384b50286 0xeb41d7821d09d1 0x10f401380250afa) (w 0x1c420982df08da 0x16d42f3859700a6 0x18ac08d811d08da 0x18f431986050c52)) (q (w 0x3f431c81070b9a 0xc25082450022 0x18c0834025802e 0x1a4012863a804f) (w 0x9600184a1048a 0x7e40a640298e4a 0x116c05880fa8057 0x1744330846d019a)))) (q (q (q (w 0x67401a80150cde 0x8ec24b81df012a 0x10dc24f8727009e 0x5240af83d7048a) (w 0x9401580fd0052 0xa628180258006 0x77c2338189063d 0xa411d802b8292)) (q (w 0x142012c003004a 0x100c13283450572 0x4d40a281590112 0x65411e817705de) (w 0x4411e81070fe2 0x5c00184a1048a 0x1c940138725004a 0xc01280e90a06))) (q (q (w 0x9608b81068023 0x89401280270479 0x39a012c7250022 0x7b4299813f0e2a) (w 0x198a013c1290232 0xbc0138029806a 0xc407a839f002a 0x4b40de805d006e)) (q (w 0x44c24b81df041a 0x8e40c680fd022e 0x1c9c02780e90476 0x91421b84a1093e) (w 0x5240c4815f0022 0x460128003002e 0x5e015823b01d1 0x4600180250022)))))) (q (q (q (q (q (w 0x12840e640258c7e 0x6240a4831f048a 0x5c00180250022 0xe0198003004a) (w 0x2a2008c1f900ed 0x10401c401782c6 0xfc01b8740804b 0x6040ab8016804f)) (q (w 0xae1228406802f 0xe61f583ed08a5 0xd22020c17f0085 0xa1413d848d08c2) (w 0x12624e86408087 0x16143c084610f6d 0xc1e584990072 0x12a404580028073))) (q (q (w 0x160401c866d087a 0x19ac2e882f50a4a 0xd42f586610cba 0x127424c839f0092) (w 0x6343924039857a 0xae401e82fb093a 0xe601c82bd07aa 0x34c0d2403d822e)) (q (w 0x19f42fc86b30b4a 0xb6417882f90d36 0x13408b83d4809b 0xa026c3b5073e) (w 0x13e17d80438086 0x13c17980cf0005 0xedc1da803d07aa 0x126401c804d0092)))) (q (q (q (w 0x45c02183d4807b 0x12401e8667024a 0x1f7a01cc49d0072 0xa4c38a85250ac6) (w 0xe0a021c79b007b 0xf616d803d087a 0x64c1408197055d 0x166c16e80430222)) (q (w 0x19841dc839f0332 0x198c24c866b0cba 0x10e24e80350072 0x19ac021803d0cd9) (w 0xd433186610cba 0x127424c839f0072 0xdbc00186408073 0x14c02d8724807b))) (q (q (w 0x19b401e8663088a 0x19ac14985eb0066 0xd4401a86610cba 0x127424c839f0072) (w 0xf613586aa8073 0x1ea2021c1850951 0x35c308404985ba 0x424024404d81b2)) (q (w 0xcac19887808093 0xe601c878104de 0x13e0768417012d 0xe2028c0190ee1) (w 0x69c0f540398eaa 0x8840c7820e80b3 0x202c02580ab001e 0x65c39a809103c2))))) (q (q (q (q (w 0x1242007c1fd0326 0xa025c1f70d16 0x1eb4311405b81f2 0xf1438b817080bb) (w 0xa4c024406385ba 0x1a61a8875e8093 0x1f9a038c203035d 0x1de1ab83c70e16)) (q (w 0xe63c2836f0071 0x2440d081f303c1 0x1e60a086b50306 0x1fe06b80d909f1) (w 0x682045c17b00ad 0x2360e0815702ee 0x1e603c87990005 0x23e0f981f90341))) (q (q (w 0x85403f803702b5 0x128c00b808d00a2 0x1e40eb81d90d6a 0x5e0478163026e) (w 0xc5404581c90341 0x11c427c81df0282 0x5c001818300f2 0x77c0d1868c80ff)) (q (w 0x1ad403f8007003e 0x1a32003c01700f2 0x68c003800b0d6a 0xb2a03fc01703be) (w 0x96c1fd868304a2 0x136c26e871b0a8e 0x1b4c1a283a8811b 0x14c34180270596)))) (q (q (q (w 0x16ac1ec808d01f6 0x32c01f80fd0d42 0x177c0bf818d0d86 0x8543e886c90946) (w 0x11dc23980470942 0x60c18a81a10442 0x76c0a481410d7a 0x5942ff807f027a)) (q (w 0x5c0018007000a 0x1e35a8079012a 0x5e0f982990005 0x1f42013c007005d) (w 0x86c1e1403f8012 0xa242114079887a 0x8cc247813300ff 0x23e102844c811b))) (q (q (w 0x24e1b780ef0155 0x41a04bc15901f1 0x7543d780ab040e 0x64c016806503a2) (w 0x25c14381830446 0x68c0d581ad0f6e 0x1960eb87350032 0x12841a2802b03a9)) (q (w 0xb417780c10156 0x6b414381830326 0x640ed81a30356 0xae03281d70e6a) (w 0x68c3f98093020d 0x194015819703ae 0x6240d681ab0032 0xa240b940198056))))))))) (q (q (q (q (q (q (w 0x6b404d84230496 0x61c143402b8346 0x582016c1a30316 0x1a340834065832e) (w 0x6ac0078735012f 0x29c05081d70346 0xe9c02e400f8256 0x18bc18680cd010e)) (q (w 0x18f43de8015012a 0x1734053862d035a 0x1a3400487d1022e 0x75c095800f0e6a) (w 0x2625181ab0346 0x3e1b583770155 0x68c0d6804f00c9 0xb60eb8735005a))) (q (q (w 0x13e16a83cd0601 0x64004816508c9 0x17619683228033 0x19604387bd020d) (w 0x41c032836f0921 0x2ac00c802d03ae 0x2600480050356 0x68c0d586fd012d)) (q (w 0x240eb8735005a 0x1f6402e84908013 0xb604984908033 0x1760ff841f0135) (w 0x1740f180890185 0x68c0d6828703fe 0xcc083405d8012 0x5b400f860e80cb)))) (q (q (q (w 0x21e01a82a3054a 0x1ef402a80e30a4d 0x103411f40558c6a 0x4c18683090522) (w 0xe341c783f707f6 0x12fc29286d501f6 0xe9c021858d0b02 0x32c02683d90ba6)) (q (w 0x11ac07e86850cee 0x1a0424e84a3042a 0x128411080170fa2 0x60c33f80af0006) (w 0x18ac34181490282 0x5409e80330cf6 0x304035804e8027 0xea403381ee802f))) (q (q (w 0x5fc0c6801700b6 0x5e001801f0292 0x10e083811d0389 0x10c18a8477002d) (w 0x1274251823d0006 0x76401981390442 0x181c01b80548087 0x52c20d8149020e)) (q (w 0x10c24e800300da 0x764009803300f6 0x4e04a801f03b6 0x52c0aa81490fe1) (w 0x854110800300da 0x76c0198013093a 0xde109801383b2 0x66c09780730049))))) (q (q (q (q (w 0x5ec0ba862b041e 0x4c01b823d02a6 0x4e019801f03b2 0xa012c80b0005) (w 0x4c01240378012 0x1fb402f4013806e 0x3f43f286630102 0x166c3e883510812)) (q (w 0x634062804b091e 0x9403e868d08f6 0x1974019866d0cce 0x7f40098725006a) (w 0x21c00b40258006 0x11dc23980350cce 0x7240bf817b0fa2 0xc01981fd062a))) (q (q (w 0x15e402d40178e4a 0xb5400b80a503de 0x5ec0a4801f05a6 0x15e200bc72502fe) (w 0x38c1d48301068a 0x5fc0c6801700ea 0xd4333847308ee 0x7f418a8149003e)) (q (w 0x5e01987250006 0x50400b8183055d 0x1c9401a865d004a 0x52a009c0010026) (w 0x125c0f181e1037e 0x127400181fd063a 0x60c0a08090802f 0x5a00fc1e303c2)))) (q (q (q (w 0x5e00080130066 0x1b2012c0030001 0x4c403081d507fa 0x1ef408e80e300ba) (w 0x7843c481a300ca 0x940fe803f03c6 0xcc00b862b0c6a 0x8ca00bc0010026)) (q (w 0x125c0f081bf08c6 0x1c9400181fd063a 0xcc0098001002e 0x202c144821e8027) (w 0x5e0d3810b00e2 0x960f980c50479 0x864070800d0055 0x8bc1d4400d83fa))) (q (q (w 0x15c04080190156 0x5c23b817b0946 0x51c0a4816f0442 0x240ef8141062a) (w 0x1cd437e8183003e 0x240f1402b83fa 0xde0fe80099016 0x4a021c1f50461)) (q (w 0x1444009404d80c6 0x1aec0428246809f 0x62439240558d02 0x7ac08281de80af) (w 0xc0fe847d09ee 0x72418a87f080b7 0x7f40bb805b004a 0xfc02b80030fa2)))))) (q (q (q (q (q (w 0xa1400e40578006 0x7600181fd092a 0xe40bc83930579 0x102431040398f0a) (w 0x155419f8351092a 0x77428a87150a3e 0x18940fe809904b2 0xc23e83bf039e)) (q (w 0xd42cd80530cd2 0x15c00a8013023a 0x125400e803880bb 0xd402e865f06de) (w 0xc0fe847d09ee 0x4c1608057022e 0x10dc0b6401d805e 0x6c01cc051080e))) (q (q (w 0x12c0168227000a 0x125c03e868d08f6 0xb0439281490106 0x7f423e84f70026) (w 0x15a00ec01d0006 0x7400481490f66 0x72016c00303fa 0x13c31740518942)) (q (w 0x18ec31c80530946 0x5240168051002a 0x7f400e80090026 0xac00640158006) (w 0x3600a801d0006 0x8401c4015820e 0x125c01b84710036 0xc0fe81490106)))) (q (q (q (w 0x12c03f848e8037 0x7f41198011037e 0xdc40580150036 0x13dc31340118006) (w 0x4400b81fd08fa 0x4bc00180150036 0x7f440581e300fa 0x60c02d40118006)) (q (w 0x440a08003002e 0x1fea00bc0150036 0x10f401a859b0486 0x8602a8690803b) (w 0x82013c0270029 0xa41608119003a 0x22c0118043004e 0x25407e818d024e))) (q (q (w 0x30c0e481e10fa2 0xa6400980170296 0xc006801b03fa 0x5e00a8011028e) (w 0x19bc32f80770cc1 0x8c02180350b72 0xa408c80fd012a 0x127c06181e10fa2)) (q (w 0x128411981c9031a 0x4414c80170932 0xc0fe800d0036 0x92400982c1002a) (w 0x4400b84a1028e 0x340144011802a 0x10ec3d0808c802f 0x94400c83c90692))))) (q (q (q (q (w 0xb2424c81690cbe 0x160c147866b01aa 0x14d402680490e2a 0x198407283a10a66) (w 0x44005800303fa 0x19a4336800d020e 0x662f5801300a6 0x10f41e2806900f1)) (q (w 0x1140ae80408037 0x1bc216828f0096 0x132c34c808f06a2 0x1d4c3fd85610aaa) (w 0x6c1d585d101b6 0x126c119866f07b2 0x4c008800303fa 0x10f4334800d020e))) (q (q (w 0x6424f866b0cda 0xd42cd85eb00a6 0x4c16080170232 0xe6c01e8790802f) (w 0x30424a8409027e 0x11c251811f077a 0x60c250814100b6 0x540b28007003e)) (q (w 0xb04008847d09ee 0x11ac006803f0026 0x7f400b80090532 0x63400a40078006) (w 0x72401d4007800e 0x13dc14c877302fe 0x25a004c00508fa 0x1f44004880b004a)))) (q (q (q (w 0x11f427b800701fa 0x2c006800303fa 0x4fc01740078022 0xc415f839f0052) (w 0x10cc21a8765001e 0x89c2048407048a 0xbf4025848f01fa 0x1a3423d80590fa2)) (q (w 0x6240c183db031a 0x202c01b81e3002a 0x11f427b80130582 0x14006800303fa) (w 0xe00380110016 0x1c0018149020d 0x8033001a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1319548 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1432 96),(R (R Z2642 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨(R u65 Z449 65),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4109⟩,⟨Z779,Z2063,Z3633,Z779⟩,⟨(R (R Z1181 u95 95) u119 119),Z2273,Z3873,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1527 96),Z2695,Z4012⟩,⟨Z546,Z1888,(R u127 (R u125 Z3165 125) 127),Z4129⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2112 u97 97),Z3721,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1256,(R u62 Z2332 62),Z3908,Z1256⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),(R u62 Z2767 62),Z4034⟩,⟨Z598,Z1958,Z3341,Z4156⟩,⟨Z948,(R (R Z2196 u47 47) u59 59),Z3774,Z948⟩,⟨(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3931,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z347 u79 79),Z1770,(R u125 Z2944 125),Z4055⟩,⟨(R Z667 u79 79),Z2025,Z3467,(R Z667 u79 79)⟩,⟨(R Z1044 u23 23),Z2240,Z3832,(R Z1044 u23 23)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2538 u97 97),Z3959,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,Z2647,Z3983⟩,⟨Z471,(R u98 Z1839 98),Z3111,Z4114⟩,⟨Z786,Z2070,Z3644,Z786⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2294,Z3877,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1538 96),Z2706,(R Z4020 u23 23)⟩,⟨(R Z559 u79 79),(R Z1899 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4136⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3737,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1267,(R u62 Z2341 62),Z3913,Z1267⟩⟩,⟨⟨Z261,(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z4040⟩,⟨Z617,(R (R Z1983 u47 47) u55 55),Z3397,Z4162⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z3789,Z961⟩,⟨(R u82 Z1332 82),Z2472,(R Z3940 u79 79),(R u82 Z1332 82)⟩⟩,⟨⟨Z357,Z1790,(R Z2962 u123 123),Z4059⟩,⟨Z690,Z2031,Z3495,Z690⟩,⟨Z1065,Z2250,Z3839,Z1065⟩,⟨Z1397,(R u98 (R u82 Z2577 82) 98),(R Z3964 u79 79),Z1397⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u125 Z1480 125),Z2664,Z3994⟩,⟨(R Z507 u66 66),Z1860,(R (R Z3120 u123 123) u128 128),Z4119⟩,⟨Z795,Z2080,Z3680,Z795⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z2302 u47 47) u61 61),Z3895,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 (R u31 Z1569 31) 63),(R (R Z2726 u55 55) u61 61),(R Z4025 u23 23)⟩,⟨Z580,Z1929,Z3317,Z4142⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3756,(R u82 Z906 82)⟩,⟨Z1286,Z2356,(R Z3919 u79 79),Z1286⟩⟩,⟨⟨Z305,Z1746,(R u88 Z2904 88),Z4044⟩,⟨Z628,(R (R Z2005 u111 111) u119 119),Z3445,Z628⟩,⟨(R u18 Z972 18),Z2223,Z3808,(R u18 Z972 18)⟩,⟨(R u31 Z1342 31),(R (R Z2484 u111 111) u128 128),Z3945,(R u31 Z1342 31)⟩⟩,⟨⟨(R Z378 u24 24),(R Z1796 u97 97),(R u62 Z2978 62),Z4063⟩,⟨Z718,Z2051,Z3553,Z718⟩,⟨(R u18 Z1081 18),Z2257,Z3859,(R u18 Z1081 18)⟩,⟨Z1414,Z2594,(R Z3970 u79 79),Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u62 Z1510 62),Z2679,Z4006⟩,⟨Z519,Z1875,(R u127 (R u125 Z3161 125) 127),Z4124⟩,⟨(R u96 Z820 96),Z2091,Z3703,(R u96 Z820 96)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u125 Z2312 125),Z3901,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u88 Z1646 88) 96),(R Z2749 u119 119),(R Z4029 u23 23)⟩,⟨Z587,(R u98 Z1942 98),Z3328,Z4150⟩,⟨(R u82 Z914 82),Z2170,Z3761,(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),(R Z2378 u126 126),Z3924,(R u82 Z1316 82)⟩⟩,⟨⟨Z329,Z1763,(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z652,Z2011,Z3460,Z652⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2233,Z3828,(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1375,Z2499,Z3952,Z1375⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1811 34),(R Z3012 u126 126),Z4105⟩,⟨(R u31 Z738 31),Z2057,Z3611,(R u31 Z738 31)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2266,Z3863,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u96 Z1425 96),(R (R Z2619 u55 55) u59 59),(R Z3974 u79 79),(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1433 96),(R Z2644 u123 123),(R Z3979 u79 79)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4110⟩,⟨Z781,Z2064,Z3637,Z781⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2275,Z3874,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1528 96),Z2696,Z4014⟩,⟨Z548,Z1892,(R u127 (R u125 Z3166 125) 127),Z4131⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2115 u97 97),Z3722,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1262,Z2333,Z3909,Z1262⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1668 1) 34),(R u62 Z2768 62),Z4036⟩,⟨Z612,(R (R Z1979 u47 47) u55 55),Z3342,Z4158⟩,⟨Z951,Z2200,Z3784,Z951⟩,⟨(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3933,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z348 u79 79),Z1777,(R u125 Z2945 125),Z4056⟩,⟨(R Z668 u79 79),Z2027,Z3488,(R Z668 u79 79)⟩,⟨Z1051,Z2241,Z3833,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2539 u97 97),(R Z3961 u79 79),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u31 Z1448 31),Z2652,Z3984⟩,⟨Z472,(R u98 Z1840 98),Z3117,Z4115⟩,⟨Z788,Z2074,Z3661,Z788⟩,⟨(R u88 Z1215 88),(R (R Z2297 u47 47) u61 61),Z3878,(R u88 Z1215 88)⟩⟩,⟨⟨Z194,(R u96 Z1540 96),(R (R Z2721 u55 55) u61 61),(R Z4022 u23 23)⟩,⟨(R Z560 u79 79),(R Z1903 u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4137⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3738,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1273,(R u62 Z2345 62),Z3914,Z1273⟩⟩,⟨⟨Z262,(R u98 Z1736 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4041⟩,⟨Z618,(R (R Z1984 u47 47) u55 55),Z3399,Z4163⟩,⟨Z966,(R (R Z2219 u111 111) u123 123),Z3792,Z966⟩,⟨(R u82 Z1334 82),Z2476,Z3942,(R u82 Z1334 82)⟩⟩,⟨⟨Z366,Z1791,Z2965,Z4060⟩,⟨Z694,Z2039,Z3496,Z694⟩,⟨Z1072,Z2252,Z3840,Z1072⟩,⟨Z1402,(R u98 (R u82 Z2583 82) 98),(R Z3965 u79 79),Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u125 Z1482 125),Z2665,Z3996⟩,⟨(R Z510 u66 66),Z1866,(R Z3121 u123 123),Z4120⟩,⟨(R u96 Z815 96),Z2083,Z3682,(R u96 Z815 96)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R u125 Z2308 125),Z3896,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u63 (R u31 Z1572 31) 63),(R u125 Z2731 125),(R Z4026 u23 23)⟩,⟨Z581,(R u98 Z1932 98),Z3319,Z4144⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3758,(R u82 Z907 82)⟩,⟨Z1288,Z2357,Z3921,Z1288⟩⟩,⟨⟨Z309,Z1751,(R (R Z2906 u119 119) u128 128),Z4045⟩,⟨Z634,(R (R Z2008 u111 111) u119 119),Z3446,Z634⟩,⟨(R u88 (R u82 Z997 82) 88),Z2227,Z3823,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u31 Z1353 31),(R (R Z2485 u111 111) u128 128),Z3949,(R u31 Z1353 31)⟩⟩,⟨⟨(R u88 Z399 88),(R u34 Z1802 34),Z2995,Z4095⟩,⟨Z720,Z2052,Z3559,Z720⟩,⟨(R u18 Z1082 18),Z2261,Z3860,(R u18 Z1082 18)⟩,⟨(R u96 Z1421 96),Z2597,(R Z3971 u79 79),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u62 Z1519 62),Z2681,Z4008⟩,⟨Z520,Z1881,(R u127 (R u125 Z3162 125) 127),Z4126⟩,⟨(R u96 Z822 96),Z2093,Z3716,(R u96 Z822 96)⟩,⟨(R u88 Z1231 88),(R u125 Z2321 125),Z3902,(R u88 Z1231 88)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u88 Z1649 88) 96),Z2753,(R Z4030 u23 23)⟩,⟨Z588,(R u98 Z1948 98),Z3333,Z4153⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2191 u47 47) u59 59),Z3762,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1319 82),(R Z2379 u126 126),Z3928,(R u82 Z1319 82)⟩⟩,⟨⟨Z336,Z1764,(R (R Z2934 u59 59) u61 61),Z4051⟩,⟨Z653,Z2019,Z3462,Z653⟩,⟨(R u82 Z1011 82),Z2235,Z3829,(R u82 Z1011 82)⟩,⟨Z1381,Z2511,Z3954,Z1381⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1826 98),(R Z3016 u126 126),Z4106⟩,⟨(R Z746 u47 47),Z2060,Z3613,(R Z746 u47 47)⟩,⟨(R u88 Z1156 88),Z2268,Z3864,(R u88 Z1156 88)⟩,⟨(R u96 Z1426 96),(R (R Z2620 u55 55) u59 59),(R Z3975 u79 79),(R u96 Z1426 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1437 96),(R (R Z2645 u119 119) u123 123),(R Z3981 u23 23)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4111⟩,⟨Z782,Z2065,Z3639,Z782⟩,⟨(R u88 Z1211 88),Z2276,Z3875,(R u88 Z1211 88)⟩⟩,⟨⟨Z146,(R u96 Z1529 96),Z2697,(R Z4017 u23 23)⟩,⟨Z554,Z1893,(R (R u125 Z3175 125) u126 126),Z4134⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3733,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1264,(R u62 Z2337 62),Z3911,Z1264⟩⟩,⟨⟨Z247,(R u34 (R u1 Z1669 1) 34),(R Z2804 u126 126),Z4038⟩,⟨Z614,(R Z1980 u47 47),Z3384,Z4159⟩,⟨Z952,Z2205,Z3786,Z952⟩,⟨(R u82 Z1329 82),(R (R Z2459 u47 47) u64 64),Z3935,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z350 u79 79),Z1780,Z2948,Z4057⟩,⟨Z671,Z2028,Z3491,Z671⟩,⟨Z1063,Z2242,Z3835,Z1063⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3962 u79 79),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u31 Z1458 31),Z2653,Z3985⟩,⟨Z497,(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z4117⟩,⟨Z790,Z2076,Z3670,Z790⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z2299 u47 47) u61 61),Z3879,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1551 u126 126),(R (R Z2722 u55 55) u61 61),(R Z4023 u23 23)⟩,⟨Z565,Z1905,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4138⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3739,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1274,(R u62 Z2348 62),Z3915,Z1274⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1739 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z4042⟩,⟨Z622,Z1985,Z3437,Z4165⟩,⟨Z967,(R (R Z2221 u111 111) u123 123),Z3801,Z967⟩,⟨Z1337,Z2479,(R Z3943 u23 23),Z1337⟩⟩,⟨⟨(R Z374 u24 24),(R Z1794 u97 97),(R u62 Z2966 62),Z4061⟩,⟨Z695,Z2042,Z3517,Z695⟩,⟨Z1074,Z2254,Z3854,Z1074⟩,⟨Z1404,(R u98 (R u82 Z2586 82) 98),(R Z3967 u79 79),Z1404⟩⟩⟩,⟨⟨⟨Z113,(R Z1494 u95 95),Z2666,Z3998⟩,⟨Z512,Z1872,(R (R Z3122 u123 123) u128 128),Z4121⟩,⟨(R u96 Z817 96),Z2086,Z3683,(R u96 Z817 96)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2309,(R Z3897 u79 79),(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u31 (R Z1574 u23 23) 31) u32 32),(R u125 Z2743 125),(R Z4027 u23 23)⟩,⟨Z585,(R u98 Z1936 98),Z3323,Z4146⟩,⟨(R u82 Z909 82),(R u98 Z2160 98),Z3759,(R u82 Z909 82)⟩,⟨(R u18 Z1299 18),Z2368,(R Z3922 u23 23),(R u18 Z1299 18)⟩⟩,⟨⟨Z315,Z1752,Z2912,Z4046⟩,⟨Z644,(R (R Z2009 u111 111) u119 119),Z3456,Z644⟩,⟨(R u82 Z1000 82),Z2229,Z3826,(R u82 Z1000 82)⟩,⟨Z1369,(R (R Z2486 u111 111) u128 128),Z3950,Z1369⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1803 34),Z3001,Z4103⟩,⟨Z722,Z2054,Z3570,Z722⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2262,Z3861,(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1423,(R (R Z2615 u55 55) u59 59),(R Z3972 u79 79),Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u62 Z1520 62),Z2682,Z4009⟩,⟨Z522,Z1882,(R u127 (R u125 Z3163 125) 127),Z4127⟩,⟨(R u96 Z823 96),Z2102,Z3718,(R u96 Z823 96)⟩,⟨Z1235,(R Z2324 u111 111),Z3906,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u62 Z2755 62),(R Z4031 u23 23)⟩,⟨Z590,(R u98 Z1949 98),Z3335,Z4154⟩,⟨Z917,(R (R Z2193 u47 47) u59 59),Z3763,Z917⟩,⟨(R u82 Z1322 82),(R Z2380 u126 126),Z3929,(R u82 Z1322 82)⟩⟩,⟨⟨Z342,Z1766,(R (R Z2935 u59 59) u61 61),Z4053⟩,⟨(R Z665 u79 79),Z2020,Z3463,(R Z665 u79 79)⟩,⟨Z1023,Z2236,Z3830,Z1023⟩,⟨(R Z1388 u95 95),Z2512,Z3955,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1827 98),Z3071,Z4107⟩,⟨Z777,Z2061,Z3620,Z777⟩,⟨(R u88 Z1158 88),Z2269,Z3866,(R u88 Z1158 88)⟩,⟨(R u96 Z1427 96),Z2630,(R Z3976 u79 79),(R u96 Z1427 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1439 96),(R (R Z2646 u119 119) u123 123),(R Z3982 u23 23)⟩,⟨Z460,(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),Z4112⟩,⟨Z784,Z2067,Z3641,Z784⟩,⟨(R u88 Z1212 88),Z2281,Z3876,(R u88 Z1212 88)⟩⟩,⟨⟨Z159,Z1532,Z2699,(R Z4018 u23 23)⟩,⟨Z558,Z1894,(R u62 Z3195 62),Z4135⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2126 34),Z3735,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1265,(R u62 Z2339 62),Z3912,Z1265⟩⟩,⟨⟨Z249,(R u34 (R Z1729 u2 2) 34),Z2859,Z4039⟩,⟨Z615,(R (R Z1982 u47 47) u55 55),Z3392,Z4160⟩,⟨Z960,Z2211,Z3787,Z960⟩,⟨(R u82 Z1331 82),(R (R Z2460 u47 47) u64 64),Z3938,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z351 u79 79),Z1789,(R u125 Z2956 125),Z4058⟩,⟨Z676,Z2030,Z3493,Z676⟩,⟨Z1064,Z2243,Z3837,Z1064⟩,⟨Z1394,(R u34 (R u18 Z2560 18) 34),(R (R Z3963 u23 23) u79 79),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u31 Z1461 31),Z2654,Z3986⟩,⟨Z504,Z1852,(R (R Z3119 u123 123) u128 128),Z4118⟩,⟨Z792,Z2077,Z3675,Z792⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z2300 u47 47) u61 61),Z3881,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 (R u31 Z1566 31) 63),(R (R Z2724 u55 55) u61 61),(R Z4024 u23 23)⟩,⟨Z569,(R u34 Z1922 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4139⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2152 98),Z3741,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1285,(R u62 Z2349 62),Z3916,Z1285⟩⟩,⟨⟨Z300,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z4043⟩,⟨Z625,Z1991,Z3439,Z625⟩,⟨Z970,(R (R Z2222 u111 111) u123 123),Z3803,Z970⟩,⟨Z1341,(R (R Z2482 u111 111) u128 128),Z3944,Z1341⟩⟩,⟨⟨(R Z377 u24 24),(R Z1795 u97 97),(R u62 Z2977 62),Z4062⟩,⟨Z697,Z2045,Z3525,Z697⟩,⟨Z1076,Z2255,Z3858,Z1076⟩,⟨Z1410,(R u98 (R u82 Z2587 82) 98),(R Z3969 u79 79),Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1500,Z2678,Z4000⟩,⟨Z517,Z1874,(R Z3123 u128 128),Z4122⟩,⟨(R u96 Z819 96),Z2088,Z3684,(R u96 Z819 96)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R u125 Z2310 125),(R Z3900 u23 23),(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u88 Z1643 88) 96),(R u125 Z2744 125),(R Z4028 u23 23)⟩,⟨Z586,(R u98 Z1938 98),Z3327,Z4148⟩,⟨(R u82 Z910 82),(R u98 Z2163 98),Z3760,(R u82 Z910 82)⟩,⟨Z1311,Z2370,Z3923,Z1311⟩⟩,⟨⟨(R Z326 u23 23),Z1754,Z2920,Z4047⟩,⟨Z650,(R (R Z2010 u111 111) u119 119),Z3458,Z650⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2230,Z3827,(R u88 (R u82 Z1007 82) 88)⟩,⟨Z1370,Z2488,Z3951,Z1370⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1810 34),Z3007,Z4104⟩,⟨Z723,Z2055,Z3602,Z723⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2265,Z3862,(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1424,(R (R Z2616 u55 55) u59 59),(R Z3973 u79 79),Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1521 u32 32),Z2691,Z4010⟩,⟨Z541,Z1887,(R u127 (R u125 Z3164 125) 127),Z4128⟩,⟨(R Z825 u79 79),Z2103,Z3719,(R Z825 u79 79)⟩,⟨Z1242,Z2329,Z3907,Z1242⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),(R u62 Z2761 62),(R Z4032 u23 23)⟩,⟨Z596,Z1955,Z3339,Z4155⟩,⟨Z925,(R (R Z2195 u47 47) u59 59),Z3765,Z925⟩,⟨(R u82 Z1323 82),Z2435,Z3930,(R u82 Z1323 82)⟩⟩,⟨⟨Z345,Z1768,(R (R Z2938 u59 59) u61 61),Z4054⟩,⟨(R Z666 u79 79),Z2021,Z3464,(R Z666 u79 79)⟩,⟨Z1032,Z2239,Z3831,Z1032⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2537 u97 97),Z3957,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1828 98),Z3085,Z4108⟩,⟨Z778,Z2062,Z3632,Z778⟩,⟨(R u88 Z1161 88),Z2271,Z3868,(R u88 Z1161 88)⟩,⟨Z1429,(R (R Z2641 u119 119) u123 123),(R Z3977 u79 79),Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
