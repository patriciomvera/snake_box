import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1637979 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146674501828630) (lf 131407143526599) (lf 102265050841116)) (node (lf 12013707411) (lf 13490512009) (lf 1974385) (lf 131956428636256)) (node (lf 12081004712) (lf 133605092909203) (lf 8389369917) (lf 12081004712)) (node (lf 1360113478899417102) (lf 1810525) (lf 3408215) (lf 1360113478899417102))) (node (node (lf 13356032135) (lf 106115288719529) (lf 136904835915945) (lf 138550143057966)) (node (lf 117659959222418) (lf 128657491845258) (lf 1085498367919587536) (lf 136355683172466)) (node (lf 127005875298439) (lf 47834326425623) (lf 991297) (lf 127005875298439)) (node (lf 106114751783085) (lf 139103322218701) (lf 3539303) (lf 106114751783085))) (node (node (lf 7453250302387237781643) (lf 102816283967642) (lf 131407546245291) (lf 126456320278586)) (node (lf 1286173) (lf 183623811153990) (lf 134156727763122) (lf 1286173)) (node (lf 8560118009301034123400) (lf 972895731106496662) (lf 3490079) (lf 8560118009301034123400)) (node (lf 1466419) (lf 123710025212065) (lf 3449251) (lf 1466419))) (node (node (lf 385039) (lf 6912811079) (lf 139104127639725) (lf 123159664394326)) (node (lf 6509830173) (lf 1080987069898653896) (lf 1117027414004367540) (lf 6509830173)) (node (lf 1053937981860438154) (lf 1117015867454554312) (lf 3522871) (lf 1053937981860438154)) (node (lf 1089973376620331187) (lf 194621209362531) (lf 138548129792016) (lf 1089973376620331187)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 8781695141208057757862) (lf 123155772080156)) (node (lf 12013756563) (lf 14564270217) (lf 7583965233) (lf 128658296356966)) (node (lf 30239724199943) (lf 1089990970819895442) (lf 16980541676) (lf 30239724199943)) (node (lf 131403519221931) (lf 51133398229021) (lf 3539287) (lf 131403519221931))) (node (node (lf 109962438246537) (lf 136902151184553) (lf 136904835670185) (lf 119858981978166)) (node (lf 6107144219) (lf 7315529805) (lf 1085497268139327664) (lf 6107144219)) (node (lf 1035927981128999046) (lf 1540278906820018198) (lf 3162371) (lf 1035927981128999046)) (node (lf 106114751783057) (lf 139103053652125) (lf 3441003) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 106115288670369) (lf 131407411765419) (lf 136351925076026)) (node (lf 990879889489084564) (lf 1712209) (lf 66528306159701) (lf 990879889489084564)) (node (lf 58827831894059) (lf 66526963769431) (lf 3326245) (lf 58827831894059)) (node (lf 63225878470707) (lf 123709890961617) (lf 3416479) (lf 63225878470707))) (node (node (lf 95667176464518) (lf 127008023060679) (lf 132507057627309) (lf 133055269191766)) (node (lf 106113677893777) (lf 50033618231379) (lf 66528305946681) (lf 106113677893777)) (node (lf 7315234859) (lf 1558296054712582170) (lf 3350935) (lf 7315234859)) (node (lf 7852171315) (lf 16242262243) (lf 1523770) (lf 7852171315)))) (node (node (node (lf 9597689991) (lf 101167352135846) (lf 1908841) (lf 133051376877596)) (node (lf 116558702747794) (lf 7181393995) (lf 132507192107185) (lf 138553901154406)) (node (lf 100617059377319) (lf 14832804051) (lf 1958111) (lf 100617059377319)) (node (lf 1071953480082866342) (lf 123709890977997) (lf 3490139) (lf 1071953480082866342))) (node (node (lf 11476770955) (lf 1414163272303001642) (lf 1117024664621220008) (lf 131953610063926)) (node (lf 102814874558603) (lf 13758980237) (lf 1666395641519685682) (lf 102814874558603)) (node (lf 11879653543) (lf 122610110881943) (lf 3449251) (lf 11879653543)) (node (lf 132504104607917) (lf 9298167940976811278492) (lf 3457393) (lf 132504104607917))) (node (node (lf 918828891648401546) (lf 106115221553312) (lf 1062978719843958954) (lf 123158187999296)) (node (lf 1288047087359016974) (lf 7583965201) (lf 136905641320629) (lf 1288047087359016974)) (node (lf 129204361732267) (lf 136904298930391) (lf 3457327) (lf 129204361732267)) (node (lf 133602945179827) (lf 1013431976714764496) (lf 105562780467216) (lf 133602945179827))) (node (node (lf 97317584773261) (lf 117661167575174) (lf 1135039063399170220) (lf 126458467762266)) (node (lf 105563922071696) (lf 50033618214931) (lf 136904835801273) (lf 105563922071696)) (node (lf 15906218155) (lf 121510733373595) (lf 3342661) (lf 15906218155)) (node (lf 16443154611) (lf 1612345848116297766) (lf 1835104) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 136905372803303) (lf 123156980039726)) (node (lf 118209782145171) (lf 129207314768011) (lf 132507057856721) (lf 138554169589866)) (node (lf 127004935774343) (lf 14564368533) (lf 1024097) (lf 127004935774343)) (node (lf 1450033) (lf 139103053766861) (lf 3162467) (lf 1450033))) (node (node (lf 13624270987) (lf 102816351084699) (lf 1630362445917274154) (lf 105565599039546)) (node (lf 837755303000948874) (lf 14832738445) (lf 134706483585203) (lf 837755303000948874)) (node (lf 15637815465) (lf 118211661586583) (lf 3457291) (lf 15637815465)) (node (lf 132503030800529) (lf 14967070935) (lf 3473779) (lf 132503030800529))) (node (node (lf 139279) (lf 1745101) (lf 139104396091627) (lf 133053792796736)) (node (lf 157231907782670) (lf 132506252353737) (lf 139104933028021) (lf 157231907782670)) (node (lf 129205167055019) (lf 1008925627905638600) (lf 3408183) (lf 129205167055019)) (node (lf 133603213631667) (lf 1013430876934635680) (lf 126453501706256) (lf 133603213631667))) (node (node (lf 7674638256168252850312) (lf 7047028807) (lf 16040943847) (lf 136354072559706)) (node (lf 160532187676712) (lf 133605092925651) (lf 136904768684216) (lf 160532187676712)) (node (lf 1062946280693907596) (lf 999920078253867162) (lf 3457359) (lf 1062946280693907596)) (node (lf 1098979476296319124) (lf 128108608643271) (lf 1982578) (lf 1098979476296319124))))) (node (node (node (node (lf 141838208024582) (lf 1396146674501730326) (lf 127008828350631) (lf 105563585773596)) (node (lf 10403111059) (lf 14564335817) (lf 7584194609) (lf 133055940280416)) (node (lf 1368103) (lf 1089990970954121427) (lf 14020088509751603462204) (lf 1368103)) (node (lf 1360113478899384334) (lf 68725987057755) (lf 3424599) (lf 1360113478899384334))) (node (node (lf 7305658333200028598407) (lf 136902151184567) (lf 136905372803273) (lf 102266795671606)) (node (lf 117659959222406) (lf 1679437) (lf 1085498367919587504) (lf 138554706460786)) (node (lf 819750800968704134) (lf 1540279456911474758) (lf 925793) (lf 819750800968704134)) (node (lf 132503030849709) (lf 123709890863261) (lf 3309929) (lf 132503030849709))) (node (node (lf 15944059559947) (lf 35738222026781) (lf 130307900334251) (lf 128655343566906)) (node (lf 121506840682651) (lf 183623811153934) (lf 1099011914909499570) (lf 121506840682651)) (node (lf 1400875) (lf 999917878962077846) (lf 3522847) (lf 1400875)) (node (lf 32439284441139) (lf 123710025179345) (lf 3187075) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 6912925767) (lf 130307900154029) (lf 126458199326806)) (node (lf 4362346513) (lf 1008921229187940496) (lf 1135041812513849524) (lf 4362346513)) (node (lf 1053944578930204810) (lf 1794139) (lf 3391803) (lf 1053944578930204810)) (node (lf 1089971177462849682) (lf 133606435250403) (lf 1277980) (lf 1089971177462849682)))) (node (node (node (lf 9799024774) (lf 101717107859607) (lf 1044962122311188646) (lf 126454307012636)) (node (lf 14161240211) (lf 15638012041) (lf 13577312604388730732592) (lf 131956831289446)) (node (lf 56628540203047) (lf 1089990970954113170) (lf 16980541660) (lf 56628540203047)) (node (lf 131403519221927) (lf 68725718605853) (lf 3391835) (lf 131403519221927))) (node (node (lf 1138699) (lf 864792845495992488) (lf 1117024664621465768) (lf 123157516910646)) (node (lf 50031738724379) (lf 14027432139) (lf 1990771) (lf 50031738724379)) (node (lf 3288670247) (lf 122610110882003) (lf 3187075) (lf 3288670247)) (node (lf 132504104607919) (lf 9298167940976811344076) (lf 3457387) (lf 132504104607919))) (node (node (lf 112710479126669) (lf 12953518256) (lf 1071986469458690250) (lf 138550948364346)) (node (lf 990879889489084556) (lf 5436416017) (lf 13724936103172250435636) (lf 990879889489084556)) (node (lf 58827026554891) (lf 123709622509781) (lf 3211559) (lf 58827026554891)) (node (lf 63225610002451) (lf 123709890961569) (lf 1179664) (lf 63225610002451))) (node (node (lf 1187857) (lf 118210990497927) (lf 139104127393965) (lf 136353804124246)) (node (lf 123705863938193) (lf 63227757764691) (lf 136905641238745) (lf 123705863938193)) (node (lf 4094042157) (lf 1558295504352788506) (lf 3547567) (lf 4094042157)) (node (lf 4094107701) (lf 1892455) (lf 1572928) (lf 4094107701)))) (node (node (node (lf 10134560903) (lf 101167352135830) (lf 66527500755017) (lf 136349911810076)) (node (lf 116560313360530) (lf 129207314784459) (lf 132507192074449) (lf 131957099724906)) (node (lf 127005338443943) (lf 16443416787) (lf 1949918) (lf 127005338443943)) (node (lf 1071953480082866318) (lf 139103322218715) (lf 3539291) (lf 1071953480082866318))) (node (node (lf 13624254603) (lf 1414163272303001626) (lf 1925227) (lf 133053121708086)) (node (lf 120409073885339) (lf 14832771277) (lf 1666395090623021106) (lf 120409073885339)) (node (lf 12416524455) (lf 119311441649815) (lf 3482023) (lf 12416524455)) (node (lf 132503030833297) (lf 9298154428528259072156) (lf 3482023) (lf 132503030833297))) (node (node (lf 918828892453707914) (lf 178126521466952) (lf 1071985919098699946) (lf 126456722931776)) (node (lf 157232310468630) (lf 132506252353741) (lf 139104664576213) (lf 157232310468630)) (node (lf 102815948431499) (lf 136903762043081) (lf 3506479) (lf 102815948431499)) (node (lf 133603213615283) (lf 1013431976714764448) (lf 117657408552976) (lf 133603213615283))) (node (node (lf 7674566190327676371080) (lf 126457260597382) (lf 16175194347) (lf 128657491050586)) (node (lf 123156108116112) (lf 63227757748243) (lf 136905574121688) (lf 123156108116112)) (node (lf 11879686285) (lf 122610245066955) (lf 3162439) (lf 11879686285)) (node (lf 12416622741) (lf 1612345848116068390) (lf 1884262) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 66524816023607) (lf 132506789404873) (lf 128654538260526)) (node (lf 118209782145159) (lf 128657491853515) (lf 132507057856689) (lf 133057014022256)) (node (lf 100617059360903) (lf 16443482325) (lf 1024065) (lf 100617059360903)) (node (lf 35737416622097) (lf 139103053766813) (lf 3424615) (lf 35737416622097))) (node (node (lf 11476885643) (lf 12550815914) (lf 1630361895557480490) (lf 117660227125306)) (node (lf 981870491076804746) (lf 15906480269) (lf 133605898215603) (lf 981870491076804746)) (node (lf 12416524425) (lf 122609976533143) (lf 3408159) (lf 12416524425)) (node (lf 132504104607889) (lf 123160269373654) (lf 3506547) (lf 132504104607889))) (node (node (lf 3154255887) (lf 14228750536) (lf 132507057873101) (lf 136352327729216)) (node (lf 1318945) (lf 123709085524113) (lf 136905641074869) (lf 1318945)) (node (lf 129204361715851) (lf 1117015867454570708) (lf 3424567) (lf 129204361715851)) (node (lf 133602945163411) (lf 1859683) (lf 128652524994576) (lf 133602945163411))) (node (node (lf 7674638256168252833928) (lf 14027399367) (lf 16040943791) (lf 138553095848026)) (node (lf 1417385) (lf 133605361361107) (lf 1121530463204868280) (lf 1417385)) (node (lf 1433647) (lf 999920078253801626) (lf 3490127) (lf 1433647)) (node (lf 1499191) (lf 128108608643239) (lf 2031736) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 1071984270166999238) (lf 117658213859356)) (node (lf 12013723795) (lf 15638077641) (lf 7584161873) (lf 136354475212896)) (node (lf 30239724216359) (lf 981902380739747986) (lf 139104664527069) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 53332555816989) (lf 3473751) (lf 1360112928808026126))) (node (node (lf 92368641532038) (lf 136901614297257) (lf 136905372803241) (lf 105565330604086)) (node (lf 1269787) (lf 5436448843) (lf 1085498367919390896) (lf 138555109113976)) (node (lf 1035927981531660455) (lf 1540279456911474710) (lf 925761) (lf 1035927981531660455)) (node (lf 106114751783081) (lf 139103322218653) (lf 3342697) (lf 106114751783081))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 130307900137643) (lf 131953878499386)) (node (lf 121506840682637) (lf 183623811121166) (lf 133605831098546) (lf 121506840682637)) (node (lf 32438747504683) (lf 999917328870719638) (lf 3178789) (lf 32438747504683)) (node (lf 63225610018867) (lf 123710025179297) (lf 3219847) (lf 63225610018867))) (node (node (lf 79174434898054) (lf 5839052807) (lf 139104396091597) (lf 128657222615126)) (node (lf 6509830161) (lf 1080978823225868432) (lf 1135043461982617780) (lf 6509830161)) (node (lf 1053944579064422538) (lf 1558296054712647754) (lf 3506491) (lf 1053944579064422538)) (node (lf 1089973376486105234) (lf 15705358563) (lf 1425454) (lf 1089973376486105234)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 1071984270166769830) (lf 128653330300956)) (node (lf 14161436819) (lf 8560262142083443769480) (lf 132507192107241) (lf 133056342933606)) (node (lf 56628003266567) (lf 7852433491) (lf 16980476124) (lf 56628003266567)) (node (lf 131403384971407) (lf 68725987057693) (lf 3440987) (lf 131403384971407))) (node (node (lf 80396297311661228071944203) (lf 1116994424628740264) (lf 1080992019110232232) (lf 126456051843126)) (node (lf 6107389979) (lf 14832738507) (lf 1666395641519816786) (lf 6107389979)) (node (lf 7046766631) (lf 119311441748119) (lf 3326211) (lf 7046766631)) (node (lf 132503030849681) (lf 8265136760400524181660) (lf 3506539) (lf 132503030849681))) (node (node (lf 112711552966797) (lf 12953518240) (lf 1071986469458690218) (lf 117660629778496)) (node (lf 990878240020267148) (lf 7584096337) (lf 139104933028083) (lf 990878240020267148)) (node (lf 102816082665643) (lf 136903762043093) (lf 3408175) (lf 102816082665643)) (node (lf 11289920813158069854226) (lf 123709890896033) (lf 100065222246416) (lf 11289920813158069854226))) (node (node (lf 88520417992845) (lf 127008023044231) (lf 1080994218401956012) (lf 138552827412566)) (node (lf 123708011454621) (lf 63228026200147) (lf 136905641238713) (lf 123708011454621)) (node (lf 11879686315) (lf 122610379350227) (lf 3178821) (lf 11879686315)) (node (lf 12416622771) (lf 57731273252903) (lf 1753174) (lf 12416622771)))) (node (node (node (lf 11208302727) (lf 101167352037526) (lf 66527500754985) (lf 138548935098396)) (node (lf 1237015) (lf 120410282221707) (lf 132507192074417) (lf 133056611369066)) (node (lf 100616656707719) (lf 14832836821) (lf 1024121) (lf 100616656707719)) (node (lf 1071953480082833550) (lf 123709890977949) (lf 3318163) (lf 1071953480082833550))) (node (node (lf 10403045515) (lf 1414163272302936090) (lf 1630362445917470794) (lf 136351656640566)) (node (lf 120409073868947) (lf 15906513101) (lf 134706483716307) (lf 120409073868947)) (node (lf 15637749927) (lf 122609976631495) (lf 3514795) (lf 15637749927)) (node (lf 106114751733905) (lf 15101321435) (lf 3391859) (lf 106114751733905))) (node (node (lf 1171471) (lf 1679561) (lf 1941613) (lf 128655746220096)) (node (lf 157232310468622) (lf 123709085556881) (lf 139104664576181) (lf 157232310468622)) (node (lf 129205167038635) (lf 136904298930389) (lf 3522863) (lf 129205167038635)) (node (lf 133602810945683) (lf 1013431976714698912) (lf 119856431841296) (lf 133602810945683))) (node (node (lf 7674638247921714299016) (lf 126458200121478) (lf 16175194343) (lf 131956025983066)) (node (lf 123158188531868) (lf 12470512451469814947858) (lf 136905574121656) (lf 123158188531868)) (node (lf 15906250925) (lf 120410684874907) (lf 3408207) (lf 15906250925)) (node (lf 16443187381) (lf 1612345298024710182) (lf 1917034) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 106115288719541) (lf 132506789404841) (lf 131953073193006)) (node (lf 100065692762246) (lf 119860459298954) (lf 132507057660081) (lf 136355548954736)) (node (lf 127005875364007) (lf 14832803989) (lf 991345) (lf 127005875364007)) (node (lf 62126769446959) (lf 139103322218709) (lf 3457383) (lf 62126769446959))) (node (node (lf 13624369291) (lf 12550815898) (lf 131407546245347) (lf 119859250413626)) (node (lf 981886983818403986) (lf 8707854109071898132620) (lf 134156727894226) (lf 981886983818403986)) (node (lf 15637881001) (lf 999917878962176198) (lf 3440927) (lf 15637881001)) (node (lf 7084346957107568115856) (lf 123710025212121) (lf 3539315) (lf 7084346957107568115856))) (node (node (lf 3154239499) (lf 1630279) (lf 132507057873069) (lf 138551351017536)) (node (lf 2214830097) (lf 132505178546321) (lf 139104664330421) (lf 2214830097)) (node (lf 129205167022219) (lf 1117012018962530504) (lf 3473719) (lf 129205167022219)) (node (lf 133603213598867) (lf 63229100089443) (lf 131951059927056) (lf 133603213598867))) (node (node (lf 5570453523) (lf 14564270279) (lf 16040911023) (lf 126458870415456)) (node (lf 1482921) (lf 133605361377491) (lf 2072701) (lf 1482921)) (node (lf 11142049619144025096206) (lf 990912328639266970) (lf 3539279) (lf 11142049619144025096206)) (node (lf 30239992635415) (lf 131407277777063) (lf 2064508) (lf 30239992635415))))) (node (node (node (node (lf 1204359) (lf 101717107957927) (lf 1071984270166999206) (lf 119857237147676)) (node (lf 14161207443) (lf 15638143177) (lf 7584161841) (lf 138553498501216)) (node (lf 56628003282983) (lf 1089988771796639890) (lf 139104597410012) (lf 56628003282983)) (node (lf 97318524510375) (lf 51133398294557) (lf 3490135) (lf 97318524510375))) (node (node (lf 109962438189190) (lf 136902151184565) (lf 132506789159081) (lf 117659958689846)) (node (lf 3959660571) (lf 7315497035) (lf 1085498367650955440) (lf 3959660571)) (node (lf 1035923583082487942) (lf 1540279456911376406) (lf 794689) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 139103053717661) (lf 3391851) (lf 132503030849705))) (node (node (lf 112710479093899) (lf 68723570860061) (lf 131407411962027) (lf 133053390143546)) (node (lf 720662262378037388) (lf 183623408467982) (lf 2007157) (lf 720662262378037388)) (node (lf 32438747488267) (lf 1777753) (lf 3195173) (lf 32438747488267)) (node (lf 32439284424723) (lf 123710025113761) (lf 3391869) (lf 32439284424723))) (node (node (lf 95667176464522) (lf 12027736550504451858438) (lf 139104396091565) (lf 131955757547606)) (node (lf 6510092321) (lf 1728595) (lf 2039929) (lf 6510092321)) (node (lf 1417261) (lf 1558296054712647706) (lf 3522875) (lf 1417261)) (node (lf 4094074931) (lf 16242229475) (lf 1490998) (lf 4094074931)))) (node (node (node (lf 2617368583) (lf 828762948696850582) (lf 1071983720075411622) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 1663051) (lf 132507192107217) (lf 136354877866086)) (node (lf 10847144912192706764806) (lf 14564368595) (lf 139104597410012) (lf 10847144912192706764806)) (node (lf 792729753094504590) (lf 123709890978005) (lf 3473755) (lf 792729753094504590))) (node (node (lf 10403029131) (lf 1531963) (lf 1117020816129196200) (lf 128655075131446)) (node (lf 102814874558611) (lf 15906480331) (lf 1666395641519816754) (lf 102814874558611)) (node (lf 7046832169) (lf 122610110881991) (lf 3350935) (lf 7046832169)) (node (lf 106114751766673) (lf 9298167940976811344028) (lf 3539307) (lf 106114751766673))) (node (node (lf 918820095555379338) (lf 12953452704) (lf 1071986469458493610) (lf 119859653066816)) (node (lf 990879889489035404) (lf 6510223377) (lf 136905641320661) (lf 990879889489035404)) (node (lf 96218878664843) (lf 123709622509769) (lf 3440943) (lf 96218878664843)) (node (lf 102816619602099) (lf 123709622460577) (lf 102264245534736) (lf 102816619602099))) (node (node (lf 114909770817679) (lf 126458200129735) (lf 1135037413930401964) (lf 123159932829786)) (node (lf 123708011454609) (lf 63228026216531) (lf 136905641107641) (lf 123708011454609)) (node (lf 11611234445) (lf 121510733439131) (lf 3293509) (lf 11611234445)) (node (lf 12148170901) (lf 1612345848116297798) (lf 1785946) (lf 12148170901)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 13282196226605859799080) (lf 117659421818926)) (node (lf 5838921751) (lf 129206375243915) (lf 132507191877809) (lf 136355146301546)) (node (lf 127005875314855) (lf 16443449557) (lf 1024113) (lf 127005875314855)) (node (lf 1071952929991475342) (lf 139103053766869) (lf 3514795) (lf 1071952929991475342))) (node (node (lf 11476787339) (lf 1414162721943142426) (lf 1630362445917470762) (lf 138550679928886)) (node (lf 120409073868939) (lf 15906611405) (lf 134706483716275) (lf 120409073868939)) (node (lf 12416589993) (lf 122609976631447) (lf 3547567) (lf 12416589993)) (node (lf 132504104607913) (lf 15101321431) (lf 3424627) (lf 132504104607913))) (node (node (lf 3154255887) (lf 1745097) (lf 68727060930667) (lf 131954281152576)) (node (lf 157232310435854) (lf 132505178579089) (lf 139104933028053) (lf 157232310435854)) (node (lf 102816082649227) (lf 136904298930377) (lf 3162419) (lf 102816082649227)) (node (lf 102816619585683) (lf 1013431976446263456) (lf 123154966773776) (lf 102816619585683))) (node (node (lf 7674638256168252850316) (lf 1646665) (lf 16175194287) (lf 133055537627226)) (node (lf 123158188531856) (lf 120410953392339) (lf 136905573990584) (lf 123158188531856)) (node (lf 15906218125) (lf 999920078253867210) (lf 3440975) (lf 15906218125)) (node (lf 16443154581) (lf 131407277777123) (lf 1966192) (lf 16443154581)))) (node (node (node (lf 13355901063) (lf 136901614297269) (lf 136904835915977) (lf 136351119769646)) (node (lf 117657878806662) (lf 128656552321162) (lf 132506789224625) (lf 138554572243056)) (node (lf 127005338427527) (lf 1761367) (lf 991329) (lf 127005338427527)) (node (lf 62125695688721) (lf 123709890928797) (lf 3506535) (lf 62125695688721))) (node (node (lf 13624500363) (lf 12550750362) (lf 131407546245323) (lf 123157785346106)) (node (lf 981886983818403978) (lf 5033746447) (lf 134156727894194) (lf 981886983818403978)) (node (lf 15637749897) (lf 999917878962176150) (lf 3473695) (lf 15637749897)) (node (lf 8855234388183685070992) (lf 123710025212113) (lf 3342709) (lf 8855234388183685070992))) (node (node (lf 3154239495) (lf 5839069255) (lf 139104127639757) (lf 119861129461846)) (node (lf 4362346525) (lf 132506252353681) (lf 1135043461982863540) (lf 4362346525)) (node (lf 837765199746654346) (lf 1117015867454570696) (lf 3506487) (lf 837765199746654346)) (node (lf 837769598330101906) (lf 194620672491619) (lf 136349106503696) (lf 837769598330101906))) (node (node (lf 10403094675) (lf 15638012103) (lf 1080995317913796782) (lf 128657893703776)) (node (lf 1482925) (lf 120410953375891) (lf 8389500989) (lf 1482925)) (node (lf 1360113478899417126) (lf 999919527894007962) (lf 3162451) (lf 1360113478899417126)) (node (lf 1396146674501828646) (lf 128108608413863) (lf 100066027552796) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9e2eb819f0c31 0x602354c28304b5 0x17042a746ab80ae 0x34a357c59b0d5b) (w 0x29411e46b1815a 0x1ad61f184048d67 0x10c22cec5330b39 0x4d421846b7850a)) (q (w 0x1aee15586a88d73 0x65a2a1c5370a85 0x42c0bf46bd82b2 0x15442d9853e8d7f) (w 0x1b0e04a82128d83 0x602362c0ad01a9 0x38c2eb46c78292 0x77400540e381ce))) (q (q (w 0x15142e185568d93 0x13920e6c0f9039a 0xa0c1a1455783ea 0x68c25146cb84f6) (w 0x64c01c844e8d9b 0x1b4636080d48d9f 0x14cc29f86b301a9 0x7b40ef46d38aa2)) (q (w 0x1b5e0b885088dab 0x130236cc4590941 0x108c27946db899a 0x15e62d985788dbb) (w 0xf5a36fc1b704a1 0x149c2f846e185b2 0x165c2bd46e38bd6 0x156a372c5530af7)))) (q (q (q (w 0xe9406745318a62 0x159629a85648dcf 0x14ec2b1c5c90ac5 0x15962b285908dd3) (w 0x1bae31c85270c7d 0x19bc376c5270c9d 0x1b9e07686e68ddf 0x1524129852f0ae1)) (q (w 0xe841ce825a8ae3 0x14340ba824e8de3 0x1bd608e81908de7 0x154237bc2fd0679) (w 0x2405e46f98a66 0x17042c140bd817e 0x160e193853d017f 0x155237dc5310a79))) (q (q (w 0x2fc2bb45558a6e 0x1bfe0d0824e8dfb 0x171a380c39904b5 0x14d42a045c78b92) (w 0x150609c84f48a6b 0x402381c1a50201 0x15b412947058342 0x3e429785488e0f)) (q (w 0x152601a81968a5f 0x1c12384c4cd09ed 0x5b411d4705834a 0x151c07c470b8496) (w 0x8f401d823a8a8f 0x1c3e0ac844e8e1b 0x12fa388c1ab0495 0xec0054713899a))))) (q (q (q (q (w 0x1c5e0eb800a8e2b 0x160438cc5c90b15 0x146c28a865a8b03 0x96c16983d08e37) (w 0x13e426b84230de2 0x106434f471d89ee 0x6ac34f471f8d22 0x133427947218c42)) (q (w 0x1474292865a8e47 0x1c9e2bc853e8e4b 0x14543424729858a 0x148c342472b8a32) (w 0x147c32d472d8a3a 0x1484342465b8ca2 0x103232dc65b0a4e 0x18d2342c113083a))) (q (q (w 0x1612397c62b0a3e 0x1cce1f987318b3a 0x4022adc6ad0ab5 0x6c412746ad8272) (w 0x17da39bc1010e6b 0x1cee2fe87398a2e 0x1544299853f01ad 0x1cf62e085768aa3)) (q (w 0x19c239fc11d032d 0x18523a0c68d05de 0x8fa122c2450486 0x152628881570a92) (w 0x1a3a3a1c3dd0cfd 0x60a3a2c67d0a3e 0xa1421747478aa2 0x1a723a4c4a50946)))) (q (q (q (w 0x1cb639686810a3e 0x129a3a5c1cf0475 0x16c23a6c283050e 0xe2c33745338a66) (w 0x8d22d8c6090d0e 0x8b23a7c2470292 0x78a3a8c0fb01fe 0x1d4e11d823f0112)) (q (w 0x3ca3aac5c10b6d 0xad423747578166 0x6f23acc4a70946 0x4cc09241bd826e) (w 0x18a408586708eb7 0x1d7e0f6823c8ebb 0x4023b0c16d0201 0x65c0a68763826e))) (q (q (w 0x156c0c24765832a 0x1d9e2e185288ab7 0x1da607c80030a8a 0xa3b5c5c90b69) (w 0x58a294c52b0a52 0x17242a6452b82da 0x65c29581948edb 0x86e10d85fa8a57)) (q (w 0x187a3b7c1b70495 0x17a230fc6490292 0x14dc2b347718292 0x159e08583f48a6f) (w 0x1dce01d803d08a5 0xe601b803908a5 0x49a3bac4c70a15 0xe5c38047778262)))))) (q (q (q (q (q (w 0x13823bcc3770e03 0x1db42da477b862e 0x1df61b7823e8b6b 0x10e23bfc5b30b55) (w 0x17242d347818292 0xc1a3c2c5590f07 0x88412547878626 0x127624e846c8f13)) (q (w 0x16a23c5c4550a19 0x12b421a85b70b82 0x1e3620d84a08b6f 0x7fa2d3c76d0b4d) (w 0xc6c286476d8216 0x15b42e1857e8f1f 0x1e4623381008aff 0x9ca3c9c4e5097d))) (q (q (w 0xd161a2833f04fa 0x166a3cac2fd06fd 0xe4412d45c18b82 0x1e6618a825a8f2f) (w 0x10123cdc083067d 0x4e4217479d87d2 0x96a3cfc4a1094a 0x96a3d0c34b069e)) (q (w 0xc4412d47a386ae 0x13e40fa84e28f4b 0xe3c3cb47a789e6 0x1eae09b822a8f53) (w 0x10b23d6c1ed0455 0x1ebe27984f7027a 0x49a3d8c13909f1 0x85c3d9c2130266)))) (q (q (q (w 0x3fc0df824e8f6b 0x1d9c2b647b781fa 0x9322b6c2530006 0x11ec1f247678daa) (w 0x71c3b447b988fa 0x1ee425f41c38386 0x1eee09b822c838f 0x96a3dec24f049a)) (q (w 0x76410b47bf85b2 0xf5c15983d28f83 0x95412c835d0f87 0x1f1e16d825a8f8b) (w 0xf922b8c57101f1 0xf4a3e4c47308ea 0x141a3e5c3d50506 0x133428347cd862e))) (q (q (w 0x1f4608585f28f9f 0x1f4e28c85270cb9 0xec23eac27d04e1 0x4021d7c3af04b2) (w 0xbf419f43b18266 0x1f6618d84bc8faf 0x1f6e01a80190015 0x13ca3eec3930a15)) (q (w 0x13da3efc42906a6 0x2a3f0c4f3027a 0x13123f1c0990136 0x172429d47e583b2) (w 0x1a041a8869c8b93 0xf523f3c5270a42 0xcfa3f4c0ef05aa 0xf414f47eb86a2))))) (q (q (q (q (w 0x35a3f6c37906ee 0x13823f7c2010df6 0x11ba3f8c1f10972 0x6dc25147f3856e) (w 0x1fde26887628feb 0x1ac42c5c5c90b15 0x15b22e4c0ad06d2 0x1e8a174c2f105d2)) (q (w 0xb4c3df47a386aa 0xa4405483688f7f 0x12840ba87f28ff3 0x16cc2c747fb894e) (w 0x10ec1b285ab8b56 0x53c08047fd8522 0x128c234825a8fff 0x7c411d48018e9a))) (q (q (w 0x201605380d29007 0x201e2e580dd0bc5 0x1ec03b8011004d 0x12b42cb85ba804f) (w 0x76425f40778b22 0x202e37d82009013 0x34a406c2290201 0x88408045838b06)) (q (w 0x204624c84f2901f 0x204e238817108a5 0x1b222c3c5970b0d 0x15ac2b0481582ba) (w 0xcf400f833e8ac3 0x205e12382328ad7 0xcf240cc13d04a1 0x1eba40dc56b04e6)))) (q (q (q (w 0xd441e8481d86a2 0x84c00e8126903f 0x25c06948218422 0xadc15a83d09047) (w 0x402413c25b104b 0x21c1094829844a 0x101c09984f89057 0x84138482d8842)) (q (w 0x103a417c405080e 0x13ca35cc4050d72 0xc4c27948318832 0x20d605682369067) (w 0xda241bc1350859 0x15bc1294839815a 0x13140f884e48adf 0xd8440d483b897a))) (q (q (w 0xfd40968416907b 0xd4440d412d87de 0x21061e2824c907f 0x1642129c57f04a5) (w 0x2dc1bf457f8b2e 0x164604b820086ff 0x206a2cbc4730f3d 0xfc14e479f8696)) (q (w 0x166a421c44d0896 0x6c4080459b8e7a 0x6e40d981008e7b 0x211609e824a8373) (w 0x1282423c0850015 0x16406a48498832 0x84c00e82109097 0x16439480d4909b))))))) (q (q (q (q (q (q (w 0x213e01e829c8e53 0x1e52428c22309ed 0x14943f347958772 0x207e1db881e8fcf) (w 0xb2001c52d0005 0x151407c402d8a72 0xb62d9802c81f3 0x15ca296c5c30b31)) (q (w 0x17142a345398b86 0x151e2ca856e8a8b 0x1fc2001c5690005 0xad424e45698626) (w 0x15be39883ee893b 0x4020f7c1ef0125 0x1c642ba457389a2 0x166605588168b2b))) (q (q (w 0x12922d9c2090da9 0x10542b845c3856e 0xec0b044138826 0x1c04387b4882b) (w 0x171605d823c8ae3 0x402398c08b0479 0x162c06a47b5836e 0x205e05488228fe3)) (q (w 0x13123ecc3110fb1 0x352429c4bf0626 0x215e16388558e4e 0x11ba42cc4750a25) (w 0x11be25084a702ea 0x2a42dc4cf1061 0xe2c3fc485d8242 0x2186043830490bf)))) (q (q (q (w 0xb0a431c08d0609 0x164168885590aa 0x219e20c87fa90cb 0x842434c2190495) (w 0x76411e486b8262 0x21be1aa885a90db 0x167a438c0dd0e51 0x98c1f783650afe)) (q (w 0x89c406457f8522 0x21d62bc82c690e7 0x142a43bc1af0201 0x131c25648798626) (w 0x151c2d1487b87b6 0xe00185a48a8f 0x16122d1c4591085 0xf7419184350efe))) (q (q (w 0x1696177829104c6 0x20ce3f684931065 0x141a43ec4d70a15 0xe2c1b3487f89ae) (w 0x2342b8438b8152 0x22063aa858c8ae3 0x112a03bc07706c9 0x1541634883855a)) (q (w 0x220e4418842910b 0x402129c25305e9 0xf7421a42f589aa 0xe9c1d4825a910f) (w 0x1f3618a87cc874f 0xc22442c25d1109 0x22261a1833d010e 0x9a423a841b0809))))) (q (q (q (q (w 0x22360dd824e9117 0x1282447c2690809 0x128a448c27f04f6 0x1ad2449c4a5050a) (w 0xf8c22546b588f2 0x12f244bc479112b 0x12fa44cc4d305f2 0xabc14f489b89aa)) (q (w 0x227e0e88100913b 0x228622d82930895 0xcf236cc4730db1 0xa641bd48a384d2) (w 0x7c408048a5816e 0x103c13f8406914f 0x225415688429153 0x224419e48ab87c6))) (q (q (w 0xa0c14386d89123 0x11cc22c8891115b 0x22be25a85089123 0x22c60ae80b1047d) (w 0xc1a457c8af1085 0xf52459c37b0116 0xc1c1bb48b58f7e 0x22e61318322916f)) (q (w 0x22ee11e816d0829 0x114c225815508e1 0x22f60aa823e88e3 0xedc45a834b07a5) (w 0x95c13d88888697 0x11d420d846e917f 0x22b4370446f84aa 0x22c14f837a9183)))) (q (q (q (w 0x230e3f683070012 0x1b64421841b07cd 0x842462c45908e6 0x1c9c16148c783b2) (w 0x9ae13583429193 0x48a465c2230495 0x119428340218042 0x101c0108404919b)) (q (w 0x219e23a88668043 0x96a467c4790a25 0xd3412d48d18846 0x107c44748d386a6) (w 0x101413e882e911f 0x235e239851291ab 0x1064418831b0f4d 0xc5415986a891b3))) (q (q (w 0x95c21187a68d53 0x23763d2881a91b7 0x13da46fc45b0941 0x22cc1bb48e189c6) (w 0x238e230850c9167 0x74099820b0245 0x13d2105c3430816 0x142a472c4d9043e)) (q (w 0x11043a948e789b2 0x23ae23c83e691d3 0x1e9e12b82850f4d 0x13e2476c1d7042d) (w 0x4dc27c48ef844a 0x116423984250946 0x23ce26c810091e3 0x222247ac7bf0db1)))))) (q (q (q (q (q (w 0x73c08048f7876e 0x101247dc11711f3 0xbbc45c48fd865e 0x237e3df88de91ff) (w 0x84a480c7e10201 0x11a40804903865a 0x241e12a8358920b 0x1302484c0930199)) (q (w 0x1422485c4d103a6 0x119c284490d899a 0x96c23287ce921f 0x12f443184be9223) (w 0x244e09c842c90c7 0x13da48ac45b04b5 0x118428444db89b6 0x11740d984a4922f))) (q (q (w 0x21f643e825a9233 0x21fe380887f04b5 0x35a48dc2570759 0x3a4126491d812e) (w 0x2486111824c923f 0xcfa3ccc2ad0f31 0x12f2491c3010132 0x2412492c2f9099e)) (q (w 0x1f3412d4905826e 0x1fd2456c459115a 0x162c06c47f5883a 0x1e9615687a4924f) (w 0x1ae2494c7f106cd 0x16ea35cc405050e 0x1194286492b8b0e 0x24be12c846c925b)))) (q (q (q (w 0x8d2498c2ef0649 0x21cc12645658aca 0x24d626c84f69267 0xf5c1ea83570de1) (w 0x24e622f8506926f 0x142249dc4d50a15 0x15ec2d6493d89aa 0x1fc63f8885e927f)) (q (w 0x21ca4a0c1b10f69 0x92427c494388ce 0x251e18787ec928b 0x13e24a4c08d060d) (w 0x13ac250494b8452 0x1422283c4650a0e 0xc5c271494d82ea 0xd9a4a8c4f5129f))) (q (q (w 0x12dc22849538156 0x255e1f1845292ab 0x4024acc1a90329 0xe7c12d495b83a6) (w 0xe74286495d8746 0x2586059823e92bf 0x258e18b830f0979 0x64a031c0630329)) (q (w 0xc543cb49658346 0xdec04583768f2f 0xd5446f87a292cf 0x2186187886091bf) (w 0xa724b4c1d30475 0x25ae229844d055e 0xd6e1ad825706bd 0x8f21afc1af049d))))) (q (q (q (q (w 0xa2c013496d83ba 0x1432013c07b027e 0x4d4094428b82ea 0x22541f1881292df) (w 0x2256143825a9027 0x25c60e984d1097d 0x8ea4b9c1130321 0x3524bac23f0112)) (q (w 0x1c041bc49778152 0x25ee2e083f092f3 0x1d2607d81a30e91 0x131425e81f103bd) (w 0x25fe0b8810092fb 0x128a4c0c11d0429 0x4d4091498382e2 0x19fa4c2c405081e))) (q (q (w 0x10e24c3c63f0292 0x1da24c4c1810b4e 0xeb2083c10d020e 0x4362858509056e) (w 0x12c23b4c19f0b9d 0x1dac258498b8392 0x263e0f88508931b 0xd0a4c8c1b10495)) (q (w 0x1024c9c28704fe 0x1422020c17102ee 0x8fc11e84410ad2 0x6400d840e932b) (w 0xc1c188837a932f 0x5d4236437f86fe 0x19f24ccc24b0a12 0x21e44bc499b8216)))) (q (q (q (w 0x14321cbc257072e 0x1d3448a487988d6 0x26762668808922b 0x13d24cfc4230941) (w 0x142244ac6d5112a 0xdcc28949a188be 0x1df428549a3887e 0x144c1b6850a8efb)) (q (w 0x1b54284877d0882 0x234c143886309ea 0x12f404689a104b6 0xdb64b184cd097e) (w 0x7b43bec9170201 0x12fc1b684f70fc2 0xabc229436d899a 0xb4439449a1889a))) (q (q (w 0x144c1958862934b 0x258c25e84490526 0x149429186508893 0x218c1da8358934f) (w 0x12f44b185130656 0x1f9c2f549a9850e 0x26ae3e985f08fcf 0xb124d6c5170d0d)) (q (w 0xe444d349af84c6 0x96c3f3886306f6 0x8a3f3c963050e 0x269e1a880a104de) (w 0x1f9c32b851b0d3d 0x92c22489a90a22 0x96c278836d0472 0x3f40ef813912c6)))))))) (q (q (q (q (q (q (q (w 0x12f40468287085a 0x14643404449897e 0x148c2f847e78d3e 0x266c31547e78fce) (w 0x3f411f81de9337 0xa1c25f808d085a 0xd443f349a9897a 0x26ce1b689b190c6)) (q (w 0x26b434049b592c6 0x25c19247d38fa6 0x14f405f85ed135b 0x269c02a85e701aa) (w 0x229400587d3134f 0xdb44da82fd06de 0x3f40ef834705ce 0x144425f84bd011a))) (q (q (w 0xd624dac0a51342 0x26d24dbc36f07aa 0x11244d484f10496 0x10b441b813f0272) (w 0x26d6143896304b6 0x19c05d804b00f5 0x17aa025c0db006a 0x12c03c807b81c6)) (q (w 0x2344b1886306a2 0x12e06d84bf097a 0x36c02582fd136d 0x92c288813f136a) (w 0x13c421681391352 0x96c22489a108f6 0x12e25e8963050e 0xed4149839106f5)))) (q (q (q (w 0x40409d89a681c7 0x36c005845108c6 0xf5445280a50472 0x1e8c3cb829301c6) (w 0xed4289847b0eb6 0x7b41a382e706ae 0x23402584f50daa 0x38e25e82fd097e)) (q (w 0xb1c02a80a10045 0x98c19185850af2 0x184161413f868e 0xb340ff855d0af2) (w 0x185c33386610216 0x17cc10c813f0c4e 0x144c005847b0eb6 0x70414783730532))) (q (q (w 0x179209fc08d05ce 0x148c31542938eda 0x158414982998c62 0xd1c13183230b12) (w 0x11c423d85f30bda 0xd6413e8289027e 0xdb417e80e3120e 0x8644b182e70382)) (q (w 0x23402584f50daa 0x1a7a025c4bf097a 0x2032071c5230a32 0x26c209fc1ed117a) (w 0x12e4b1836d0096 0xa2632280a70c1d 0xdcc1da89071025 0x233c23c832b10c6))))) (q (q (q (q (w 0xb364b184bd06da 0xdcc22582b505c1 0x144419583c310c6 0xb861418963097a) (w 0x57a224c28306b1 0xec11c81df01fe 0x1aec15a837b08a2 0xbf422483c90f46)) (q (w 0x258c25f84bd011a 0x12c170851308f6 0x12e4b189b3059a 0x10a43a6813709e9) (w 0x25c40aa810104b6 0x22841b9889508a6 0x235c239832b10c6 0x12f404689630096))) (q (q (w 0x1174226404b897e 0x213c11f42cd88e6 0x96c17d845305c3 0x7b408081551342) (w 0x23427b86d50fc2 0xdce25e804b097e 0x218a224c0970fdd 0x1a7a30bc4bd1346)) (q (w 0xbf417046278a4a 0x11341b982570c2e 0x1b540aa89a108a6 0x1f8427b81ed0202) (w 0x12fc25e808d0096 0xdce3f7863685c3 0x1fbc30bc5170c61 0x33c03080db06e6)))) (q (q (q (w 0x27400280bb0126 0xeac04a82190bca 0xf5c06183b286e7 0x7041b9476d87a2) (w 0x1b5411f876d03da 0x95c12a847b06da 0x1ebc4c982fd050a 0x1b540aa82cd08f2)) (q (w 0x1f8427b81ed0202 0x13cc25f84bd011a 0xdce17085110096 0x5dc22880330539) (w 0x1ebc12a82fd06e6 0x55416682e108f2 0x13dc0f681010daa 0x12fc25e808d0fc2))) (q (q (w 0x4fc11540338096 0x23436a81ed06ea 0xdce2248630827f 0xdd631584490cc1) (w 0xdd429183730ccd 0x8643e9824f01b6 0xdbc1e885e500c2 0x4fc2288175047e)) (q (w 0x95c142803310c6 0x144423d84790f5e 0x4040aa82cd05c2 0x1f8427986d503da) (w 0x7041b6804b09ee 0xce25f84bd011a 0x1fb2025c5950585 0x1f6c0c8413f8a22)))))) (q (q (q (q (q (w 0xb3611f89750326 0xb86284831b09c1 0x155a1b9c14d0201 0x6421bac4bf10a6) (w 0x22a4138455788ee 0x194c131864c84e3 0x1f4e1f184068b2b 0x1f6e09b81330321)) (q (w 0xb8623082e111c5 0x11b23c7c78f09c1 0x14240b082b708ee 0x1d22406c6d70a16) (w 0x11323a4c46708ee 0x11ec0a8881388c2 0x22560f6823a909f 0x185226fc78f09bd))) (q (q (w 0x4021c1c383070a 0x1c8c1d9478f843a 0x264c21748a1903e 0x241e3df84a6914b) (w 0x128a4d1c47d0a25 0xa4416049a788b2 0x26a614882c28583 0xd9412e88750b1d)) (q (w 0x46e08d821690eb 0x10324d8c47b12d5 0x89c08049b388f2 0x26de0f1823c936b) (w 0x8fa4dcc2910be9 0x1d7c4db49bb82a6 0x1e3e110878e936f 0xe0c303838d0cf5)))) (q (q (q (w 0xf4c3e183b28707 0x1f0e09b8760871b 0x5644dec2b708d9 0x22544dfc50b0a12) (w 0x7b411649c183ea 0x271609981949387 0x26c21d8c75f0761 0x11ec35e49b182b2)) (q (w 0x271e44a824c8d7b 0x272612a82570765 0x1f2a1c1c3830b61 0x8a412845b19392) (w 0x25b404584c08f97 0x14244de850a9397 0x27064e0824c937b 0x27361da83b70609))) (q (q (w 0x273e19f856b0139 0x65216ac2d50f8d 0x14443e3c017003a 0x274610a8211108e) (w 0xeb24e9c1a30201 0xacc37889d58e02 0x20da4ebc31b074e 0x276627a84f7050e)) (q (w 0xc5c12b883709f1 0x8f24edc9d909c6 0x27760f888030076 0x277e0ca803702c5) (w 0x4dc09980fb0fb6 0x278e25b83e693c3 0x11be12b87bf08dd 0x1e324f2c4590a19))))) (q (q (q (q (w 0x275c286478d88ea 0x11d425149d78a12 0xed43f649e78832 0x27ae01e80b893d3) (w 0x12942548475085d 0x27b626c8508885f 0xf424f7c2290495 0x144448349f18f7e)) (q (w 0x1bc428549f393e2 0x27de22c850893eb 0xda24fcc4d90a1d 0xb7412d49fb8522) (w 0x1bd60a186f493fb 0xde241fc3b7107d 0x166c1f749ff8166 0x222400382728b37))) (q (q (w 0xa1c2184a018612 0x28160a484369407 0x1ad6143827d0d69 0x96a503c6e50305) (w 0xc40294a09883e 0xa0403c807501d2 0x147c352428184aa 0x144a395c72b0d0e)) (q (w 0x88c27c4a0b88ee 0x17ec1a485f0941b 0x12e404681e48693 0x9641724a0f83e2) (w 0x284e1e88a1184ae 0x1a621a4c3490bd9 0x7c41084a158522 0x283e5078212942f)))) (q (q (q (w 0x2a39fc47d0e7d 0x9fc40d4a198132 0x1c141254a1b867a 0x287e0d0824a943b) (w 0xdc0c84a218202 0x84404281e4806f 0x4440804a23842a 0x289e23d8512944b)) (q (w 0x6520adc15b0d9d 0xc5c48a4037806e 0x1b3e27c875909ea 0xbbc498892b0965) (w 0x24ae2128758922b 0x28a619e827f09f1 0x28ae1a384f90691 0x8f411f8157108d))) (q (q (w 0x28b63d083d6908f 0x28be3df82d5037d 0x218224ec1750939 0xee437b432d865a) (w 0x1c3e23d870e8def 0x1fd2424c4751091 0x11d434247f588ea 0x218623e89728d0b)) (q (w 0x46a4b9c473134d 0xa0c45f411b8136 0xb8607f82e0917f 0x28a20adc47b02b5) (w 0x11cc46f49a786a6 0x270607f89c091bf 0x24aa09fc47b027d 0x14034492b81f6))))))) (q (q (q (q (q (q (w 0x1c051406780ce 0x7744e540698142 0x28e23c88aa8143 0x2282455c2551189) (w 0x5c423648a186a2 0x272e3a8824a918b 0x2e23c9c8530f25 0x241a514c005000e)) (q (w 0xf741f841ad835a 0x28ce10e824a9463 0x58a51ac2cf0bc1 0x58e0c8803702e2) (w 0xa7251bc26307e5 0x1c0934a398556 0x98c34841e583ca 0x28f600b82149477))) (q (q (w 0x276251fc21f1051 0x290e10a8a41823a 0x10c620388a90861 0x96418882e507a1) (w 0xfc0af4a4584ae 0x9320afc44d0896 0xb442eb444d8f1e 0x13d40f88212948f)) (q (w 0x9c6138840e9493 0x1a0c33789310cc1 0x2936148836a9497 0x2ea527c2910875) (w 0xa444644a518106 0xed41bd40d181a2 0x2956057800a94a7 0x8f252bc1b11195)))) (q (q (q (w 0x105411e4a598106 0x297607f874b14b7 0x1e2252fc3930a19 0xedc2894789836e) (w 0x16ae2d5843a94c3 0x243a531c4670a19 0x8ea532c46709be 0xe8c3d04a6782e2)) (q (w 0x29ae077824c94d3 0x92a536c31309c5 0x92a537c74b030e 0x2ea538c229034a) (w 0x29ce4ba823f007a 0xb3253ac4b9139d 0x3ca53bc15908f6 0xbf42b54a798352))) (q (q (w 0x113c475845094f7 0x6bc0da88f891d7 0x29fe0ec823a94fb 0x764463801d0425) (w 0x45447c8212918f 0xd4404f4a81803a 0x2143e3800a9507 0x137e26f85088f8f)) (q (w 0xb821adc3cb06b5 0x2862170c15514fe 0xdbc182411b8236 0x2a161d280ba9433) (w 0x26f426f892f09c1 0x29ca544c1f5150f 0xc5427b437186e2 0x6451e4a8b89ae))))) (q (q (q (q (w 0xa1414184f8947b 0x7640e784e2951b 0x2a1c0ba84de89c7 0x15fe177857e951f) (w 0x852548c11d0421 0x27a47dc21311f6 0x25445064a938662 0x218254bc425152b)) (q (w 0xee42894861834a 0x13d44a784f89533 0x2a7611484211537 0x13d2430c15910c1) (w 0x7241004a9f8452 0x13d454f89b49543 0x2a7e11584f6936b 0x181a357c6af0305))) (q (q (w 0x3543628aa3814e 0x15fe1ee857e954b 0x13d2553c0970bcd 0x2aa612585090936) (w 0x5fa555c4190041 0x2aa22dac4af0b6a 0x92c0d8876f11e6 0x12bc3aa853c8edf)) (q (w 0x2aa626684f491e7 0x2a8a556c2910cdd 0x250c3b74aa3815a 0x13b421189f49287) (w 0x12841df851293eb 0x92424b83d6955f 0xf342544ab18a22 0x14345578ab1049e)))) (q (q (q (w 0x1dbc4fa850909de 0x27cc12483d8955f 0x13cc26b85050f7e 0x1dbc55784650f46) (w 0x7fa4fac76f13ea 0x1e160858a050f0a 0x1e122e4c2910b91 0x823c2c1c907ba)) (q (w 0xc342a34aaf88ea 0x9e40978417054e 0xfd421d84b3095e 0x5243c2817f07e2) (w 0x1dfc2ce86f907ba 0x7fc2ac876b0aba 0x1dba097c10b0392 0x13b4487427990e6))) (q (q (w 0x9e40d8876f0946 0x11dc2f242a79286 0x11242f342a7854e 0x7042a3c5ed082f) (w 0x8f403088bf0abb 0xeb407480c305c6 0x24344fa82230432 0x1cd406d84d7054e)) (q (w 0x12a415984a30a22 0x6c43b7850909da 0x1c023c2c94304f2 0x1cd44fa80f305ba) (w 0x1dbc28484ed0952 0xe6c13c81b11286 0x41c10147858f0a 0x72c0e285310c82)))))) (q (q (q (q (q (w 0x35c3f7853d0392 0x71604b85ec820f 0x1a5432385c90ced 0xac2f381c5020e) (w 0x314444817902ca 0x3cc030827b0736 0x5ec486816705c6 0xae06d82b30702)) (q (w 0xac07482dd13a9 0x144423a82b3049e 0x135c25189730952 0x86428484ed09de) (w 0x6c44fa876f0446 0x1e14153894304f2 0x142015c9430a1a 0x14606780c9005e))) (q (q (w 0x179a083c0a90c01 0x26a43174165838a 0x60436086c482cf 0x9e602b85ca838b) (w 0xa9e0c086e50585 0x1a3a323c0570389 0x1bda372c6350216 0xb1a3b7c27b0506)) (q (w 0x250e131878580c2 0x226a101c0970405 0x55440949a983a6 0x27560aa8a7e9027) (w 0x252a4fac2230421 0x29640054ab18842 0x844109801d13ba 0x1d1a4eec1f103ea)))) (q (q (q (w 0x162c1c54ab380c2 0x262e177898a956b 0xb0c13182910d11 0x42c3444ab7858a) (w 0x2ae60c186c70c5e 0x2aee29285210d39 0x40447c8a6f0421 0x2af61258a1f034a)) (q (w 0x3bc55fc1a9049d 0x8ec10381909583 0x2b160ec84c09587 0xda2563c085067d) (w 0x15c06a45658aca 0x5243234ac9815a 0x2b360a184389597 0x96a567c1570475))) (q (q (w 0x265c1384ad19152 0x2b5620c84f495a7 0x2b5e26288530609 0x13da028c1f300a1) (w 0x1c420f9c4d1044e 0x10744b94ad983da 0x31e0b980c692e7 0x25ba56dc58b0ff1)) (q (w 0xc34265496f8032 0x132e2118906861b 0x2b7645a835507a5 0x13ca56fc4cd0a15) (w 0xadc12d4ae18a0a 0x12a23a6c4a50e9a 0xe443d14027804e 0x42408281c295c7))))) (q (q (q (q (w 0x932084c145028e 0x70e0808147844e 0xf541eb83a30f45 0x12bc18684b295cb) (w 0x14bc29685bf07be 0xf8c1b640f981f2 0xf7e04681de861b 0x14be22c84730949)) (q (w 0x134c56845bf85be 0x1d32568c47907c6 0x1474333474d862a 0x2ba637883d295cf) (w 0x2bae4d983e90815 0x20e2576c6c10301 0x5d42274aef8522 0x11a44684af182da))) (q (q (w 0x27f2468c4a5094e 0x2bce46889fd85ae 0x1f1a3ffc7ff0325 0x4744c08211006e) (w 0x27640f889da8f8f 0x27660fa85089303 0x12ca4e8c03713a1 0x224c4eb4af587ba)) (q (w 0xa1c4894af7894a 0xe9a489c7091552 0x1c245548adf050e 0x10b414384f695f3) (w 0x226a57dc8e509b2 0x117c568489b83a2 0x2bf603086c495a3 0x1e02213c42704b5)))) (q (q (q (w 0x44451147818522 0x2c0616d86f095ff 0x128a581c0610389 0x6ac41046cf8d9e) (w 0x1032582c2230832 0x1b040c2440d84ba 0x5c411f46c181ae 0x25c4058822960f)) (q (w 0x118e231844e9017 0x1b3a2b3c2630acd 0x12ec01946cf884a 0x55423140338972) (w 0x1b3e0db86ce9613 0x2c2e125816d047d 0x25dc177898d0a75 0x2c36061823c931b))) (q (q (w 0x1a02587c31b09c5 0xa1c1ac4b118a2e 0x2c4e27b84f5062a 0x85210dc21b0bd5) (w 0x18406b4b15813e 0x2c662668900962f 0x177a58dc0570bb9 0x116434b4b1d80ae)) (q (w 0x11642ed4b1f8d3a 0x27742844b218bba 0x240b0897493bb 0x296e52d823a9647) (w 0xdf401f844502c1 0x8f42868569160e 0x25841cd80b30a16 0xfc222889c86fb))))))))) (q (q (q (q (q (q (q (q (w 0x174602d85d0888b 0x227630780a90ce9 0x1932592cadb12ed 0x25da593c6610a4e) (w 0x281c4d74b298a86 0x45c5114a078216 0x2cb609884a29657 0x2a597c41909f1)) (q (w 0x23e44104b31918e 0x1400380ba9667 0x2cde47c823c966b 0x142a59cc4d709ed) (w 0x187c34b4b3b914e 0x246628889188c3f 0x13da2adc55b0409 0x4cc2034b3d89c6))) (q (q (w 0x19fa59fc511027a 0x14445694b41955a 0x25ae288896a95a7 0x28da5a1c4d109ed) (w 0x23436a4a378216 0x12fa5a2c4bd097e 0x14221efc4bd07be 0x96a5a3c23b096e)) (q (w 0x1abc1f84b498852 0x8ec0e082048d5f 0x205640a89a09697 0x20d2175c2eb0ad9) (w 0xe143fc48358292 0x5242d58838870b 0x2d3609c87608b57 0x164a5a7c0a701a9)))) (q (q (q (w 0xac34b4b519652 0x21925a9c6990d26 0x176a5aac2910152 0x26f25abc6431592) (w 0x12d41a04b5981fe 0x19140a4869296b7 0x178428b85dc96bb 0x2d86362864a96bf)) (q (w 0x2d8e07e80ff037d 0x212a3b4c7690c89 0x2d5c3394b65814e 0x2d9e1ee8a0496af) (w 0x2da611e870d0175 0x17aa5b5cb130a15 0x23f441640e781ce 0x3842f148fd8a22))) (q (q (w 0x2db6061873481c3 0x19225b7c0e906bd 0x24d25b8c679015a 0x5c444b4b73843e) (w 0x150c57e489792ae 0x40c04a8ab296eb 0x2dde0f882110426 0x25da5bcc0a501a9)) (q (w 0x2df630a8b7b80c2 0x1b7a072c0e50b95 0x1d8411f46df8442 0x2e0602d85d496ff) (w 0x19525c1c5230bed 0x225e1478291112e 0xd625c2c96310c5 0x2aa438489630852))))) (q (q (q (q (w 0x299607f8a64970f 0x57e239845902bd 0x27fc11e83971291 0x3321cbc0b30736) (w 0x19ea4a4c24b02e6 0x92406349ff96c2 0x192c056867a818f 0x2e2615983aa96c3)) (q (w 0x1a625c5c5150d3d 0x2caa5c6c64b0292 0x295c5994b2b81fa 0x73c52e4b338446) (w 0x95c14388e094bb 0x20840e78a95085a 0x3f454b48e18446 0x1b2c4eb4a978442))) (q (q (w 0x40423381b10952 0xac45287c91136 0x177a452c51308ea 0x25344de46478c8e) (w 0x1c2419684bc929b 0x4c41254b8f899a 0x2cc25c8c2111042 0x1f9408085710442)) (q (w 0x11fc4ea84471136 0x29fc0ec823d0076 0x85409888f89663 0x1d625c9c24b0426) (w 0x3ec0db8b95883a 0x7c19987d4972f 0x2e660ba81be8667 0x2e6e30080a90c79)))) (q (q (q (w 0x17da5cec4191419 0x7945114b9f91ae 0x1ac430341e59042 0x1b440c04ba1900a) (w 0x2e961fe85129747 0x255a53dc3b914f5 0x7ec553495788f2 0x26ee05889ba954f)) (q (w 0x299247ec42111f9 0x87c5244ba78056 0x29660428a589493 0x1f1a54ec0fd1539) (w 0x109458247c788fa 0x274628889d0960b 0x142a54bc02b152d 0x9ec1404ba9873a))) (q (q (w 0x29161878a448503 0x2d52265c2570995 0x88c54a4b5581ba 0xdc61b8823e952b) (w 0x2ea2367c02b0d9d 0xa0c3d34ba989a6 0x2aae23a8aaa8f4f 0x2bca537c21d14dd)) (q (w 0xb3c1614af38366 0x2eae3da824a859f 0x28ca5d6c4410a25 0x5b40b04baf96c6) (w 0x2ece10e824c9763 0x263a407c80f1725 0x2ecc080498f8922 0x115e22b867e976b)))))) (q (q (q (q (q (w 0x1f743bd8a1309c1 0x664465477b8726 0x2d740cf85da9427 0xa744754bb78292) (w 0x2eee05586149773 0x25da1c7c38f0f7d 0x19ec30a805701ba 0x1aec4594bbd8bc2)) (q (w 0x4e454a46bb87aa 0x98c3384bbf81fa 0x26ba5e0c3271262 0x1841624bc385a2) (w 0x29fc3b0824e978b 0x282c2f24bc79766 0x2f2e1b981909793 0x7641f28a5d0f25))) (q (q (w 0x1a2c0cf85d8979b 0x8540e78a248bb3 0x3425e7ca1f0426 0x4c40f240d18152) (w 0x3bc2f04bd19446 0xa2442585dc97a7 0x1dbc1eb4bd581de 0x2f522d8c34f0b62)) (q (w 0x3f457f4bd581b6 0x2f5e585810095ff 0x8ca595c2211655 0x2e8a5ecc247014e) (w 0x1840c14bdb80ae 0x2d5433d4bdd8aaa 0x2f7e34c86150bc2 0x96a5f0c5790589)))) (q (q (q (w 0x235c33f48a39146 0x2ed636f8bb497c7 0x25da5f2c46f04b5 0x18f430085cf00ae) (w 0x152c000810e97cf 0x79c0958545039a 0x20d411a818502d6 0x2bfa087c1490d8e)) (q (w 0x21ac410412b8442 0x7360e0883482d7 0x6420f3c877100d 0x1642ef454593be) (w 0x1ffe38287fe8a97 0x9345478221178d 0x1432435cbb3049e 0xe941ea824f093a))) (q (q (w 0x277e29a8ac890ef 0x211e04f8083108d 0x61e10881870475 0x17f2547c2071795) (w 0x1840c24ac98a32 0x2f2e28d85ea95ff 0x1ecc3e04be98bfa 0x54c59b47b383b2)) (q (w 0xbe42604b37847e 0x2bd61778af497d7 0x6421a2c5710689 0x15c623b81a70222) (w 0x142a415c08d1055 0x15a42854bed83e2 0x19625f8c21317df 0x1954329863916ce))))) (q (q (q (q (w 0x22404584c496cf 0xbae17982ea97e7 0x33243bc0ed10ed 0x134c5f54bf58166) (w 0x2fde267881c97d7 0x76c5fcc3010989 0x2405b837e83b7 0x10ac012828c86ff)) (q (w 0x96415788b28857 0x1e9e3d382e497f7 0xdea5fec7f30949 0x14321bdc295016e) (w 0x29cc2294bff856a 0x96417d87ec88a7 0x14e0b9805285f7 0x13dc3f087ad097d))) (q (q (w 0x235620c88d49803 0x300e32285170c95 0xd4442d82f9107d 0xc4418d84c2980b) (w 0x301e13d833c8987 0x2e2a604c7a905f5 0x27ec33d4b8b8a3a 0x2eec33d4c0b8d32)) (q (w 0xa6e156829a9777 0x5e00d80170685 0x1a72606cb550bc1 0x273a607c5150a2e) (w 0x25642f24c118012 0xf5a4acc05500c2 0x2b41b34c138f7e 0x305e02c85e0982b)))) (q (q (q (w 0x3066358858b1829 0x1fec4ae84230e35 0x306260dc3cd01da 0xcf460ec09505ce) (w 0x257413f89930cf6 0xf5c3fd80db1836 0x1fee1cf83810f7e 0x2ff639a81bb17f9)) (q (w 0x17c2072c0e50be1 0x2b42b24c1b81ce 0x91c2b24c1f8522 0x308e1488c218156) (w 0x19d2153c05b054d 0x1f641d94aef95de 0x309605183e3056e 0x309e1eb82df0ba9))) (q (q (w 0x307e5e48149183d 0x1843a786e91549 0x1454309474f9546 0xa440a48c211853) (w 0x30ae28a86969843 0x2dd42c94c219842 0x36c40d82e706ce 0x30143df838d10ce)) (q (w 0xe044e480ad1842 0x30861db8a0b0bca 0x1d3c06d80dd184d 0x179461086730c0e) (w 0x307a3a7c3b71416 0xe0434c83b7048a 0x307e077824e848b 0x1843638bbd0332))))))) (q (q (q (q (q (q (w 0x91432e8a0b0bca 0x27ec2c985550a86 0x1d3c34c867b1776 0xedc46b83b70702) (w 0x1b142c58838848b 0x146c32a474f8522 0x193a3a7c0610e9e 0x1d3e3a78c218a36)) (q (w 0x2e342f0819b0389 0x1843a7867b0cba 0x179406d80ed01d6 0x1fec3df847707ae) (w 0xe7c1db822f0702 0x66e12283b711ae 0x71612a82570755 0x1592122c4d11061))) (q (q (w 0x6dc3e545658522 0x162e2c589fa8e9f 0x3922e1c2b30b85 0x216c5c447fb911a) (w 0x3a45fe4b8990ce 0x212c2f285d708ee 0x27ec2c9854315fa 0x2ff605683810cfe)) (q (w 0x309e15982b70b2d 0x4023fdc0db0ff5 0x2d0e0d882491686 0x30b623985c3036e) (w 0x66e28c819b0be1 0xacc0dd80e9004d 0x23ba013c2b9056e 0x66c2fe42b9884a)))) (q (q (q (w 0xb6e16d83d68337 0x13ca617c30103bd 0x30c61cf83a31412 0x13e4202847d0415) (w 0x228c20f8269096a 0x16ca618cc3112ba 0x146c32b4c33810a 0xfe425e4c358a2e)) (q (w 0x73425f4c3789e6 0x16ac2c983db0a6e 0x736056829113f6 0x12f425f8227185d) (w 0x17922d5c85109ee 0x3b45724c3980c2 0x13cc4e482851877 0x1f2a40ec3b7103a))) (q (q (w 0x1ce23d8c2290f62 0x30dc19e419b8336 0xedc188831b0e73 0x66e0cd85fc987b) (w 0x178a5c5cb8b0d49 0x21646074c3f81be 0x1a5a620c19b06a2 0x165c30f86131846)) (q (w 0x8bc60785151416 0x1e8462082b70bde 0xf241a8834f14d2 0xd822cbc19b0702) (w 0x115c3404a69838a 0x308e2cb89aa88af 0x2ff2620c4730e99 0x145c340802701ca))))) (q (q (q (q (w 0xeac15983af0cde 0x29c40804bfd862a 0x165c28c8bfc9887 0x17c25fecc230336) (w 0x50c5814c458b2e 0x39422781990bca 0x9c2398c411416 0x2e0c15682b70566)) (q (w 0xebc1d58c450bde 0x2ff40cd83150b2e 0xef453445979846 0x29a60cd83150b2e) (w 0x12841f284eb0979 0x7b41264b0390ce 0x2bbc3494bfd8202 0x2c0c28c8b1095df))) (q (q (w 0xadc19586a90a22 0xc542cb83bd0756 0x17c2534ca690336 0xef44d54b039706) (w 0x19ba588c19b0b2e 0x14d428c8b8395fa 0x179403081810aa6 0x310407281990356)) (q (w 0x50c5888b03004e 0x1e6415b8a69089e 0xebc0e283ab0d52 0xc542cb8511077a) (w 0x6b2013c5fd0336 0x90c2b2419b88ee 0x184c34b861f0156 0x193a0d6c22f0a42)))) (q (q (q (w 0x195a0e2c6790a42 0x286a121c7251576 0x19522b2c993183a 0x17940d68afd0b16) (w 0x6b40cd80f0835b 0x216406d80ad0aca 0x1bc40e282430dc2 0x9c1c0839d074a)) (q (w 0x25f404284c48337 0x66c32d41ad867e 0x19e428f866e8337 0x1c961db865a8b2f) (w 0xedc2f8419b8336 0x1bc420d85648f33 0x196c121839d11ea 0x15960cd80270702))) (q (q (w 0x224e22c84731125 0xf8c15b88990759 0x1c942b248f58146 0x95448d45658bde) (w 0x9ae04d826a8e4b 0x206c61383110759 0x2304392491b8de2 0xe9422c80a31236)) (q (w 0x159406d865b0486 0x39c3cc80270336 0x82460040a38aca 0x107c4c983e5097e) (w 0x133427987090de2 0x66e188810c81cf 0x28c07384cd0e72 0x22640864565804e)))))) (q (q (q (q (q (w 0x13342b2873987ca 0x159601380a301ce 0x286c25f83010b65 0xe9c20f899307ca) (w 0x13cc384822f0aca 0x159601380a3099a 0x306432785250ce9 0x264c49b809501b6)) (q (w 0xe043788423050a 0x133408684cd09e6 0x195a2d9c31105ce 0x19ba327c5230a4e) (w 0x25460c46579832 0x306c04a86570dda 0x16cc1d283a71326 0x15944678a1b05ce))) (q (q (w 0x28c26684f30702 0x30cc36d4565804e 0x30dc1a04337866e 0xcdc266819b0b67) (w 0x1ce41db822f0e12 0x19ba0cdc3b7099a 0x1a4a32bc67f039a 0x195a36dc675039a)) (q (w 0x25340c885e50c9e 0x81c0f681010dae 0x107c1f284bf168a 0xe040cd83a70846) (w 0x13cc38487e1045e 0x144401380a3099a 0x24320cdc565076e 0x1c9447a87af08b2)))) (q (q (q (w 0x1a02376c3b7099a 0x193e32786510a4a 0x66c37683a70846 0x13342798565076e) (w 0x2d4a051c0270146 0x147c33c851f039a 0x1bc4086419b8cae 0x9c42c83e51132)) (q (w 0x2d5c0a482368acb 0xd9c2c985430a6e 0x8da328c22f015a 0x2a8c55286578dd2) (w 0x18432886730292 0x1c9437080db01de 0x12f40e082e70aca 0x179442c83e5097e))) (q (q (w 0x159605183811416 0x1594328c6f10e59 0x5243fe46ed804e 0x1a5c28e86928e73) (w 0x19e428e86749183 0x71c61784bc9237 0x29a64d1851307ca 0x147446081cd0cf1)) (q (w 0x8bc53485e50db6 0x228c1f241cd96b2 0x95c12a84bd0db7 0x3bc442842a94d3) (w 0x93c1108041079a 0x15e44cc8509137a 0xe0460a82910b1e 0x1ce42f2404184aa))))) (q (q (q (q (w 0x71e25f81c707b6 0x25342f289a30081 0x70400582370292 0x30542c98537038e) (w 0x29a4173891b015a 0x248c13585131182 0x1bb439280bd039a 0xa6c01383810aca)) (q (w 0x1792020c22f0146 0xe042408a0b0336 0x9c05183a509fa 0x1041d2872d0082) (w 0x21142544041804e 0x66e4a080bd885e 0x10426a850513ae 0x24a20e3c0a3004e))) (q (q (w 0xb9c2f78061015a 0x36c1f281ad039b 0x71c39286e110b2 0x8bc50585e50702) (w 0x275c39e80bc838f 0x1043c484d50a0a 0x2f60e380270146 0x6c425481cd1435)) (q (w 0x1efc37080db0202 0x21643c480bd0e4a 0xe0450585e5038e 0x135428284d30146) (w 0x9a05ec0270082 0x6b20e3c0bd0ca2 0x14742ef41ad8db6 0xf5c0778bd5039b)))) (q (q (q (w 0x172442580950d96 0xb54403429b845e 0x150c14d80db07ae 0xa4405688390b26) (w 0x71c39288c11236 0x134c0518381017a 0x19fa05ec0270082 0x17940a4861f0a3e)) (q (w 0x30542cb41c7845e 0x71c0c2854d0e32 0x1d1439780610216 0x1cb4505888b0bca) (w 0xe040d682e7096a 0xea41d284d3045e 0x10401380bd074e 0xa6e0d884a8835b))) (q (q (w 0xcf450d827b0202 0x2b449342d59116 0xb9c2cb842b982a 0x229404a806105aa) (w 0x1f2450587890bca 0xe9c0d685130e5a 0x141426a80bd074a 0x9c05183810082)) (q (w 0xd0c00e89848083 0x11e41f182691152 0x6b607782da817b 0x1a3c16ac51d0d15) (w 0x22bc448825a85b7 0x177a2b2c45908e6 0x165e2fb851d05a2 0x36429f8579058a)))))))) (q (q (q (q (q (q (q (w 0x25412e80ad00c2 0x1b12162c33f067a 0x30542c98543100e 0x6b416282e700c2) (w 0x1cb448d83a50de2 0x10451385e511ae 0x10601380a30702 0x17c4162c51f0bf5)) (q (w 0x104328c3b70b93 0x1b6e1db872c8083 0xd02376c0e9157d 0x96c188833d066e) (w 0xf9415b841f07f2 0x89c0808917121a 0x1c2427987e10b56 0x8bc0518041099a))) (q (q (w 0xd3c3784041804e 0xcde1d2865a8147 0x17c21fcc4670535 0xb1401380410146) (w 0x133418a810c8b57 0x1042d58351004e 0x16ac1a98027074e 0x148432e40278082)) (q (w 0x206a020c71b0d4a 0x30fc2f545ab90b2 0x1a6456d8b7c8e37 0x1e8446e472f8c2a) (w 0x17a239cc3b7184e 0xc443cf4845804e 0x2d441c5479f876e 0x1cbc03085150c26)))) (q (q (q (w 0x12a2448c0db110b 0x17ea217c42f1032 0x201c44248198a2a 0xb9c448842f0376) (w 0xecc41d82b3056e 0x21643e485e50f3e 0x144c4e483811416 0x10be1d783b70082)) (q (w 0x10bc442cc0f1715 0x25dc2f1442f8bde 0x272439c88849123 0x10be2178c25075e) (w 0x2f9a39ccc210cf5 0x18f43258601156a 0xa441c5860c914b 0x150c44848a986ca))) (q (q (w 0x17bc39788a90b26 0xb9c50585e500c2 0xe3443380db107e 0x27241c08c050f7e) (w 0x10bc1d78351076e 0x179461a872e915f 0x22bc1db83811346 0x1ce639c83af01b6)) (q (w 0x1ebc25c8b691805 0x1ce441f830106a2 0xebc21789c9004e 0x30f45fb4739915e) (w 0x22743f848dd86a2 0x145c33a47f18d26 0x1643f8489d8cf6 0x145c30785dd1247))))) (q (q (q (q (w 0x1a64606869e924f 0x3bc44e89270c2a 0x23741c680db0e72 0xd441db89c9115e) (w 0x235c39cc3af085e 0x171244ec3af076e 0x146c32548af82ba 0x18e601388af0c72)) (q (w 0x18e407788af1149 0x112c228847b0bca 0x22743d784b9096a 0xecc1c682b701b6) (w 0x1e7c17383010f4a 0xd4439c8c25107e 0x27241d783b7085e 0xe8c5f2438d804e))) (q (q (w 0x74c1b943af873e 0x30c586823f06e7 0x12d656389ce885f 0x18e623a80fb1729) (w 0xdce11f83730479 0x1ce61c683af1355 0x352031c11f00c5 0x1aa45c4458b8b16)) (q (w 0xb9c43a479f90ce 0x1f023d2c33f0686 0x2952090c1210136 0x219e53f886d0076) (w 0x8f243ac47714c1 0x13cc436896d14ea 0x25743df84230eda 0x1db61db83a306a2)))) (q (q (q (w 0xe3402088451356 0x1ce639c83e50fb2 0xc541f2885b0e55 0xedc2e183ab0fb2) (w 0x216e50581ab08ee 0x227632585150c91 0x256c52d48af804e 0x30c436875091bb)) (q (w 0x23740d887350496 0xdd246ec475172e 0x93c12681b71386 0xf945e6872b01da) (w 0x1ce442d88af11ba 0xebc3cf4375871a 0xd440768c12875f 0x146431f479f876e))) (q (q (w 0x17c242dc64b0f3e 0x216c3b688af9592 0x9c1d783e50fb2 0xdd639c838d06ea) (w 0x19e21d7c42f049d 0x30c2217c67b0a2a 0xedc1cf83a306a2 0x9b408f840e8e73)) (q (w 0x291c153476d88fa 0x19fc34085d70522 0x216e4dd8100854f 0xe3402087391605) (w 0xdd4442404186ea 0x30c37f893291bb 0xa9a1b9ca7106e6 0x8fc0a186810d4e)))))) (q (q (q (q (q (w 0x162a153c0c301d2 0x2dbc11f80e5014a 0x93c126887302da 0xe0433f8061054e) (w 0xdcc153c5e501c6 0x23742f787390bd2 0xdd41c680270082 0xdce25a84c48083)) (q (w 0x189e61a86270cb9 0x1c1423f465d86ea 0x19740768513049e 0xdd42f48971076e) (w 0xf9446e8027071a 0x30c12749278082 0x29c438283ae92b7 0x25c4493865d054e))) (q (q (w 0xdd41c680270bd2 0x17bc46e804107ca 0x9c23d8a60804f 0xadc156870e8083) (w 0xedc46b8026854f 0x1edc3dd4375910a 0x206a1d7c24f049a 0x1caa32ec311062a)) (q (w 0xc6c562437586ea 0x11740de470f8622 0x267c26584f901d6 0x11cc3df84230dc2) (w 0xe7c1a8895d0c4e 0x9c1ba8041076e 0x278c11d40eb871a 0xa740ba816d08a2)))) (q (q (q (w 0x93c572881d145e 0x3b43cf87b11162 0x9c422804101d6 0x1ce41d1839f076e) (w 0x1061ba8351071a 0x3ae345810b0c61 0x1f9a0dec0411355 0xe8e020802711ae)) (q (w 0xc6c48587e1153d 0x6dc0e144518622 0x170c5848c2d0c4f 0x2db445e4739855a) (w 0xc6c48589008f6f 0xeae39c83ab0622 0xcac3a6890b0f69 0x14443db83ab0d52))) (q (q (w 0xe8c0de88450fce 0x9c0208375071a 0x10635a80bc804f 0x195205ec3b710b1) (w 0x1a5a0dec603164a 0x6f42908613164a 0x36c2f281c500c2 0x28c1db86f10dc2)) (q (w 0x90c013838110ea 0x10412d41bd8cb6 0x22641db83a11346 0x10601383e311ea) (w 0xe741d083b70ac9 0x2dec30541c5804e 0x6f40e2824286eb 0x6f601383370cb6))))) (q (q (q (q (w 0x8f40ab8b350015 0x71618084b90476 0x9c3788a0b0e59 0x26f44a689ca8487) (w 0x1bc442c872c866f 0xadc0cd438d804e 0x11fc4d483ad0566 0x1bc428983e50cba)) (q (w 0x90c1c6819b804e 0x8f2121c845037a 0x27425c838d966a 0x228c1a18301066e) (w 0x1e8412b826910b2 0xa443d243a384aa 0x4ec14685f50672 0x123424881010496))) (q (q (w 0x26a42898509121e 0x17bc1f2837307ca 0xdcc1808b690972 0x21d43df85e500c2) (w 0xf9412a87a104ae 0x7141b943398746 0xf9419c847f066e 0x95439287a10746)) (q (w 0x211428983810486 0x2d1a0e2c027037a 0x1732121c447087a 0x246a19cc631134a) (w 0xb9c4ca80a51252 0x90c46b880706e6 0x289c2f280610a26 0xe0437880a3035a)))) (q (q (q (w 0x9c42281bd038a 0xc0425c8b688747 0x1c94086883d0757 0x10412183a31132) (w 0x9c4228513038a 0x7141d285c8838b 0x1c0a0e2c651004e 0x56411d82cd03a6)) (q (w 0x39e1a880e68487 0x175a1d1c1371225 0x182433f868116aa 0xc54228443d8cde) (w 0x13344228447821a 0x39e01381c501ce 0x39c1db84cd088d 0x39e01381c5108a))) (q (q (w 0x2742218b350481 0x264c1808033121a 0xd4437884f31436 0xdb402084cd108a) (w 0xce01381c501ce 0xcc392865d0219 0x7140738041099a 0x13340864033804e)) (q (w 0x243c0804241876e 0xc5448587e10f5e 0xedc39282410622 0x211407380410066) (w 0xce01381c5099a 0x1bc459a809d1325 0x2cd404e4041876e 0x4343d783110b66))))))) (q (q (q (q (q (q (w 0x8fc4ba80410e4a 0x13cc3f0822712fe 0x142415b88d30e12 0x133442280330056) (w 0x3002019c027038a 0x234c279841f07ca 0x22540804041899a 0x1041b684610886)) (q (w 0x13341d48af90fbe 0x256c11f4041874e 0x89c3be897f129a 0x1f7c27984230082) (w 0x24341d388d315f2 0x71426680330752 0x1c52019c027108a 0x28c4368a7f04d6))) (q (q (w 0xd92020c1db0de2 0x29fa025c2910096 0x2c073c86d0076 0x4543d941218242) (w 0x57408087e30f82 0xab4153844f13ba 0x1c3c47a83ad056e 0x1444013803313aa)) (q (w 0x1f8c5ad4115876e 0x10405183e50802 0x282c392819a8083 0x2034020872d10b2) (w 0x39c28981d90476 0x6f40198845004e 0x66c0618bc68337 0x2034020872d0f12)))) (q (q (q (w 0x76411e823b0a26 0x6f4422803301ce 0xd841a04041804e 0x76c47683e50806) (w 0x1c945b483ab0132 0x39e38781d9021a 0x2c3443586df178d 0x6f402083b701ce)) (q (w 0xcc42281d9004e 0x235c4678b308083 0x76411d81590a26 0x2ecc04d880e81cf) (w 0x39c08a8b0d10ce 0x21140ec804113aa 0x1060198027037a 0x133456283010241))) (q (q (w 0x1c24196821281cf 0x39c1f289d5147e 0x13344ce81d9158a 0x9c0198041108a) (w 0x206c32e8a00804f 0x46c10b4033804e 0x23e444a82128083 0x1f6c10a40e78202)) (q (w 0x39e28880e70222 0x146434d802b0d45 0x141c3d141158a46 0x4863d480328237) (w 0x252a0cdc7650bc9 0x89c26d41bd884a 0x8a44a881bc838b 0x76e01580fd084a))))) (q (q (q (q (w 0x26d451f81370f59 0xf9420c8ad5094e 0x9063e4846908b6 0x9ae1ab891117d1) (w 0x113a153c587064d 0x2c14b82bd0062 0x49403380690046 0xa408081d103aa)) (q (w 0x9ac0dd81ab0362 0x12841f2842504de 0x1f2412084a51092 0x130425e87bf0f46) (w 0x17ca014c35706a2 0x113c14782c704c6 0x15542bc81810286 0x18419285890b0a))) (q (q (w 0x2c142f281650bda 0x6641a883470356 0x19b428d864c80cf 0x9062b7832283ab) (w 0x194a135ca3b0d22 0x9ac28d85950482 0x1044252806703aa 0xd1c1f288df08b6)) (q (w 0x1efc3e483db06a2 0x26d45f440678f46 0x19c424841908d2 0x244425d87bf0f46) (w 0x19e01482e706ae 0x9061a8847511a9 0x218c135c3b50a25 0x12a214bc35100ce)))) (q (q (q (w 0xd86124887308d2 0x1541d5c54301ad 0x1a419280230b12 0x754115813b02ca) (w 0x1e8c1bd800b06c2 0x1d6c3df83d501b6 0xd1c27881ed0daa 0xd5c1a8826f076a)) (q (w 0x18dc28d862486c3 0x1a4428d865286f7 0x111e39983228803 0x111c51d851b0b29) (w 0x7541bd84010216 0x13d420884950496 0x11dc1a8834706c2 0x13d424a88ca86c3))) (q (q (w 0x17941b08be90446 0x234120829708ee 0xb9c03384bf10c6 0xd5c48883510052) (w 0x19e0d585e48053 0x2eaa120c4690535 0x1e8c5f4824109a2 0x13ac1ab89110f7e)) (q (w 0xf62014c02909de 0x108c4a242978f7e 0x2d0c252429b8996 0x1efc14d825b08b6) (w 0xa5e0de8473052e 0x218a1b0c1b111a1 0x91408044478ae6 0xed41b0844707ca)))))) (q (q (q (q (q (w 0x9163df89f1103e 0x912228c3c70e69 0x9160148297037a 0xa4122851113e1) (w 0x133436e8910848b 0x13cc3fb84f8852f 0x132c4cf842302ea 0x13e448284a0891b)) (q (w 0x1444246825b13e6 0x42c35744bb87a2 0x17940b5806106f6 0x12dc46881990346) (w 0x134428883db0202 0x2c544be437b8802 0x2411f8777139a 0xaf4150803d000a))) (q (q (w 0x5b40d181731342 0xdec223846911a2 0x1044212841909da 0x96c14b84d10976) (w 0xf4428883b5091a 0xa412287bf103e 0x98c2cd82c6807b 0x59417383288543)) (q (w 0x40451f81ed0982 0xa3c03082a0857b 0xaf40d18af10bca 0x98c1f7859f0b0e) (w 0xf6c1f2845b094a 0x13dc43184010822 0xf441884f30fc2 0xed4288848d04b6)))) (q (q (q (w 0x1efc40f81d507a2 0xa60148245052e 0x18dc317871910bd 0x202c29d85ff0c52) (w 0x8fc05285ed01a6 0xf9425f8b450382 0x12944bf810108ba 0x214412480ed02ca)) (q (w 0x36c56f8be9038a 0xf441ec8511076a 0x13dc10c87e110de 0x95c1aa8c05099e) (w 0xf1c127403d8052 0x13cc24f84930a26 0xa41aa84cf007a 0xf440887cf17d2))) (q (q (w 0x17e40148355099e 0xf63d584a88053 0x3ec09b87f30951 0x6c008828c83ab) (w 0x1bc43d1848c8023 0xe4c43187c90f7e 0x6e266839d0742 0x91627984230de1)) (q (w 0x6e266801b06a2 0xa6c17e87c906e5 0xedc3cf85b11142 0x283416c825704aa) (w 0x112431642978846 0x1574262429b8cc6 0x91c32042a180c2 0x28ec28182630c16))))) (q (q (q (q (w 0x14f42e380bf0652 0x8ec2f680d70a76 0x25fc15082e70972 0x594254806108aa) (w 0x9242f287c908ea 0x1b84505851301b6 0x6f41c083b5072a 0x13442638a0d05b2)) (q (w 0x108c27c821909e6 0xa400d8be9052e 0x3b439a42978bf2 0xa5c4e481010543) (w 0x108c27984d1037a 0x17e4014801b17d2 0x26bc131859a852f 0x282c2f280610536))) (q (q (w 0xb2416f83bf100e 0x8640e0845d094a 0xf6c1f285ed0822 0x214427984f70982) (w 0x21bc1cf83110fb2 0x40401381b1099e 0x6c5f481bd03e6 0x170c12d80290bf2)) (q (w 0xa5c0de81010362 0xa400d8be903e6 0xa5c01487a90bf2 0x190c5928600857b) (w 0x13b412543738c7a 0xa841d982b30482 0x9c43184470362 0xaf43e487d90f52)))) (q (q (q (w 0x6c5f481bd052e 0x9320dec5f90052 0x144c3e4886309de 0xd542fc801b17d2) (w 0x6f41de83cb06a2 0x6f41ab87970052 0x236c3d4401b8052 0x6c255802b15c6)) (q (w 0xf4412c88328053 0x6f61da847313e2 0x5942f485511571 0x253c0f888031722) (w 0x5840cc824909ea 0x36c01582410952 0x1622120c5e500c2 0x125412542978756))) (q (q (w 0xb4c35d824109e2 0x22cc46182af052a 0xa40de835506a2 0x12ac239847508ee) (w 0x35a014c3b50036 0xa413541bd9192 0x90600c81288053 0x1e0c11884ff1409)) (q (w 0x524363854d0ac6 0x7c40f2423187ba 0x88c5ce88511042 0x19040e4829a84d7) (w 0x304441742958c5a 0x64c1f4811f00ca 0xc4c22e84510aae 0x714418810112fe)))))))))) (q (q (q (q (q (w 0xad448382df0f46 0x106454e89e7094e 0x144a08fc4cb0056 0x93c252829b878e) (w 0x21cc38842bd82e2 0x640c982bd06f7 0xac495811f0252 0x4041138710873f)) (q (w 0x24ac1cf8191057a 0x126442142bd8056 0x1c641b3439f85a6 0xf1427b43ab8a76) (w 0x155c4b781928767 0xdec22e81510946 0x6c255811f057a 0x128c1f3839e823f))) (q (q (w 0x117415ec4a513ce 0xdee014801b0956 0xe7e1488ab70cc9 0xe7c33889af0cbd) (w 0x28dc31444018586 0x1992223c6710cbe 0x22a4177860510be 0xa4431744498e5e)) (q (w 0x17b414a8943146e 0x15e422384ab0ea6 0x35c29e853f0b82 0x10440308a6102ca) (w 0x86406d829b094e 0xfa4555824b049e 0x12ac07f80fb06f6 0x47c2f280290036)))) (q (q (q (w 0x12ac388826a852b 0x9ae3c482230036 0x216214dc0290bdd 0x41a135c26b078a) (w 0x1012083c0d30d62 0xd1c12e883110f6 0x1dac05f89310652 0x594083853b0a7a)) (q (w 0xc7c23a841904d6 0x6c17780db01da 0x98c1c5860a84d7 0xca41bdc2ef1476) (w 0x14ec29e8719017e 0xac177826b020e 0x9ae06d80ed0036 0x7042c985370b31))) (q (q (w 0x178c2fe82130716 0x2540b285e90446 0xc7c14d82ef04d6 0x9ae015801b01da) (w 0x283c428429b8bda 0xcc4f844518446 0x13dc20c8313091b 0xac46d83b709f2)) (q (w 0xedc24644bb86a2 0x14fc36288a4891b 0x47c2f2806117c2 0xc4440f82c90926) (w 0x29b441884f3091a 0x114425d82270492 0xcfc46d825d05ce 0xa6c1db83510686))))) (w 0xac07780ed01b6 0xa6e00d84ab0052 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,198463056855046),(8,8560262142083443318919),(11,999917878961627271),(13,136905372737650),(16,71939646596776408078729384),(19,133605495619799),(20,1121528813467689153),(21,139104932995265),(22,128451098641342737766514699),(25,69521425977625283500105928),(27,1071953480082833547),(28,1071985919098216587),(30,596758434119136660111943450804),(32,7932924208295196278922),(37,3948017612972844777486),(40,544755279328478220417351524496),(41,918831641232777354),(49,8781690607368437637255),(51,132504104607790),(52,14362787991),(59,35063091961364546388115530),(61,123158188392481),(80,134156727574675),(81,1139534415615697111),(94,132506655138007),(95,3449175),(99,58337496888945382551404692),(104,32342123342418309883805710),(112,10469777441),(113,16913399905),(114,15033565217),(115,67404514350054094482522262),(117,8855473083357954695207),(124,61479310120983581885907971940762877992),(131,10552375365460568571926),(132,2176963526717933445159),(134,9335151502766045298844),(135,427444833521999235499864098696168592326670),(138,1121529361075159137),(141,626472924403076053714224226512),(143,616566986126414753424532177071),(144,69521536662594974652227784),(149,8929093428670369226921),(150,891425031574052344718489616454),(151,2434173912501107104681488659439663),(159,8818534579561804955823),(163,136902151151776),(173,1062978716488294539),(175,76473450479738993033724076),(177,71939831077705953421156518),(178,14362787863),(179,100953939833753197487767566),(181,8486331036855090684078),(195,6899911046516069245103),(205,71937986182618901518598190),(214,8302034751047320739985),(220,132503232192657),(222,360328654267531278),(225,1121502421631434912),(226,1121515068766822581),(227,9150639026029722034219),(230,136349106446352),(234,623994626214584623076549796009),(237,1121529364297031849),(242,599232499111769452597506064552),(243,7121253957702868238369),(247,116560246251666),(249,1121529912375124149),(257,1396163716999208998),(261,4706091024657837519533771406647470),(269,136352327213111),(280,2535585959008060410167016827510798),(288,1035927981128999055),(289,73451025250219835964907692),(290,76473745668184817987723480),(297,34457559077345613054541842),(309,75264524615070225643348055),(312,8781690634858845749382),(316,9664061455),(320,497712046973484638866670493838),(324,1080966175620202523),(325,139102986313901),(329,11437765008663691845682),(330,5050916750347589660053767594549418),(331,188568391827470),(332,131956429209654),(333,616566985646655288470307782747),(336,1085491218207842461),(339,1932092624492609558),(348,1121528812863414441),(350,5050919227134842404555130045939888),(352,1504261105521393734),(354,2031713),(358,1071959527463968938),(359,1504255606821888014),(362,131956831363174),(365,136355549855846),(368,9335169523209788121261),(372,27506272503542194532073478),(373,34759827421229969580310534),(378,1139545412208001192),(381,8966171584196203208917),(390,9335174031210683621558),(406,119861331779735),(409,14564253847),(411,76473708774696121416556726),(412,72542264440277413631623194),(418,569519521387187744467288481926),(420,136354475982937),(421,1085491220020125856),(429,1117014218187128993),(431,106114483224721),(432,75264524673627467636285613),(438,9335174031210683580598),(440,995407130629849244),(441,579421831705618373486062075918),(442,86446682307337515455340576),(445,856730677998323770544490209351),(446,9335169514413695025309),(447,73148203427459771806474379),(449,1135030266030686301),(450,1558304301452582941),(453,1558314196654506013),(454,981887535050621063),(455,1085491220087267537),(459,76473487314676498885468317),(463,827014676889547573699134709774),(465,76473745663680668939722921),(467,139103053611165),(469,1292583676697788442),(471,74962256122557184735445136),(472,842274846687944858),(473,9187577550726460014753),(495,9003105606937009897652),(508,9335137996364538454189),(512,100953940049995807582715918),(518,1071984270166507591),(521,36573880323514957748928556),(522,1053937981860438171),(523,6715006686787539304462),(531,1085495617529675945),(533,3394610782212584554510),(535,138555109883994),(536,74962256325246109491724454),(542,72544183262030420321108064),(546,15906463915),(547,886434589406704404525478527023),(548,57494222564338353396845956916255776800),(550,106115154411680),(553,71939757254718454488187036),(555,8855491120847081283680),(561,8781708637711677890730),(567,9298244509318174744777),(568,623994324130717185556325417147),(590,130307833077937),(602,8191327264458147283123),(609,1094498969097773234),(623,1139547061408858292),(625,9298262511619103187123),(660,213856219643910),(661,71939720181062681064751242),(662,3187043),(663,1139543212648169648),(664,3449143),(665,3481969),(666,3514655),(668,3187015),(672,1121530459983323305),(673,3547423),(674,71939720181063231424790694),(675,7896026149469550805006),(676,1004405532986228875),(677,136349106503695),(682,3547439),(683,1085464278964977830),(685,16624574905800796888285198),(688,3547447),(689,3416379),(691,13208332681419566800943),(692,136355885244595),(693,999917878962176135),(694,3099395317538511470598),(696,1085468127255675049),(700,3481935),(701,3514703),(703,34760565385583354886971479),(704,2842967),(705,3247018808625516986390),(707,3514711),(709,3948017612969488891918),(712,1396163716999209010),(715,136355549151313),(718,3481959),(721,76473450493254742402875596),(722,34760602292582301121052759),(723,2973999),(725,8892330561406966055112),(730,287236849347309189185243791398),(731,35063092006408789468790858),(735,9335137998014946607249),(736,3449191),(738,8043622687134687838346),(740,2031840),(744,864770297587687439),(748,8855473062466562695215),(779,131953610170422),(783,9150639005139001606187),(787,9187564022332304752800),(796,9298244509318174343337),(803,5030394144708060616257149094674464),(807,16107962560),(811,1292565532004139034),(813,16644833472),(834,1085494517078286505),(851,8264925050529462878257),(852,14832836817),(853,1360113478899417105),(854,128105185681580),(857,12550815771),(859,1117024664621293736),(860,74962256325246109492125894),(862,1058448728514674830),(863,11142297321521979711530),(864,1734183115005916004366),(865,101167352135703),(867,11142315338119512449038),(868,1094477525801844870),(869,999917328803635350),(870,8892402629997260824749),(871,75264524673617020665036969),(872,166578159304718),(873,1364693503376097294),(874,837771247731761298),(875,139104596893867),(876,1139543212648366288),(877,136355549798615),(878,1121530463808848073),(880,8892344075504450085024),(881,1835200),(882,9150620988537844391975),(883,9335065917326600863884),(884,2580767),(885,123158188736570),(886,106114617417873),(887,123159933616218),(888,139103322218696),(889,1139531664957218976),(890,8781690611216795689003),(891,1094495120471548102),(892,3481903),(893,2547999),(894,2810191),(895,106114617548960),(896,139103053766856),(898,106114953126063),(899,213310893555784),(900,1139547611231617208),(901,869297544769192109),(902,12550815883),(904,132504104665263),(905,1139547611231699122),(907,842273747645841542),(908,3416411),(909,12886179873),(910,76473745654665222811222200),(911,9298280537558256320614),(912,9298028305192797995054),(913,1139547611231748312),(915,2744607),(916,360326455244308497),(917,16913465568),(918,16644964576),(920,116011027546259),(922,132504104575136),(923,1085473625149341856),(925,2064624),(926,1085473625149415592),(927,1040432130981970062),(928,8929260079443331440723),(929,8634085096041432768608),(930,136354878718054),(931,1771099121151471960078),(932,9335169526511208620205),(933,102816619602090),(935,1121528811319795872),(936,136351858475181),(937,1089973926376145066),(938,3449203),(939,8265127736155416256656),(940,76171219038350535755694252),(942,8486484158686758821927),(943,102816753819802),(944,98967926169768),(945,101716906614956),(947,7121280982050149761170),(948,8855274904080005603375),(949,3416435),(950,1040455773166362759),(951,1094495120404390089),(952,102261762416683),(953,1071985919098314891),(954,16980344949),(955,1035925232752582790),(956,9335052420824927125704),(957,5132063721132225703147426842837136),(959,3481963),(960,13355929156955450859567),(961,3416427),(962,183623408468015),(963,1103514963975757970),(964,132504104657065),(965,16980344941),(966,1085497268072218825),(967,106115288719532),(968,1139543212782157992),(969,9298276039463032750258),(970,1094495120404332698),(972,14967038048),(973,8191327264458147061907),(974,8929296117045168758982),(976,123709622509772),(977,136904298930380),(979,76171514204273410609610896),(980,123709890977992),(984,1121515067424448672),(988,16040878255),(990,1116998822675251360),(991,132506252378321),(992,1094477526070509718),(993,101716906614955),(994,9150598492536249622688),(995,1040432681274704047),(996,16175194339),(997,1121502421899878560),(998,139104060383445),(999,1139547611231781084),(1000,126447528566823),(1001,8966189605742343676070),(1002,119311374540934),(1003,8966117539351138853014),(1004,133605831188693),(1006,139104597319899),(1008,136905573990569),(1010,1094498968359362743),(1011,16913400032),(1012,8302034753246612430993),(1013,9187491980683735875734),(1014,8634076146574324023500),(1015,2066283061724913516558),(1016,39881586497183740525574657474623152142),(1018,1085497268072095913),(1020,1558304301117038621),(1021,132506185113633),(1022,3948044635120968810538),(1023,71938207521027039251513483),(1024,72846562326914918312706221),(1025,134702725243050),(1026,1288061931168702486),(1027,10470162465),(1028,1099011914909311159),(1029,3209985700644520198170),(1030,9335151511013455913098),(1032,9187577559523492823249),(1033,9335124487216131694765),(1034,601710798849949524908637053062),(1035,10551947485560401297437),(1036,2031741),(1037,8486502191785355919560),(1039,1121520017039089872),(1040,8486331036855090659496),(1041,1288077325875019802),(1042,1067476821644869837),(1043,8744770122914773762248),(1044,1121498024323219628),(1045,116010826260627),(1046,9187550532427432263849),(1048,1121530463808970968),(1050,11585037213481465954351),(1051,1080992019110232231),(1052,1558296054712582203),(1053,9298276039463033012434),(1055,9187514500331140169928),(1056,1013432526269063352),(1057,8781713157805590659276),(1059,963873136339771526),(1061,157232310468625),(1062,101167352135815),(1063,1139539913509036205),(1064,1121530462130938039),(1065,133605831123122),(1066,360328654267564046),(1067,333304857480085518),(1068,16175128798),(1069,842272097640358027),(1070,1040432130444902538),(1072,8671010152272834715817),(1074,508947441970790417),(1076,12953452601),(1077,626472622134709629916601049248),(1078,133603213631642),(1080,360326455042981905),(1081,136902151184556),(1083,9335106467319795687581),(1084,139102986543277),(1086,1139547609688015048),(1087,9335174027361318961352),(1088,3039579),(1089,8781713157805590683866),(1090,16913465584),(1091,13355960682703672369226),(1092,73148203422957272563351750),(1093,1085494518957662409),(1094,132504104468625),(1095,9187550532427432255689),(1096,1288115261442097166),(1097,1139543212648112304),(1098,102816753819818),(1099,601710798702222432333000695872),(1100,1139544311555875029),(1101,1139544311555612853),(1102,138555109621818),(1103,1094475326778867880),(1106,5111707018198156017429247556968480),(1107,134702188298408),(1109,76473487400253688167137481),(1110,1139543212648243404),(1111,2064608),(1112,129205166907531),(1114,8892344075504718610592),(1115,599230082514666463382942072978),(1116,1540287703315832914),(1117,8633918497494803005611),(1118,129205167038618),(1119,8929224050653896777929),(1120,136355549888618),(1121,599233709365916789913845137612),(1122,1080994218401956011),(1123,1094477526137757831),(1125,136902151168176),(1126,1139544862318362829),(1127,15772475614),(1129,136903762043084),(1130,75264524673637914204905686),(1131,16175161566),(1132,76171514204273961841959128),(1133,9298280542513911234761),(1135,9187564045425740357849),(1136,41875732786451682312077987517155360936),(1137,139103993299117),(1138,1139547610493149365),(1139,139104932823221),(1140,73148830697834615089316020),(1141,1090000867967975594),(1143,1121523865061089449),(1144,9335174030111171870889),(1145,1292596872448065586),(1147,73148314103421714820661446),(1148,842273747646120104),(1149,8523238036351483216022),(1150,9187519004481060266153),(1151,12618090917005437370455),(1153,8006855317920656318642),(1155,8892402627797768110256),(1156,66498742309026112384155788),(1158,139104933011692),(1161,76473745663680668939780273),(1162,34760233285634986286137366),(1163,139104597401773),(1164,8892389112049942503569),(1165,136355549757530),(1166,1288077325875019790),(1167,106115221397649),(1168,136902151168160),(1169,39881586497183740525574657474623152145),(1170,1121529913046393045),(1174,139104395952333),(1175,1080994218402029740),(1176,12618090910408166268950),(1177,136902151078048),(1178,1139547609419415733),(1179,9335174021314206367904),(1180,1139544861915709645),(1181,139104530170037),(1182,139104530301109),(1183,2974031),(1184,132504104632497),(1185,1504258906229653551),(1187,70730351792736862870347980),(1188,66498041350774506225090708),(1190,1139544862251368625),(1191,1135041812513890484),(1193,12765561280206010277917),(1194,74055672631994578025996458),(1195,1094503917571096746),(1196,1071962825327517711),(1198,123709890822301),(1199,139104060448981),(1200,120409073991837),(1201,133605831155925),(1202,8892402596458196713614),(1203,999920078253801619),(1204,133603213615274),(1205,8670987650769452613770),(1208,1121529913046163637),(1209,9335137998015349260457),(1210,12550750355),(1211,1288079523354746894),(1212,9335052420824927109274),(1213,1896072624640639014),(1214,8966135548799832473746),(1215,130304208887976),(1216,623997044361407791257462661287),(1217,8892402627794479456427),(1218,71939609680754869359984774),(1219,8634085135073625366571),(1220,32644945066119525420056590),(1221,111829918476942290041921591),(1222,287236849089221406438027665422),(1223,9335138000211017097393),(1224,132504104665261),(1227,1071983720074961031),(1229,8486511180284925698087),(1231,9187564047075276095689),(1232,1071985919098724522),(1233,15503966383),(1235,9187478466036227449016),(1236,1139544311555645621),(1238,1540279456911474743),(1239,1504258906229702670),(1240,8670987648018593210506),(1241,1058473471284658342),(1243,8929066406522781909138),(1244,15704219723),(1245,102815948316811),(1246,1139544862251368620),(1247,76473561182699992212930731),(1248,76473413397078220452782240),(1250,8781483441785578791054),(1251,869297544567799968),(1253,1116998822675218605),(1256,8228076619823022727334),(1257,1085466478122492072),(1259,139104060317896),(1260,139104060121269),(1261,623997044361407791257462669479),(1263,15827716275247633399825),(1264,8781704123665549222057),(1266,139104396075228),(1267,1121528814205984944),(1268,8634089657373206134988),(1269,914332989407846546),(1270,139104932954293),(1271,136902151110825),(1272,8892344075504718643412),(1274,1121502422369714342),(1275,139104597450987),(1276,1139547610761887925),(1277,1558304301117038618),(1278,132505379938449),(1279,86447494243346117275418638),(1281,1117024664621359272),(1283,31133049948863736691679246),(1284,1121524415823773900),(1285,16175055023),(1288,131955691233424),(1289,136902151168049),(1290,1135035757280059467),(1291,1103483076057931942),(1292,8154424767462272884882),(1294,106115221586095),(1295,106115221545133),(1296,869295895233290408),(1297,8929061902373466046630),(1298,824257699600760999),(1299,15772401839),(1300,102265051635847),(1301,1044958273215070297),(1302,8302034750498034778272),(1304,13208386729564038815782),(1305,106115154485424),(1306,1134986279256858705),(1307,13208337187767973240879),(1308,119860794843274),(1309,1135033558256771143),(1310,101167351849095),(1311,136901614297260),(1312,75264635363083714307678375),(1313,75264635363083714307678358),(1314,8855450587356829737104),(1315,1008885488952279121),(1316,1121523862846480534),(1317,846824135148410040490903928854),(1318,1558304301049856026),(1319,1630361895557619754),(1320,981870491076845706),(1321,1013430877135913114),(1323,1121528811319910573),(1324,12550594707),(1325,1053945129088696492),(1326,1053945129424298158),(1327,139104060448987),(1328,15973753047),(1329,139104395952301),(1330,1139547061408899245),(1331,130304678707373),(1333,123708011643025),(1334,1135041812513841332),(1335,7121285486199667286183),(1336,136902151102633),(1337,981896331747737756),(1339,129205167063215),(1340,8265010637068486058140),(1341,1094495120471548039),(1342,7121285486199533084817),(1344,6899911046515666509959),(1345,9187491977930661314694),(1346,76472860120873839417770122),(1347,76473708765688922161709228),(1348,626472622319213125292392915116),(1349,1139547609755197624),(1350,136903225057464),(1351,4827676531163361769376186134552744),(1352,1040432681274720431),(1353,1004422024049868934),(1354,76171514204269011489185972),(1355,9187568552321285021865),(1356,15973703895),(1357,9298280542513306992820),(1360,11437499272096421175318),(1361,119857236893723),(1362,10552519480646496944142),(1363,5838921751),(1364,1139547611231748280),(1366,1008926170479853643),(1367,72846340961487379959759016),(1368,1121523315305357481),(1369,216198623187435542),(1370,1292601818639646749),(1374,869297544769233071),(1375,106114617442449),(1376,123708011569297),(1377,71937986182620551457398954),(1380,2064481),(1381,32342123247851515010088977),(1382,1630397080600928330),(1383,102816284008587),(1384,76473598089726430331855014),(1385,8523413698179507732623),(1386,1121530463808970936),(1387,8966135553199758000274),(1388,1085473625216540847),(1390,9187564039927511089312),(1391,139104933011676),(1392,9335174027911947329752),(1395,131955757621334),(1396,9335065933273479315616),(1397,1089998668676251814),(1398,1292559484488859662),(1399,104580938887782971285930043),(1401,9187564047073665196177),(1402,111829881547431942942285874),(1403,1139543212849725616),(1405,626472924366146514227314466984),(1407,166029410254886),(1408,1139534415615631505),(1409,1966304),(1410,75264524651099022461124785),(1411,130304678666394),(1413,869297544769151130),(1415,9298262516566905512115),(1417,9187577550176570228920),(1419,157233317150742),(1420,9335174031209408135340),(1421,1080943082922696719),(1422,1116971880478531599),(1423,9335169524304802873450),(1424,9335119933581074186256),(1425,1053945128820244627),(1427,123159665180758),(1428,1950108668578209806),(1429,8929264569304701395113),(1430,8892402629997260775591),(1431,1121528813870317752),(1433,616566985831122729758635704488),(1434,119857237680263),(1435,842273746907775115),(1436,1139547609419653304),(1437,1139531664017686696),(1438,623997043402050974995499638963),(1439,1040455773703315625),(1440,1053965472737525835),(1442,9003105606937009922230),(1444,1121524414548639913),(1445,11437823592292419944470),(1446,128105185681579),(1447,1288061931168702478),(1450,508965587872096273),(1451,708172432675303137889025908768),(1454,8855491099955487432747),(1455,138554572406800),(1456,1135026965348057115),(1457,1080963428250927248),(1458,1288061931168702481),(1459,7342831510231565632045059540516911),(1460,981887535050621074),(1461,9335174031759701098680),(1463,106114483200145),(1464,1117012566838542363),(1465,1139547609419407541),(1466,1950108670390296608),(1467,74053495677473402898472992),(1468,157240564908046),(1471,842272098244427930),(1472,981863889644150799),(1473,86446461225628507155324960),(1474,9003105606939157668054),(1475,626472924476808986263375249577),(1478,9298212957725321977899),(1479,76473745663672971553079447),(1480,8486371569801828384942),(1481,7121285486749557293206),(1483,76171219038350535688724649),(1484,8855504605810728960144),(1485,981886983817609243),(1486,9187564043225643098295),(1487,15772401776),(1488,10552519480646496944150),(1489,1771099123350495248398),(1490,128108608602279),(1491,1139543762806513837),(1492,139104530211029),(1494,130307900293291),(1495,8855306450726129352848),(1496,1053939631262097546),(1497,106115154485408),(1498,1085473625350701216),(1499,594281947880267333963476230187),(1500,73148720008353628869181578),(1501,9298140883638609731611),(1502,86447494243329625943932975),(1503,76171514204247570341306537),(1504,103371644061172647422779414),(1505,12322934004626560786446),(1506,183623811121199),(1508,16175054894),(1509,1572989),(1511,7121285486749557317782),(1512,599232499111769452597506089134),(1513,9298172429179449999376),(1515,7121285486749355933850),(1516,1414199006430904349),(1517,1771099123350495248401),(1518,238047489024038),(1519,76170960693818624415072369),(1520,233651590184974),(1521,1085490670397636704),(1524,2064576),(1525,1139544310817661106),(1526,139102986346675),(1527,1139547059932258483),(1528,76473708666593784085536918),(1529,133605830647955),(1530,8117553783565471350924),(1532,1094498968694833299),(1533,73148756843296081651089613),(1534,869293145917292704),(1535,139102986576077),(1537,138554572750906),(1539,8191327264458147504329),(1540,73450877631247195081187528),(1541,104581381609640741120475162),(1546,1558296054712647739),(1547,138548129792015),(1549,15033958433),(1551,123708011577489),(1556,136349911851036),(1557,136355146342506),(1564,1425423),(1565,9187491980683265974429),(1569,1121502422168363180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1637979,get4 s1637979 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1637979 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c55085010c6d 0x158c38c8531046a 0x2b4069853b0a7a 0x179414a88a50286) (w 0x127c10c811f10e6 0x214427984f70926 0xc241888313103e 0xb9c19680870616)) (q (w 0xac07780ed01b6 0x25400d84ab0052 0x216413942358536 0xedc2b5833d11b6) (w 0x17b400d84ab0056 0xd442f6427384d6 0x17bc11a826b04e6 0x26e40de42358052))) (q (q (w 0x13cc2498512837b 0xcc40f89f10626 0xedc01480bd107e 0xac00d84ab11b6) (w 0x296404f426b86a2 0x23e410989f51502 0x9ce1118a57152e 0x1c642e08449088d)) (q (w 0xa5606b853b0a7a 0x2e8a14dc1611005 0x1794030823b0286 0x7dc181808f014a) (w 0xa406d84f7038a 0x664135827300d2 0x12ac0ed81010496 0x23e11a89910036)))) (q (q (q (w 0xa6a0e2c4950a25 0xf140e284f511be 0x76c080824b011e 0x8d44c8801b0956) (w 0x1c34005408f8012 0x3b41c68235011e 0x13d2047c2350052 0x4040f883b3038a)) (q (w 0x76c4c8824b011e 0x19c2047c01b0956 0x15e45f089af06f6 0x35c29d853f0e32) (w 0x7140de865e838b 0xe0414a41bd82ca 0x144420884f107a2 0x6f416484a50952))) (q (q (w 0x25fc0aa89e700c2 0x59400d80db0202 0x8a411382490ea6 0xac07685e5011e) (w 0x8d413582730052 0x47a047c01b0956 0x9cc04781ab08ee 0x6c255823504d6)) (q (w 0x92c1138752811f 0x6f6439824a823f 0x205a0e2c0ff0ea5 0x18c433382ef156a) (w 0x8d628b86750c1e 0x47e08f814d0379 0x35a0dec0591785 0x6f42f0426b80b2))))) (q (q (q (q (w 0xca417384bd099a 0x14f429f80bf0af2 0xc120dec2630a2e 0x12f405087dd148a) (w 0x2863dc8511099a 0x19b413581bd0d21 0x17dc28b80a10bc2 0x3bc06d87b908fa)) (q (w 0x28608f8165011e 0xa3c51d815912ad 0x2d5443287290d32 0x19b433d82d10152) (w 0x6f634f86150bc2 0x183c2ee89230ce9 0x29dc0de82958a2e 0x144c1da83c115be))) (q (q (w 0x3b406d811f0142 0x402050c08f01de 0x4020dec3c503e6 0x6f428987b912e2) (w 0x1a6a0dec1a50342 0x10b211ac517046a 0x13dc27a83571346 0x23c0508249034a)) (q (w 0x8ec0c485128537 0x284382829b03e2 0x5645ef87208313 0x40411a880311ce) (w 0x6241da83c10766 0x9240d081a5037a 0x3bc07680db0142 0x1d1a050c17b011e)))) (q (q (q (w 0xe4c45f41898206 0x8d60fa822a837b 0x135c1158137120d 0x3d214dc1f50056) (w 0x2592181c0750092 0x2bb406b430b88ee 0x2b521bdc057065b 0x27a1c6c21f142e)) (q (w 0x1e2223c0050012 0x1c1a240798606 0x9fc41b82148607 0x60a1a2c34309f2) (w 0xc640f741098212 0x8fc11e8031019a 0x1aaa0f7c0b10012 0x4543504319833e))) (q (q (w 0x2542c144498a3e 0x12361b888ea88a3 0x124e2a48207159d 0x23fa24ac35d1049) (w 0x143225dc9af0dfa 0xed428888430742 0xed428882bc8997 0xb7416b887e857b)) (q (w 0x154030819a85bb 0xa6c27c419b8a22 0xa6e21288ef09e6 0xa6c1de83c30235) (w 0x9745e2411b8a22 0xf0e16888708537 0x133e2f585250bed 0x40226dc5210bf5)))))) (q (q (q (q (q (w 0x267c37844f191ce 0x13fe288850d077e 0x1e8c27885050489 0x13fc23284670236) (w 0x17dc2f586e309b6 0x46e5f485eb0a4a 0x9160d189830615 0xc2e2eb8acb0cfd)) (q (w 0x1892278c11b0a25 0x194c32a8659025e 0x1a0c097862a89ff 0x13fa097c67d0cfe) (w 0x2fa2097c12f0a4e 0x221c34744ff8a12 0x17aa280c6970d42 0x149c32944db89b6))) (q (q (w 0xbbc33a45038cfa 0x149c32a45078cce 0x22543a9451b8cfe 0xf7429386828a43) (w 0x524281843716ce 0x1892292c6eb0a36 0x196229bc62b0a4e 0x21622a8c6830a4e)) (q (w 0x28fc097455d8236 0x3c1798002825f 0x5fc191812d00ba 0x155405f85c10d8e) (w 0x52429285af0b52 0x193c240865b09ce 0x146c2a883dd045e 0x2e12001c50304c6)))) (q (q (q (w 0x1bbc2d28551099a 0x2c9c32d834717d2 0xfe01f837e801f 0x1414461405d82c2) (w 0x89436a412d899a 0x12f40f6808d0202 0x4bc32d8be90e26 0x196c27384f50432)) (q (w 0x1f2423984750902 0x1bac32784770bca 0xfe01f880c825f 0xfc44a88290ea5) (w 0x193c239812d08ce 0xfe08d8be90cb6 0x16242b082930a6d 0x20240e082e70646))) (q (q (w 0x86401f8713097a 0x119c09684f5025e 0x196c1a38be90236 0x98c23b87c908e6) (w 0x193c23a8503164e 0x2942288214807f 0x17411f87530e36 0x11dc23980fb0262)) (q (w 0x11d42818b2704c6 0x2fa408d83970c9e 0x29447980d480bb 0x8fc38d80610382) (w 0x174080816d0476 0x13bc2a8839707ba 0x27b427f84c7099a 0x196c1a38be90236))))) (q (q (q (q (w 0x11cc28d84750a06 0xfc32784770bca 0x1bac486800280bb 0xfc254819900ba) (w 0xa1c1a98b27001e 0x2fa412a825704ee 0x140c3e4865b068e 0x1794239851b08ea)) (q (w 0xe32784f108ee 0x15b201fc7010a15 0xfd40a5805f04c2 0x15542e0817f0306) (w 0x16dc2d785a905da 0x1761ee8291086a 0x17e37787010a19 0x11cc28d81cb00ba))) (q (q (w 0x6645f484650546 0x179423a85030216 0x10d202ec64f08ee 0x1dfc0c183f5057e) (w 0x16f42dc85550b3a 0x14dc085805d095e 0xf7423b85e502d6 0x11cc28d84750a06)) (q (w 0x17a02ec1990c9e 0x16e43bf84350522 0x12a402e81c1095e 0x96c2a8846507ba) (w 0x135c26684eb09de 0x140c32d8be9098e 0x13c4239851b08ea 0x251a02ec0030c9e)))) (q (q (q (w 0x234c12d800f062a 0xc02e84ff08ca 0x1f2432d8be90236 0x11cc28d84750a06) (w 0x1422001c64f09e2 0x193c32d84a909d6 0x1765f4800308aa 0x17e08581c90b69)) (q (w 0x52402f8bd10a6d 0xf740cc85e50dd6 0x175a02fc5030aa2 0x4b602d85d10a4e) (w 0x12bc2de85550302 0x66432781c10372 0x2c9c1a98778825f 0x159c14786ef05ce))) (q (q (w 0x170421d8a4f095a 0x15342a787830ed6 0x5ac29b810b02fe 0x11dc2f2811b025e) (w 0x13bc26c84c70332 0x13fc266855107ba 0x2fa4001845500ba 0x146c23a85030cb6)) (q (w 0x4be32784f108e6 0x17c09781430ea5 0x146c26384cd09de 0x193c23a847708e6) (w 0x115402e84ff09b2 0x2fa432d84f10006 0x25403d8b1680bf 0x4b40c18103042a))))))) (q (q (q (q (q (q (w 0x12bc2de85550a86 0x17c0b581c10372 0x1334277855107ba 0x66427f84c709b2) (w 0x1794001845500ba 0x11cc23b85030a36 0x196c5f484f108ea 0x125c27840038c9e)) (q (w 0x1bba02ec0030c9e 0xb7428185510976 0x196c5f489e70f9e 0x140a02fc2c90c9e) (w 0xf6c007807b91aa 0xb0c2ba8783086a 0x146c16486ef0522 0x11545f482d7115a))) (q (q (w 0xd34593805f091e 0x1aa402e865b13fa 0x1fb4001864f068e 0x27f416b830f115a) (w 0x1aa43278be90236 0x2ffc171400f8006 0xa0c3548be9001e 0x169403d400f8006)) (q (w 0x2c9c1a38455091e 0x1fb4377851b069a 0x46c35482d7115a 0xc3c18b84bd0aa2) (w 0x196c327800313fa 0xc4fe87cd17d2 0xf9202ec64f17d2 0xb5c456805d0aba)))) (q (q (q (w 0x2fa4007812d00bb 0x2fa2007c0030c9e 0x176327800300ba 0x68c0d389f90201) (w 0x17e327865b17d2 0x17c25184eb1199 0x11dc02e82e3056a 0x1aa4141800f0bca)) (q (w 0x2fa432d864f0006 0x3e1c988c28007 0x136a02ec3a11259 0x2fa202fc0030f46) (w 0xe001805f00ba 0x133a02ec3f707c9 0x22044c540038006 0xf6282803c80bf))) (q (q (w 0xf203dc6e115d1 0x1c743df89f109da 0x135c26c80030236 0x11643f6403d97d2) (w 0xf34455412d88ca 0x212a097c3930de2 0x21520bfc2c30e4e 0xddc4bc828f014a)) (q (w 0x46c0308bc88347 0x2b8425441b9899e 0x2fa41c986e28397 0x135c408887e845f) (w 0xf444f882d305b2 0x2fa408d822f0dc6 0x8be26d84cf0006 0x11d441688f107d1))))) (q (q (q (q (w 0x1b8a130c4250e46 0x46c3f084d713e2 0x2fa426d8003099e 0x22fc09b81ca84ef) (w 0x1094391803309f2 0xf4377403384c2 0x14fc2bc82c3073e 0x12a40b282c901ae)) (q (w 0x1f8427c8505026e 0xae421281b911e2 0x8bc13b803304c2 0x2fa400184cf09b6) (w 0x1ec37140338236 0x2fa408d803301b6 0x3c2019c4cf0006 0x27c40e583a50366))) (q (q (w 0x95c21182d90dc2 0x136c37180030236 0x27c201ec4cf17d2 0x46c0d9c50f09ae) (w 0x119c37184db0006 0xf43788be9099e 0x13ca01ec6e317d2 0x6cc24c810109b2)) (q (w 0x276438e41b387a2 0x1b7412d41b98202 0xe741d081b90a0a 0xcc371803d0366) (w 0x2fa400184cf09b6 0xb2416140038236 0x14fc1c0857907a2 0xce14880d50b16)))) (q (q (q (w 0xf65d081070c79 0x210a08dc45913ad 0x13da0d9c44b0556 0x6520dcc4d9112a) (w 0x13e20e5c5110e0a 0x24e43d1422f9082 0xd9a130c4f7077a 0x8f428680a50702)) (q (w 0x28541b5427794ce 0x9de11e80a504ee 0x293c34c890d1181 0x5c413b858f0efe) (w 0xf6c0ec823b0286 0x186c0818afe84ef 0x5345288a4f0f82 0x143411d83a50286))) (q (q (w 0x8f41da870d14ce 0x1dfc2c9855503b2 0x50c11d42838b1e 0x1dfc1418699149e) (w 0xa0e1ed81d90b1e 0x15ec06c8321058d 0x16bc2d680610a86 0x50c0a68a4f0c42)) (q (w 0xa4411e80a50476 0xf6c1db866d0d32 0x40c369817c8527 0x1f0403080df033a) (w 0x1a4c30d860d112e 0x27ec1b4886b14a2 0xf041d28143029a 0x1434486823b0702)))))) (q (q (q (q (q (w 0xa0c149870d14ce 0x2941da851104ee 0x37e1f281d9047a 0x19ec533890d1235) (w 0x2b5a0bec1d9076a 0x8f40be80df17e6 0x37e1db83b503b2 0x137c0bec2230005)) (q (w 0x8f4041821314ce 0xc077835e833b 0x1a6430a8b550bc2 0x8f4057819d0d3e) (w 0x2214111870a815f 0x2a14286419d8006 0x2bc0ce870d14ce 0x2be11e80df076a))) (q (q (w 0x137c1e089210005 0x2bc33d8a670a1a 0x17ba057c0df076a 0x3b4379419d876a) (w 0xa442804277874a 0x14ec3c1851d1182 0x29406a82070862 0x2c1c06d824b1196)) (q (w 0x1434379845502ea 0x21aa141c3e90a22 0x18414142939242 0xa0e14983c10bca) (w 0x183c34d80611319 0xedc141861d0cce 0x131c06d82770382 0x2a3c14983c10a16)))) (q (q (q (w 0xf0428681750496 0x2bc06f85110526 0x13f4057c003033a 0x1d4a06fc0fb01fe) (w 0x238c0ac88030486 0x129a0cec50b0a22 0xb32121c41d08ea 0x13e2141c14d0342)) (q (w 0x64211ac4f3046a 0x1d1a0c8c1930482 0x2340f1424182ca 0x14840b884de811b) (w 0x5d448685208527 0x13644de42b982da 0x200c28442bf81fe 0xb764ec84de85af))) (q (q (w 0x1bc41ce841b120d 0x2b544a78b2e85c7 0x93402887bc85db 0x1052028c0ed0542) (w 0x276444a875f08b2 0xbce3a889908543 0x8f42628bf31431 0xdbc0458304862b)) (q (w 0x13a44c5408b8622 0x158404b89ad1542 0x16343aa80bf0b26 0x2d942ff431785de) (w 0x36c07780ed0b9a 0x6145db87688643 0x28c28643238306 0x5fe02c817e8147))))) (q (q (q (q (w 0x9321bfc51d0c69 0xa321cbc24f0f86 0xe7e1e686f10796 0xfd607780590bb9) (w 0x14a41f0814b149d 0x93400143e18a5a 0x10561f1896a87ef 0x142c1bc85690479)) (q (w 0x27ac1bc443b8726 0x1e841e8444b86ee 0x11844aa891688a3 0xc1118884891f) (w 0x181c41c8600892f 0x1cac5d3872c8933 0x8b412544a98006 0x133e220880c895f))) (q (q (w 0x2af226dc6e917b1 0x53456144e9843a 0x13c62888a1f0342 0x8f45d888cb03c5) (w 0x4e436c44ff847e 0x4c435e45018a5e 0x140e0ac847b0326 0x146e28588030ea5)) (q (w 0x2cf2292c0570e8d 0x2a6c2168257050e 0x155a293c1cf03b2 0x14a60e7857113a6) (w 0xa296ca971665 0x28f410681cf0396 0x32229bc2090e2e 0x1cc029839b0166)))) (q (q (q (w 0x1c41cd8bf480a7 0x14e0da805301ea 0x45429185070961 0x1dac05f89611496) (w 0xcb429d853d0286 0xac072827901ae 0xc49080f30bca 0x1c60cc84c7068e)) (q (w 0x50403880530775 0x13d45468255147a 0x30c07a4053850e 0x5cc11f850d00e6) (w 0x1c603c876102ea 0x73c0388a7d0495 0x3cc061850c80e3 0x2c2c125824d1732))) (q (q (w 0x1c400180738056 0x2a6c02980718202 0x2540ec81c1050e 0x4c04d8a3d041a) (w 0x24c1048a8d0a6e 0x73c0eb871704ae 0x138c214807080a7 0x28f402984f709f2)) (q (w 0x82454685370026 0x14e0e7871704ae 0x4041f38813015d 0x10a4211841f09fa) (w 0x1e8c27b84f909c6 0x76412a825700a6 0x14e1048511039e 0x1c64718a6301bd)))))))) (q (q (q (q (q (q (q (w 0x1e61258139045d 0x1bc403881010006 0x11c206fc209039e 0x40414e842107ce) (w 0x2ec2718b0b04b2 0x9cc49080ed0766 0x144404d81d70006 0x14c06f8a9b076a)) (q (w 0x73c10481d90e2e 0x50628b85fc822b 0x183c0b9c7f10ce9 0x179403081410d3e) (w 0x9cc49080db01da 0x37c08a8003076a 0x14dc38b809b03b2 0x29f43ab40df80a6))) (q (q (w 0x76412584ff1242 0x82400181cf03ae 0x1c5c04d83bb0a6e 0x29f4128411581be) (w 0xece06d80e51836 0x204c12586ad1455 0x9cc05f87e7064e 0x98c58b80030a7a)) (q (w 0x8241d98095039e 0xeee0ec809b07ce 0x148c00182730d15 0x9cc33344718cfa) (w 0xeec33085230006 0x4540ec809b08e2 0x14dc06f85e50a22 0x1d0c33e41158e2e)))) (q (q (q (w 0x1c041d380ba8777 0x19ba238c8e3117a 0x138e3418661122a 0x40420c84710fcd) (w 0x103c575842107d2 0x144402980df022a 0x8340e781d703b2 0x13da029c717003e)) (q (w 0x37e5368307061e 0x26c0ec82731605 0xe7a08ac7170006 0x11043b0850d0272) (w 0xc1e289823f09fe 0xabc0ba843f08d9 0x92a21fc50d06ee 0x97c17544418412))) (q (q (w 0x1a4c2c183250296 0x14f405f869b0cce 0xcb42fe851701a6 0xaac15183d1068e) (w 0x1843d483770fda 0x2c2c467841f014a 0x37c5df81010a4e 0x9cc0068095152a)) (q (w 0x73c50e85e50136 0x6640ec871703ae 0x110449080db0412 0x10fa006c11500a6) (w 0x343ee83930f0e 0x9cc02981d70a26 0x1c5c04d81d9022a 0x2efc5eb400d8882))))) (q (q (q (q (w 0x3b400680bb060e 0x76450e84411242 0x7c00981cf03ae 0x82408a80530e2e) (w 0xe8443c400d8006 0x7e378892c8027 0x14a2029c02b0005 0x234c04f409b82ae)) (q (w 0xbb429680028177 0x26c0ec81cf00a6 0x14e106800d0412 0x8240e78a1d0005) (w 0x456189830881bf 0x231206fc0df0bc9 0x1434065823f0576 0x1c6c45883a50162))) (q (q (w 0x36c1268053001a 0x1e9c1ec414b8412 0x32c02380450176 0x1c6c00280b112ba) (w 0x11e06d8429008b 0x11c293841f0089 0x75c0ec814b1536 0x934029800d039e)) (q (w 0x8241d9820901b6 0x10a41d38908808b 0xea40f7404789f2 0x26f426b80470176) (w 0x2cdc11f80fb0062 0xc600288b10162 0x2bac23f815d11d5 0xab415b810d09d6)))) (q (q (q (w 0x11fa023c2590732 0x1434275845f15d6 0x2a4c28980470a16 0x11e00280bb0666) (w 0x2c609c824b0005 0x13e40e7846b0202 0x232c00140bb8412 0x11c05d846d02ea)) (q (w 0x37c0bd81cf0062 0x75c106800d00a6 0x40205dc20903b2 0x2ec471845f1692) (w 0x13dc26b84f90a1a 0x5ec0e78031008e 0x834006805301be 0x2ee10481d903ae))) (q (q (w 0x19d2065c15d0919 0x19ba086c6930b16 0x434291867f0b16 0x8fc05280b700c2) (w 0x14140658381008a 0x2ec106804709ee 0x14c06f817b0062 0x340eb81cf0412)) (q (w 0x2c459b40bb83b2 0x11c27c80bb0472 0x73c0eb81d90062 0x5ec104800d041a) (w 0x1f9a018c05301be 0x103a018c03100a6 0x207c04f40478676 0xcf4164829a8163)))))) (q (q (q (q (q (w 0x15e404f83b7103e 0x29b404a8b170a7e 0x37c0028a8309ee 0x2a0c27b8b0f008a) (w 0x73c00680050062 0x11610481d903ae 0x57446282b50161 0x1142868053000a)) (q (w 0x2c60eb800d0062 0xd441db89a7104d 0x8fc05b8115013e 0x142c28684d70162) (w 0x3400281d703b2 0x2c602280310412 0x11fc08080af0a25 0x141420f84290196))) (q (q (w 0x1bc41ab84f709f2 0x11427e80b1074a 0x340e781d90062 0x37c0bd820900a6) (w 0xc61aa8b38801b 0x11658b87270f09 0x14440ae8773047d 0x854176812680a7)) (q (w 0x8942128a9a815f 0x2c40be80ae8163 0x73c0ec800d000a 0x81c4c88002815f) (w 0x2bc0ab809b01ce 0x4744ed409b801a 0x73c0ec85490926 0x73c4148214815f)))) (q (q (q (w 0x23ec4c040bb801a 0x76405d820701bf 0xa545de40bb801a 0x1840c185530a6a) (w 0x66453e80b70bca 0x2484125823f01b6 0x2a6c1fd80530006 0x7640818207024e)) (q (w 0x54c07d8005039e 0x26c05780bb1376 0x14c24b821480a7 0x852029c00d0136) (w 0x40411280b101be 0x26e00681cf03b2 0x2384029885d0429 0x764111800d14ae))) (q (q (w 0x1cac27880fb03ae 0x76411184a880a7 0x29f403984de815f 0x764057824b02ea) (w 0x14c27880fb039e 0x2e4c006872c80a7 0x73c08082210f12 0x13a4512405380a6)) (q (w 0x2be52c800a80e7 0x4043a58a5d02ba 0x45c5c840b180e6 0x1cc109884d0162) (w 0x88c02989f50e16 0x84c38680ae8163 0x1caa057c053109a 0x5c4288872d15ee))))) (q (q (q (q (w 0x14c3c7823b02da 0x9a029c0b1015e 0x2742057c5111532 0x4040d281110442) (w 0x2ee2a1826a8163 0x17c416281a11195 0x19fc148885481bf 0x7c4521872c81cf)) (q (w 0x43610e821315b2 0x1f9a08ac1ab0e59 0xcc45b5411d8356 0x45408e8b7309b2) (w 0x874125810d043a 0x43406f80b0821b 0x232c0db87e68163 0xe8c51140df8202))) (q (q (w 0xac581410d8262 0x39429240df81be 0x37a08ac5d70d4e 0x277c2a9411d94ae) (w 0xe6c08181830cea 0x17740798a2300ae 0x5d40d7890d0a1a 0x1f9c32288cb0332)) (q (w 0xfdc06d8523023a 0x14c05885e50be2 0x37e2e480df0446 0x192433c861f0c8d) (w 0x19ba08ec5e50a3e 0x6ec08e863f0616 0x28cc01580db0332 0x2c445785e51766)))) (q (q (q (w 0x2dda08ec05301be 0x28cc06d89f70332 0x37c10e85e51766 0x47456481278162) (w 0x2ecc06f411d8be2 0x71c28f863e8297 0x1b0c19641538c3e 0x3cc1cd815317da)) (q (w 0xac09381990376 0x179403088af1466 0x4743fd8053043a 0x4760a580b101be) (w 0x2c4c54583b90759 0x1424285891f08be 0x1f9c26c82bf175e 0x37c10e80b10e5a))) (q (q (w 0x1840b940b1823a 0x2b5206fc69f0c1e 0x1512093c21f09a2 0x25320a5c1010222) (w 0x136c402415d899a 0x2e341bd85e082e7 0x71e0d788ca82fb 0x75e2f2861f0631)) (q (w 0x17dc0f7c51d0bf5 0x2ecc39e82508413 0x97e5a785e2844b 0x9ae0c185530a6a) (w 0xda424c82470cf5 0x14ec2b187190466 0x17a2123caa3154a 0x29c5ed425f84be))))))) (q (q (q (q (q (q (w 0x174c565866484e7 0xa8e2a18aa4852b 0xa8c056859306cd 0x17942f4829505de) (w 0x2ecc1e089e4852b 0x233c0b542a3823a 0x73c10e805314ba 0x1cc10840539466)) (q (w 0x88c50f8bcf001a 0xad628e85f680e7 0x852162c3ff106d 0x88c4fa82eb801a) (w 0xc1e40c85fc85db 0x21b418a836f004d 0x214c3f284670a1a 0xc4c461430983b2))) (q (q (w 0x241a185c92d0fda 0x1e844f84313884e 0x71423643258726 0x135c01f4331918a) (w 0xbac108435584ae 0xd5e0fa87bc85d7 0xa1b4c4490005 0x133425e40b18162)) (q (w 0x23e047800286ef 0x2e5a1cdc4790fa5 0xe6449643a788ea 0x18e23e80628733) (w 0x2fea014c0290005 0x79c38d43a9856e 0xece1da843a83cf 0x752212c2290d9d)))) (q (q (q (w 0x28400141d5827a 0x109e1db8a2c8143 0xa82171c47505c5 0x130c18a42a181fe) (w 0xc961db8324862b 0x1dea065c8b10195 0x201c1354429876a 0x68e38081a284d7)) (q (w 0x168a212c0fb0849 0x87c57d443b88e6 0x26604c8302843f 0x482007c3b5001d) (w 0x3fc1494121876e 0x43e056810e8527 0x1302181c25d0651 0x10fe11e850b0116))) (q (q (w 0xf4a220c3b513e1 0xc2c285444981da 0xbdc192430b8726 0xe4c3f6830b064b) (w 0xf94184430b8732 0x17f2184ca6505c2 0x17241c983998a2a 0xbd43c344718bf6)) (q (w 0x1e24232812d064a 0x142c1da88590612 0xecc05a84710a1a 0x1fb2096c3070b92) (w 0xb84009823b0ad2 0x17241da810112fe 0xc1c238850d0a16 0x111402088b685c3))))) (q (q (q (q (w 0x29bc26e874b09aa 0x14342858baf039e 0x2c46384288083 0x4b402082e10442) (w 0xc1c1d980b7016a 0x10623885c9076a 0x291407e84e10a15 0x11c402080ed0896)) (q (w 0x172407783b5060e 0x112c1108bf0816b 0x3bc02083b501da 0x2de18384710b92) (w 0x27c00e8bef0421 0x112c05a82fd016e 0x3b41838471076a 0x8842e480ef0082))) (q (q (w 0x215424485f6813f 0x27c110882a816b 0x17a405a826a816f 0x40c08885e500c2) (w 0x2940418089041e 0x259c14780b706f2 0x11c41da8221013e 0x3bc02080ed01b6)) (q (w 0x73459040838b92 0x2d60f78288813f 0xa7c219809f02fe 0x3b406d850d055e) (w 0x2407785970082 0xed42388967051e 0x177204fc3070b92 0x19aa05bc5df0a3a)))) (q (q (q (w 0x268c16d826315ce 0x85c08183230bca 0x15a427082fd088e 0x104183821d0fba) (w 0x172407783b5148a 0x209448183a8825b 0x40423685691136 0x1cfc50f87dd07ca)) (q (w 0x17241da851d03ae 0x4b42fb850d060e 0x164394844b0106 0xd4425853f0df2) (w 0xa3c52980b90076 0x36c2cb80b702fe 0xc1c23883b5016a 0x172407680ef0082))) (q (q (w 0x2ebc2704035813e 0x19ac3ee82fd144e 0x17241da8a45060e 0x233c16d8263056a) (w 0x2d405b8729006a 0xed42cb809f0896 0x10407680db08e2 0x235a01ac5c901de)) (q (w 0x1fb2020c5c9076a 0x1041854083925a 0x17241da8307006a 0x2d63c48100813f) (w 0x1efc1ae828707f2 0x226c17d82fd0882 0x1041f28083013e 0xed4183803510b2)))))) (q (q (q (q (q (w 0x113201ac4710b92 0xd423883070de6 0x1d24519814a806b 0x178a020c1ab08ee) (w 0x36c4bb808381da 0x178428a85de813f 0x1a2408786408173 0x14fc37c853b0ac6)) (q (w 0x4b64dc8942821f 0x4b431d88350cc9 0x1f942f281c1021e 0x1f2423b8475098a) (w 0x14ec2b181fb0a26 0x17e44bb853f0af2 0x26e41b5410f85ce 0x25dc29d8719021e))) (q (q (w 0x43e2f185ef0152 0x1bd2096c0350bdd 0xf8401685e500ce 0xba438385f30086) (w 0xb2c131826505e2 0x215c1b58389070e 0x172c14887f902fe 0x1e0c38c853f0bea)) (q (w 0xb606d80a90a76 0x18ec02088350bc9 0x99c1f583e50fca 0x94c29c800100fa) (w 0xe1c16582e70e0e 0x5fc42b836b0712 0x19a433282910ff2 0x1444054802d0ba6)))) (q (q (q (w 0x27c29d87190ac6 0x3bc183810f025a 0x172401a80db01da 0x17dc2e480ed0bc6) (w 0x140408040018a3a 0xf041e382a311c6 0xc1c2e482b511ae 0x24b43d040018002)) (q (w 0x9c3e4889913e2 0xd433a86770a26 0xb62e483b7060e 0xc1c01a80270a19) (w 0x2a401940418002 0x10434a86110146 0xedc18380ed01b6 0x1474000802d0b92))) (q (q (w 0x2a43d080328083 0x10e1db86950c22 0x1194021802708a1 0x3b406d80350082) (w 0xb42e483b7060e 0x16aa020c51d0002 0xb4c4f8804305f2 0x10416c83cf079a)) (q (w 0x17241db80ed01b6 0x17dc000851d005a 0x41db8b9f0a3a 0x2792000c51d0b92) (w 0xc1c2e482b5025e 0x622016c0010956 0x84c10885e5012a 0x28cc5f687110332))))) (q (q (q (q (w 0xf045d380b5043a 0x12ac18385c901b6 0x263c12540418002 0x2e9c3c781e51042) (w 0x216450585c914c2 0x23e45b44043860e 0xd450580990086 0xc1c5d385c901da)) (q (w 0x1b1c339404390b2 0x14fc37c8373052a 0x17b2033c5e504be 0x83c1a380951782) (w 0x19c1c08bed07a2 0x60c20081030592 0x14fc05f86f90af2 0x179452e825f0a7a))) (q (q (w 0x87451987110332 0x21643c480430202 0x3b406d8035174e 0x12ac18385c901de) (w 0x6020802d0002 0x17da016c7710be9 0x1d1a000c51d0002 0xd604a85e5033e)) (q (w 0x17ba000c0010bf5 0x1642e54041813e 0x62e480ef0002 0x60008735176a) (w 0x10bc0558c291775 0x19d45e186708087 0x183a033c65f0baa 0xb6a03ec6130a3a)))) (q (q (q (w 0x60c22a848b07da 0x14cc37c844f12ae 0x2e8c29f828f0286 0xb4406a88650e52) (w 0x14743244099833e 0x4104409f8c8a 0x79408182ea8003 0x17940cc89130306)) (q (w 0x41118a1f0496 0x2ca2051c0fb01fe 0x411183f701b6 0x2e3c5e98686816b) (w 0x40c17682151446 0x12141f783f307b6 0x15f42d089af1786 0x145c2918363016a))) (q (q (w 0x88c1fb80ff04c6 0xe4c52340b58002 0x15ec4d780670a1a 0x28c1258b990aa6) (w 0x2d40a081c7143e 0x148c000822301f6 0x172a033c3eb063e 0x6fa05ac0ef05a2)) (q (w 0x2e4c5408131108e 0x411182eb0496 0x4b610f8100821f 0x432097c3eb0002) (w 0x43607e80010446 0x2543848347064d 0x411182151446 0x179424381828297))))))))) (q (q (q (q (q (q (q (q (w 0x52c081811107e6 0x1704087812f01fa 0x15f42bb8555017e 0xc7c07780b5135e) (w 0x62c0df40b584c6 0xbac12585130262 0x17c2088c0010446 0x44908523016a)) (q (w 0x2caa033c0670282 0x411184211552 0xc7c08785f3016b 0x6d4125412f8202) (w 0x41118101025e 0x233c497850e825f 0x3bc0588b1306b2 0x233a0a5c0010446))) (q (q (w 0xf6c1f484e304c2 0x7040e8840f007e 0x11f454880950666 0x52c5d78a431482) (w 0x24d410f841f068e 0x4bc07e84d911ca 0xc7c29180010446 0x2d605a810c825f)) (q (w 0x40a0812f1241 0x1b440c1406780ce 0xbac11f8103014a 0x4be06d80010446) (w 0x60c2a9853504bd 0x24340978a230206 0x17945cc819902da 0x3040e38a1f0496)))) (q (q (q (w 0xfdc06d80fb01fe 0x17f4000822300ce 0xd41a140678a2e 0x40c1db835100e6) (w 0xd6000822305d6 0x13e420f8b350eed 0x1e8c12d823f0726 0xc40ba816d0a1a)) (q (w 0x43c50f824b0026 0x411182eb0cda 0xd413f82c48063 0x3cc018835109f2) (w 0xbac06d851700d6 0xd1201ac0010446 0x13e438583fd001a 0xedc1a881110a26))) (q (q (w 0x88c17580ef0062 0x14c080400d8002 0x92c0e381b50352 0x88c01a800d0bae) (w 0x3628b85230002 0x4b2018c8cb0001 0x186201ac001021a 0x233c33f86c714f2)) (q (w 0xd60cc863f006a 0x179446786c70cfd 0x66401a8a1f0146 0x2d3c29f86f90062) (w 0x88c05887e70c7e 0x3406d85230002 0x79201ac0c100ce 0x288c0808a1f174a))))) (q (q (q (q (w 0x13e45b987090272 0x411183b706a2 0x19c00685ed0147 0x446580350182) (w 0x2006c5170bfa 0x3600680359242 0x41118a1f1871 0x2d605a803080cf)) (q (w 0xfc21e81a91871 0x28cc26c80b1119e 0x24d44728287043e 0x88c03380b50202) (w 0x1642e9403f8002 0x28cc01f80ef0146 0xfe03380b50202 0x28e34380ef182d))) (q (q (w 0x145c2918035007e 0x2a441e58bec807f 0x4042f28935043e 0x411180b500c2) (w 0xf945c3812a816b 0x6a451987c70202 0x16430c85d7144e 0x2c4000822300c2)) (q (w 0x24840518067016a 0x148c000803f063e 0x2a0c029403f8a2e 0x40452c8187126a) (w 0x4c45c988f91502 0x2484051824b00ce 0x145c006803f05d6 0x30400082230a46)))) (q (q (q (w 0x17c401a80830bee 0x5fa006c5f70a46 0xfe3378aad015a 0x1822029c9af0bd9) (w 0x70404a80e902e6 0x88c4fa82151242 0x248406d863f0002 0x2aca033c00105da)) (q (w 0x36c17581031426 0x26c10980951242 0x88c006802b14ae 0x1cc00040838002) (w 0x1cc04185e480e7 0x3408e88d680e7 0x49c199879c8107 0x5ac5828475173a))) (q (q (w 0x40400082230426 0x26e00681b1036e 0x104433e83bb07e1 0x7c4524868315aa) (w 0x20c04d820d113e 0x16c0c1854f0b82 0x40c0bd82230bae 0x6dc08081bb0332)) (q (w 0x4018800d0362 0x1044518871e8147 0x83444f8a4906d2 0x5ec24086990136) (w 0x1840c1854f0b82 0x6c40db81010a32 0x664000800d0056 0xc405188d70206)))))) (q (q (q (q (q (w 0x5f2018c00d023a 0x92c06d81990376 0x85404a81db044a 0x3401585190446) (w 0x6dc44f409b8002 0x28e465800d0362 0x27d403980830136 0x27d2041c0010062)) (q (w 0x26e01880010146 0xe340cc82310cf9 0x26c51186830496 0x18fc4fa81c10446) (w 0x19c2eb805b00e6 0x4006802b0d0e 0x20c5f180830062 0x4745e4800d023a))) (q (q (w 0x23c0004031801a 0x60068031006a 0xa018c03f0bad 0x146460540358002) (w 0x2a9429d85f10e32 0x17c201fcaa30706 0xfc1b9406781c2 0x1ce1c1803f80ce)) (q (w 0xe64d880390a05 0x11943648beb04b5 0x9a41368163006e 0x1a1408984a30c72) (w 0xde288841d034e 0x6cc2528b4d0941 0x332041c9a108b6 0xedc01f409b8092)))) (q (q (q (w 0x2494395403f8772 0x1caa051c3b71132 0x144440a40b1876e 0x10745968406816b) (w 0x144453184650202 0x9a435c83408183 0x1444285825b0972 0x30412d40e9815e)) (q (w 0x28c05786db1116 0x13ac1a040c18162 0x12e427b410d897a 0xa0c115810d0656) (w 0x4042888405130a 0x7740ec809d11fa 0x179429180de821f 0x10641ff854901c2))) (q (q (w 0x84141823481bf 0xcbc19a837701be 0x96c42d80b5021e 0x23f444781010d92) (w 0x28c1dc85110182 0x2d61db85f103b2 0x8fa03ac04900e9 0x1240b780e516f2)) (q (w 0x29406d80d48093 0x12602480cd019e 0x12602480e11121 0x178c16480750b95) (w 0xa441c282c3059e 0x6640a184150bea 0x1be42bc8183030a 0x12429d853f0e32))))) (q (q (q (q (w 0x1405785ef00c2 0x7740518093132e 0x46408085f1002a 0x1444136840f0206) (w 0xedc05a876d0bca 0x299c28640158772 0x101420c80e28093 0x12428884c5066a)) (q (w 0x55420a4075815e 0x8ea05ac5110ee6 0xdac2c7877f159a 0x1a1c22b867f0522) (w 0x106405a80750cde 0x8f4052804909ca 0x101420781350202 0x131425f82e7066a))) (q (q (w 0xedc1dc8511002a 0x1f9a00ac0a3015e 0x10141db87130832 0x1d628884c5066a) (w 0x21e412d841b0e59 0x293205ac511080a 0x2d408040c1815a 0x14442078405026a)) (q (w 0x1d43c983b7066a 0x1d605180af098a 0x1d4180803503bd 0x83407440b5802a) (w 0x1444233846b0862 0x2bc266850d01f6 0x13b419d821481bf 0x3862888407081e)))) (q (q (q (w 0x38e19783ff09f1 0x38c074c10d0809 0x1444070820d040e 0x11c10a40e1897a) (w 0x37c0808b3f022e 0x28c28880e109ca 0x11e05a84bd00ea 0x1cb4445892d04b5)) (q (w 0x28c05783b7099a 0x3a206fc0b5097a 0xe0c01f40e18a22 0xedc3f340e380aa) (w 0x3a423486cc81d3 0x436288812307fe 0x434203841901d1 0x223c080825b01c2))) (q (q (w 0x21406f883b11fa 0x2d4023897d000e 0x28c288801500ea 0x4040a88190802b) (w 0x2e6c06a40478a22 0x10940014075954a 0x20c421845d0202 0x1cac1dc80e90a22)) (q (w 0x53c0cb4083876e 0xa0c00140858a56 0x144412240b58a22 0xedc070c7e701bf) (w 0x13b450f8002821b 0x2d41ef84e5021a 0x3ec09281290032 0x560518035002a))))))) (q (q (q (q (q (q (w 0x6633f80310c7d 0x1842f285110109 0xedc1dc807300aa 0x62018c0150106) (w 0x1f9c1b082c91592 0x20c1dc851101ca 0xf7c272803116de 0x661db80a3006a)) (q (w 0xc6003800900c9 0x196049808117f1 0x3d200cc0190005 0x1f9a039c0f70136) (w 0x8b406680f315e6 0x1cc11f8b0b02de 0xd405783b70a22 0x28c032801901f6))) (q (q (w 0xc1cb823e80cb 0x1f9a032c01900ca 0x1ce1db80030e6a 0x2d02042ca150cf5) (w 0x2152042c0850a32 0xb241b0409b8336 0x1cac4c880850136 0x36c28880030fce)) (q (w 0xedc03280a500e6 0x541dc80830146 0x146434c40158032 0x1f9c212872a8033) (w 0x22ba032c5110006 0x1940804073876e 0x1cb200ac3b7002a 0x2bc56f4083899a)))) (q (q (q (w 0x19ba00ac0150137 0xa4458f40a381ce 0x120428f88550cf2 0x1722051c0a3016b) (w 0x33a00ac3b7002a 0x2c2049c09301ee 0x2bc00a84b70a16 0x29cc48c80928163)) (q (w 0x118c155842d0562 0x13d4469834d06a6 0xee4288822b09ee 0xbc51c4093876e) (w 0x11740bc84a5089e 0xf8c04987e70362 0x77408083b90a22 0x2c411f850b03b2))) (q (q (w 0x2bc00a84b7076e 0x8ac0d88800805f 0x20c456a8419069a 0x2c401783e501d2) (w 0x142c0ec81010a22 0xbe0578015096e 0xf9407489e70e55 0xbc0aa81710ec2)) (q (w 0x12dc2858101076e 0x8ea017c0af002a 0x24e080802f02aa 0x2c6277832b0981) (w 0x5c43b089e70fcd 0xbc02483b70476 0x24c1f280af0202 0x1241db872b002a))))) (q (q (q (q (w 0xbe0578101005e 0x14ec38c852315dd 0xd046018095007a 0x100c00580df0602) (w 0x72c3ff806307f6 0x15411680b101e6 0x144401f8a1f049e 0x4040d0802f0002)) (q (w 0xee41c1801507ca 0x5fc2f0403f876e 0x21428c8a3516c2 0xedc1dc803f0dda) (w 0xf8c023403f805e 0x11c01f85f0808f 0x5408083b70342 0x1e0c527403f8002))) (q (q (w 0x19fc5c181490a76 0x293a024c66f0c7e 0x2dd42d740638292 0x1464325406380c6) (w 0x2140318018810b 0x146433d40198092 0x661ed80490032 0x42c024c97b0a79)) (q (w 0x18e348863713fe 0x18fc4cd80491705 0x104403185190cfa 0x1f9c22e81b10946) (w 0xedc000851100c2 0x179400c83e30772 0xf6c1db83b9007e 0xfe01780150202)))) (q (q (q (w 0x19c024cb6f01c9 0xfe08083b7007e 0xedc02483b700cd 0xee407140498202) (w 0xfec0704063876e 0x11c1f280630396 0xbc00a81010342 0x1f9a023c3b70002)) (q (w 0x8dc0a1844f08ba 0x91c29d828f0ac6 0xedc1c1851100ea 0x17a403083b91546) (w 0xee402385e50032 0x70400a8101076e 0x11e024802f007e 0xa742f2844f0031))) (q (q (w 0x5bc0bb804d0326 0x3344a480310492 0x1240238b6f0192 0x77c00480890102) (w 0xedc1dc8511007e 0xbc00a8101015e 0x5d425740198002 0x400c850d15be)) (q (w 0x660018101015e 0xbe21a893f0585 0xfe28584b714b5 0x18428f8b710169) (w 0x36c12740478bca 0x2ab40174047808e 0x115403080470cfe 0x90c164803f0bca)))))) (q (q (q (q (q (w 0xf9431c87f5006e 0xf6c05783b70772 0x6421281b701f6 0x560018511002a) (w 0x140401bc8930235 0x4f42534047836e 0x6402380728093 0x142a00ac0150006)) (q (w 0x5405783b70106 0x561db801900ca 0x17f200cc50b0d49 0x146405780190136) (w 0x1a9200cc7990a3e 0x147c00c84d109aa 0x563cc80150a32 0xf6200cc2e70715))) (q (q (w 0x1361eb85111106 0x18e2af825d054d 0x18c2032c2d1140d 0x184503406786fe) (w 0x42f34073833e 0xa1424f842c8107 0x17345aa862e810b 0xfda049c6310bfe)) (q (w 0x282204dc50909da 0xa2c057c3a1073a 0x6841ba85e48163 0x150c04d80db0006) (w 0xa442bf83650b26 0xe040588411074a 0x2d617781750516 0x190a04dc3c10135)))) (q (q (q (w 0x32605280ab047e 0x17942a181c516ad 0x342c980ef0342 0x36c06483670006) (w 0x2d4306809b07ae 0x2141d2816d05de 0x243405886f10846 0x3ec1c0839302ea)) (q (w 0xa2c1c985ef0516 0x5d448685f8801b 0x17b2006c00d010b 0x1bc413f800d11ee) (w 0xe4c0ba890d073a 0x150c190400d8516 0x2ac1b380030b26 0x17fc314862305de))) (q (q (w 0x28dc5ee85a08137 0x17c1b240ab8216 0x2ac33887410c82 0x2ac319405f8136) (w 0x17b42f2805f0d1a 0xf5c44480cb03ca 0xf9c42784cb1772 0x1bc4546841f04fe)) (q (w 0x142414784c709da 0x664208800d11d6 0xe040b680fb01fe 0x24341d0839d074a) (w 0x36145839302ea 0x16c010847902cd 0x12b42e683db05a2 0x16342bc87551316))))) (q (q (q (q (w 0x179417789530b1e 0x2f0a02fc5ef0bee 0x18b431885cd00b6 0x16342bc87551316) (w 0x26e17789530b1e 0x18a45c080650ba9 0x17c04d86750ce2 0x179427984c70bc6)) (q (w 0xe941c080fb0332 0x4006828b0726 0x17e0d081af0056 0x212032c5810651) (w 0x71202fc00300be 0x17a40ba890d02da 0x17e2f6805f006a 0x9ec1eb82490005))) (q (q (w 0xedc44484f90de2 0x5d4486800d00be 0x361458393073a 0x5d407f802709bd) (w 0x17e145800d0726 0x2b4300875f16fd 0x21609b80a50152 0x26e1af8735016d)) (q (w 0x1ef2055caa31735 0x407f824f001a 0x18455f85e4801b 0x150c06980d9100e) (w 0x5941c083670b26 0xedc1d283c10002 0x2c417785f88163 0x93404283b70bda)))) (q (q (q (w 0x2d61d283c1049e 0x2d426082e70161 0x7b412783a5010a 0x17bc1e0824d03ea) (w 0x1ec43de4085876a 0x3404280010202 0x34a042c3c1077a 0x21400140b18756)) (q (w 0x6944f0824a810b 0x5d44e540b58a22 0x326042850d0002 0x246c04f87811181) (w 0x2f1205ac0b50bca 0x440ca85e50b2e 0x96c146825d04ea 0x15e405a845f15a2))) (q (q (w 0x129c29d853f0f06 0x4ec099813d007a 0x36c1e380ef078a 0x1444127824b02ca) (w 0x143422a800109a6 0xed426680c90202 0x214001893b076e 0x19c08582da8023)) (q (w 0x1e0c55980b515a2 0x10406d853b02ca 0x4dc2f2824d00c2 0x6640d281b70262) (w 0x115406481010022 0x21449d83b50a1a 0xc00083b7099a 0x1645e185f68023)))))))) (q (q (q (q (q (w 0xce2020c2db0b96 0x4428540b584c6 0x21a45504011810a 0x201a065c53d0a62) (w 0x30401e85f50b7e 0x17e417780cb062e 0x17b42f785e70bf6 0x40b283b50022)) (q (w 0x17a4001802b076e 0x32c05a862c819b 0x3bc1e2803d1562 0x2ac2f687cb01b6) (w 0xedc0008165076a 0x3342f485f90412 0x26ca05ac0110006 0x10446085970536))) (q (q (w 0x15e42f68149045e 0x40b280d90a7e 0xcb42f48061076e 0x2ac0008165100e) (w 0x179403083b7076a 0x6dc09881370272 0x2d40cc81a5036a 0x220406040418006)) (q (w 0xed42f782ef15ea 0x17e40e483b70bda 0xa4433b40b58022 0x15e411b87850392) (w 0x36429d853f0ac6 0x14ac2f280610292 0x9c4207800504ba 0x144405a85f315a6)))) (q (q (q (w 0x40b283b50156 0x441f483b70006 0xc00085e70bea 0x1dac3ba898a800b) (w 0x136428e86a0816b 0x1164230869b0202 0x14ec05a850d0a16 0x3644ac88068183)) (q (w 0x17ba01ec0ab007a 0x21400285e70182 0xf402080110bda 0xc1db800102ca) (w 0x162f48511076a 0x72405a85590409 0x17b400880850bf2 0xedc001800102ca))) (q (q (w 0x17bc2f480050206 0xc00085e7076a 0x4601a85e6800b 0x2b7c01ec0010f79) (w 0x106042893b01da 0x1e042f740c18006 0x30400240cd8bea 0x2a8405a85588183)) (q (w 0x86c04285ef0bf2 0xedc2f68aa70182 0x142a05ac3b50022 0x2d4076824d06ae) (w 0x440fd8005010a 0x9dc0768932816b 0x17a400280b50006 0xc1148078800b))))) (q (q (q (q (w 0x1e604288e70202 0xe41f388610005 0x428d40398a22 0x140428003016b) (w 0xad40cf869c8183 0x59403080b7065a 0xe5c2f280db01de 0x3040a180030002)) (q (w 0xed400281010072 0x6fa01cc3b700f2 0xc125824d01de 0x142c11d81f502b2) (w 0x21401c80fd17da 0x1640684039800a 0x230403e891b0b2e 0x93456080db016e))) (q (q (w 0x7dc3738a5b02ca 0x2a1c15d8bed03ea 0x4285850d0662 0x2141da80390006) (w 0xe61db8079000a 0xc40fa89c50459 0x2da456087110356 0x41da851114b6)) (q (w 0x92c1e380488183 0x2cec5f681b7072e 0x142024c0850a22 0x296c00080c10dda) (w 0x24b400280b50092 0x21428580790072 0x21401c89e50006 0x72c099824a8073)))) (q (q (w 0x15403085e5034a 0x70401885c48093 0x4cc3f781cb0a92 0x104403824b0432) (w 0x13540808ac1034a 0x21400280390a16 0xedc2f68097076a 0x1460da8c1e8063)) (q (w 0x2acc372810b05a9 0x4c4126840701b6 0x66409b8139036e 0x42f680970a22) (w 0xb5876e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,192),(2,139103322235066),(6,9335065929973400707232),(7,626470808524578760987141374156),(8,54),(9,139103322087597),(10,16309280983),(11,999917878961627271),(12,1558361477936275485),(13,136905372737650),(15,1139543211977056456),(16,71939646596776408078729384),(19,133605495619799),(20,136905372737755),(21,139104932995265),(22,128655343083563),(23,3984978658962830868494),(24,626465670183872889811387211790),(25,557140121030885110656383795214),(26,183),(27,1139543212648177840),(28,1139543761733017772),(30,136352395329696),(31,626471110756042672391633354924),(32,9335146999716509130909),(33,9298276025714438791195),(34,333304858486767638),(35,1139543212648046761),(36,1004408831856680975),(37,3948017612972844777486),(38,584378731273543600310540959904),(40,123708011520145),(41,1504319930198786062),(46,131407344902371),(47,9335065929974877135021),(49,1400728891425480726),(50,1562796904956870678),(51,136355549462582),(52,14362787991),(56,76472860129882140331925677),(57,34155954825249610090799121),(58,10552519497145680920590),(59,35063091961364546388115530),(60,1139547610023714988),(61,9335137992517187469472),(62,136355549249564),(65,1581110),(66,139103322235101),(69,121510397894811),(70,1089987120515678387),(71,136905372737697),(73,72544183072845150305345590),(76,337600488154310557938968884676861163085838),(77,1116998822071107600),(79,136355549495354),(80,75263934269716972233416865),(81,344406966280506626206094533790937844498446),(85,119859250954267),(87,9335174025712856998109),(88,3394610782210772647958),(90,5030597198613676727494984463736879),(91,136355549151248),(92,138555109277712),(93,238046415077393),(94,132506655138007),(95,3449175),(99,58337496888945382551404692),(100,9335169517714645983405),(101,86747548793258855467769878),(102,13356496671532535734319),(117,8855473083357954695207),(124,61479310120983581885907971940762877992),(131,10552375365460568571926),(132,747733617413580559899878055950),(138,554649731186174852289863663638),(143,75264561364439886183399599),(144,8486515705333084250312),(159,8818534579561804955823),(160,2064497),(163,136902151151776),(169,9150639026030528282667),(173,1062978716488294539),(174,9335174031211019190449),(175,76473450479738993033724076),(178,14362787863),(191,360328654267564049),(206,626468692498543533470875304111),(209,626464763342010801181216210958),(214,8302034751047320739985),(220,9335174016364055011498),(222,626470808192523857961066045641),(225,1121502421631434912),(226,1089973926376087722),(234,76171219020328988810092713),(243,810745250981314593),(247,2031729),(249,1121529912375124149),(257,1396163716999208998),(260,2031856),(261,4706091024657837519533771406647470),(288,64684246180424114311004174),(313,17833426938439130822189073),(316,9664061455),(320,497712046973484638866670493838),(321,1071962826737049773),(329,76473708765659781815255213),(331,188568391827470),(332,131956429209654),(336,9335137971623983227054),(348,76473745411448850015985837),(350,616567288468599684212614488240),(351,1139547611030438069),(352,1504261105521393734),(358,1071959527463968938),(363,1139540460647653546),(365,136355549855846),(366,1139547061408858297),(369,9335137995815923720368),(377,1117025211692531885),(385,1540340479806816278),(387,2064632),(390,9335174031210683621558),(393,72846562295386971605172393),(394,8966135554849025515698),(396,1360149213027319825),(406,1771099123350495215630),(408,73148867591322213893497014),(411,76473708774696121416556726),(420,136354475982937),(421,1085491220020125856),(426,139104932815061),(429,1117014218187128993),(438,9335174031210683580598),(440,995407130629849244),(441,579421831705618373486062075918),(443,1139547611231699154),(445,1771099123350495215633),(446,9335169514413695025309),(455,1085491220087267537),(459,106114953076896),(460,2064505),(461,1094503917638443174),(463,76473118393306922014220424),(465,76473745663680668939722921),(467,9298244509318174482601),(471,74962256122557184735445136),(472,842274846687944858),(481,508945242746208273),(506,8855450571410420662287),(518,1071984270166507591),(521,36573880323514957748928556),(523,6715006686787539304462),(531,1013428127618662560),(533,3394610782212584554510),(535,138555109883994),(541,9335137998015014060236),(543,9335151513211137122482),(548,8302034753247350628509),(553,71939757254718454488187036),(567,9298244509318174744777),(583,76473524266702093262626986),(586,614089896642395533077114364104),(590,130307833077937),(599,9150454355355659272360),(602,8191327264458147283123),(605,34760417753075723381899278),(615,9335151511013657239690),(623,1139547061408858292),(656,1089973926577488042),(663,1139543212648169648),(664,3449143),(666,3514655),(672,1121530459983323305),(673,3547423),(675,7896026149469550805006),(677,136349106503695),(685,16624574905800796888285198),(688,3547447),(689,3416379),(691,13208332681419566800943),(700,3481935),(701,3514703),(707,3514711),(712,1396163716999209010),(718,3481959),(723,2973999),(736,3449191),(748,8855473062466562695215),(779,131953610170422),(787,9187564022332304752800),(811,1292565532004139034),(857,12550815771),(859,1117024664621293736),(863,11142297321521979711530),(864,1734183115005916004366),(868,1094477525801844870),(869,999917328803635350),(875,139104596893867),(880,8892344075504450085024),(888,139103322218696),(891,1094495120471548102),(892,3481903),(893,2547999),(895,106114617548960),(908,3416411),(913,1139547611231748312),(916,360326455244308497),(918,16644964576),(920,116011027546259),(922,132504104575136),(923,1085473625149341856),(925,2064624),(926,1085473625149415592),(930,136354878718054),(931,1771099121151471960078),(935,1121528811319795872),(936,136351858475181),(937,1089973926376145066),(938,3449203),(940,76171219038350535755694252),(942,8486484158686758821927),(943,102816753819802),(945,101716906614956),(947,7121280982050149761170),(948,8855274904080005603375),(949,3416435),(951,1094495120404390089),(952,102261762416683),(959,3481963),(960,13355929156955450859567),(961,3416427),(965,16980344941),(966,1085497268072218825),(968,1139543212782157992),(970,1094495120404332698),(973,8191327264458147061907),(976,123709622509772),(977,136904298930380),(979,76171514204273410609610896),(980,123709890977992),(984,1121515067424448672),(988,16040878255),(990,1116998822675251360),(991,132506252378321),(994,9150598492536249622688),(996,16175194339),(1000,126447528566823),(1002,119311374540934),(1003,8966117539351138853014),(1004,133605831188693),(1006,139104597319899),(1011,16913400032),(1012,8302034753246612430993),(1013,9187491980683735875734),(1015,2066283061724913516558),(1022,3948044635120968810538),(1027,10470162465),(1029,3209985700644520198170),(1037,8486502191785355919560),(1041,1288077325875019802),(1042,1067476821644869837),(1061,157232310468625),(1068,16175128798),(1081,136902151184556),(1083,9335106467319795687581),(1086,1139547609688015048),(1090,16913465584),(1092,73148203422957272563351750),(1094,132504104468625),(1098,102816753819818),(1102,138555109621818),(1107,134702188298408),(1109,76473487400253688167137481),(1111,2064608),(1114,8892344075504718610592),(1116,1540287703315832914),(1117,8633918497494803005611),(1120,136355549888618),(1121,599233709365916789913845137612),(1127,15772475614),(1129,136903762043084),(1131,16175161566),(1132,76171514204273961841959128),(1133,9298280542513911234761),(1137,139103993299117),(1139,139104932823221),(1140,73148830697834615089316020),(1155,8892402627797768110256),(1158,139104933011692),(1161,76473745663680668939780273),(1163,139104597401773),(1165,136355549757530),(1166,1288077325875019790),(1176,12618090910408166268950),(1178,1139547609419415733),(1179,9335174021314206367904),(1181,139104530170037),(1182,139104530301109),(1184,132504104632497),(1190,1139544862251368625),(1198,123709890822301),(1199,139104060448981),(1201,133605831155925),(1204,133603213615274),(1209,9335137998015349260457),(1210,12550750355),(1215,130304208887976),(1219,8634085135073625366571),(1220,32644945066119525420056590),(1224,132504104665261),(1229,8486511180284925698087),(1236,1139544311555645621),(1241,1058473471284658342),(1243,8929066406522781909138),(1246,1139544862251368620),(1247,76473561182699992212930731),(1248,76473413397078220452782240),(1251,869297544567799968),(1253,1116998822675218605),(1260,139104060121269),(1266,139104396075228),(1268,8634089657373206134988),(1271,136902151110825),(1272,8892344075504718643412),(1277,1558304301117038618),(1281,1117024664621359272),(1285,16175055023),(1288,131955691233424),(1296,869295895233290408),(1300,102265051635847),(1319,1630361895557619754),(1321,1013430877135913114),(1324,12550594707),(1325,1053945129088696492),(1327,139104060448987),(1328,15973753047),(1329,139104395952301),(1333,123708011643025),(1336,136902151102633),(1339,129205167063215),(1341,1094495120471548039),(1347,76473708765688922161709228),(1348,626472622319213125292392915116),(1367,72846340961487379959759016),(1390,9187564039927511089312),(1391,139104933011676),(1408,1139534415615631505),(1409,1966304),(1417,9187577550176570228920),(1420,9335174031209408135340),(1421,1080943082922696719),(1422,1116971880478531599),(1425,1053945128820244627),(1434,119857237680263),(1437,1139531664017686696),(1439,1040455773703315625),(1442,9003105606937009922230),(1445,11437823592292419944470),(1447,1288061931168702478),(1450,508965587872096273),(1454,8855491099955487432747),(1455,138554572406800),(1457,1080963428250927248),(1460,981887535050621074),(1461,9335174031759701098680),(1478,9298212957725321977899),(1484,8855504605810728960144),(1489,1771099123350495248398),(1491,1139543762806513837),(1492,139104530211029),(1494,130307900293291),(1496,1053939631262097546),(1509,1572989),(1529,133605830647955),(1534,869293145917292704),(1539,8191327264458147504329),(1540,73450877631247195081187528),(1546,1558296054712647739),(1557,136355146342506),(1565,9187491980683265974429),(1569,1121502422168363180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1637979 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10440382190fdd 0x17940e080b50496 0x124018803f14b6 0x1354080805100f2) (w 0x21400280390a16 0xc61db85ed012e 0xfe23281b70625 0x135403c80ed0079)) (q (w 0x10604280390a16 0xc4314803f0125 0x4269850d0a22 0x142c26a810100a2) (w 0x1041da80850072 0x2a406e80988063 0x18a42e685ff0c62 0x8ec25b8452807f))) (q (q (w 0x92c59f85d88093 0xcb436081990216 0x4288803f012e 0x50c221839701b6) (w 0x6742f280610092 0x144020803113ca 0xedc28880010bda 0x1354080850d00f2)) (q (w 0x21400280390a16 0x1c4018c003076a 0xa01cc085000a 0x4c1988adf0192) (w 0x21428688e314c6 0x1601c80050062 0x4e50186b707ad 0x10d2018c795004d)))) (q (q (q (w 0x13da01cc2a50552 0xdbc1d6403f968a 0x10628584bd0622 0x25a408083a313dd) (w 0x1461bd85ca8093 0x144a038c73116d1 0x301c40d4079802a 0xf4c3f487a2810b)) (q (w 0x2660a383968127 0x9ca05ac19f06f5 0x2d3c29f86f90212 0x53401a81c48183) (w 0xde01b852e806b 0x32609c81311365 0x33e2fb835103dd 0x33c2fd801f0731))) (q (q (w 0x7e1a8834f0f42 0xf444f882f90109 0x23c1e94085876e 0x33e183801f076e) (w 0xc205dc0db0175 0xa3c04e87c917e6 0x15f416380010a26 0x1ac05d805901e2)) (q (w 0x25437b825d14f6 0xe541db801f0fae 0x3bc5e54031804e 0x236c37080310b96) (w 0x7c1db80cf0242 0xedc42c83070bfa 0x1ae1c980268063 0x7c01880bd010a))))) (q (q (q (q (w 0xa4406d8044810b 0x25428984770bca 0x222412e85ef00f6 0x1efc37888ab0bea) (w 0xedc4f88393010a 0x104a022c031003e 0xe40b481e90992 0xfbc21a84b30bf6)) (q (w 0x1dfc3aa84f30582 0x163426385790b3a 0xd9403b87fd0b1e 0xa44022833f05ce) (w 0x9fc45585f507ba 0x17cc2fc888904ba 0x17bc37883810f7e 0x7c1db89f10726))) (q (q (w 0xba01cc0850062 0x17d41ee82910f16 0xf9c2fc85ef0876 0x17cc1648259010a) (w 0xf4416f85cb00b2 0xc401c839d076e 0xbdc0d1402f803e 0x1ec06d8059005e)) (q (w 0xb7c2e582c904ae 0xc401c839d07a2 0xedc42c801f076e 0x2b7c0578722805f) (w 0xe63b787a88063 0x82200cc0190bdd 0x6e40804045805e 0x3604c87b1001a)))) (q (q (q (w 0x239c41288e90661 0x1de000850d15be 0x2a4444825d0785 0x1ac07785cb0bde) (w 0x178c03b8393073a 0xedc289800d01da 0xc01785f7003e 0xbc2fb8141008a)) (q (w 0xe601c8026801b 0x1c6419e86f70031 0x212c394853b04ba 0x178c2fe85cb014e) (w 0x112456f80db01de 0x7c1db803907a6 0xb2400685e90006 0x294c514809c8033))) (q (q (w 0xd0c19e8889010e 0x1ca40bf825d051e 0x178c2e58a11014e 0xf4c22480db01de) (w 0xb24017801f076e 0x17a400180010032 0x6f41724045801a 0x1de15983b70f4e)) (q (w 0x1dc0d686f10281 0x7c1db8019008a 0x6601785f70006 0x30542f783930281) (w 0x97438c833d05ce 0x29c5a787290a76 0x178c2e582d100b2 0x30ec1c080db01de)))))) (q (q (q (q (q (w 0xedc00c83d107ae 0xc01785f7003e 0xf9200cc00d0bd2 0x133458c803f122e) (w 0xfe0f980010062 0xbc2fb801903dd 0x142422a87808033 0x1164fd858f0efe)) (q (w 0x148c2fd802b0bed 0x14642fe80778a3e 0x17ea043c5f100f7 0x40428e89c10142) (w 0x40d581a50bee 0x25603b85f10032 0x17ec28e8a0b0bed 0x1401a8095023e))) (q (q (w 0xd600080770be2 0x26f203bc0050a25 0x2cc05140959512 0x241c164806f01e6) (w 0x8b409e84a3094e 0x1e421f81f509a6 0x21cc12780db0002 0x29402a824b0506)) (q (w 0x1be53b82cd0472 0x28623682550929 0xa0c439806f0411 0x70420b406f8496) (w 0x154037823d0147 0x17b412780db0432 0x1be03c80010496 0x8e408084d5087d)))) (q (q (q (w 0x652054c3b10266 0xb3403c80a900de 0x8ea037c24b0506 0x17b402a818d0146) (w 0x954137405581b6 0x2c286802308da 0x2e11c8bf3062a 0xfd202cc0590b99)) (q (w 0xc9c1a4854b0a3a 0x1642c8855f0b0e 0x59406d85ed0a8e 0x97413782810002) (w 0x8f40e086c90046 0x93c10c80690016 0x4cc4de84cd0002 0x92c4d481010276))) (q (q (w 0x4cc02a818f02ae 0x93c12582190202 0x1ee44d4847714ee 0xdda005c00108fa) (w 0x8fc3a88adf0116 0x43dc800b029a 0x26fa005c06f0496 0x684080896909aa)) (q (w 0xd400581ab034a 0x148c4cd81148017 0x3ac2ad40238bca 0x17940118b1b0c62) (w 0xd65d38b028047 0x175202ac80b0531 0xd9a02cc675016a 0x941cf825d00ca))))) (q (q (q (q (w 0xe4c1c080a5166a 0xe7c2c3830280cb 0x1c25880250b76 0x19411e89b70382) (w 0x17940b2805905de 0xd407680ef0726 0x137c06d824b09da 0xe5c0b684c70a1a)) (q (w 0x7140a186d702e2 0x42f685f9174e 0x1e07d80ff0016 0x1b5c0b684cd1395) (w 0x1c644fd40258002 0x1334069853b1182 0xf9201ac38102ca 0xd419b83770062))) (q (q (w 0xc1405280010796 0x9411f89751752 0xae43de4031800e 0x3fc000824d049e) (w 0x2b7c5cc89ca806b 0x19607d80010a1a 0x19406d80310bdd 0x2c003803501de)) (q (w 0xc41b8848e8063 0x3bc03283930186 0x9411f823b006a 0xbca018c0070016) (w 0xc600080310056 0x194034c0c301e5 0x2c1258991035e 0x9411f80350062)))) (q (q (q (w 0xac02a4065800e 0x29407d80ff045a 0x19410c8031047e 0x8ec0e0803501b6) (w 0x42f68007004a 0xdb42218048800f 0x133448689bd061a 0x9601580070002)) (q (w 0x32411e81c10045 0xd64079827d0186 0x59401584f90796 0x4e409b831b0016) (w 0x4044f781b50286 0x43a98397000e 0x78a011c4d9004a 0x8c52d81610012))) (q (q (w 0x2c00084d90ea6 0x1502004c025000e 0x2408089ef026e 0x3bc5894023800e) (w 0x7b4125824d1732 0x1424005802301fa 0x242011c02b0012 0x7e2018c31d00fe)) (q (w 0xf2c0794049844e 0x4dc09c81b509f6 0xc4024810113de 0x8f411d80990186) (w 0x2600380090046 0xe5c06d814300a1 0x42f288e70ea6 0x94000800b02ca))))))) (q (q (q (q (q (q (w 0x4044f781b50332 0x26003800911ce 0x1d1a011c001075d 0x80a012c2790fa2) (w 0x92c08585310432 0x35c0cc85d90a7a 0x5942f38279004a 0x17b401180db0bca)) (q (w 0x9600080090016 0x14f40a185311695 0xc608580d70d82 0x36c04185f304f2) (w 0x40b2800b0bca 0x93415087bc8093 0x2c00080250092 0x2eb44de40258012))) (q (q (w 0x1ef40fa89d9112a 0x94077888d049a 0x240038001000a 0x126150872c804b) (w 0x2c000824d0f7a 0x10fa012c009004a 0x592028c4d503a6 0x18401840558002)) (q (w 0x942f280db0be6 0x42f380550016 0x2a1c0f889bc804b 0x1034193405594b6) (w 0x704100855f0b0e 0x19623a897314b6 0x12dc10080630815 0x296c4de80950382)))) (q (q (q (w 0x29441140638432 0x158410081c1047a 0x97419385890a86 0x148416e84430812) (w 0x19403184790736 0x92c10c8133027a 0x1cb2031c001036a 0x92a037c00901de)) (q (w 0x40403781bb0542 0x3bc1a4816500c6 0x24003800b0bda 0x36c04180250002) (w 0x24c402b829680c7 0x17941be85ef0b96 0x36c00585ed01e6 0x17e4004834900c6))) (q (q (w 0x4cc032405180a2 0x6dc20e824b0432 0x2c2f680510202 0xd240128083000e) (w 0x14600081650012 0x94028800510b1 0x92c0cc832c80a3 0x17b40a184170432)) (q (w 0x1794030816501b6 0x2302031c00b0002 0x8fc052891b0066 0x143452f835b00c6) (w 0x15426980a100c2 0x36c0048007137a 0x2c2f2800500a2 0x1401288cf0382))))) (q (q (q (q (w 0x1c4678a5a8067 0xcc01280050016 0x24028872c800f 0x2c0244007800e) (w 0x93400480010f7a 0x1f540d64033800e 0x2cd409186f10812 0x2ec42218023004a)) (q (w 0x22543af803b099e 0x1f7428583a513b2 0x4dc002801303ea 0x43de82a1049e) (w 0x240058007049a 0x8e416b40078066 0x11cc248810114b6 0x5241394009836e))) (q (q (w 0x17fc2e6862f0c46 0x148c4c3400b8bca 0x17940a9802b16ba 0x1d4c0358ade8027) (w 0x8e0008007057e 0x4c31f85191719 0x17d40a4817b0006 0x4dc01a81008027)) (q (w 0x934127852103a6 0xc000802d0476 0x9c1a540258286 0xd64e380028067) (w 0x4040db81d504a1 0xc4428735006a 0x2504001403b8792 0xc12780250e76)))) (q (q (q (w 0x50c001803b028e 0x16c25d403b804a 0x1a3a024c2c90d22 0x12428a8b1d0976) (w 0x2e44f485f9085e 0xb2416f830f12c6 0x14441ea88b50f8a 0x6dc09e83e50eb2)) (q (w 0x221439a8101074e 0x12600185ed068e 0x8a439d87370005 0x7c01d80350092) (w 0x7e0a180250006 0x9401a89410e75 0xc00f82510286 0xbbc02d804a803f))) (q (q (w 0x2e421787d90bf2 0xb7c1c787bf0702 0x14441eb83d30592 0xf94128813d0eb2) (w 0xc3a783a7036e 0x1cd401a81008077 0x17d40a1803b0006 0x7c0018735004a)) (q (w 0x4290824c806b 0xf5c1e980390006 0x50c01a85ed076e 0x185c31b401f803e) (w 0x1cea01ac0030002 0x17d43b88025003e 0x93c44a8762803f 0x960018735049a)))))) (q (q (q (q (q (w 0xafc127815d0ea5 0x4c01287e70e5a 0x50c0018001003e 0x10402e87228027) (w 0x2b7c15b80c311a6 0x1d4c03c84cd121a 0x1cb4003823f057e 0x7e00180010fce)) (q (w 0x592012c0230005 0x9439d4039801a 0x960a18013003e 0xee001800100cd) (w 0x94442800d000d 0x4c0a18003003e 0x7e2fa81490bd2 0x7c009808f0be1))) (q (q (w 0x1d12012c00300f6 0xfa424d800d0042 0x24080807905ae 0x8644c8824b036e) (w 0x8fc01881c10fde 0x9418380070476 0x50c0bd800100ae 0xb400f801301b6)) (q (w 0x6ec2e540098006 0x14c410082190496 0x70405280d30a7a 0x36c001823b047e) (w 0x4c00f802d0012 0x1a459d40098286 0x264412581b70376 0x86001823f0476)))) (q (q (q (w 0x1840ff86fb01a9 0x5442c87450216 0x29401082190a42 0x8ec11f802b0382) (w 0x17b406d800d115e 0x7c0088009012e 0xc00081430026 0x262fa81490bd2)) (q (w 0x2aa006c0870005 0x41968ba30072 0xc07680db0332 0xc0dd82790fba) (w 0x229c006800917fa 0x4e00181b70362 0x5600181ed1281 0x7e31b85150c69))) (q (q (w 0x934010c08f060d 0xc0068013002a 0x5600c85ec8027 0x6042a785310b22) (w 0x4c39d402580ae 0x89c5358b62805b 0xc000815d03c2 0x1f413980b68063)) (q (w 0xc06d80ed01de 0x12606e82728083 0x404063809b00fa 0x7b409b80890102) (w 0x27c020824d0ece 0x5ec00180010062 0xb400981990012 0xf601e80028063))))) (q (q (q (q (w 0x3bc01c837b016d 0xc000803d01b6 0x23425a40398332 0x7c401c815d06a2) (w 0x40188007129a 0x1400980090006 0x17da009c00d005a 0x195c03a402d833e)) (q (w 0x2c8c0f140318156 0xc00081e10526 0x29643f5403983da 0x78c0468039000e) (w 0x7b4001800103c2 0x8c01f4039800a 0x2b7c48683cb12fe 0xb401240238452))) (q (q (w 0x8c01d80b7004b 0xc07782190012 0x1840428546807b 0x7b40068039007a) (w 0x93c12580db0432 0x7040bd80030002 0x945af40398026 0x3bc183808f006a)) (q (w 0x92c10c800d0006 0x7040048003049e 0xcb2009c0390026 0x400f402582ca) (w 0x1454347401f8006 0x8412740358d22 0x189a01cc00d0006 0x3401c80210362)))) (q (q (q (w 0x30ac34c403d8006 0x4c0bd8a5a807f 0x10600180390362 0x98c2fc80330bd9) (w 0xa4452782c707ba 0xb24029403386c6 0x17e2025c3d50696 0x159c17383dd098a)) (q (w 0x109c1a385ed1172 0x12c1c7839107ae 0x16c019842f076a 0x1e0c05f85c10af6) (w 0x1afc2a6854f0aa6 0x8400983e5006a 0x7c004800d0332 0xc01c81bb0172))) (q (q (w 0x27ea019c03d007e 0x1ea44ae842f0086 0x25c06c40358702 0x2aba00fc01f015a) (w 0x22d424f8c0907d2 0x7c21783b507aa 0x14d401a834b0bda 0x6042a685530e32)) (q (w 0x6dc0bd800100b6 0x2e400481990042 0xfc00180390376 0x11bc01e8041113a) (w 0x296a00fc00d0066 0x169c21b4021974e 0xce08583dd030a 0xd60018001095d)))))))) (q (q (q (q (q (q (w 0x1cf449e80030056 0x9201cc003127a 0xe940138061100e 0x40426a893b0fba) (w 0xc00081990376 0x24006803908ce 0x10ac3ae4025803e 0x36c03086c106e6)) (q (w 0xb9c1718165049e 0xe9401380070982 0x135449d87dd0702 0xc00980090002) (w 0x94080801f001a 0x9600f803908ce 0x92a013c791003d 0x7c001850b03ea))) (q (q (w 0x2b402285f48073 0xca01ec5ef003e 0x190c311864100c2 0x1414171803d14b6) (w 0x401c83810726 0x4c004817b0006 0x3400f846708aa 0x9e01285f9004e)) (q (w 0x6042a687830199 0x66422a800900c2 0x13740074033804e 0xe4c3ee83d10f42) (w 0x16c4c44039800a 0x190c31e85cf0522 0x296c08080390066 0x9c0cc81bb093a)))) (q (q (q (w 0xc22a846708ca 0x7c009800902f6 0x1d2013c025001a 0x1840c085530a6a) (w 0x93412580db0332 0x21dc1c984e113b2 0x24286895f0a12 0x8400680050056)) (q (w 0xc0bd8013003e 0x592010c027004a 0x36c00086c1005e 0x6dc12740258006) (w 0x1dc00f40278006 0x1f44012401f801a 0x340108011004e 0x7a010c00900c2))) (q (q (w 0x12200fc02108ea 0x3bc03e80b7005a 0x296c396809f10ee 0x240bd80fb0452) (w 0x92c288801f0026 0xc2010c003049e 0x2ac5d187690392 0x1e6a012c01f0012)) (q (w 0x1c11e8b6900e2 0x120c31840278a22 0x9c05580251746 0xf2c01a80230bf2) (w 0x115428689d90726 0x7c00980090002 0x21dc01080db0496 0xc12780ef0a22))))) (q (q (q (q (w 0x2e8c359800a804b 0x431885cd033e 0x4c004817b0006 0x13bc013400b803e) (w 0x5c436b875114be 0x21dc000823b14b6 0x162013c5110006 0x10e40c2829103fa)) (q (w 0x1da43c186f90062 0x1d45d1853b0a7e 0xb600f80090156 0x3c43e827b0415) (w 0xfa41e8882508fe 0x8c1aa84ef09da 0x1f7428681f5006a 0xc127824b0726))) (q (q (w 0xc642ed400f8a22 0x14fc37c802d0d26 0x24012800b00ea 0x3bc288887701b6) (w 0x92c1278027001e 0x7c01080130006 0x8ea005c00d02f6 0x7d40f3400f9176)) (q (w 0x2d3c06d824d026e 0x6042a985350006 0x178c2f480090332 0x2c007801f129a) (w 0x3443b817b0026 0x1cea004c5110006 0x144c0308009003e 0x24a004c00d000a)))) (q (q (q (w 0x1407789371602 0x3e04b80148017 0x2600f80090e75 0xf9c080845d0099) (w 0xefc12688d9044e 0x1d3c01588d7077a 0x6c25580290006 0x6c422e82bc8027)) (q (w 0xc3a780090386 0x2b7200ac01b0956 0x4e00480150026 0x17cc16480730b95) (w 0x1446789370016 0x17b400985f70e76 0xc00085e70032 0x7ac07c400b8012))) (q (q (w 0xc3410082330bf2 0x14c405380c1028a 0x17a42f985630ed6 0x414085853b0a7a) (w 0x1d1c48e8517000e 0x59402b819f065a 0x178c2fb873b0bda 0x42f380190b96)) (q (w 0x36c27380090866 0x23c00180ed01de 0x14183400b8016 0x2c18340138016) (w 0xf9c3df878c802b 0x279449e895f0de2 0x1c2fb815f08b2 0x5ec2fd80190a3a)))))) (q (q (q (q (q (w 0xc00480ff0016 0x15c1204019802a 0xf2c08580b700be 0xb6c0cc81af01b6) (w 0x1434467824b0f7a 0x4c01d810108c2 0x40058019045a 0xda009c0090006)) (q (w 0xc00981010362 0x2c18380190012 0x5402382088027 0x24001800b0026) (w 0xc344894009801a 0x17940028a0a8017 0x4e104800d0012 0x68453882bf0201))) (q (q (w 0x242f280130056 0xac01140158006 0x660018013044e 0x18043228b550b9d) (w 0x3c08380cb0c86 0x17e407780db0056 0x41258019023e 0x93c00680ed0026)) (q (w 0xc00485e5002a 0x740c7400f8022 0x1b2c17f809d002e 0xf4412d88c3027e) (w 0x1434277846b02e2 0x17bc1c987dd06aa 0x437f81a10032 0x17942898013001e)))) (q (q (q (w 0x40400280030012 0x4c01582bf14e2 0x288400180090bca 0x4c0158a71057e) (w 0x3400180090bca 0xc4398012800b 0x2462185e4801f 0x2c2008c0030026)) (q (w 0x17bc06d82ef0156 0x92c00585f9049a 0x400280130056 0x17b400381650006) (w 0x93423d8a6101da 0xc00080090bca 0x6002850b0702 0x24d2003cb6b0025))) (q (q (w 0x117c000800711a6 0x4c00884d90a12 0x32000c00f000a 0x400984d90fba) (w 0xc0098a710202 0x13a000c0090bca 0x1434062806d055a 0x64c0bc815b089e)) (q (w 0x1bfc0d0815108c2 0x1794002847b0002 0xc1c000c0030012 0x34047824e800b) (w 0xc00485e50356 0x873b000a 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s1637979 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1364 u31 31) u59 59),Z2632,Z3945⟩,⟨(R u65 Z440 65),(R u98 Z1829 98),Z2859,Z4137⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2106,(R u64 Z3193 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2329,Z3718,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1425,Z2682,Z4033⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1904 u97 97) u103 103),(R Z2906 u128 128),Z4165⟩,⟨Z963,Z2185,(R u64 (R u63 Z3271 63) 64),Z963⟩,⟨Z1210,Z2369,Z3792,Z1210⟩⟩,⟨⟨Z244,(R (R Z1498 u94 94) u125 125),Z2730,Z4059⟩,⟨Z671,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z671⟩,⟨Z1021,(R Z2220 u123 123),Z3465,Z1021⟩,⟨Z1235,Z2465,Z3861,Z1235⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u39 Z1752 39),Z2788,Z4115⟩,⟨(R u15 Z781 15),(R Z2058 u103 103),(R Z3015 u114 114),(R u15 Z781 15)⟩,⟨(R Z1072 u81 81),(R Z2275 u76 76),Z3579,(R Z1072 u81 81)⟩,⟨(R Z1283 u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3917,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,Z2643,Z3952⟩,⟨(R u65 Z449 65),(R u98 Z1840 98),(R u64 Z2879 64),Z4153⟩,⟨Z934,(R Z2115 u97 97),(R (R (R Z3225 u94 94) u125 125) u128 128),Z934⟩,⟨Z1159,Z2338,Z3724,Z1159⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1438,Z2693,Z4040⟩,⟨(R u15 Z622 15),(R u34 Z1917 34),(R Z2911 u128 128),(R u15 Z622 15)⟩,⟨(R Z967 u81 81),(R (R Z2196 u47 47) u59 59),Z3317,(R Z967 u81 81)⟩,⟨Z1216,Z2375,Z3805,Z1216⟩⟩,⟨⟨Z287,Z1649,Z2742,Z4063⟩,⟨(R Z720 u94 94),Z2011,Z2968,(R Z720 u94 94)⟩,⟨Z1038,Z2229,Z3496,Z1038⟩,⟨Z1248,Z2472,Z3875,Z1248⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1780,Z2795,Z4121⟩,⟨Z817,Z2065,Z3087,Z817⟩,⟨(R u18 Z1083 18),(R (R Z2300 u47 47) u61 61),Z3613,(R u18 Z1083 18)⟩,⟨(R u18 Z1297 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3924 u12 12) u76 76),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1389 u95 95) u123 123),Z2647,Z3958⟩,⟨(R (R Z507 u66 66) u76 76),(R u39 Z1866 39),Z2889,Z4157⟩,⟨Z948,(R u98 Z2148 98),(R u127 Z3260 127),Z948⟩,⟨(R Z1177 u95 95),Z2357,Z3739,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1469 u31 31) u61 61),(R Z2699 u114 114),Z4046⟩,⟨Z652,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z652⟩,⟨(R u82 Z997 82),Z2203,Z3333,(R u82 Z997 82)⟩,⟨Z1223,Z2379,Z3829,Z1223⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1657 u95 95) u128 128),(R Z2751 u125 125),Z4070⟩,⟨(R (R u15 Z746 15) u47 47),(R u39 Z2021 39),Z2995,(R (R u15 Z746 15) u47 47)⟩,⟨Z1053,Z2255,Z3540,Z1053⟩,⟨Z1265,(R Z2482 u128 128),Z3903,Z1265⟩⟩,⟨⟨Z393,(R (R Z1794 u97 97) u103 103),(R Z2805 u114 114),Z4127⟩,⟨(R (R Z824 u76 76) u79 79),Z2077,Z3117,(R (R Z824 u76 76) u79 79)⟩,⟨(R u82 Z1109 82),Z2311,Z3641,(R u82 Z1109 82)⟩,⟨(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),(R (R Z3931 u12 12) u76 76),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2678,Z4025⟩,⟨Z554,Z1898,Z2897,Z4161⟩,⟨Z953,(R u98 Z2158 98),(R u64 (R u63 Z3267 63) 64),Z953⟩,⟨Z1182,Z2363,Z3765,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1490,(R (R Z2724 u55 55) u61 61),Z4050⟩,⟨(R Z665 u79 79),(R u98 Z1949 98),Z2948,(R Z665 u79 79)⟩,⟨(R u82 Z1009 82),Z2211,Z3366,(R u82 Z1009 82)⟩,⟨Z1227,(R u127 Z2420 127),Z3839,Z1227⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1739 98),Z2781,Z4076⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2054,Z3004,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1064,(R Z2271 u76 76),Z3574,Z1064⟩,⟨Z1274,(R Z2487 u128 128),Z3912,Z1274⟩⟩,⟨⟨Z404,(R u34 Z1802 34),(R u127 Z2843 127),Z4131⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2093,(R (R Z3122 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1126 u94 94),(R Z2325 u125 125),Z3684,(R Z1126 u94 94)⟩,⟨(R Z1337 u94 94),Z2623,(R (R Z3937 u12 12) u76 76),(R Z1337 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1366 u31 31) u59 59),Z2636,Z3946⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),(R u64 Z2874 64),Z4138⟩,⟨Z917,(R Z2111 u97 97),(R Z3202 u61 61),Z917⟩,⟨(R (R Z1154 u31 31) u55 55),Z2332,Z3719,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1427,Z2690,Z4034⟩,⟨(R (R Z563 u76 76) u79 79),Z1905,(R Z2907 u128 128),Z4166⟩,⟨(R Z964 u81 81),(R (R Z2191 u47 47) u59 59),(R u64 (R u63 Z3272 63) 64),(R Z964 u81 81)⟩,⟨Z1212,Z2370,Z3799,Z1212⟩⟩,⟨⟨Z249,Z1503,Z2733,Z4060⟩,⟨Z701,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2962 u123 123),Z701⟩,⟨Z1023,(R Z2221 u123 123),Z3467,Z1023⟩,⟨Z1236,Z2466,Z3866,Z1236⟩⟩,⟨⟨Z332,(R u39 Z1763 39),Z2789,Z4118⟩,⟨(R u15 Z785 15),(R Z2059 u103 103),(R Z3016 u114 114),(R u15 Z785 15)⟩,⟨(R Z1074 u81 81),Z2276,Z3591,(R Z1074 u81 81)⟩,⟨(R Z1285 u81 81),Z2525,(R (R Z3918 u12 12) u76 76),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1375,(R Z2644 u123 123),Z3955⟩,⟨(R u65 Z450 65),(R u98 Z1841 98),(R Z2882 u55 55),Z4154⟩,⟨Z935,(R Z2116 u97 97),(R (R (R Z3226 u94 94) u125 125) u128 128),Z935⟩,⟨Z1162,Z2339,Z3735,Z1162⟩⟩,⟨⟨Z194,(R Z1441 u76 76),(R Z2695 u114 114),Z4041⟩,⟨Z628,(R u98 Z1932 98),Z2912,Z628⟩,⟨(R u18 Z971 18),Z2197,Z3318,(R u18 Z971 18)⟩,⟨Z1217,Z2376,Z3806,Z1217⟩⟩,⟨⟨Z288,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2747 u125 125),Z4064⟩,⟨(R Z721 u94 94),(R u39 Z2018 39),(R Z2991 u50 50),(R Z721 u94 94)⟩,⟨Z1039,Z2250,Z3500,Z1039⟩,⟨Z1251,Z2474,(R (R Z3895 u12 12) u76 76),Z1251⟩⟩,⟨⟨Z353,Z1781,Z2799,Z4122⟩,⟨Z818,Z2067,Z3111,Z818⟩,⟨(R u18 Z1087 18),(R (R Z2302 u47 47) u61 61),Z3620,(R u18 Z1087 18)⟩,⟨(R u18 Z1299 18),Z2594,(R (R Z3925 u12 12) u76 76),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1390 u95 95) u123 123),Z2655,Z3959⟩,⟨(R (R Z509 u66 66) u76 76),Z1886,Z2891,Z4158⟩,⟨Z950,(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z950⟩,⟨(R Z1179 u95 95),Z2358,Z3741,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1470 u31 31) u61 61),Z2700,Z4047⟩,⟨Z654,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z654⟩,⟨(R u82 Z998 82),Z2205,Z3335,(R u82 Z998 82)⟩,⟨Z1224,Z2380,Z3830,Z1224⟩⟩,⟨⟨(R Z298 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2752 u125 125),Z4073⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2051,Z2997,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1057,Z2257,Z3542,Z1057⟩,⟨Z1268,(R Z2484 u128 128),Z3907,Z1268⟩⟩,⟨⟨Z401,(R (R Z1795 u97 97) u103 103),(R u127 Z2834 127),Z4128⟩,⟨(R (R Z825 u76 76) u79 79),Z2080,(R (R Z3118 u123 123) u128 128),(R (R Z825 u76 76) u79 79)⟩,⟨(R u82 Z1114 82),Z2313,Z3642,(R u82 Z1114 82)⟩,⟨(R u82 Z1328 82),(R (R Z2619 u55 55) u59 59),(R (R Z3934 u12 12) u76 76),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1401,Z2679,Z4029⟩,⟨Z558,(R (R Z1899 u97 97) u103 103),Z2898,Z4162⟩,⟨Z960,(R u98 Z2160 98),(R u64 (R u63 Z3268 63) 64),Z960⟩,⟨Z1190,Z2365,Z3787,Z1190⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4054⟩,⟨(R Z666 u79 79),(R u98 Z1950 98),Z2958,(R Z666 u79 79)⟩,⟨(R u82 Z1010 82),Z2214,Z3462,(R u82 Z1010 82)⟩,⟨Z1228,(R (R Z2430 u79 79) u103 103),Z3840,Z1228⟩⟩,⟨⟨(R u39 Z310 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z4077⟩,⟨Z777,Z2055,Z3007,Z777⟩,⟨Z1065,(R Z2272 u76 76),Z3575,Z1065⟩,⟨Z1277,Z2488,Z3913,Z1277⟩⟩,⟨⟨Z405,(R u98 Z1826 98),(R u127 Z2847 127),Z4132⟩,⟨(R u82 Z906 82),Z2096,(R Z3123 u128 128),(R u82 Z906 82)⟩,⟨Z1129,(R Z2326 u125 125),Z3686,Z1129⟩,⟨Z1341,Z2624,(R (R Z3938 u12 12) u76 76),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R Z2641 u123 123),Z3950⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),(R u64 Z2876 64),Z4139⟩,⟨Z922,(R Z2112 u97 97),Z3220,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),Z2333,Z3721,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1429,Z2691,Z4035⟩,⟨Z618,(R u34 Z1906 34),(R Z2909 u128 128),Z4167⟩,⟨(R Z965 u81 81),(R (R Z2193 u47 47) u59 59),(R u64 (R u63 Z3273 63) 64),(R Z965 u81 81)⟩,⟨Z1213,Z2371,Z3800,Z1213⟩⟩,⟨⟨Z275,Z1504,Z2736,Z4061⟩,⟨Z712,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z712⟩,⟨Z1025,(R Z2222 u123 123),Z3488,Z1025⟩,⟨Z1239,Z2468,Z3868,Z1239⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z1764 39),Z2793,Z4119⟩,⟨(R u15 Z786 15),(R Z2060 u103 103),(R Z3017 u114 114),(R u15 Z786 15)⟩,⟨(R Z1075 u81 81),(R (R Z2297 u47 47) u61 61),Z3595,(R Z1075 u81 81)⟩,⟨(R Z1286 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3922 u12 12) u76 76),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1381,(R Z2645 u123 123),Z3956⟩,⟨(R u65 Z452 65),Z1850,Z2886,Z4155⟩,⟨Z936,(R u34 Z2125 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z936⟩,⟨Z1171,Z2345,Z3737,Z1171⟩⟩,⟨⟨Z218,(R Z1444 u76 76),(R Z2696 u114 114),Z4044⟩,⟨(R u15 Z634 15),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R u15 Z634 15)⟩,⟨(R u18 Z974 18),Z2200,Z3327,(R u18 Z974 18)⟩,⟨Z1218,Z2377,Z3808,Z1218⟩⟩,⟨⟨Z293,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2748 u125 125),Z4068⟩,⟨(R Z722 u94 94),(R u39 Z2019 39),Z2992,(R Z722 u94 94)⟩,⟨Z1051,Z2252,Z3538,Z1051⟩,⟨(R Z1259 u17 17),Z2476,Z3901,(R Z1259 u17 17)⟩⟩,⟨⟨Z381,Z1792,(R Z2802 u114 114),Z4123⟩,⟨Z819,Z2070,Z3112,Z819⟩,⟨(R u82 Z1103 82),Z2303,Z3632,(R u82 Z1103 82)⟩,⟨(R u82 Z1316 82),Z2604,(R (R Z3929 u12 12) u76 76),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),Z2656,Z3960⟩,⟨Z512,Z1887,Z2892,Z4159⟩,⟨Z951,(R u98 Z2154 98),(R u64 (R u63 Z3265 63) 64),Z951⟩,⟨(R Z1180 u95 95),Z2359,Z3756,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4048⟩,⟨Z663,(R u98 Z1943 98),Z2946,Z663⟩,⟨(R u82 Z1000 82),Z2207,Z3337,(R u82 Z1000 82)⟩,⟨Z1225,(R u127 Z2411 127),Z3835,Z1225⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z2753,Z4074⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2052,Z2998,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1058,Z2261,Z3543,Z1058⟩,⟨Z1271,(R Z2485 u128 128),Z3908,Z1271⟩⟩,⟨⟨Z402,(R (R Z1798 u97 97) u103 103),(R u127 Z2837 127),Z4129⟩,⟨(R (R Z826 u76 76) u79 79),(R Z2088 u33 33),(R (R Z3119 u123 123) u128 128),(R (R Z826 u76 76) u79 79)⟩,⟨(R u82 Z1115 82),Z2320,Z3682,(R u82 Z1115 82)⟩,⟨(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),(R (R Z3935 u12 12) u76 76),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1421,Z2680,Z4030⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1900 u97 97) u103 103),Z2901,Z4163⟩,⟨Z961,(R u98 Z2161 98),(R u64 (R u63 Z3269 63) 64),Z961⟩,⟨Z1191,Z2367,Z3789,Z1191⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2727,Z4055⟩,⟨(R Z667 u79 79),Z1955,(R (R Z2959 u123 123) u125 125),(R Z667 u79 79)⟩,⟨(R u82 Z1011 82),(R Z2217 u123 123),Z3463,(R u82 Z1011 82)⟩,⟨Z1229,Z2462,Z3841,Z1229⟩⟩,⟨⟨(R u39 Z316 39),Z1746,Z2783,Z4078⟩,⟨(R u15 Z779 15),Z2056,Z3010,(R u15 Z779 15)⟩,⟨Z1069,(R Z2273 u76 76),Z3577,Z1069⟩,⟨Z1280,Z2499,Z3914,Z1280⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1827 98),(R u127 Z2850 127),Z4135⟩,⟨(R u82 Z907 82),Z2102,Z3177,(R u82 Z907 82)⟩,⟨(R Z1150 u31 31),(R Z2327 u125 125),Z3688,(R Z1150 u31 31)⟩,⟨Z1355,Z2627,(R (R Z3939 u12 12) u76 76),Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1369,(R Z2642 u123 123),Z3951⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R u64 Z2877 64),Z4140⟩,⟨Z924,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),Z924⟩,⟨Z1156,Z2336,Z3722,Z1156⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1433,Z2692,Z4039⟩,⟨(R u15 Z621 15),(R u34 Z1911 34),(R Z2910 u128 128),(R u15 Z621 15)⟩,⟨(R Z966 u81 81),(R (R Z2195 u47 47) u59 59),(R u64 (R u63 Z3274 63) 64),(R Z966 u81 81)⟩,⟨Z1215,Z2374,Z3803,Z1215⟩⟩,⟨⟨Z282,Z1510,Z2739,Z4062⟩,⟨(R Z718 u94 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,(R Z718 u94 94)⟩,⟨Z1037,Z2223,Z3489,Z1037⟩,⟨Z1247,Z2470,Z3874,Z1247⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z1770 u33 33),Z2794,Z4120⟩,⟨(R u15 Z787 15),Z2064,Z3071,(R u15 Z787 15)⟩,⟨Z1076,(R (R Z2299 u47 47) u61 61),Z3596,Z1076⟩,⟨(R u18 Z1293 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3923 u12 12) u76 76),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1388 u95 95),(R Z2646 u123 123),Z3957⟩,⟨Z455,Z1852,Z2888,Z4156⟩,⟨(R Z941 u17 17),(R u98 Z2145 98),(R (R Z3229 u94 94) u128 128),(R Z941 u17 17)⟩,⟨(R Z1176 u95 95),Z2356,Z3738,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1447,(R Z2697 u114 114),Z4045⟩,⟨Z650,(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z650⟩,⟨(R u18 Z983 18),Z2201,Z3328,(R u18 Z983 18)⟩,⟨Z1222,Z2378,Z3809,Z1222⟩⟩,⟨⟨(R Z295 u66 66),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2750 u125 125),Z4069⟩,⟨(R Z723 u94 94),(R u39 Z2020 39),Z2994,(R Z723 u94 94)⟩,⟨Z1052,Z2254,Z3539,Z1052⟩,⟨Z1262,Z2479,Z3902,Z1262⟩⟩,⟨⟨Z388,(R (R Z1793 u97 97) u103 103),(R Z2804 u114 114),Z4124⟩,⟨Z823,Z2076,Z3113,Z823⟩,⟨(R u82 Z1108 82),Z2309,Z3639,(R u82 Z1108 82)⟩,⟨(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),(R (R Z3930 u12 12) u76 76),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R Z2673 u50 50),Z4023⟩,⟨(R u15 Z531 15),Z1888,Z2895,Z4160⟩,⟨Z952,(R u98 Z2157 98),(R u64 (R u63 Z3266 63) 64),Z952⟩,⟨(R Z1181 u95 95),Z2361,Z3763,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4049⟩,⟨Z664,(R u98 Z1948 98),Z2947,Z664⟩,⟨(R u82 Z1007 82),Z2209,Z3339,(R u82 Z1007 82)⟩,⟨Z1226,(R u127 Z2414 127),Z3837,Z1226⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1736 98),Z2755,Z4075⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2053,Z3003,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1063,Z2266,Z3553,Z1063⟩,⟨Z1273,(R Z2486 u128 128),Z3909,Z1273⟩⟩,⟨⟨Z403,Z1799,(R u127 Z2841 127),Z4130⟩,⟨(R (R Z828 u76 76) u79 79),Z2091,(R (R Z3120 u123 123) u128 128),(R (R Z828 u76 76) u79 79)⟩,⟨(R u82 Z1121 82),(R Z2323 u125 125),Z3683,(R u82 Z1121 82)⟩,⟨(R u82 Z1334 82),Z2621,(R (R Z3936 u12 12) u76 76),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1424,Z2681,Z4032⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1901 u97 97) u103 103),Z2904,Z4164⟩,⟨Z962,Z2170,(R u64 (R u63 Z3270 63) 64),Z962⟩,⟨Z1192,Z2368,Z3791,Z1192⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2729,Z4056⟩,⟨(R Z668 u79 79),(R u39 Z1971 39),(R (R Z2960 u123 123) u125 125),(R Z668 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2219 u123 123),Z3464,(R u82 Z1012 82)⟩,⟨Z1231,Z2463,Z3849,Z1231⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z1751 39),Z2787,Z4114⟩,⟨(R u15 Z780 15),Z2057,(R Z3013 u114 114),(R u15 Z780 15)⟩,⟨(R Z1070 u81 81),(R Z2274 u76 76),Z3578,(R Z1070 u81 81)⟩,⟨(R Z1282 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3916,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1828 98),(R Z2855 u103 103),Z4136⟩,⟨(R u82 Z910 82),Z2103,(R u64 Z3192 64),(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2328 u125 125),Z3697,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2630,Z3944,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
