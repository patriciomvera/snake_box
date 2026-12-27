import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 90119) (lf 1089973376620331187) (lf 51133398278171) (lf 3195173)) (node (lf 1237015) (lf 68723839311931) (lf 123709555343520) (lf 3424599)) (node (lf 157232310468622) (lf 5973352521) (lf 1135039063399416012) (lf 1835104)) (node (lf 1053944579064422538) (lf 132506252353743) (lf 1135041812513849524) (lf 123159127523406))) (node (node (lf 13355901063) (lf 170427993702438) (lf 1810525) (lf 3522863)) (node (lf 100065759912082) (lf 139101174472891) (lf 1612345298024710182) (lf 3162467)) (node (lf 123708011454617) (lf 58829979607051) (lf 70926084186161) (lf 131951596797976)) (node (lf 1433647) (lf 133605361344659) (lf 14020102025498824900668) (lf 131956428636256))) (node (node (lf 11476787339) (lf 12953493657) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 6107389979) (lf 1581121) (lf 1117024664621465768) (lf 3482023)) (node (lf 10846928735012546469894) (lf 14027432139) (lf 1666395641519816786) (lf 105564793733166)) (node (lf 62126769446959) (lf 16443482325) (lf 8658067569) (lf 138554706460786))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3162443)) (node (lf 121506840682651) (lf 1630279) (lf 62129722712141) (lf 3416479)) (node (lf 1400875) (lf 114912858267791) (lf 68727597867093) (lf 126456320278586)) (node (lf 32439284424723) (lf 8120967257) (lf 3350935) (lf 32439284424723)))) (node (node (node (lf 1204359) (lf 4094074931) (lf 1558296054712647706) (lf 3326245)) (node (lf 1677910023) (lf 68723570860077) (lf 194620672491619) (lf 3359067)) (node (lf 2214830105) (lf 13490512009) (lf 1974503) (lf 1982578)) (node (lf 7315234859) (lf 1728595) (lf 13872528070710125199448) (lf 133054732320846))) (node (node (lf 110512261243017) (lf 12282388647) (lf 53332555816989) (lf 3309875)) (node (lf 10268876937) (lf 139100906021037) (lf 66528037642343) (lf 3457383)) (node (lf 1417385) (lf 120410416455883) (lf 13577380161132188991536) (lf 100066027552796)) (node (lf 1360113478899417126) (lf 6241820755) (lf 139104664527069) (lf 128658296356966))) (node (node (lf 13624500363) (lf 16711688361) (lf 139103322218715) (lf 3440961)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 58830516477995) (lf 3178869)) (node (lf 100617059360903) (lf 15906513101) (lf 134706483716275) (lf 119858981978166)) (node (lf 106114751783085) (lf 5973368903) (lf 8658034785) (lf 106114751783085))) (node (node (lf 5570256915) (lf 103916399648923) (lf 53332555800609) (lf 3440975)) (node (lf 8117288054694580748428) (lf 6912860231) (lf 68727060930637) (lf 3441023)) (node (lf 58827026554891) (lf 53331750412365) (lf 13724936101522781667380) (lf 136351925076026)) (node (lf 11289668611578937106450) (lf 66526963769429) (lf 3547567) (lf 11289668611578937106450)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 121510733439131) (lf 3162411)) (node (lf 3691175955) (lf 35738221912093) (lf 16242229475) (lf 3490139)) (node (lf 6509830169) (lf 15638143177) (lf 1925327) (lf 100065759117336)) (node (lf 11879686315) (lf 63227623530515) (lf 16712114409) (lf 126458467762266))) (node (node (lf 2885804043) (lf 12282405017) (lf 68725718605853) (lf 3424567)) (node (lf 1946378251) (lf 106115557073053) (lf 66528037642313) (lf 3457387)) (node (lf 1368103) (lf 1053955576194228362) (lf 16175145169) (lf 119857237147676)) (node (lf 11745452199) (lf 7852499029) (lf 139104597410012) (lf 138553901154406))) (node (node (lf 5301723147) (lf 1116992775226982552) (lf 139103053766861) (lf 3547567)) (node (lf 120409073885339) (lf 12953460897) (lf 1630361895557480490) (lf 3252619)) (node (lf 1035923583082487942) (lf 44535523139599) (lf 134156727763122) (lf 131953610063926)) (node (lf 132504104607917) (lf 188022394601542) (lf 8657838145) (lf 132504104607917))) (node (node (lf 10403111059) (lf 103366643826842) (lf 12987084341976316379168) (lf 3244369)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 13429788193594314162220) (lf 1245208)) (node (lf 102816082665643) (lf 62128917192783) (lf 136905641320629) (lf 123158187999296)) (node (lf 133602945179827) (lf 136903762026649) (lf 3244315) (lf 133602945179827)))) (node (node (node (lf 4764917767) (lf 2007221) (lf 990912328639266970) (lf 3408175)) (node (lf 3691175943) (lf 95509714830349899516968988) (lf 56631493189671) (lf 3375457)) (node (lf 53330676293657) (lf 58829174317131) (lf 1695919) (lf 119856968712216)) (node (lf 15906250925) (lf 63228026183699) (lf 2072701) (lf 136354072559706))) (node (node (lf 9597722763) (lf 16711688375) (lf 53332555702301) (lf 3391803)) (node (lf 3959644179) (lf 139100905906333) (lf 136904835915977) (lf 3342701)) (node (lf 30239724199943) (lf 7315497035) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 35737416622125) (lf 14295916693) (lf 1139544861982818492) (lf 138554169589866))) (node (node (lf 5301985295) (lf 33539064487963) (lf 123709890928797) (lf 3293509)) (node (lf 981870491076804746) (lf 1679561) (lf 15772442795) (lf 3187075)) (node (lf 1384615) (lf 1504246261309063182) (lf 68727597867123) (lf 105565599039546)) (node (lf 32439284441139) (lf 1777753) (lf 3227907) (lf 32439284441139))) (node (node (lf 14161240211) (lf 1548349) (lf 123709890896033) (lf 3293523)) (node (lf 1812127759) (lf 1646665) (lf 139104396091597) (lf 1523770)) (node (lf 129205167055019) (lf 12396716465226540220488) (lf 139104933028021) (lf 133053792796736)) (node (lf 133603213631667) (lf 136903761928345) (lf 3473695) (lf 133603213631667))))) (node (node (node (node (lf 155655) (lf 1089971177462849682) (lf 51133398212635) (lf 3227941)) (node (lf 1677910035) (lf 33539064504349) (lf 1013430876934635680) (lf 3473751)) (node (lf 157232310435854) (lf 7047094345) (lf 1080994218401956012) (lf 1884262)) (node (lf 1417261) (lf 132506252353741) (lf 1135043461982617780) (lf 126457662455886))) (node (node (lf 13356032135) (lf 170427993702422) (lf 53332555817045) (lf 3211569)) (node (lf 100065759912070) (lf 103916399665309) (lf 15504007335) (lf 3309923)) (node (lf 105563922071704) (lf 12175256455500821782538) (lf 62129722499121) (lf 133051108442136)) (node (lf 26941189349415) (lf 119860996235410) (lf 14020102025498824769596) (lf 133055940280416))) (node (node (lf 13624270987) (lf 16711688373) (lf 105181121531399715324264476) (lf 3309885)) (node (lf 50031738707987) (lf 35738221944865) (lf 1080992019110232232) (lf 3391859)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 62126769446957) (lf 14832803989) (lf 8658067553) (lf 138555109113976))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3244363)) (node (lf 121506572230805) (lf 5302198343) (lf 62129722712109) (lf 3359103)) (node (lf 58827026571307) (lf 13893198023) (lf 68727597867061) (lf 128655343566906)) (node (lf 63225878470707) (lf 6510288921) (lf 3449251) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 1558296054712582170) (lf 3162407)) (node (lf 3691192343) (lf 68723570860061) (lf 194621209362531) (lf 3391835)) (node (lf 4362346525) (lf 14564335817) (lf 1974479) (lf 2031736)) (node (lf 4094042157) (lf 6107603027) (lf 1693423836756607080) (lf 136353267253326))) (node (node (lf 92369178402950) (lf 12282388631) (lf 68725718605909) (lf 3326259)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 62129454243913) (lf 3211625)) (node (lf 1482921) (lf 120410282221707) (lf 13577380161132188794928) (lf 102265050841116)) (node (lf 1360113478899417102) (lf 7852433491) (lf 139104664527037) (lf 131956831289446))) (node (node (lf 112161729912970) (lf 16711688345) (lf 123709890977949) (lf 3473729)) (node (lf 120407060603027) (lf 1441222253865205792) (lf 1630362445917470794) (lf 3277173)) (node (lf 127005875298439) (lf 15906611405) (lf 134706483585203) (lf 123157516910646)) (node (lf 132503030849709) (lf 5973368855) (lf 8658034753) (lf 132503030849709))) (node (node (lf 5570453523) (lf 103916399583387) (lf 53332287299617) (lf 3457359)) (node (lf 8117414157133615939732) (lf 5302181895) (lf 68727060930605) (lf 3473791)) (node (lf 58827831861259) (lf 62127843434573) (lf 13724936103172250435636) (lf 138550948364346)) (node (lf 11289920813158069854226) (lf 66526963769417) (lf 3383707) (lf 11289920813158069854226)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 121510733373595) (lf 3244331)) (node (lf 3691175943) (lf 68723839311917) (lf 16242262243) (lf 3539291)) (node (lf 6510092321) (lf 8560262142083443769480) (lf 1925295) (lf 102264782405656)) (node (lf 12684992683) (lf 7718264915) (lf 16712114393) (lf 128657491050586))) (node (node (lf 5033287691) (lf 16711606453) (lf 68725987057749) (lf 3506487)) (node (lf 3959660571) (lf 139101174472877) (lf 66528037642281) (lf 3506539)) (node (lf 30239724216359) (lf 1679437) (lf 16174948529) (lf 123155772080156)) (node (lf 11745452175) (lf 14564368595) (lf 139104597409980) (lf 131957099724906))) (node (node (lf 43433863536651) (lf 1116998272785121432) (lf 121510733389981) (lf 3178821)) (node (lf 120409073868947) (lf 106115489988768) (lf 15906726091) (lf 3375481)) (node (lf 1035927981128999046) (lf 44535523106831) (lf 1099011914909499570) (lf 133053121708086)) (node (lf 132504104607913) (lf 188022394601494) (lf 3162371) (lf 132504104607913))) (node (node (lf 12013723795) (lf 103366643761306) (lf 12987084341976047943712) (lf 3260753)) (node (lf 2214813719) (lf 127007083520135) (lf 139104396091627) (lf 1277980)) (node (lf 102815948431499) (lf 62128917192781) (lf 139104664576213) (lf 126456722931776)) (node (lf 102816485367955) (lf 136904298930377) (lf 3359007) (lf 102816485367955)))) (node (node (node (lf 4765048839) (lf 16443220149) (lf 120960977617050) (lf 3440943)) (node (lf 100615582834835) (lf 106115557187765) (lf 1612345848116297798) (lf 3440993)) (node (lf 106113677893785) (lf 58829979639883) (lf 1080992568866095278) (lf 123155503644696)) (node (lf 12684992653) (lf 12470512453668838203410) (lf 68727329366109) (lf 138553095848026))) (node (node (lf 10403029131) (lf 12282306713) (lf 68725987057693) (lf 3440955)) (node (lf 6107127827) (lf 7084401006900703232156) (lf 136905372803273) (lf 3285391)) (node (lf 56628540203047) (lf 6241787981) (lf 1990771) (lf 133051376877596)) (node (lf 62125695688749) (lf 14832836821) (lf 1139544861982818492) (lf 133057014022256))) (node (node (lf 9961593105863866925062) (lf 33539064422427) (lf 139103322218701) (lf 3342661)) (node (lf 1286173) (lf 1745097) (lf 1062978719843958954) (lf 3219847)) (node (lf 1450153) (lf 1504246261309030414) (lf 66528306159701) (lf 113262180548666)) (node (lf 63225610018867) (lf 6510288981) (lf 3260675) (lf 63225610018867))) (node (node (lf 14161436819) (lf 35738222026805) (lf 123709823844560) (lf 3342675)) (node (lf 1288047087359016974) (lf 5436416071) (lf 139104396091565) (lf 1572928)) (node (lf 129205167022219) (lf 12396716473473078755400) (lf 139104664330421) (lf 136352327729216)) (node (lf 133602945163411) (lf 1117012018828214424) (lf 3490079) (lf 133602945163411))))) (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 50033349713947) (lf 3260709)) (node (lf 3691192343) (lf 68723570860085) (lf 1859683) (lf 3490135)) (node (lf 157231907782670) (lf 14027399367) (lf 1135037413930401964) (lf 1917034)) (node (lf 3288703019) (lf 132506252353737) (lf 2039929) (lf 128656685744206))) (node (node (lf 7305658333200028598407) (lf 170427993604118) (lf 53332555817037) (lf 3162419)) (node (lf 100065692762246) (lf 139100906021045) (lf 1044962122311188646) (lf 3342691)) (node (lf 123156108116120) (lf 12175328513094859710474) (lf 62129454063665) (lf 136349643374616)) (node (lf 26941189349391) (lf 133055135768722) (lf 14020102025498287898684) (lf 136354475212896))) (node (node (lf 11476885643) (lf 16711590041) (lf 123709890978005) (lf 3350935)) (node (lf 50031738707979) (lf 1441222253865304112) (lf 1925227) (lf 3424627)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 1666395641519685682) (lf 105565330604086)) (node (lf 62126769446953) (lf 16443416725) (lf 8658067521) (lf 62126769446953))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 1843297) (lf 3342667)) (node (lf 121506840682637) (lf 56630151028807) (lf 68726792478797) (lf 3383707)) (node (lf 32438747488267) (lf 936862535504150670) (lf 66528305913909) (lf 131953878499386)) (node (lf 63225610002451) (lf 8120901705) (lf 3482023) (lf 63225610002451)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 1558295504352788506) (lf 3211559)) (node (lf 3691175955) (lf 35738221977629) (lf 194621209395299) (lf 3440987)) (node (lf 6509830173) (lf 15638077641) (lf 1974447) (lf 2064508)) (node (lf 7315267629) (lf 7718215763) (lf 1693423836756607064) (lf 138552290541646))) (node (node (lf 1138699) (lf 100617260679318) (lf 68725718605901) (lf 3359031)) (node (lf 1269787) (lf 106115557138589) (lf 66527500755017) (lf 3342697)) (node (lf 1482925) (lf 129207314800843) (lf 13577380161131920359472) (lf 105563585773596)) (node (lf 1360113478899384334) (lf 6241853525) (lf 139104664395965) (lf 133056342933606))) (node (node (lf 1171471) (lf 16711491737) (lf 139103053766869) (lf 3506497)) (node (lf 102814874558603) (lf 12953559217) (lf 1630362445917470762) (lf 3309941)) (node (lf 819750800968704134) (lf 15906480269) (lf 134156727894226) (lf 126456051843126)) (node (lf 106114751783081) (lf 5973270551) (lf 8657969249) (lf 106114751783081))) (node (node (lf 10403094675) (lf 102816351084699) (lf 12987084341976316444752) (lf 3490127)) (node (lf 8117414157133615939724) (lf 56630151012359) (lf 62129722466349) (lf 3506559)) (node (lf 10994520702001000833034) (lf 53331750412361) (lf 139104933028083) (lf 113262583201856)) (node (lf 11289920815357093109778) (lf 136904298930389) (lf 3244303) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 1548469) (lf 120410684874907) (lf 3309867)) (node (lf 188423) (lf 68723839311901) (lf 1892455) (lf 3244381)) (node (lf 35736342732825) (lf 1663051) (lf 1892559) (lf 105563317338136)) (node (lf 15906218155) (lf 6107586579) (lf 16712016089) (lf 131956025983066))) (node (node (lf 2885902347) (lf 12953510057) (lf 53332555767837) (lf 3522871)) (node (lf 6107144219) (lf 139101174472861) (lf 13282160193960348811304) (lf 3178861)) (node (lf 56628003282983) (lf 5436448843) (lf 132507057856721) (lf 126454307012636)) (node (lf 792729753094504590) (lf 14832804051) (lf 139104597278908) (lf 133056611369066))) (node (node (lf 3154239495) (lf 1531963) (lf 139103053766813) (lf 3227973)) (node (lf 120409073868939) (lf 630857) (lf 15906726059) (lf 3424633)) (node (lf 3288670247) (lf 43435743043599) (lf 133605831098546) (lf 136351656640566)) (node (lf 1080961229026328744) (lf 188022394503190) (lf 3187075) (lf 1080961229026328744))) (node (node (lf 14161207443) (lf 846779546229620890) (lf 123709890961617) (lf 3342673)) (node (lf 2214813711) (lf 126457663258823) (lf 139104127639757) (lf 1425454)) (node (lf 129205167038635) (lf 62128917192777) (lf 139104664576181) (lf 128655746220096)) (node (lf 133603213615283) (lf 123709622395033) (lf 3408159) (lf 133603213615283)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 120960977551514) (lf 3457327)) (node (lf 100615582834823) (lf 106115557187757) (lf 1612345848116297766) (lf 3490145)) (node (lf 123705863938201) (lf 50033081278475) (lf 1974385) (lf 126454038577176)) (node (lf 15906349229) (lf 133605361361107) (lf 68727329366077) (lf 126458870415456))) (node (node (lf 11476770955) (lf 16711606441) (lf 68725718491165) (lf 3506491)) (node (lf 3959644171) (lf 9298010295745849426076) (lf 136905372803241) (lf 3375473)) (node (lf 56628003266567) (lf 7315529805) (lf 64329148424243) (lf 136349911810076)) (node (lf 35737416622121) (lf 16443449557) (lf 3129472) (lf 136355548954736))) (node (node (lf 113259295359110) (lf 32439015923739) (lf 123709890863261) (lf 3162439)) (node (lf 33537319477275) (lf 1745101) (lf 1941613) (lf 3375485)) (node (lf 1384585) (lf 1504245711217672206) (lf 66528306159669) (lf 119859250413626)) (node (lf 63225878454323) (lf 8120901717) (lf 3293443) (lf 63225878454323))) (node (node (lf 86321931657363) (lf 35738222026797) (lf 123709823844512) (lf 3359063)) (node (lf 1288047087359016974) (lf 5973286983) (lf 132507057627309) (lf 1687630)) (node (lf 1053944579064430763) (lf 123709085573325) (lf 1135043461982863540) (lf 138551351017536)) (node (lf 133603213598867) (lf 1794139) (lf 3522847) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 1558296054712647754) (lf 3309861)) (node (lf 204823) (lf 33539064438813) (lf 63229100089443) (lf 3539287)) (node (lf 1318945) (lf 14564270279) (lf 1974507) (lf 1966192)) (node (lf 4094009387) (lf 1080978823360118984) (lf 66528306077785) (lf 131955220676686))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 68725987057755) (lf 3277107)) (node (lf 10330573015638421454856) (lf 103916399599773) (lf 1908841) (lf 3424615)) (node (lf 160532187676712) (lf 12175328519691929477130) (lf 13577380161132188991568) (lf 138548666662936)) (node (lf 26941189316623) (lf 5973385299) (lf 14020088509751603462204) (lf 138553498501216))) (node (node (lf 13624369291) (lf 12953395353) (lf 123709890977997) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 1441222253865304096) (lf 59930564976683) (lf 3506547)) (node (lf 100617059377319) (lf 14832771277) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 11216124826914795126824) (lf 9003002018649834406036) (lf 8658034801) (lf 11216124826914795126824))) (node (node (lf 3422773267) (lf 103916399648939) (lf 53332555800657) (lf 3359055)) (node (lf 6936696433977169445004) (lf 6912811079) (lf 68726792478765) (lf 3408255)) (node (lf 58827831894059) (lf 1712209) (lf 13724918087124272185396) (lf 133053390143546)) (node (lf 63225878437907) (lf 8120901657) (lf 3514795) (lf 63225878437907)))) (node (node (node (lf 1105927) (lf 1482931) (lf 121510733439179) (lf 3326247)) (node (lf 188435) (lf 68723839311925) (lf 15705358563) (lf 3473755)) (node (lf 4362346521) (lf 14027399305) (lf 1925351) (lf 85772107743256)) (node (lf 7315365933) (lf 63228026200147) (lf 1693423836756508760) (lf 123159932829786))) (node (node (lf 1812062219) (lf 12953510069) (lf 51133398229021) (lf 3408183)) (node (lf 1946378259) (lf 139101174472885) (lf 66527500754985) (lf 3391851)) (node (lf 12081004712) (lf 120410416439435) (lf 16175177937) (lf 113260167282716)) (node (lf 1360112928808026126) (lf 7852466261) (lf 139104127525053) (lf 136354877866086))) (node (node (lf 3154239499) (lf 864791196094234776) (lf 121510733455517) (lf 3522881)) (node (lf 120407060603019) (lf 12953559201) (lf 1630362445917274154) (lf 3342709)) (node (lf 1035927981531660455) (lf 1695823) (lf 134156727894194) (lf 128655075131446)) (node (lf 132504104607919) (lf 5570617367) (lf 8657969217) (lf 132504104607919))) (node (node (lf 12013707411) (lf 103366643826858) (lf 12987084341976316444704) (lf 3539279)) (node (lf 8117414155484147122316) (lf 6912794631) (lf 13429788191944845393964) (lf 3539327)) (node (lf 10994736881380184383498) (lf 62127843434569) (lf 136905641320661) (lf 119859653066816)) (node (lf 102816619602099) (lf 123709622493337) (lf 3490073) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 1482901) (lf 120960977617098) (lf 3359023)) (node (lf 450583) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3318163)) (node (lf 53330676293661) (lf 50033081294923) (lf 1892527) (lf 113259898847256)) (node (lf 12685025453) (lf 7718199315) (lf 136905574121688) (lf 133055537627226))) (node (node (lf 5033385995) (lf 12953510041) (lf 68725987057741) (lf 3359035)) (node (lf 50031738724379) (lf 139100905971869) (lf 13282196226605859799080) (lf 3244397)) (node (lf 56628540153895) (lf 6241755211) (lf 132507057660081) (lf 128653330300956)) (node (lf 1450033) (lf 16443416787) (lf 139104060407996) (lf 136355146301546))) (node (node (lf 5301723143) (lf 33539064487979) (lf 139103322218709) (lf 3260741)) (node (lf 837755303000948874) (lf 178126521466952) (lf 130307900137643) (lf 3449251)) (node (lf 7046832169) (lf 1504246261309063238) (lf 2007157) (lf 138550679928886)) (node (lf 1466419) (lf 188021991850006) (lf 3195139) (lf 1466419))) (node (node (lf 12013756563) (lf 102816283967642) (lf 123709890961569) (lf 3277139)) (node (lf 2214780943) (lf 126457260597382) (lf 139104127639725) (lf 1490998)) (node (lf 102816082649227) (lf 12396644407632502292552) (lf 139104933028053) (lf 131954281152576)) (node (lf 102816619585683) (lf 136904298930329) (lf 3440927) (lf 102816619585683)))) (node (node (node (lf 11208351879) (lf 30239992635415) (lf 120410617757850) (lf 3506479)) (node (lf 83573018345606) (lf 106115557187741) (lf 1612345848116068390) (lf 3514795)) (node (lf 123708011454621) (lf 58829174300683) (lf 62129722695729) (lf 128653061865496)) (node (lf 8707709976289488486540) (lf 120410819158163) (lf 14020102025498824900700) (lf 128657893703776))) (node (node (lf 10403045515) (lf 16711606425) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 6107127819) (lf 9298023808193998979228) (lf 132506789159081) (lf 3457393)) (node (lf 56628540137479) (lf 7315628109) (lf 63228563054643) (lf 138548935098396)) (node (lf 62125695688745) (lf 14564368533) (lf 8658067577) (lf 138554572243056))) (node (node (lf 1204243) (lf 1414163272303001642) (lf 139103322218653) (lf 3211591)) (node (lf 51129505521691) (lf 14228750536) (lf 68727060930667) (lf 3391869)) (node (lf 1908905) (lf 14027448523) (lf 68727329415253) (lf 123157785346106)) (node (lf 63225475784723) (lf 6510288969) (lf 3326211) (lf 63225475784723))) (node (node (lf 954862087519248530) (lf 35738222026781) (lf 123709823778976) (lf 3408215)) (node (lf 157232310468630) (lf 7047028807) (lf 139104127393965) (lf 1785946)) (node (lf 1053937981860438154) (lf 123709085573321) (lf 1117027414004367540) (lf 119860592590926)) (node (lf 837769598330101906) (lf 51133398278219) (lf 3178789) (lf 837769598330101906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1637a81c10df5 0xb7a3e3c37106ad 0x1b942f947c98616 0x1f2e36b861a8be7) (w 0x1f363ce84a90f49 0x3fa3e7c6e50c8d 0x1da408987d18182 0x17a432747d38f32)) (q (w 0xb2c2f3864c8c9f 0x1b5c36a47d58bf6 0x1d7a324c6490faf 0x1b9430b47d98182) (w 0x1b5436b869a8c2f 0x1b562c684730d37 0x16223edc11308e5 0x3043b047dd8952))) (q (q (w 0x1b8c2de47df8f22 0x1f8636985eb8bd6 0x1a623f1c6e50da5 0x1b9437147e58dca) (w 0x1fa62de87e78d32 0x1b9431b47eb88e6 0x1aa62f286a88c6f 0x1f843ee47ed8942)) (q (w 0x1f8e3f1862c8fdf 0x1f223f8c7e10b15 0x1b9435e47c98682 0x17a42fe47f38dc6) (w 0x195436886b68bfb 0x6a2277c2d709de 0x185c35e47f58276 0x1fde0e082ca8c2f)))) (q (q (q (w 0x16f23f0c7e10b19 0x17ec2f387f98dda 0x187436085f88ff7 0x1ffe04b87d08ffb) (w 0x402400c27f0e71 0x59c0d548038182 0x201e0898700900b 0x32404c3e10fd5)) (q (w 0x1b64312480b83fa 0x49c0f585ff0c4b 0x203e14082c4901b 0x1682408c2190b05) (w 0x204e2df8563050a 0x20560df84b30a51 0x40a40bc7fd0201 0x83c0ff4819810a))) (q (q (w 0x64c0ca85b29037 0x18de31b8646903b 0x1f2240fc2b501d9 0x106c23e847f0766) (w 0x1b4432a4821883a 0x209616b86951047 0x15b42a8443f887e 0x1df414f876a904f)) (q (w 0x20ae120812e9053 0x20a415a82ab0eb1 0x20b625d85969053 0x1a72417c2ab04e1) (w 0x1936326869d8d3e 0x1bac335c6c10cd5 0x20ce12e82269063 0x19b241ac3850901))))) (q (q (q (q (w 0x20de30f866d8d3e 0x18c241cc2af025d 0x33400645e38bc6 0x1b94344483b8192) (w 0x20f62f3863c8d13 0x17d431cc6e10c71 0x20f641e8690907f 0x21063af82ab0f4d)) (q (w 0x210e3c785d10edd 0x196a344c6890db9 0x182416b88458bc2 0x21261bf82de908f) (w 0x11f4240845b08ae 0x212622388489097 0x11fa374c6e90b79 0xfbc16f845b06fa))) (q (q (w 0xb7a426c84b07ea 0xb4a427c45b08ae 0x214615985b70332 0x1072429c2471055) (w 0x1872194c4510652 0x192c0d688558bca 0x1db428c87408c97 0x215e1be82de8e83)) (q (w 0x1632316c6e50c59 0x75c13046498c92 0x216e2f3863290b3 0x105a42ec5fb044a) (w 0x217e224847f0f92 0x17dc340c6d70d01 0x19f2431c3d510c3 0x178c2fb467d8dca)))) (q (q (q (w 0x187436086ea90cb 0x219e0d6861d8b7a 0x19a2310c5e90c41 0x72416946698d02) (w 0xb7a435c2b310d3 0xf843aa486d88a2 0x1b8436f486f8e96 0x179e2f385fa90e3)) (q (w 0xb5a439c1c9025d 0x91c09748758ca6 0x49c2f0860890ef 0x18260e688728bc3) (w 0xb22439c2a104e1 0x5dc006464d8c9a 0x21ee197800c90f3 0x199a43ec56d0a9d))) (q (q (w 0x1b8434546678dca 0x165a43fc67f0dcb 0x19ac2fc48818ada 0x171c2e687a49107) (w 0x18c63e58630910b 0xacc3e5c1d105a5 0x22264318102910f 0x222e3d683930f21)) (q (w 0x2236140827f0e7d 0x16f416487cf0dc5 0x1d8413f87348f9f 0x1dbc1c98778911f) (w 0x224e254849e9123 0x1b41e180e300fd 0x38e243879e80db 0xf0e39980b50f1d)))))) (q (q (q (q (q (w 0x22563b080b30e69 0x17ec376c69f0dd9 0x225e3fd81028bf7 0x22143d085c90f79) (w 0xa6c0f7826e910b 0x17962f286be9133 0x1ccc3d384310f1d 0xa2c0b382628d7f)) (q (w 0x4a409682509137 0x9cc03b8202913b 0x1b5c362489f84de 0x228606881248d8b) (w 0x106c20f83430661 0x22960fb82709147 0x1e420a7c159029d 0x18ba453c7490276))) (q (q (w 0x9ba454c6c30dc2 0x1b4c2c748ab83ae 0x83c10a8270915b 0x22c60c8812e915f) (w 0x6ba459c647058d 0x64c0bf48b58c62 0x22e61388277116f 0x17fc45dc6d90ba5)) (q (w 0x5a445ec127000a 0x1b84361416982c6 0x22a645482228d87 0x1245fc167035d) (w 0x15122e9c5d50ba6 0x1f8c2c745d58ab2 0x1b8430c48c1844a 0x2316151812e9187)))) (q (q (q (w 0x18fa463c2110405 0x15642d145e98bd2 0x232609d84a08c7f 0x16c2465c43b0b3d) (w 0x9e42da48cd8aae 0x13cc2d848cf8aae 0x21b6226886c91a3 0x2332469c3bd0afd)) (q (w 0x9ca466c54109ba 0x1b0435848d58822 0x16c410d857e91af 0x78c13048d98b6e) (w 0x23760b384ce91b7 0x18bc46fc6e10d5d 0x238e10881fe91c3 0x140a472c2130405))) (q (q (w 0x17a412f45378a6e 0x185e30b81aa91cf 0x16da357c8c30d5d 0x1b6433048c38782) (w 0x23a62ac878c8cc3 0x2122475c2b3025d 0xa842da4849888a 0x23be0e0870691db)) (q (w 0x1692478c7c50e0d 0x160c2a748f389be 0x23de26f852a91eb 0xb7a353c6d70d4d) (w 0xa2c39646d7888e 0x23ee1dd82de91f3 0x94a47ec3f305bd 0x8642c048ff8252))))) (q (q (q (q (w 0x111436b49018b2e 0x24161f3858c9207 0x241e3b984870ee9 0x130a484c15b049d) (w 0x133a485c59702be 0x674281490d91ae 0x16c4488c5b5121f 0x245624b85289227)) (q (w 0x6aa1bfc37f10ad 0x5640a8485790aa 0xb4a48bc22d02a3 0x4b40ea8919842a) (w 0x22ec329491b8256 0x123a329c2d7000a 0x22f245dc5170a26 0x160a48ec1d903c2))) (q (q (w 0x24862d6891f8436 0x942491c8bb0a9d 0xb7a492c2d302b6 0x7e41164927870a) (w 0x12041a3847c9253 0xb6416e83fb1257 0x24be0fc8276925b 0x49a498c29d04e5)) (q (w 0xc2c23e4847908e 0xef42d8493388fe 0x24de28586fc926b 0x1934237493991e2) (w 0x24ee0ac812e8c9b 0x16d249ec3c10a99 0x57c2cb493f8892 0x107c1a1841a82bf)))) (q (q (q (w 0x250604380fe8687 0x18224a1c1f90aa9 0x1b842fa4945845e 0x25262ac87e0928f) (w 0x1b9a3f4c7e908dd 0x16f4203894b8dca 0xc5c18e8652929b 0x254641f8262929f)) (q (w 0xcc24a9c0b31282 0x255620d8417008e 0x255e11188650205 0xb1a4acc19d025d) (w 0x15fa4adc5c5052a 0xb1a4aec2130a96 0x11ea324c5cb0c92 0x257e16e82db070e))) (q (q (w 0x151a282c34b0a09 0x132a12ec4d104ba 0x251c345496189be 0x30420587d10d17) (w 0xb5c4118670928f 0xe2c329437786ee 0xfbc16f4823872a 0xfb447e43f587ea)) (q (w 0x249e1c1892691fb 0x258e18d80b50815 0x101c35886c10d1d 0x9ba358c31b09a2) (w 0x3fa360c2130436 0x109c20549658166 0x16f42fd810092cf 0x191433245fb80b2))))))) (q (q (q (q (q (q (w 0xc9600283250bbe 0x149a4b4c1f90a9d 0x1a12255c4ab06ea 0x88a42dc22310b6) (w 0x924097486590ca 0xf4c430810292d7 0x25c43180fe90c3 0x25b60bd892e90c7)) (q (w 0x1a124b7c36d08e5 0xf54376c5bd0dda 0x25ce37385bc92e3 0x1fa24bac43b0fd1) (w 0x1b843734977884e 0x1b862de86df8dbe 0x196c16b46e78b3e 0x25e611a812e8cb7))) (q (q (w 0x11b24bdc1211099 0x1a12371c6e30fca 0x1b7c2d246858d3e 0x25c4b847e58b7a) (w 0x25fe2f486ee92fb 0x18d24c0c5bd04ca 0x88c37786358ca2 0x1b7c2d046518b7a)) (q (w 0x3044c046df8b7a 0x261604b80fe9307 0x261e1a5834908f5 0x4ba3f9c7f30b79) (w 0x12a424d4989847a 0x2636107812e9317 0x165a32ac65505ad 0x15b42d8498f876e)))) (q (q (q (w 0x264e06082649323 0xc9a4cac0c10815 0x196416b49978066 0x155410985828cb3) (w 0x211430745838a9a 0x634277460f85ae 0x2116366856689df 0x253a371c6e30b79)) (q (w 0x266e1ca89998716 0x107a348c69f0d21 0x25fc2de499d81aa 0x267e04b822292ff) (w 0x9824d0c2dd070d 0x115c2d8497f92fe 0x26960e8812e9347 0x1f9e2de87e708e1))) (q (q (w 0x252c20449a7884e 0xa7c138494b8b7a 0x26ae42785b09353 0x1f1a4d6c2e906ad) (w 0x20c42de47c785d2 0x23c616088f09063 0x1f72490c3c11241 0x17443ed47dd8b8e)) (q (w 0x24e616089388fb7 0x257a40ac5c71029 0x1744326495f88b2 0x17762ee80048c9b) (w 0x122efc5df0009 0x176400245d78bae 0x162ed80048bb3 0x49a2edc5ff024d))))) (q (q (q (q (w 0x180c09345ff8c02 0x180e30281268c03 0xb5a093c607024d 0x1bbc2de42d78cae) (w 0x16f637585bc8c0b 0x1a822f7c69f0bdd 0x1b6432e46078db2 0x182e36c860a8caf)) (q (w 0x175a308c6d90c21 0x1b6c2ff45d78db6 0x176636885d88bff 0x1952300c6d10c01) (w 0x1aec33946558da2 0x1635d80048cbb 0xb5a301c6bb0c05 0x1a5c33c42d78d76))) (q (q (w 0x177634b85dc8ce7 0x18aa32cc6970cb1 0x19142ef462b8c8a 0x19161db895c8bbf) (w 0x203a29bc3490a6d 0x4244a946798b8a 0x1a7e2e189768d2f 0x1962350c5c3134d)) (q (w 0xd7235dc3e507ba 0x19ac20683d701f2 0x1ba42de86e50d02 0x15c409746d192e6) (w 0x1b6e18d89ac8db3 0x211a375c27f058d 0x5fa377c4ad095e 0x1d448b480f808a)))) (q (q (q (w 0x22dc13849538012 0x2c03c88b8916f 0x25de2f5864692bb 0x4ba4d3c7f30a55) (w 0x177431449ad83a6 0x26b60e889ac935f 0x2612334c66906b9 0xed449e49b1816a)) (q (w 0x153c1db8554927b 0x26d627d812e9367 0x177a488c9111345 0x268e0818095011e) (w 0x194a4dbc2930bc1 0x25ca4dcc2eb05c6 0x10c44b149bb8dca 0x26fe03d83a2937b))) (q (q (w 0x122c4e0c5df0d49 0x27164bb82ca9387 0x25024e3c5df0cf5 0xa842db49c9816a) (w 0x269e26f89a69397 0x106a4e6c38907a5 0x273e1e980ad0712 0x22de0fc88b7125d)) (q (w 0x3fa4e8c7fb1281 0xb4a4e9c7f90bce 0x25aa4eac1b704f2 0x25dc16349d78486) (w 0x276e29e85a293b3 0x277617582e3129d 0x12d2356c5df0d59 0x1a0a25ac5ff0d56)))))) (q (q (q (q (q (w 0x121c1e884cb11ae 0x1a0e1c9831b05d2 0x71e2ff8623038d 0x211a156c2ad025d) (w 0x211a275c4eb09d2 0xa7416944e789ce 0x1fcc293462383a2 0x2554298898e8d57)) (q (w 0x277e10a812e931f 0x10224f0c5771225 0x254a4f1c0b50862 0x75c138495380f6) (w 0x1b1434649e5815a 0x132c0c484f093cf 0x253618d894c93d3 0x1b8a4f5c0570ca5))) (q (q (w 0x178435c49ed86e2 0x24d61dd893493df 0x12cc2c549f191b2 0x27d626f859e93e7) (w 0xd724fbc23b025d 0x27e617583d50022 0xd5a4fdc5750a9d 0x177a4fec33b066e)) (q (w 0xd6c1ab80330022 0xf54032839a93ff 0xd141984a0187a2 0xbce179800c9407) (w 0x110632a86950881 0x1a561ad899706ad 0x149c296833f09dd 0xcdc26544ef8952)))) (q (q (q (w 0x15644fa4997867e 0x9dc154817e93eb 0x281e1508272940b 0x9ca504c0d104e1) (w 0x88a505c277118e 0x3341394a0d83ae 0x107403c83a4941f 0x284e493847e9423)) (q (w 0x216250ac3a5082d 0x216620d8551015a 0x1f3a50bc1c50cf1 0x2544a74a198502) (w 0x287617483d09437 0x257250fc38907a1 0x28861d2895d80f6 0x288e1388191101d))) (q (q (w 0x158427581c50589 0x28962d285a30ac6 0x289e1b584e90a4d 0x1072514c3150839) (w 0x2c03c8a2b8662 0x24ea516c955074a 0x233c1634a2f842a 0x220c1ac48cf8fc2)) (q (w 0x114c22782de9463 0x1a543308874889f 0x198627c85b088a7 0x816116820f0409) (w 0xf5a519c389082d 0xb7a51ac397011e 0x24021f8c3f907e2 0x105a1fcc2db0976))))) (q (q (q (q (w 0x9340974a119422 0x28e614082c6946f 0x16da51dc2810591 0xaa42db4a3d856a) (w 0xc344804a3f89ee 0x177c3324a4185b6 0x1a5402880571487 0x29161748a3506b6)) (q (w 0x291e2ed861102d9 0x292637486c50a81 0x32452c8a50019 0x4ac2c04a4b807e) (w 0x7dc00644c38986 0x29360f7812e8b03 0x1bb4527c3931439 0x29460af812e8ddb))) (q (q (w 0x3fa529c19d0b69 0xd1420b4a55810a 0xac41564a578696 0x29660fc8270855b) (w 0xc9a52dca1f0a99 0x13ec2d943279486 0xb7c27c89909487 0x15344df854e94bb)) (q (w 0xb5616a82f0937f 0x15042a3820b0ad5 0x298627b85b294bf 0x165a4f0c9e105bd) (w 0x86c1384a63861a 0x2996227841c8437 0xf4c1e8801905e1 0x299e32285b885e3)))) (q (q (q (w 0x20e234dc69b08dd 0x7142f048398566 0x4dc24e4a698386 0x25c0814a6b895e) (w 0x29be06a800c94db 0x19644224a7181a6 0x273604089cc908b 0x29ce3fc86910815)) (q (w 0x167c10683af1089 0x7f413b48458b4a 0x29de345810494eb 0x16a53cc62703d1) (w 0x151a53dc5d90bda 0xc0c24d4a7d83ae 0x2a060b584d094ff 0x2a0e16e84f911b1))) (q (q (w 0x16d42d88349121d 0x2a1616e8502921f 0x11cc2c785250595 0x17ac34e87d70c8e) (w 0x12a292c7f90dd2 0x66e07480eb0336 0xf42543c39307a5 0x202c1384a898726)) (q (w 0x21c1c988609517 0x20f641e826290c3 0x2a360f4862b0cb5 0xfcc4274a8f8416) (w 0x2a4e240847f1523 0x16d254ac08512ad 0x15d42d94a978aea 0x1ace33686b29533)))))))) (q (q (q (q (q (q (q (w 0x89254dc5e904c5 0x13ec4eb4a9d8c6a 0x2a861be88fc953f 0x752551c1990b65) (w 0x13aa552c12b025a 0x1022553c5630ac2 0x152426d4aa9816e 0x2aae14e89d68a93)) (q (w 0x1932556c17704e5 0x1692326c2950876 0x12cc2754aaf8516 0x19c4064ab18962) (w 0x231615388c49567 0x2ad605c80bd0bbd 0x176a55bc28f058d 0xb7a55cc1b9037a))) (q (q (w 0x49a55dc45d08b2 0x9da55ec1b9037a 0x16da55fc2730422 0x3441394ac188ae) (w 0xef41d9854c9587 0x2b1e1d983a2958b 0xc92564c2110b69 0xeec36b43258066)) (q (w 0x222604388888daf 0x293a565c93307f5 0x9ba334c2e90cd2 0x7f41384acd83ea) (w 0x2b462e887f8959f 0x2b4e0cb81990b6d 0x2b560fa85710a9d 0x2b5e139807704dd)))) (q (q (q (w 0x292a56cc0b50201 0x130c4854a4b80e2 0x180433144c39202 0x23dc0b386168c03) (w 0x2b6e10882be8c2f 0x84c0ff4add832e 0x4ba56fc5550a9a 0x5dc5054ae1832a)) (q (w 0x27064e0848c95c7 0x22f2572c1510409 0x1512573c13d026a 0x1b0c2a24ae983c6) (w 0x2bb631081a895d7 0x93a577c1e30441 0x2bc60af8215059e 0x9c2579c88d0df1))) (q (q (w 0xed420e4a05940a 0xe924cec99d074a 0x4ec3ce4af5876a 0x764142825e95ef) (w 0x120422c837e850b 0x13fc2db4af988fa 0xc1e18382f695f7 0x25a257ec4870a85)) (q (w 0x99c26d4aff8ada 0x103e2d885b3081e 0x107246ac5af11a9 0x135446a85b504d2) (w 0x26fc40d840f09a6 0x15b42a7854d00f6 0xaa42d9440f958a 0x206c107812f09ee))))) (q (q (q (q (w 0x153403d840f02be 0x1bf2207c56d0a9e 0xba41ad48d580b2 0x187630e81ae9603) (w 0x1d2a581c059112d 0x25c1e94af795ee 0x1fde2e787f6960b 0x11fc583c8070df5)) (q (w 0x2c2e02c83589613 0x2c363ad80b30e5d 0x2c3e3b280b30e71 0x11ba588c0b30e65) (w 0x26143a84b138876 0x2c5e04b8956962b 0xd7258cc37106b1 0x2c6e3c387ab05d2))) (q (q (w 0x181258ec1c10ed9 0x1643b648e791ce 0x18562ee8614963f 0x145c0a94b2182da) (w 0x14644aa4153836a 0x2c9643c82729647 0x2c9e2d983c10afd 0x2741164b298b6e)) (q (w 0x26cc4084b2b8292 0x1a6c2c648118a9e 0x2cb617487728d37 0x28fa597c21504dd) (w 0x2c9e15484f7164e 0xe8a598c2a9113d 0x230c2bf4b33876a 0xd2c28685029187)))) (q (q (q (w 0x20742da85b302fe 0x294e52985b0966b 0x12a59bc6450822 0x83c597404b869a) (w 0x56c0ac81b4869b 0x15f6461857c965f 0x230e21384290e7d 0x4ba59cc1710de9)) (q (w 0xac40974b3b845e 0x1a942454b3d85a6 0xc6c1ab4b3f8bc2 0x2cbe59781529683) (w 0x2d0e457820304e1 0x1e6a5a2c2351675 0x230e46187310876 0x1ec25a3c8e90f11))) (q (q (w 0x2d262ac855d0dde 0x2d2e38685590e11 0x2d362838509091d 0x16ca5a7c15b1161) (w 0xba43a34b518ada 0x2d56243874c96a7 0x5e41a5c34b0a05 0x9ba5abc5b50b66)) (q (w 0xb6c2314b59854a 0x230c35f4b5b85b2 0x16cc1a585b48d7f 0x230e1b884708697) (w 0x7045aec4a90a51 0x2d861558ac296bf 0x11ea06bc04701ad 0x213c2da4b63924e)))))) (q (q (q (q (q (w 0x2d9e070812496cb 0x106a5b4c31b0815 0x137c3554b6b81a2 0xadc2da46ab8b82) (w 0x2dbe0b384cc96db 0xb7a41bc8370359 0x1fb42de4b718972 0x2dc53947ed890e)) (q (w 0x1da41f3871294e7 0x1d541f3871096e7 0xf841f3871a96eb 0x1c941f187a496ef) (w 0xb6c4d04b7996ee 0x2dee18d87b89343 0x11ea5bec6bd0a4d 0xec0254b7f86ce))) (q (q (w 0xee07580f10b6e 0x12e16c83f51069 0x1d1a078c10914a9 0x208252ac75106e2) (w 0x13c2ef4b818896 0x66429b4b838cb6 0x28ee2e28a3a8a6f 0x18fa47bc5c111ed)) (q (w 0x1704479463f8b7e 0x272608489c891e7 0x230a55bc5bf156d 0x4b459348c38b9a) (w 0x2d7e2e38b5e964f 0x2c8a08bc1170c99 0x171c3f7464d8a26 0x25262df89488fdf)))) (q (q (q (w 0x27ca4f6c5cd13d9 0x156c5a449f38b8e 0x1fc62df87f09647 0x28605080090145) (w 0x289a051c5cd0955 0x171c4fa44ab8b82 0x289e0058ae293eb 0x185a50cc5c51431)) (q (w 0x171c27746178b82 0x2b8e0ca850289df 0x81247ac9b311e9 0x108420d4b498292) (w 0x2e1e243849c970b 0x127a5c4c50d0de9 0x1a94246449f85d2 0xb4c1588b449717))) (q (q (w 0x1e3417487b0971b 0x26261198988971f 0x2e463d884a90f85 0x24b423f88fb0901) (w 0x2e4e254870291f7 0x208a5cac60d0281 0x12a43db4b9785ce 0xaec2da4b998f52)) (q (w 0x2e764a287729737 0x13425cfc31b0819 0xc6c5184ba18636 0x1a242d140fd81fa) (w 0x3240064a3193c6 0x2e9603882709747 0x20425d3c80f04e1 0x15f45214ba983f2))))) (q (q (q (q (w 0x11242db4a4389f6 0x2eb614e8b449757 0x2ebe0da822904dd 0x2ec63df85590f75) (w 0x2ece39e84310f31 0x362320c6030c81 0x2ed656b8273008e 0x162a261c3c10985)) (q (w 0x144c3a74bb78952 0x2bc2ef4bb989be 0x34420e40af8162 0x9cc1538a4c8163) (w 0x7e41374bbb84ee 0x2efe0c88b44977b 0x292a5e0ca690cb5 0x8642a74a4b803a))) (q (q (w 0x5d45de8b269787 0x10441d14b27853a 0x2ca4542857e978b 0x2f1e10c8a858696) (w 0x2ca2209c4131769 0x107a5daca850332 0xe245c24bc9862a 0x16fc370863e970b)) (q (w 0x2ac41f285888dc3 0x2302275c5bf09d6 0x88a460c3e70116 0xa941384ab183c6) (w 0x86e10d89689797 0x2f363fc866d06b9 0x2b5a325c64b0589 0x4ec3a34bcf82e2)))) (q (q (q (w 0x59c37c4bd18f06 0x2f5609d870297a7 0x2cc3984bd78dee 0x2f6e080880317b3) (w 0x1e425eec1670e09 0xc6c3c74bdf890e 0x3045ec4be18f02 0x165c23a85b097b3)) (q (w 0x11d42bb892688eb 0x12ec4d544758a72 0x11d616684750b22 0x2f8e2c884bb16c9) (w 0x14ce16885330901 0x14cc16984790a71 0x2f8c2d985930b6e 0x16a45b1447588ea))) (q (q (w 0x13e447e85970aee 0xb3c241453388ea 0x12ec29a8b65109e 0x13e447e85330b22) (w 0x2384110447588ea 0x251a299c13b16de 0x121c29948e18636 0xa84137453383c6)) (q (w 0x1c441f18860928f 0x2c5c430c7490e96 0x2d9458b875296cb 0x38413888d503ae) (w 0x11d4125823908c2 0x41c2bb8b8916a2 0x14e41a3850b0c46 0x74415985b30b22))))))) (q (q (q (q (q (q (w 0x492230ca9f13ae 0x275c31184750496 0x1d4a230c46108aa 0x2b9c112475390c2) (w 0x7940ed85e30ec2 0x40c4ab85f703c6 0x1e5c470878890c3 0x25c43087b50ece)) (q (w 0x67c0c0802d0ea6 0x49446a845501ca 0x10840d08b510306 0x142428582d3020e) (w 0x11d412582390a0e 0x2a7c4eb82b303a2 0xacc2db84611712 0x1f9a072ca9f13ae))) (q (q (w 0x17243f541818b92 0x118605a872a833f 0x1c4223ac0870e25 0x1c023a9c097010e) (w 0x4ec57748618222 0x137418a84ce91c3 0x2d962f38802953f 0x194a576caed0c09)) (q (w 0xbec03483a90676 0x2f9602c835c97c7 0x25c1124be785d2 0x2fae05980f097d3) (w 0x2ef25f6c1f513f5 0x43c1634bef82ea 0x2fce0f0822697e3 0x2ba25fac0590f01)))) (q (q (q (w 0xc6c3d44ae98726 0x2fde1ad835905d2 0x2fe647787c50eed 0x20143a7813b0f51) (w 0x137c5b74bfb835a 0x2ffe22e83f497fb 0x300614e81731779 0xa5421885c51461)) (q (w 0x28de1228a369463 0x5fa601c1f90aa1 0x23fa602c8bb09b2 0x20f420548ff825a) (w 0x301e2198658907b 0x1bba4dbc28f136d 0x10cc32d4c09886e 0xfac4b74c0b886e))) (q (q (w 0x301e21b8c0692df 0x512606c6a30915 0x6a60d481ab0026 0x303e2c5859d0a51) (w 0x30462ed860b0351 0x50a24ec13b0939 0x1332609c5db0c16 0x2f42e94c1591ae)) (q (w 0x2a6e54d8604982f 0xe8a60cc11313b1 0x102a60dc5551366 0x2082263c5a5098e) (w 0x6d2410c44b023e 0x20fc0824c1d8262 0x24c2e94c1f84c6 0x308e1be83f49843))))) (q (q (q (q (w 0x258a5e0c3731781 0xd241fa4c258d16 0x30a61bf847a984f 0x15aa615c4291551) (w 0xfb423e456b8756 0x2de43f04c2d9426 0x30c62b685b4985f 0x2eda619c5a90b2d)) (q (w 0x7844c04c358b8e 0x3e41134c378172 0x4cc45e4c39835e 0x2f41448c390272) (w 0xa1461b898104be 0x18142f486350c42 0x305e05c8c16850b 0x23f2610c08d1841))) (q (q (w 0x59c4734c37888e 0x30ee47e883491cf 0x11741bf88fd0901 0x117447e445988b2) (w 0x151a22ec47f0902 0x12242b5c5430ad6 0x176c2f086070d9e 0x15402785dc987b)) (q (w 0x7fe03d81fe987f 0x11fc23e8c2713e1 0x213c23e4c278892 0x310e2c9847c9883) (w 0x311628784930949 0x3042623c7fd0355 0x301c55e4c1182ce 0x312e0b3825e9893)))) (q (q (q (w 0x313610c82150b65 0x32627c4870a8d 0x7c44fd409b8136 0x163c1d7856883e3) (w 0x27bc27843af8b16 0x314619c84f093df 0x314e19c86b909e1 0x31564b988df09a1)) (q (w 0x1644014c57890e 0x237618d88dc98b3 0x16dc2bb84d31421 0xe4c2ea44d3927e) (w 0x7b64d781ec98b7 0x26be3e184270f31 0x283a62ec3930a89 0x64c15f4a0f82ee))) (q (q (w 0x31a62fc27104ee 0x6ba063c5d90be2 0x1bd22f8c1030ffa 0x19c0f647fd82f2) (w 0x318604b86f683db 0x1bfa631c2e106c9 0x21944c24c65884e 0xa5a634c09718cf)) (q (w 0x190610482978c82 0x31a635c2e91191 0x1bca636c05100ae 0xf843854c6f9362) (w 0xf843f44c7188de 0x1bcc21d870c98e7 0xdc43834c7198e2 0x182437a4c758dfa)))))) (q (q (q (q (q (w 0x31de1e6835a8c13 0x1e8243cc8790de9 0x1640814c798b82 0x1f3a63ec08718f7) (w 0x15b44df4c7f8382 0x1a441e584089903 0x29462b68a509907 0x1bea3f9c7f30a59)) (q (w 0x219a642c7010ba2 0x1545c148678276 0x2b641cc83a7066a 0xc042fe84090816) (w 0x1f9c30287e90dca 0x2e0e05a842912e6 0x321e38384f30e09 0x10842da85570fc1))) (q (q (w 0x2e0c39b4c898fd2 0xf843f047b58f6a 0x1fe464189d29917 0x10041e94c838fd2) (w 0x1fe43f489d30d0a 0x2e9e5d3826e8803 0x280a646cc750fd5 0x1c3226bc04909ae)) (q (w 0xa543df4a0398ca 0x174c35a4c658e72 0x324632c8abc991f 0x196a649cc2515b1) (w 0x21d221ac439086a 0x3046414c9587d2 0x325e06089d29907 0x20de09d88371601)))) (q (q (q (w 0x2802501ca0308dd 0x59c54d4a0185f6 0x322613c8c889933 0x306260bcc171571) (w 0x23746434c899912 0x25c3a44c8789ba 0x327613c89d89937 0x102a64fc0bb0ca5)) (q (w 0x1f9c3728ca1866a 0x362651c42512e6 0x2f2a652c0070012 0x302a5e5c12f149a) (w 0x30437c4ca7936e 0x32ae06087429953 0x3062656c4271905 0x7044e24c198ba2))) (q (q (w 0x22d645a8226995f 0xdea63fc5cf18fd 0x1bd21bdc6550ce2 0x27404d467191aa) (w 0x127e09d849e8137 0x1e1a658c1f504e1 0x1faa659c78509be 0x1e4a65ac3df06da)) (q (w 0x206a65bc7b9084e 0x32e62a6854f00f6 0x89a65dc8290e59 0x12da65ec26f03ae) (w 0xe3432944b78d5a 0xc641b6813d071b 0x28d43f683d1063e 0xba41f08be71602))))) (q (q (q (q (w 0x1ba434085bd0cd6 0x1d640b389828d5b 0xf524c1c1d703f2 0x163a5cbc3d3172e) (w 0x177c211865b095a 0x2e5c07b808f0fd2 0x1b4c1f08055009e 0x2e5e37486810bd6)) (q (w 0x1fa423680f51941 0x1a643728b97084a 0x2e5e1f085eb12e6 0x264a5f3c10d0e59) (w 0x10a4396499382ce 0x32fe21489629943 0xe4c54380f30811 0x2fc190840c9983))) (q (q (w 0x1d8c65f872a8643 0x330e09d8be8997f 0x290a356c0590d59 0x178c6614a438566) (w 0x331e46a8804998b 0x1eda664c0b30201 0x332e3dc87b301ca 0x1bca5eecbdd0df1)) (q (w 0xabc1a54ccd821a 0x25d43794ccf825a 0x170c3df4cd18e1a 0x59c3d94cd38b9a) (w 0x185c3834cd58eca 0x235437c87050e1a 0x335e401876a8c2f 0x1bca66cc0590eb5)))) (q (q (q (w 0x205c0d54cdb8166 0x337666d86f8902f 0x1bfa66fc623025d 0x2044e94c6f98de) (w 0x44c088871499c3 0xf8c043840099c7 0x339608886f08803 0x1c3a673c0b313a5)) (q (w 0x1eaa674c111021a 0xff45014ceb85d2 0x33b64a086f09407 0x33be38b8b0d1281) (w 0x1c9a678c43b0e79 0x17f407f4cf387c6 0x33c667887c299eb 0x1cfc3c6805915b1))) (q (q (w 0x33e61f1871c99ef 0x169267dccb30f19 0x273a67ec78d1966 0x273e37489d30d02) (w 0x1fa40888421010e 0x1dfa67fc3e30222 0x10040438cff1606 0x1f5c2c74d018222)) (q (w 0x1e44681c6e90952 0x145467f87990f2a 0x4442008d010a16 0x290a67fc23907c6) (w 0x2d345d44a43825a 0x341614e8bee9a03 0x1faa00ec01d1251 0x335c3cd4d0786e2))))))))) (q (q (q (q (q (q (q (q (w 0x1dac060879a99af 0x342e65486fe9a13 0x128c2474d0d81fe 0x2d2e5a587e09a1f) (w 0x34463b581670f71 0x344e07084111949 0xd2a456c5eb1159 0xacc5304aa39546)) (q (w 0x13fc1db895494c3 0x34562da85b70afe 0xacc27b857d14c1 0x13640f889788afb) (w 0xa845de851b1a0a 0xb4c689800c9a0b 0x166c5be4d139396 0x12a43f789ed0bd6))) (q (q (w 0x1e46894b7d86e2 0x250c1388191032a 0xa840fc8c01177a 0x344e0cc81d49803) (w 0x345e39580b50eb9 0x1eec3d98bb115f9 0x346e11b86f09a33 0x346a68ec4df0dcd)) (q (w 0xf8c3874cff99fe 0x1f2e15887ca9a37 0x1d4a5fcc1a117f1 0x3945214d1f843a) (w 0x15f6096857c9487 0x86a039c0731749 0x170c465421b83de 0x2d762e38b5c9197)))) (q (q (q (w 0x1b52488c4571221 0x104c13946d58b92 0x28962e78a248827 0x24424b7c5c912dd) (w 0xc2c52049118ae6 0x29062e589c48617 0x2e0a4d3c5c1134d 0x34643d54b83821a)) (q (w 0xb745154ba58f7a 0x28ae45183a5076a 0x25e268cc19102fd 0x137c3cf4d21910e) (w 0x1e3c5f086689a47 0x33fc38046698f02 0x349e1f386f09a4b 0x4845a5c70b1696))) (q (q (w 0x24841384d299a4a 0x1be460189cf03f2 0x1a141e983890dfe 0xb3c13849218ff2) (w 0x1c2a4e7c47503f2 0x2cc4e789211a4e 0x179c67680ad016a 0x47c09087f90de6)) (q (w 0x24860838d291a4a 0x2b824e7c3e70e4d 0x2ca4694ca07046a 0x33746764d2b8542) (w 0x34a2696c7f90bce 0x1fe42f38ced015a 0xa841178b29045e 0x34940908921020e))))) (q (q (q (q (w 0x349408f81211a5a 0x343c1164ced820e 0x112406c80711802 0x1140bf81951396) (w 0xa840fc8bbd04e2 0x34b2600c1a11a5a 0x141c28785111a0a 0x349408f81211802)) (q (w 0x248408381a119da 0x300604389649243 0x24825bfc42116fd 0xe1c47d49218472) (w 0x26ec5544ced925a 0x8bc4d24d058726 0xc4447d4d0f85a6 0x1bca188c4810a72))) (q (q (w 0x284247dc6e10862 0x2b0a3e4c47f0f92 0x4244b24ac3853e 0x34a61fa84809a4b) (w 0x34b637881090de5 0x34be23e83ef1425 0x8e45a5c2371695 0x2a1c17487909a63)) (q (w 0x29344a34d3387aa 0x2ca45da84f715c2 0x12cc2548c109a6b 0x22b43cf855d10aa) (w 0x60c2be8c2f0b7a 0x1e843af812f16f2 0x16d2608c7a50f46 0x2a8a69bc47d11a6)))) (q (q (q (w 0x4bc2be84570afe 0x8dc0db8c111a6e 0xb4c69a821d19fe 0x34c4490822f046a) (w 0x348469882351072 0x8e44908d31045e 0x2efe5df8bbc9823 0x133c0d483350c1d)) (q (w 0x158426f816711ee 0x2e4425984a90962 0x17ac35e88ad0fc2 0x16f442a897311be) (w 0x1c9c1b389a68353 0x6a41ec83e70902 0x137c48a8bfc8c1f 0x2bb430787c30f5e))) (q (q (w 0x237c2f586bd02ce 0xf9c681460f92e6 0x1edc38f87a9122b 0x204c59f460f8c1e) (w 0x204e26f8bfd102a 0x17ac36e86bd0e1a 0x205624a897311be 0x87430787050e16)) (q (w 0x22b2307c6f90e0e 0x1bc41f38b3f9726 0x143c3838d318e16 0x14ec59d81830c1e) (w 0x8dc5df8701036e 0x304411a892105a6 0x27341164bbf99fe 0x343c5df49cd8aa6)))))) (q (q (q (q (q (w 0x1d7a5dfc921046a 0x1eca687c79f11ce 0x2efa69ac76511ce 0x2eb437c4d37859a) (w 0x20540d44d39977e 0x183c3d2879f16ee 0x60c29d8cff043a 0x2eb469c82351676)) (q (w 0x24845df82371822 0x335458782628353 0x9e459d82b10352 0x34e44b98639046a) (w 0x204a0d4cbbf175a 0x1af43788705122a 0x25cc46f85eb0dba 0x204e21e8aae8c1f))) (q (q (w 0x239c131820b1565 0x1ee46888727120a 0x6fc0dd870b0c1e 0x8dc13c853b043a) (w 0x25cc31c85eb0da6 0x183e6088bbf175a 0x19c45681571019 0x98c0c183e70ac6)) (q (w 0x34d40978721120a 0x183c3de87bf19aa 0x25cc36986390352 0x14ec10e8d390bd6) (w 0x8dc11a891904f2 0x2efc4908d37175a 0x1f3445641a99822 0x8dc698460f96ee)))) (q (q (q (w 0x196240ac1a90a1e 0x29ca48ac127087a 0x10f42e9839b063a 0x211c04180890ce6) (w 0xf541e881270bb6 0x12bc25685630ac2 0x1ce445687e10d02 0xac41f382e90dd2)) (q (w 0x1c843d587870306 0x1ef43df8765025e 0x6a42878511102a 0x246411a8237175a) (w 0x304429d89211a6e 0x24f423e4083977e 0x2732044c48f158a 0x75c2ab8aed0262))) (q (q (w 0x2ddc6878c2f02ce 0x1ba434087a50f3e 0xc4404489268353 0x30442838b3b033a) (w 0x8dc0418921046a 0x2a6a044cbbf059a 0x22b40ab85631566 0x6a461781670306)) (q (w 0x1e7c0978b771a1e 0x123c04487a50f4e 0x9e429d8cff043a 0x141c11a8d01177e) (w 0x8bc69c8c110106 0xf9c38f4089846e 0x20c28480888353 0x2ef445882d28107))))) (q (q (q (q (w 0x8d437c822f0542 0x22649080831822 0x212c1ec87e10e15 0x2a8c2ab81a10a36) (w 0x20c67f82d30e02 0x215466342cd9242 0x6a43f043118b7a 0xb3428a83110f6e)) (q (w 0x155c0db82370112 0x20c49082d31546 0x20c117823511d6 0x1c2c48286f08113) (w 0x29842ab85eb0da6 0x11fa166c1a103aa 0x8dc16643118892 0x20c044892105a6))) (q (q (w 0x8bc11a88eb046a 0x20c1178d210106 0x73437a40839242 0x1e7c334879c8113) (w 0x228413942cd8f46 0xf843af443d82e2 0x1e8e0028a788cd3 0x250240ac3e70e39)) (q (w 0x339a450c721161e 0x1c943b4873d010e 0x23ae28986f49163 0x262a490c5170de9) (w 0x1c8c4b28487079a 0x1c8e0d483e70e1e 0x27363908b0f13a1 0x1c3a4e8c0831711)))) (q (q (q (w 0x29ce5b983e70516 0x2e3253ccccd0e01 0x20c37a4945928a 0x1bd445d8ba89537) (w 0x2cee5bc8b3e9567 0x15840c18c090fd1 0x1eac09787a10ac6 0x22b43f08b3b0f7e)) (q (w 0x2cfe3858b79020e 0x29cc3558b7f11e5 0x12a40d489cf07b2 0x300439a41a99a06) (w 0x1cf24e7c7610e3a 0x29ce39287691802 0x179c4e788a10352 0x47c2f587f90dba))) (q (q (w 0x8bc11b8235167e 0x20c55986f50a26 0x1caa59fcb4b020e 0x25d63b5875f12ea) (w 0x2cfa5bbc3e10f4d 0x2cfe04186f50a2e 0x301c0978183024d 0x158c25984b10fd2)) (q (w 0x8d4617858f0c1e 0x2de42f586d3045e 0xdc428c878a96ff 0x1bd45bf87a50fd6) (w 0x1ec25bfcb790106 0x2de45bf87c31a06 0x1fac28c8c7496ff 0x20c37a8b7f0f42))))))) (q (q (q (q (q (q (w 0x183c3d24b7f96f2 0x340c5ce8b3c8c1f 0x2de4160822f046a 0x1bd43078ce90e16) (w 0x1c1c5bf8b3f0106 0x2abc0c189148c1f 0x1d8439a8aa7025e 0x12cc25885630ac2)) (q (w 0x8d42c7858d1a06 0x17ac36e86d3045e 0x24565a580831566 0x24cc42c83b307f5) (w 0x10845d9855708fa 0x137c1458aaf0b42 0x21663b487b70e7a 0x216448a81a91029))) (q (q (w 0x17ac36e8b3f0a26 0x2acc37a89730c72 0x21663078b4b0106 0x21643e181a90f61) (w 0x1bd42f586dd0a26 0x183c5a580831566 0x2cfc04186f5128a 0x1bbc27288128353)) (q (w 0x163c2b185610306 0x8bc11a8905025e 0x17ac36e86d30e72 0x1ecc3b287ab0f7e) (w 0x20c55986f50a26 0x1ef439083e71696 0xac443441838352 0x1bd44a281828353)))) (q (q (q (w 0x145c11b8b3f0106 0x20e4e880830dea 0x3f20c1c1090e65 0x2cc13040fd816a) (w 0x199c5fb87988c1f 0x11cc2ab86990daa 0x38437e8c750b6a 0x2de421e8125059a)) (q (w 0x3452092c04d020e 0x49408f80d90892 0x2f3c5d7803f0a32 0x2ca40978d2b15c2) (w 0xb441178237046a 0xfe54d80830542 0xfc169822f1769 0x20c54d85130542))) (q (q (w 0x27ec0b88978807f 0x144c0fc8bbd091e 0xa8454d850d007e 0x218438d403f8106) (w 0xb363918b72824b 0x22845398d03139d 0x1c2c59d8706887b 0x273c166843c8ccf)) (q (w 0x199c08f88a114e6 0x1ba42f386a7046e 0xb36083803f0ff2 0x20c166857d1689) (w 0x1ef41f087a0859b 0x15f669388b0887b 0x1fbc174855714b5 0x199e45889cf19de))))) (q (q (q (q (w 0x1b560838c8d0e01 0x2de2334c6690ed1 0x199a11bc6d5046e 0x27343fc85e70d0a) (w 0x48408f848f020e 0xb342898519046e 0x4842be803f1536 0x41c28c8237023e)) (q (w 0x25e201fca9b007e 0xfc1178a9b10d6 0x16da01fc9d10106 0xad423f82d30a6e) (w 0x145c54d408388be 0x86c47a403f807e 0x86e0fc896d091e 0x318a0a8c1511251))) (q (q (w 0x1194583422f86ce 0x26dc55e87ce846f 0xb363f48c0b180e 0x15f6116807b0409) (w 0x1072333c0cf14c9 0x1244b48c1b0b5a 0x25b41388277091e 0x9cc1548bca8dab)) (q (w 0x204e01f86fa8e47 0x2f2a36ac1f90da9 0x1b52391c72302e6 0x2e0c3d646d58016) (w 0x340a42cc7350f22 0x1dba430c70307c2 0x22863f488699942 0x2f9a458c42918e5)))) (q (q (q (w 0x44c3b649058226 0x251622a841a922b 0x22924b4c1130ee5 0x2e7c3b6496d8556) (w 0x8da4bcc7750ede 0x21843834237807e 0x273613c8c1890c3 0x16a4e7c17704e6)) (q (w 0x176432d85ed196a 0x2746008808f0bbe 0x1552430c8610e15 0x86a4fdc1fb0742) (w 0x9ec0f546d58daa 0xf41e280ee83d7 0x9cc13882130afe 0x280c21082ab0b6a))) (q (q (w 0xf62f586990fd2 0x1cba077c2e90f11 0x10a439d86ad0a16 0x21643da83e10fd2) (w 0x22c439643c58dea 0xfc28383c5139e 0xb9c32943c58daa 0x2a1c5448095011e)) (q (w 0xf141f0803c8853 0x1dfa01ec6d510c2 0x273c37a86ad0a16 0x1e4443085070f26) (w 0xfc3b786d50f2e 0x1afc639403d807a 0x119400681f7140a 0xbec2ae8a8c878b)))))) (q (q (q (q (q (w 0xf4402f8a490a8e 0x1ec400684870726 0x108c2128cb70f82 0x1a143f4819f0d3e) (w 0xf8437486c50ff2 0xe4c62746ad843a 0xf144b686ac8d7f 0x2184283803d04aa)) (q (w 0x1de44a4877c878b 0xb2c0c582c68d5b 0x191c21287c11646 0x1fa434f88ad0fc2) (w 0xf12356c6ad0bd6 0x5fa1e2c8610a1a 0x9dc0c9850d0a0e 0x21841e281f904e2))) (q (q (w 0x1eb201ec6ff007a 0x3be54383d501de 0xf162858ae50102 0xf1236acb971005) (w 0xf843fc86850016 0x208a1e2c861007a 0xf541e982ef05f6 0x218239dca870f5a)) (q (w 0x274440147b58a0e 0x179c21487670f83 0x109421187f90d0a 0x10a60d0802d0fd2) (w 0x1cec21487c10ec1 0x179c3428423084a 0xb43fc87e9033e 0xf1401e83e10342)))) (q (q (q (w 0x10a65cb8cd6878b 0x9e449c8c870b6d 0x1cee38288e7100a 0x1be23e0c9830ee9) (w 0x1bd43fc85e70daa 0x27e406186529007 0x1e0c4c08cb50636 0x59c60d850b03ae)) (q (w 0x2c40187610f52 0x1a14336848f005a 0x1fa421284230ff2 0x21841e286f507c2) (w 0x1ed4430850d007a 0x292417d8a8e805b 0x1a141c98a890a8e 0x109437486c50ff2))) (q (q (w 0x87423784730846 0x121c02f85eb0d32 0x119433487610ec6 0x1b52061c767001a) (w 0x30c37a87f90bce 0x10321e2c03d005a 0x174c17880c5063e 0x6417d88750cae)) (q (w 0x1ea402f8a871512 0xf1400687ad1116 0x30c3fc86910d0a 0x10942118473005a) (w 0xf42f5869908de 0x10a43d8403d87c2 0x7ec4a985548187 0xb401e848f001a))))) (q (q (q (q (w 0xc842e9402d8f6a 0x3162868860807b 0x2802016c6ff005a 0x6f455e82cd0ce6) (w 0x1fa450c8433156e 0x17ac32383e10fd6 0x233a0fdc7f90d0a 0x2672166c5eb0c8e)) (q (w 0x2292178c0490016 0xbc413943c5955a 0x204c0168c9d114a 0x28ec55b8c4885e3) (w 0xf4a214c7610f62 0x254c57246578102 0x84e1098ac88ce7 0x106c1c486570ce5))) (q (q (w 0x1a1401687e90842 0x14341f082f10ff2 0x86c00642f190c2 0xba42148b2c8437) (w 0x1db40fd875a8853 0xbec214887b171e 0x1fac323868507a2 0xff42f587f90fd2)) (q (w 0x1db20fdc6f507c2 0x3140fd4429965a 0x10741c483a10436 0xbc429d803f0836) (w 0x108463940c5805a 0x10a2062c0c503f7 0xf4420e832f059a 0xe2401f87f90d0a)))) (q (q (q (w 0xe841f0800d0836 0xb417880c50836 0x25243cd402d83f6 0xfc1f086ad0f2e) (w 0x1df421d872c818b 0x86e0678cd083f7 0x191c0fd888d058d 0x11942f589750fd2)) (q (w 0x29c410d800d0196 0xb401f80c507c2 0xbc664488a0818b 0xb401f800d019a) (w 0xfc1784657818a 0x31401686570192 0x3160168a7107c2 0x2b92178c50d122d))) (q (q (w 0x195e28680ad19c2 0x195c03b8071122d 0x218428680c5005a 0x195e03c83a2818b) (w 0xb40fc89431366 0x1be2339c48f018a 0x147428588d50e76 0x306c0eb87c10dea)) (q (w 0x188434f848f0186 0x25cc46f86050bfa 0x1bd437f87e90842 0x155c64540c387c2) (w 0x30c03b80790aa6 0x218401f850d091e 0x30e33980c5005a 0x19ce03b80790aa9)))))))) (q (q (q (q (q (q (q (w 0x1a7e0618a6f0059 0x86e1f0821b0019 0xbc43228b371735 0x105c1c483d30102) (w 0x10840068047019e 0xf8437487e90d02 0xb4061821b03e2 0x123c062803f10c2)) (q (w 0x31424786730d3e 0x1bc2016c7b5005a 0x8dc01640478232 0xe32061c70b005b) (w 0x47c04140c5872e 0x112c08f847e8107 0x86e08787168233 0x8de16c84f51355))) (q (q (w 0x2812178c17704ed 0x3544ce438d83ee 0x35420e43978016 0x20fc07d432b8656) (w 0x1cbc3ad8b0d1136 0xdf4488837e81f7 0x130c485437d8702 0xb741ce89548987)) (q (w 0x1ab61f387168d3f 0x23ca36ac1150de5 0xf042a9473b852a 0xd041984553876a) (w 0x1eb6481869e8ecf 0x1fe055821700fd 0x1c3210bc6d50de1 0x42c37947b58b7e)))) (q (q (q (w 0x200e06084088f83 0x492409c7d10d16 0x24543c0412599ca 0x1e7c089877490b3) (w 0x2236089876e90f7 0x1c5244dc9d511e5 0x20f2450c72d0212 0x229618d80b70516)) (q (w 0x1c0244dc89b11ed 0x1a2c5b44047808e 0x187609d861c9163 0x1c02446c88d0f1d) (w 0x6dc16948cf8b86 0x34742c386aa922b 0x8922c3c37113da 0x1a245b446ab826e))) (q (q (w 0x47c22e468991e6 0x25b669187a0922f 0x25d63bf83710f29 0x260e12081a910ed) (w 0xc6c4b0499d8236 0x274662c878e939f 0x27563b685cb0f15 0x27e63cc85cb0edd)) (q (w 0x24143b8810b0e65 0x280642e80fe920b 0xb12023c0470df5 0x20fc1324a038382) (w 0x1ac60b386b0907f 0x286638385c70e15 0x29da51dc1d10a71 0x280252dc8030182))))) (q (q (q (q (w 0x20043bb4a65810a 0x1ee46128cf69003 0x2282537c78d0e7e 0x17143864217842e) (w 0x278c39748a18df6 0xc6c4f1873694e7 0x1c1a53bc40714e6 0x283c5454a8d8b82)) (q (w 0x22c645881009517 0x283e5078ba31515 0x1e343c28cb30999 0x25b64b687a69517) (w 0x2a3e3d5813b0ea1 0x2a6e6698c790f4d 0x22c242ec85d18f5 0x172c3854aa780b2))) (q (q (w 0x21442e4aad8df6 0x2ace3e086fa955f 0xd2a564c1130f49 0x2492572c2a1113a) (w 0x1145de4b239236 0x2d1c3c5404594b2 0x2cde4dd89bc965b 0x14e259dcb4d0a99)) (q (w 0x2cf616889d709fa 0x13459fc5fd0205 0x2841e980250d0e 0x2cf4127815d0ea6) (w 0x41c47e832b001a 0x206c0a7892708fe 0xfdc1ec8595041e 0x53e1f9850b05ea)))) (q (q (q (w 0x53a127c85b07a5 0x17f463e414f8a1a 0x284c1e881070d0e 0x1c9c5c7878d10b7) (w 0x216c3b64b3d8b8a 0x8e459e84290e2a 0x142c28686f5029e 0x153c4df807b0a12)) (q (w 0xf6459d8389169a 0x53e1f98a5d07ee 0x28ea42dc13b1169 0x164c0a744fd89fa) (w 0x1b6636c89be829f 0x29420a7c14f16c5 0xfb423d48b5842a 0xfb42cb8531029e))) (q (q (w 0x53e384814f0ade 0xf5a298c9090a71 0x2d344df456f85d2 0x24262b684570892) (w 0x1bda51dcb170e8d 0x1d3252ec8d512ae 0x2c5c3884b3b962e 0x15540eb8a5c8e23)) (q (w 0xa2c3b04a5d8ea6 0x3ec3c24b178e6a 0x2e3c2d38b1705d2 0x17dc438868107ae) (w 0x152c13781030bea 0x13745708a5d0712 0x14243a9853911aa 0x1bd42858507169a)))))) (q (q (q (q (q (w 0x143408382cf05a2 0x924210844b106a 0x155c11c824b070a 0x228425d85970ae2) (w 0x3ee384814f1212 0x4bc2d3c11f0f95 0x15c412480fb16b6 0x242445084bb0b2e)) (q (w 0x1caa07dc709029e 0x1d743ad87631926 0xd1c2c884fc8ae3 0x26fc36c85a708c6) (w 0x3ec5a6893d1206 0x53c48488a10492 0x164c4df40fb8e12 0x3ec1f68709169a))) (q (q (w 0x53c07d83f30dae 0x30dc1fc890281f7 0x53e07d853b01ca 0x2d8c23d82dd131d) (w 0x14e21a3c5070a16 0xe0c3e4859505a2 0xfb45088a2d068a 0x142c283814f068e)) (q (w 0x2cea0a7c0fb0a76 0xfe63a6876103c6 0x1c743b086970e69 0x1dfc1c98a7288c7) (w 0x2c043c844fd8f1a 0x1e4424f87488b4f 0x29bc1c98a76893f 0x236c11c87488d2f)))) (q (q (q (w 0x300414585f50c72 0x394398879b0e32 0x47c09080fb17b2 0x118236bc14f020e) (w 0x1cd2230c0ff0fa2 0x13f45c782e913c6 0xf5c28587cb8726 0x17d42fb86e50d02)) (q (w 0x3941c9850908c2 0x41c08f80fb029e 0x53c36b875c9213 0x242411c87528daf) (w 0x2f4236bc1210dae 0x215433581af06b6 0x1a9c34b849e9213 0x40c2fa85f70dca))) (q (q (w 0x2c043e58790893f 0x2f44372866b1212 0x40c2f885f50bf2 0x127c5e846978ea6) (w 0x165423d84210be2 0x1a5c1b38539094e 0x5d4284850b11aa 0x41c0b0812f15c2)) (q (w 0xb3c44f875301f6 0x1bd4124824305a2 0x8e40a780e5023e 0x48407d853b0dae) (w 0x90c44f414f8a1a 0x2a34386449f8542 0x127c0b889d68b2b 0x1a5e02c835a893f))))) (q (q (q (q (w 0x1b5e1b4842508e1 0x2eea3e5c42111e5 0x311c081490981a2 0x1c005809e931f) (w 0xea4034865293c7 0x29be32782ca94bb 0x1b8e2e483e10dc5 0x2aa539c7fb0209)) (q (w 0x2892036c47d00da 0x18142f5864f0dba 0x2602055c5c50502 0x29345ac4a7782ce) (w 0x2a1c3b74a8d825e 0x2cee1c48c02962f 0x1c60fb807104ed 0x1f2a59ec6e50819))) (q (q (w 0x155c59d47cb84f2 0x29640c98a2e9677 0x54a517c929125e 0x2b6e56d8add0252) (w 0x3c25a3c3931295 0x2cc634468b8d16 0x1a145444b4b83c6 0x30405a8cba96b3)) (q (w 0x2dce1b3835696b7 0x27225bfc3930819 0x121c3db49c98bfa 0x2e36626812e9707) (w 0x1dca5cbcc8f09e1 0x1dd25cdc79d0ba2 0x227a5cec79f0ba2 0x16442d94ba3869a)))) (q (q (q (w 0x1d2c2e88744975b 0x110e4128442975f 0x142c2e7c5cf0e0d 0x172c3ba48258df6) (w 0x1241cb4bb38f6e 0x23f45d9404982fe 0x23f44ea417f990a 0x1eba1cbcc85104a)) (q (w 0x32143b985cb11fa 0x2eee49a8a12976b 0x2ed25a6cb4d1589 0x27c426e86830a12) (w 0x1c240bf839707b2 0x141c4aa89f9169a 0x20941dd82dd0766 0x5fe64283ed1142))) (q (q (w 0xe5e0c7818904c5 0x101a1ddc4491459 0x137437289f10842 0x293c34183930cfe) (w 0x2ed41dd89f90636 0x275464283d91142 0x2a0a33fcbb3104a 0x142433f468388b6)) (q (w 0x5fc45086830a0e 0x23f40bfcc850e12 0x164c330467f990a 0x5fc450867f08b6) (w 0x78c127417f990a 0x14ec07d8aac849f 0x1bea0bfcc8502fe 0x5fe0bf85cf8b9e))))))) (q (q (q (q (q (q (w 0x3102298c5a90a61 0x16442984661906a 0x15e40bf892716c6 0x1022298c8a10aee) (w 0x75c056854513ce 0x19c628686708cff 0xd1a4eac5cf104a 0x14e21a3cc850892)) (q (w 0x1240be49e79866 0x5fc1a388a08093 0x2fda0becaad0b9e 0x15dc2fc88d10cd6) (w 0x11ec5b18a6d06ce 0x27545cd87910e9a 0x22840bf823d02fa 0x1ca21a3caad0b9e))) (q (q (w 0x2ebc05a847d023a 0x29b40808c9b0ea6 0x8f40be89d50206 0x2e724fccaad02fe) (w 0x11ec28388430636 0x19ac580835d06ce 0x5fc17489f90bf2 0xd1c2e7817d13aa)) (q (w 0x210a1a3c5cf0a12 0x17e43358bf70a62 0x14e43a983670206 0x57c2d4815b049a) (w 0x8f425e89d50a0e 0x2ab40be83470a12 0x57e450817f0b9e 0x57c0838661160e)))) (q (q (q (w 0x57e2e7817f1142 0x173c0bf86611141 0x1ac21a3cb07020e 0xfe437c84870726) (w 0x48c37a823f1662 0x108422f81910396 0x20d45b189e70a12 0x5fc16d84bb070a)) (q (w 0x3ec29d834713aa 0x22840968aad190a 0x32a445841cb8b9e 0x275442785b70552) (w 0x228427d8c85068e 0x2d8a0e5c1cb0b9e 0x10841fcc5b10aee 0x2ab4642817f0396))) (q (q (w 0x72e2e788a109f6 0x21545988bfb0ec5 0x1bd42fc8123047e 0x143456c81b70322) (w 0x12ec284873713ce 0x117c42789270a0e 0x14ec1a389d508ae 0x19840968aad01f6)) (q (w 0x5fc2e78c850396 0x228427d83f91142 0x173c5568c8502fe 0x15dc4ef85ba8397) (w 0x15e42cb434796c6 0x11ec1a38535025e 0x16a441682de868f 0xd1c22b845b171a))))) (q (q (q (q (w 0x2ab40af8c850396 0x57e450817f0b9e 0x5fe23d836706b1 0x22c42fc84210cd6) (w 0x1bfa0e5c31b0202 0x1bf20afc17d02be 0x1c120afc15f104a 0xe4c204417d900a)) (q (w 0xfe65ec86f8868f 0xf5a25dc86d0b69 0x1bac39944bd8726 0x14c60af87710ebe) (w 0x14d61f3808707a5 0x274a2e7c5c10f19 0x43c4a046b1821e 0x20b634283d6904b))) (q (q (w 0xa9c163810b0e5d 0xf3c1ae483584f2 0x25ca1e7c66d020a 0x22861c9884395d6) (w 0x10ac2068321193d 0xbac17186e5085a 0xc6c3688973129a 0x16408243218726)) (q (w 0x4141aa83d69283 0x24342de49d5881a 0x12c55d8d2e921b 0x279e213846e93bf) (w 0x1b7a4fcc29f04e5 0xd2a36fc4df0b82 0x80a527c2790aae 0x2d445d14aad80f6)))) (q (q (q (w 0x11ca575c1910332 0x15dc1bf4b4d86e2 0xd2a5c6c47b0b6a 0x16ca5cdc12d0af2) (w 0x12d2360c2a50d82 0x4744ef44b582ae 0x2e7631189d693bf 0xd3445784f3101d)) (q (w 0xc6c486434d989a 0x40c04980ae901f 0x19cc5e240af8202 0x195a457c2710aaa) (w 0x25e21dac3b50822 0xe4c5cf46579122 0x1d243a3874f1123 0x25e64c58772921b))) (q (q (w 0x196a5d7c5190de9 0x1b6a5d9c3db07be 0xdac32d46db9062 0x62c25a4bb586de) (w 0x2d3e5a782d2896b 0x10ee2e1843b0fcd 0x11e442784770625 0x2efe174897088f3)) (q (w 0x1b9a3f2c2810fc9 0x19141384bc58ab2 0x112415088ed0836 0x105c06b841a9797) (w 0x13dc2a48a6081af 0x1bae08586ea8a93 0x1cda5e8c15f12e5 0xf525f3c7b90862)))))) (q (q (q (q (q (w 0x1d925fdca891936 0x1dc2600c7950182 0x16bc2824c0399c6 0x78c4c04505833a) (w 0xf5c1d3839a8b5f 0xec42b3498187aa 0x1b7414087e50b42 0x9ec2ed45678bd6)) (q (w 0x194407c8c2104c2 0x57c30285e9123a 0x14402b87e58582 0xb040af89c49813) (w 0x34c4ae88a29823 0x47423f495d8016 0x83c5a74c2588be 0x30ce63a8700985f))) (q (q (w 0x1e0a61bc371134d 0x1dfc3c487850d7e 0x1e74088871c9883 0x38e071879c988f) (w 0x1a043f48b8507a5 0x70447b4b858dd2 0x12f617484bc91ef 0x212e4258aa11525)) (q (w 0x2bee22d82a915f5 0x1e4a624c8d50205 0x1fe23cbc79715fa 0xe4c3cb4c4f82be) (w 0x34cc3bf47978a8a 0x1ddc63282c898c7 0x2c7658e878698cb 0x220e63d888317c9)))) (q (q (q (w 0x32639c55d02d1 0x172434d4c7580e6 0x2d965b287f88d37 0x3fa63cc239007d) (w 0x32163fc85e719ba 0x2a8a643c5e71a19 0x173c3c34c898ada 0x31e650c8c788b9f)) (q (w 0x15e46674c8b8472 0x1c32646c12f0af3 0x16fc38548cf919e 0x142c6454c938e1a) (w 0x327666486f29917 0x1c0223ac10308ea 0x32863858c9f8b92 0x1e2a645cc8b0df9))) (q (q (w 0x112406c4cb38b7e 0x32d6649803e81b3 0x24a265bc8af0b6d 0x72010c0230042) (w 0x64c039401d803e 0xf9c324401f80e2 0x7c60289428047 0x7e005807100ea)) (q (w 0x19cc45d84a302a1 0x2400f822d145e 0x2354325401f83f2 0x1db45de81c104f2) (w 0x123c28884d90f0e 0x57c45d84a30dea 0x8b409889371916 0xf8c08b407183f2))))) (q (q (q (q (w 0x1bec378870d0de6 0xdfc039cbf90e02 0x136c28d811786ca 0x2ea411f8c1b082a) (w 0x9ac15482a7033a 0x250c4d98a2f003e 0x52c00e80210dea 0x5642a78219025e)) (q (w 0x1ca0c9c1f9045a 0xd945d4837f047e 0xed406884150b6e 0x7e44a189b31836) (w 0x2b8428d801d0042 0x4bc0c98bbd17de 0x564517801f0296 0x7e42a78219045a))) (q (q (w 0x28c439740738dea 0xaa43bf876d0f1a 0x11406680d50a2a 0x1cc0068151025e) (w 0x28bc00f89371916 0x250c1c4822d02b2 0x1c42a782190aae 0x28c43c6407383f2)) (q (w 0x29c439782a90efe 0x1d045de812f1076 0x6840d881490a32 0xe242ab821900e6) (w 0x56403889430a9e 0x7e4645822d145e 0x17cc323883480e3 0x1db4397810b01fe)))) (q (q (q (w 0xa9c62f80ad02be 0x322c09682a903f2 0x329420a811680e7 0x7e44d98021003a) (w 0x27c07fc48f1286 0x1bd42478ba9047e 0x1cc28c85110a2a 0xa9c62f8081003e)) (q (w 0x322c09682a903f2 0x4bc11d809e80e7 0x24dc0388073003e 0x2cec29a409f842a) (w 0x191c1f3867d0c92 0x8f408782c50f16 0x1db409787170382 0x45e645815f0f0e))) (q (q (w 0x2de467a868707a5 0x85c1b2823d06fe 0xe240688415025e 0x250c4d98c1b015a) (w 0x144428a848f116e 0x7e464586f5022e 0x740108007003e 0x43c011878a8043)) (q (w 0x4bc38b8557047a 0x68428c89230e82 0x27c04e82150042 0x7e4645827900e6) (w 0x860388081126e 0x14643a086b10e2d 0x204645815f0342 0x31d404e8a59015a)))))))))) (q (q (q (q (q (q (w 0x8e0388021008a 0x23d426a89b3196d 0x4a411e8ba7180a 0x2ef402281f90256) (w 0x94c6028bc280e7 0x34460d409f91fe 0x7e428a80ff091e 0x209207fc09d003e)) (q (w 0x1c5c0e0810f0faa 0x2d4407f87870eda 0x8cc0978bef032a 0x8c37a8073013e) (w 0x2ef40568c75013a 0x1c40108a59008a 0x322c0af81f9126e 0x1de435f876e8043))) (q (q (w 0xeea011c7750ee6 0x1c622488fd171a 0x2a0c4aa83b71459 0x27e0968b3080e7) (w 0x2eca07fcae30a06 0x15dc25d411793fe 0xf84237412b85b6 0x5461748a1e8297)) (q (w 0x1f220a4c1490de9 0x21b20c9c47d077a 0xaac50441b18972 0xede2b6854c84a7) (w 0x24420a7c14f02bd 0x170c58943bd85ba 0x11462288a82882b 0x279a251c5c51471)))) (q (q (q (w 0x17345a644b98b86 0xb62e4802c8977 0xe3226ac4311149 0x4b41a6438d8016) (w 0x13660cb8aea869b 0x100207fc0ff0a01 0x173c67e44018222 0x17162e08d1c8a03)) (q (w 0x31922a9c553115d 0x17345be45cf82be 0x14962e885248c93 0x161a2e8c5c7181d) (w 0x172c16645878b92 0xb040af82c8859b 0xb62c2802c8593 0x2f122e5c5c71a05))) (q (q (w 0x1734683464b8b7e 0x1a1e17083d68cfb 0x1542358c4a91181 0xa8413888ed076a) (w 0x1a6e1f0869a8e83 0x15ba178c0d505e1 0x4c0f6456f812e 0x2fa44cf828d005e)) (q (w 0x18d41638a6d130a 0x2d3a0f6c64f0bfa 0x6ba3bcc2410236 0x11f23e4c4cf0d5e) (w 0x14bc23d47d5823e 0xeec03983b30b62 0x1614228844912aa 0x2dca039cc8b069e))))) (q (q (q (q (w 0x327c01f452f862a 0x11243da48358e16 0x20ee3858835007e 0x2bec4a3864512a9) (w 0xd3c0978ae1164e 0x272c47688351916 0x2852452ccb51076 0x15ec44c857509ae)) (q (w 0x272c4768c8b069e 0x15ec11a88a48af7 0x20d465a8bcb01a6 0x27ec54142359076) (w 0x1c2a06bc0d712aa 0x32d463c850700e6 0xba438e4073906a 0x1a04385853507a2))) (q (q (w 0xf6402c84750bee 0x1a7c2868b630dea 0x123c06b838900e6 0x8d463c85090a0e) (w 0xd3c0838121023e 0x20ec41a8cb51916 0xecc283895480e7 0x35e1888a130706)) (q (w 0x20ec65a88511689 0x47c379407380e6 0x1bcc4e48604846b 0x2b6411a43838de2) (w 0xe0c37f4235820e 0x20d408f812100e6 0x1e644de87b68707 0x15ee3da87c30e7a)))) (q (q (q (w 0x1bfa3dac3931025 0x10bc1bd483b80e6 0x17d4372896301fa 0x22241c582e30e0a) (w 0x322c1f380870a6a 0x17dc34085c7020e 0x20ec11a84650de2 0x47c37988350242)) (q (w 0x141c50c40fd906a 0x169a07ec0fd05c7 0x3f4385437b97ee 0x3f43fd823481fb) (w 0x1ce03986ff106a 0x286207ec2af152d 0x1bd41c182358a1a 0x1ce645807300b2))) (q (q (w 0x1cc5a288871925 0x1daa01fc03f1432 0x1ce2039c7690b7e 0x1da2157c73d0b8e) (w 0x1c021c1c7650b8e 0x51c37a438b8b9a 0x169e0da851a828f 0x346a01fc239007d)) (q (w 0x8e63f58cf30876 0x222a3fdc2e91105 0x1e5e42186c30f2e 0x313a41ac31b0dfd) (w 0x60c38d483b8bce 0x2143a4418399d2 0xaac50748838e32 0x1dfc060875a9113)))))) (q (q (q (q (w 0x22660608b9e9117 0x22965ec895117b5 0x22be5ed8d170201 0x206245bcb7b0f35) (w 0x542e9481980b2 0x23fe18c88749183 0x244661889591321 0x1e843d287cd0b15)) (q (w 0x19f43de4951910a 0x1e7a4acc78b0f4a 0x258e3c78781154e 0x676618819d1321) (w 0x1e32359c6b306b1 0x1643c349c9884e 0x28262f388ae93cf 0x1dfa507c57516d9))) (q (q (w 0xdc467d49c99392 0x107a50ac52d0a52 0x49250fc41d15ea 0xcbc3334a318482) (w 0x28e667587868ccf 0x1db2538c0970e99 0x1d92541c77706e2 0xcdc2294a9786e2)) (q (w 0x1e403b882688a7 0x2c145a98a70954f 0x302a570c3d307a2 0x11be237847306da) (w 0x10fa571c0d11701 0x2134696443f867e 0x2bd6435885295d7 0x2c4e22f8d2d1566)))) (q (q (q (w 0x20ae559882b1a59 0x1bdc38188370df9 0x20de46a8ab3007e 0x20da593c3670901) (w 0xacc1fa8b27122a 0x2acc37a82471056 0x116c22f8d2d15d6 0x310c2dd482b9626)) (q (w 0x116c22b8b70906f 0x24565a8870888b7 0x2eb2575c1970332 0x1bda589c1970332) (w 0x2aa434686c515d2 0x2ba2554c6ff0726 0x1ca404581e31152 0x2aa4454c70f0e62))) (w 0x108412585970aae 0x2c4c569844908be 0xaa9807e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(14,1094477526070321287),(15,133603213631635),(16,133603213631566),(17,916148777717380262760439873586),(22,1035928528602734689),(29,76472675504789026187223188),(30,117580801586356887660675078),(31,1581239),(34,1094478076094898315),(35,123158188458017),(36,8929278094396429271211),(37,1085491218744606873),(54,557138306314228841378277933192),(56,5132066197012082912977442389459132),(57,1135043458022514746),(63,534854175943384603354314457224),(65,1139539363686260893),(68,106114751733806),(77,100615582834826),(79,9335142475223409205418),(80,12215058583),(81,13577312604388663763017),(85,37783396483980339681173563),(87,15090724712026558668814),(88,990912328102273181),(97,9150620989088540393569),(98,4243124977508542398470),(99,27202970889757340920266758),(107,626470505961059946005140193440),(108,76472860120839754557309066),(113,8634112177563386011744),(114,139104932995265),(119,103372086837123639960862742),(120,1288059731944095769),(125,1121528813466951794),(126,1139544311153041589),(127,73148867591322213893497014),(139,6774564994888830606675161727033362),(140,1013430326641827997),(146,15033630753),(147,222104838832168),(149,1139547609620979900),(163,100616656707630),(164,100616522227758),(165,12987084355170791555104),(167,1121528813467213953),(168,1540347077950373967),(169,55012618834602977764950150),(175,1572993),(180,32340684347767820887670790),(190,11142887295272188502030),(191,100953607963565375965708302),(192,544988887400448032),(193,123155772538913),(201,9039994590937327820960),(205,66498447071048940483936394),(206,1139547611231649965),(207,544988887132012576),(212,869290946961080477),(216,9335174025712856965339),(227,4132304886632685076520),(229,557138303620693416452831789070),(245,757653760826863226768471777298),(246,1072094763853517400867317481501),(248,1139544311555612853),(253,9298023790046486437952),(255,950361788171845811),(258,8929061901822569136274),(265,139102986346675),(267,105563586494497),(269,927825091357057057),(279,932356183070220359),(282,16644432001),(283,1139544861915750605),(284,76168082704490154001301536),(295,4243147498804342087702),(297,1139531114798792861),(302,7505387856700126030729720984199195),(322,38690238179429178918953002),(331,37478951172067865624117276),(342,106115557032093),(343,1117024659453255708),(356,1441187618913386528),(358,9335043359741414219808),(362,12027736546106740891654),(363,220457719136328),(369,16644923521),(376,986391134678147211),(377,1040442028197036170),(387,126458401448070),(389,1135044011537080521),(392,1139534415481405600),(400,4722929496052166516815),(402,32039412254177976394047494),(403,32039854976035745423245318),(404,1139531116141191322),(405,990912328303599755),(417,120410617782426),(419,1558308699163549722),(421,9335151511563211866284),(422,1139543209426722990),(443,3542153209056389070920),(445,100953940049995798590119950),(446,9335147004664445804751),(447,123709286916303),(449,1117024661466521658),(453,15033442417),(454,76473192009125538680750227),(459,1414190210337841178),(471,931043344366755122988932988980),(474,14832787611),(475,1139547611231699154),(477,626470808524578760987007107276),(478,9335147007963584798933),(481,1008926173768187931),(482,6936818045462168944774),(487,129667846065121345598078990),(504,136903761952921),(506,123709622419609),(508,119859250954267),(512,70375254482969),(519,9335174031210683580598),(521,8154375214670621786268),(522,12987070831177165439005),(532,1035941176878358592),(538,1837521980522823709),(541,563003285104230429),(542,1117024664016519257),(543,32946770778245046251094044),(544,37480131907821365445066780),(545,37480242601796606584487964),(551,121510733349021),(552,9335169527061702992077),(553,55497418989722276008234279252146061382),(556,9187491980133442781341),(557,9335174025712856998109),(558,1121520016233332893),(560,10552375365460568571926),(561,69520097519281709097910314),(567,1010265462251925877840346210336),(570,10552375365464662212622),(572,76473118393306922014220424),(590,13208337187768711438383),(591,76473745659151227903459503),(593,1441220604597854240),(597,13577366650333038239821),(602,33853797224871844402069553),(603,297139463225581012236298698758),(604,12987070831177367224352),(605,12987016787981637378080),(606,12618090917005437296662),(609,623997044361407791259945992392),(611,63145347830456800377835441619514777626),(617,626472924439956031062761234620),(618,37782879876059936313393181),(619,130305953980587),(620,9335174000420800831661),(627,309517956997911143298609086504),(629,7626495532557135621407211329585192),(631,61147003124512628533347499552801423432),(638,104581381537576552160452686),(640,940910601039015841510602686524),(642,130307833176253),(658,4464621025927824416800),(663,1504317188130594886),(664,96722330575308749361905696),(665,34760602292582298973298735),(666,188024609194009),(667,130307833077937),(676,626471110792823555704424341674),(681,8966135554847280685234),(691,7545373322991838050063339166851124),(693,921139219441970303187357696050),(695,1540287702913114167),(696,4746623651378161906564458566909966),(700,9335174029561348759733),(701,856730678662757894598180216911),(702,8929174493463661822102),(704,842273747645841542),(705,9298276039463033012434),(707,37783396483988587696324687),(714,16913399937),(723,594281949503860099956365115534),(727,4722884429266077171738),(734,3473536),(738,563013732679901276),(741,66528037625944),(743,792357796324581029851909455904),(744,931042135330241528719900909616),(745,213856219643910),(746,13651153631026661179442),(747,216055242899462),(748,218254266155014),(749,213308745809960),(750,222652312666118),(751,224851335921670),(752,224853617901608),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,3383424),(759,3514649),(760,1734183115005916004366),(761,3383583),(765,576504186167099418),(766,3547423),(767,216057524879400),(768,181972664418344),(769,220455571390504),(770,3539072),(771,3187043),(772,106114953125934),(773,3186983),(775,1414163272303001629),(776,3186987),(778,164378196393990),(779,623994323983012606578899943471),(782,4722830383870988599310),(784,3547439),(785,1085473625619144864),(786,3186995),(789,3350835),(790,3383607),(792,2548015),(794,3547447),(795,2629947),(796,3416379),(799,14020088512500852293692),(800,37478951172067315868303388),(802,136355885244595),(804,37783396483986388673036367),(805,563016481593196636),(806,990912328639283375),(807,3547457),(808,70372435574806),(809,3099395317538511470598),(810,218258695880776),(811,856727655831627959772683698202),(812,222656742391880),(813,224306009833544),(814,3285329),(816,1139543211977146528),(819,986402131270672523),(820,1117015865373171770),(821,3481935),(822,3514703),(824,16174923791),(825,133605830647955),(828,1441220604597854256),(830,508960090113040416),(831,54105149440898290397438034),(832,3449175),(833,9335169527061703041229),(834,3514711),(835,188029843685398),(836,309519165923766794971609792538),(837,1562779309213696025),(840,3514715),(842,827043686533867342118183862342),(843,1504246261309030447),(845,544999333096554528),(846,3514721),(847,8966171583096624423118),(848,563003285842821152),(851,3449191),(852,3481959),(853,1396172513025007638),(854,927825094242934862),(855,2973999),(856,38690090848697357735084057),(857,1634850650502807566),(861,222659225526348),(863,13651108587333000847410),(864,1139540460647653546),(865,3416435),(866,3449203),(872,4722776355521014874182),(874,85766269313049),(875,106390194929469433955590176),(876,75264598406563865749192872),(877,4722848424660730249295),(879,563013732679901244),(880,563016481593065532),(881,66526963794000),(882,3416411),(883,576529479565672540),(884,3440768),(885,1441222253865295901),(886,4722884453457749278799),(887,36573880323514957748928556),(904,6715299417463575478286),(913,9334894775043940892811),(925,114852565058373786924490781),(928,9335151513209727836338),(937,12215058455),(947,1053957225595887754),(956,869298093652418713),(971,8458364038432407622423863372963890),(977,17531416866987303042629638),(982,73450877631245545411035336),(986,4243165518150653706262),(992,10469515297),(994,105564794134577),(995,12322934004627232383050),(996,32644945066118975328665614),(997,14020520895449146466411),(998,9150621011627119288416),(999,576496490458251296),(1000,1288079525166710806),(1001,708176663915671775896394014742),(1002,1013430876934512797),(1003,3449209),(1004,1008908577555570715),(1005,1585320401054597185),(1006,13872496542763753201752),(1007,1035947773545725979),(1008,70376865300568),(1009,3088695),(1010,160950038792278780000107315206),(1011,576514084792041504),(1012,576514084792107040),(1013,576514084523606048),(1014,4722884455657577693222),(1015,544999334170386520),(1016,68727597858920),(1017,576522881690370096),(1018,11142297321521979711530),(1019,1441214007527989280),(1020,3506304),(1021,3800385104239814508566),(1022,129205167022126),(1023,1288079525166899232),(1024,8855301932278463569979),(1025,1558296054712647739),(1026,11142315338119512449038),(1027,15032918049),(1028,576527279267119136),(1029,1094477525801844870),(1030,34456378341592113233592338),(1031,4722852930459380867114),(1032,1135043461848514738),(1033,3394610782212584636438),(1034,1035911485299933273),(1035,1771099123350495248398),(1036,10551893424772149936153),(1037,102266796662930),(1038,139104596893867),(1039,76472675527300427052957836),(1040,1013430325634900122),(1041,3357681261970483920902),(1042,157234525061145),(1043,1139547611231568050),(1044,851266649557827642),(1045,9335088452921218826273),(1046,235850747658262),(1047,1139513522008596634),(1048,2744448),(1049,93693927983656080322551830),(1050,119853948723275),(1051,76473745632147224539922592),(1052,139101174472872),(1053,2351296),(1054,27808651491857247890653210),(1055,1292565532004139034),(1056,8264992611671437213754),(1057,576524531696025650),(1058,63140926257734053179022696360545189960),(1059,3099395317540793450536),(1060,1013431426891784399),(1061,1139547610023583904),(1062,1139534414675706009),(1063,139103322218696),(1064,1139531664957218976),(1065,12953419929),(1066,3481903),(1067,1914056233065988110),(1068,1008919579114192929),(1069,31131869222130632009891854),(1070,2914833287466688184342),(1071,76472860111866094232944800),(1072,1117024664419303521),(1073,396355253806825498),(1074,157783609982998),(1075,4722830383871055749134),(1076,8043645193034236928064),(1077,1139516820342284448),(1078,139103053766856),(1079,1117015865104736310),(1080,3416445),(1081,1139516821147631770),(1082,213310893555784),(1083,106114953085081),(1084,842267148361449518),(1085,1053965470992777249),(1086,1139547611231699122),(1087,2842967),(1088,1139547611231748312),(1089,981884784526180375),(1090,136355549806721),(1091,1139543209829310624),(1092,9335146978822566682758),(1093,981897980947316763),(1094,1008926176184057889),(1095,8486340029205837258813),(1096,12765664871794136965146),(1097,13208413754460270542886),(1098,1035930179346415643),(1099,70370891841550),(1100,12765628834200420999227),(1101,7708226831593123118503808989888592),(1102,136351657074840),(1103,8929070911221921120426),(1104,576524531696099378),(1105,8634062630277010899082),(1106,65892212823396703455674382),(1107,8486484158686758821927),(1108,539796869009287027403600125980),(1109,103366643761203),(1110,70376865202264),(1111,10552519497145680920590),(1112,32342160285471891928596494),(1113,1855553419583389728),(1114,9335174031209408209068),(1115,9298212975317508284491),(1116,8633918497494601515146),(1117,1859759),(1118,1918659564040838266886),(1119,11142315338119445266446),(1120,1751939288917991434),(1121,12987016787981905813536),(1122,103916399558813),(1123,1089975025887764626),(1124,13208332681418425950255),(1125,14020088509751603503133),(1126,111834973357709642949214290),(1127,16913268865),(1128,1139544862318485724),(1129,1117027414004408500),(1130,13824811023),(1131,3481963),(1132,9335169527061367455956),(1133,11585073225236054728730),(1134,109411771653779054783848495),(1135,3416427),(1136,11437499296285878313007),(1137,851282596369686674),(1138,1103514961828012178),(1139,4722848401019082522671),(1140,9298086821201158496334),(1141,1925166),(1142,1139544860908855483),(1143,131945757810735),(1144,131953072807985),(1145,14020088508102268911676),(1146,9298276039463032750258),(1147,111225787599529898595065903),(1148,7084252354570109820987),(1149,5755947167478973161532),(1150,136904298930380),(1151,14315155332543531278408),(1152,9298280542513307254996),(1153,123709890977992),(1154,123158188490785),(1155,8634112159971199967296),(1156,8080516178031825715357),(1157,9187577558973267247304),(1158,856725237389638863760793190426),(1159,9335151511563212128465),(1160,9335174031209676570792),(1161,9335151511563212128460),(1162,1139547610761625714),(1163,1121520016233603229),(1164,106115020226720),(1165,1080970025589129376),(1166,17833685210871661313736710),(1167,1135043461982617789),(1168,1892398),(1169,134156727500975),(1170,74960522106096258303393944),(1171,132506252378321),(1172,1094477526070509718),(1173,123709555318944),(1174,1117016416404635800),(1175,1094477526070542490),(1176,869297544030929050),(1177,123709823721632),(1178,139104060383445),(1179,1974350),(1180,95662746640433),(1181,12081004711),(1182,133605831188693),(1183,1139544861244612796),(1184,1288072927291588630),(1185,1094498968359362743),(1186,1139531116342124698),(1187,1139516821147631786),(1188,68727597850712),(1189,576511335945879578),(1190,4722848418613416312911),(1191,27506161805062804009533446),(1192,113648177709826071799431264),(1193,1035943925054292115),(1194,8634067138824709456076),(1195,247725469443735566),(1196,74962256262181963698995232),(1197,1441220604597633053),(1198,8634062628076712738963),(1199,8855450584058294812829),(1200,13356005721448725102666),(1201,4746638510286148389518614882156570),(1202,1288061931168702486),(1203,12765709902292852490266),(1204,1035933474257379361),(1205,136902151143596),(1206,9298240005718076661856),(1207,12987052816778052313120),(1208,70374650331158),(1209,3408000),(1210,8855419053355559501905),(1211,2629760),(1212,886434588447054839993682411584),(1213,1139534414675976345),(1214,70374650331191),(1215,576493741612089370),(1216,103375628089504462335557650),(1217,869290946088640665),(1218,157233854021658),(1219,130307229155533),(1220,16711606444),(1221,13208413754460270772294),(1222,12013895848),(1223,1771099123350495215630),(1224,1139547611231781084),(1225,11585037213481465954351),(1226,1558296054712582203),(1227,1630361895557636173),(1228,27506124911574656590430214),(1229,3357681263619953197062),(1230,106114617417881),(1231,20804198450),(1232,131955691233486),(1233,1842129479904903178),(1234,1085473625149415592),(1235,563012083009585200),(1236,869297544366366874),(1237,1139544861982859464),(1238,132504104632497),(1239,9298276025712023183453),(1240,1288079524898275357),(1241,133605831123122),(1242,1139543212782157992),(1243,1842040971433844776),(1244,3099408830539973672970),(1245,2842752),(1246,12765709907790410670109),(1247,1099011914909565140),(1248,4206335084793312657414),(1249,4206317070394803175430),(1250,70373106647072),(1251,186368428949510),(1252,9298140911124588765262),(1253,1139540462862344379),(1254,12684369985),(1255,109412398870107956041179215),(1256,708169410360348741612343779360),(1257,70370891874326),(1258,856757880895007683837864132630),(1259,16711688364),(1260,70373106745376),(1261,940873120095320660024565923891),(1262,3357685767219580559378),(1263,132506251927705),(1264,76473745650166570851860680),(1265,10201784459),(1266,103366642786331),(1267,1080977167783157775),(1268,7383693401798483610300883088785451),(1269,25390357139784014084825098),(1270,508960090381549647),(1271,37480832969660159670714408),(1272,9335169527061367455961),(1273,1693419988130340905),(1274,114852565094406983399596124),(1275,100617394946201),(1276,869297543829495962),(1277,1094498968963309715),(1278,1504253408134668358),(1279,123624987840968476690931730),(1280,247718872374001686),(1281,11806492730053185994799),(1282,76473192009122789901680778),(1283,1139516821147566234),(1284,15828288302226612682766),(1285,8929066404872709161106),(1286,170436315242518),(1287,1139544311152943261),(1288,1089992070801293514),(1289,1085491220020101280),(1290,61149599567608198992587028488545640496),(1291,11806479219254303875113),(1292,16644964481),(1293,27506161805062804009574418),(1294,1540287703315791951),(1295,1089991519904153746),(1296,8929278090550621724846),(1297,70729097265498520244568235),(1298,7708107968796173888456230609363004),(1299,8929066404873044705419),(1300,120960977158219),(1301,73148646149313139567640714),(1302,73148646153823889913397452),(1303,1094477526070411414),(1304,123158255804449),(1305,120960977551443),(1306,188024206442515),(1307,16711516313),(1308,1080990368231456839),(1309,7600878256384825884686),(1310,1139540462862344349),(1311,1139539913106481325),(1312,66524815949856),(1313,1139543762806513837),(1314,6937411063155642406598052764311628),(1315,17531343052985563827470346),(1316,576524531696156754),(1317,10403111055),(1318,842273747646120104),(1319,9335133493862006169661),(1320,9335174031209408135340),(1321,139104597278893),(1322,8855364996965891448886),(1323,130306826453197),(1324,1094478076094898330),(1325,3394610782212584554510),(1326,28110587807869520008265734),(1327,921139219441970303187357958226),(1328,1139544861915488429),(1329,1121530462131069129),(1330,247718872374001689),(1331,76473708738656327737770163),(1332,1842034374364004401),(1333,13208413748962376736809),(1334,157233854021646),(1335,1950129011758071840),(1336,126456051843095),(1337,70370489188366),(1338,1094477525197996179),(1339,4722848400468722704410),(1340,15033663521),(1341,2877899250978160459782),(1342,1666430276136091730),(1343,13208332681419164295238),(1344,13355924648406880313355),(1345,8855365002463449587776),(1346,626472622208523650349258932396),(1347,1540294300586934294),(1348,1540294300586934342),(1349,896344759624742151614636867626),(1350,9334894775044209459368),(1351,8855473083357954695207),(1352,1139547610023698649),(1353,1139547610023592096),(1354,247725469443760142),(1355,8855274878243026100282),(1356,1139544312226742453),(1357,138554573062273),(1358,238047958712342),(1359,1630433370859986986),(1360,1121520016837714127),(1361,9335151511563211866289),(1362,131953543487662),(1363,1139547611231117459),(1364,5132066191873483952690334415085627),(1365,136902151217339),(1366,1089987120515678387),(1367,2914833287466688184345),(1368,1396179110363324438),(1369,12886179873),(1370,224854087524358),(1371,11806479223652350337056),(1372,1747432393037717551),(1373,123709890822301),(1374,1819489987075645487),(1375,102816485294234),(1376,1139540463198052540),(1377,986394433816969373),(1378,133605831155925),(1379,119861331779730),(1380,1117015860943790113),(1381,74961702841851407391522968),(1382,1094478076094881962),(1383,1094478076094660755),(1384,28723388481),(1385,139102986313901),(1386,1121529913046163637),(1387,103366643761299),(1388,1288079523354746894),(1389,41874576557865098696580131602163679366),(1390,9298023808193931911324),(1391,8966135548799832473746),(1392,12618608887593540714578),(1393,1013430325232271517),(1394,5132063721736688653471193010454680),(1395,31131758528153741401669642),(1397,1139547606802079858),(1398,576487143736950822),(1399,1396179110363324454),(1400,75264635255000071962632344),(1401,1135009371148263485),(1402,1139516820342177945),(1403,8486511180284925698087),(1404,1013428677307007133),(1405,1139534414541709485),(1406,13651113095330943262770),(1407,9335174031210079281335),(1408,1504258905759932430),(1409,576504186167099414),(1410,188022394601527),(1411,15033958433),(1412,990906280117010465),(1413,1504246261309063215),(1414,927843788289327131),(1415,1080966175620202523),(1416,1008892084880891931),(1417,1139547610560209069),(1418,10552618574135507025946),(1419,103371201222221288081719318),(1420,12322934001327489499150),(1421,100954161410918088182415374),(1422,8855365002462174257199),(1423,927847080649941007),(1424,17531121683048928624328710),(1425,614090802156015483349516943512),(1426,6936818041062713081990),(1428,9335169527061367193780),(1429,824256600088977543),(1430,9298276038911934242894),(1431,6715407572583371096198),(1433,121510666330258),(1434,9335151508261589835914),(1435,4722929491653046165533),(1436,102815948431406),(1438,1878051077896093722),(1439,238046415077390),(1440,12322906976431257542726),(1441,8929070911221920907410),(1443,576523980396781594),(1444,73146875099735434166681735),(1445,517946396431876125),(1447,869298094256513184),(1450,8486321992267675230262),(1451,626471413208682846405227020459),(1452,1932107468168167494),(1453,7084400972809869197339),(1454,13577348635934797389872),(1455,111225640025577860217970735),(1456,1139531114798727325),(1458,576510784042172430),(1459,1008927823371657368),(1460,12765628834750780792858),(1461,990912328639144093),(1463,13355929156955920621615),(1466,1116992773347287094),(1467,1135030259722166361),(1468,136354475475033),(1471,1558308699096301594),(1472,1013430323420307610),(1473,9150638968851158327395),(1474,66194370797589734380273686),(1475,13208386729564038815782),(1476,1974318),(1477,224308023345251),(1478,76473745582604879591497916),(1479,1135033563760001095),(1480,9298276032309361516649),(1481,126451958292585),(1482,14462490573459618586630),(1483,307042983687456023622700843014),(1484,9150639029324163661929),(1485,9335174029561348718773),(1486,1121528811319943328),(1488,13355924648408021327914),(1489,1089974476467519658),(1490,7505115550093248009750285254524978),(1491,8633923006042299809964),(1492,9298276039463032807607),(1493,1139540463198101692),(1495,1695790),(1496,9298249016208954138736),(1497,224306882355276),(1498,1837530776011939919),(1499,13872528070710125273191),(1500,6715403041492127555638),(1501,76473450484242045187334304),(1502,1094478076094898346),(1503,576517383058481174),(1504,279803768429039432424491483185),(1507,626472622319213125292392939692),(1508,120410617364555),(1510,576504187979350030),(1511,846779546028318867),(1512,3408064),(1513,102261762416683),(1514,126447528566823),(1515,126456051392551),(1518,128655343083563),(1519,8486484121854260568154),(1520,8265123242997524987979),(1521,28110587830386968389304326),(1522,1504245711217672239),(1523,9298212941231439978587),(1524,20804198438),(1525,1288061932712206361),(1526,1139544311555645621),(1528,1441222253865304089),(1529,11437247068317056942099),(1530,1008919572671488015),(1532,131954280636463),(1533,12618554831199376441414),(1534,109412398870107956040917039),(1535,1013431426757140633),(1536,1080983769819512859),(1537,1008911879848329249),(1539,1824026575072108616),(1540,23878683279861125979897871),(1541,1837537373954220104),(1542,222109000056931),(1544,4362469408),(1545,30829527068746484547903494),(1546,1914089222441812010),(1547,19647221518752543628550150),(1548,6510092348),(1549,1094498968896159890),(1550,792729753094307879),(1551,2213875024314650247182),(1552,213858702778378),(1553,1013429227197423769),(1554,1139534414742790297),(1555,76473708765680674817704089),(1556,1013430876934668495),(1557,12765583798204147130397),(1558,1121528813467697312),(1559,869298094189404320),(1560,1139547611231649980),(1561,131956429406289),(1562,1693419988130340967),(1563,4612194984015663063088),(1564,767614100285683728870908674075),(1565,9187564039926302974112),(1566,61479310120983581885907971940762877992),(1567,222654258888719),(1568,916148777717380262761379512370),(1570,1089998668676251814),(1571,1035951069798907937),(1572,1288142746280001558),(1573,11585037196439035723823),(1574,16980476085),(1575,3506368),(1576,13429788193594314154028),(1577,15053101672080754696236),(1578,576519582752784426),(1579,4722884455657577725994),(1580,10551947481162623344672),(1581,13651153631026661253170),(1582,1666395641519759410),(1583,76169411027718040785748122),(1584,1490967),(1585,846820508149536170097108516886),(1587,247725469443768342),(1588,30239925469210),(1589,13208332681419029930031),(1590,27203745788116975902408719),(1591,1288149350664822816),(1592,106394770402078995073736736),(1593,2454461274771610029127131088437254),(1595,12322825905590583353358),(1597,1288072927291637782),(1598,1288072927291637785),(1599,508942496047685664),(1600,9335174031210079535316),(1601,4722803382617142419488),(1602,837755301188075542),(1603,1932164099391881238),(1604,76473745663680669208248497),(1606,76473745650166569039659176),(1607,200662080110598),(1608,25390246441301327309316143),(1609,16913465473),(1610,14315218390085811142728),(1611,576510784042172438),(1612,4722848401019082498074),(1613,119858981978135),(1614,1288115259294613518),(1616,16644833409),(1617,4722803382066446860314),(1618,119857237680263),(1619,37782510950181813489213480),(1620,12482994203),(1621,837769592356388891),(1622,4722929486155487862816),(1623,576522879072854048),(1624,1094478076094881946),(1625,1117005965943611470),(1628,1099011914909302966),(1630,93698687838172068329078806),(1631,856725236208822016331158773818),(1632,104584701487576381735501857),(1633,170431214968879),(1634,231454110310447),(1636,1288061931168702478),(1637,8633945489401927565418),(1638,10469777441),(1644,927843781712404495),(1645,10469466139),(1647,8892199941072504553632),(1654,74962256266685568695664792),(1656,9298275991627162722397),(1660,1035911484024823897),(1661,9298240005716868702286),(1666,4722884447410435088413),(1668,1135026965348057115),(1669,14631256091),(1672,9298212957725321977899),(1673,1080994214576505000),(1676,1053939631262097546),(1679,10200997911),(1682,1288061930967343126),(1684,1013424279059169433),(1686,10470228001),(1687,1085491220019675289),(1689,103371644061172647422713878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a43da8b4b0e91 0x21fe43f83d68f6b 0xb12454caa915d5 0x1bec13f81b712ee) (w 0x78c421497782be 0x25dc39887290726 0x155c569844908be 0x25de0af8b130b2e)) (q (w 0x1cb438786d51389 0x57c569845f036e 0x341236ac977047e 0x4544e24aa98842) (w 0x1b5455487190ede 0x22a40af8977047e 0x2b4c2248aeb036e 0x2b4c22486fe822b))) (q (q (w 0x317445587588dab 0x1a3432786c50596 0x34b405a84090d26 0x6440db86d50726) (w 0x165c2ab845f0842 0x57c11f819715a6 0x19fa346cb13007e 0x1cc4139826f0726)) (q (w 0x10840c8868d0e56 0x165c2ab844908be 0x19fe0cb8ad31626 0x45433f84d90df1) (w 0x26ec5b4411595d6 0x1a3618d83588cff 0x1a4e17484871315 0x1b5609788871431)))) (q (q (q (w 0x221e397827f0ed9 0x195a454c3931131 0xf3a32bc15f1376 0xba44c543cf8bce) (w 0x274a455c7910f32 0x21dc696497798c2 0x2aa61258d2c9377 0x2b4e2fb85e31561)) (q (w 0x120a574c1311889 0x2b4c6924aeb86ce 0xfc37b4b138e32 0x2cc62448a48964f) (w 0x1d2259dc83106f5 0x8642da4b459956 0x22ac5ef87929697 0x2d3650c89d29157))) (q (q (w 0x1e263bf88a10f11 0x2cf2450c2eb1301 0xc6c5e88c4f079e 0x1342d343cf80b2) (w 0xc340808229094a 0x24cc23d8107060a 0x179c24989e111fa 0xd3c01f815f0ff2)) (q (w 0x1e2447e8b8c860b 0xfc0eb815f060a 0x28fc529855715f6 0x9cc05684fb0332) (w 0xaa42db819504de 0x294c57d857700e2 0x2552038c2a9147e 0x28fc57d841706be))))) (q (q (q (q (w 0x16dc0ca826f0c8a 0x1c4469847b0552 0x1eaa182c12d14a6 0x1eec3ca87b30d7e) (w 0x12960e0852a8927 0x124a2bbc5191341 0x146c1a789390a56 0x124e1b3815f0df6)) (q (w 0x179424985151341 0x15dc37485bd0d8a 0x75c26e803f02be 0x13ec51f819504de) (w 0x11ec2bf82a90b6e 0x4b4529807111a6 0x27944214071860a 0x10841548393168e))) (q (q (w 0x1c42ab803f02be 0x9cc0568b46860b 0x10841548305103a 0x1c24038803f02be) (w 0x1c603884490dfe 0x6542db845f01b1 0x2ef40228a59003e 0x1db200fc2a900e2)) (q (w 0x43c37840458436 0x9fc2f988b280e3 0x1f6c1ef843481b3 0x170c59b421b88e2) (w 0x7d45a743058e02 0x1c1a0fac27104e6 0x2cdc64985c1173a 0x1a2c4de44938b32)))) (q (q (q (w 0x124c09086f1016a 0xc1601f86f7060a 0x1a2437a850d0e0d 0x135414580b702ce) (w 0xc1621883050df2 0x57c21880b70cfd 0x14c30e4305860a 0x2445f9405382ca)) (q (w 0xcd419e84ca82cb 0x43c1fb86f0867b 0x15de0838b088927 0x19e22d3c8b51861) (w 0xaea2e0c5eb0c8e 0x7c40ce8c3115fe 0x1d8c24387608577 0x19e65aa874e8bcb))) (q (q (w 0x1d443aa886f0fdd 0x9cc056870318d2 0x1fd2344c1d71036 0xcd4193468b82ce) (w 0x6742d34327806e 0x169e14d8cb0866b 0x174214dc29b1599 0x289428b82c31726)) (q (w 0x191c35e86d30dba 0x1afe385870d0bd6 0x43c3c4c9df0de1 0x1afa459c6fb0f77) (w 0x2aec22f842105f2 0x289416185d08d7f 0x191c35e86d30dba 0x1c1245ac4a90bd6)))))) (q (q (q (q (q (w 0x145437e89cf0a1e 0x12cc4db86a50916 0x1b4c46b82c50ba2 0x17ac2de86470d7a) (w 0x22d438186bf0f8a 0x1c2c3868abb05f2 0x1084459870702be 0x2c1c22586ff08be)) (q (w 0x12ce37d853b1566 0x1bea352c4270dc5 0xfc02346bf807e 0xe4c060840c8f8b) (w 0x63c3008322916b 0xa5439a418f8672 0x316c38646018f62 0x2c1a469c6ff0e16))) (q (q (w 0x12a42e849bd807e 0x174638587030e1a 0x116622c8aa108f9 0x289608389e588ba) (w 0x11f401d83bf06fd 0x1744415801f0aee 0x9e43838ab3144a 0x1b4c08389bd058a)) (q (w 0x17ac4e2864f0d7a 0xfc0af8bf90c0a 0xee5d785150d7e 0xea2bbc79712e5) (w 0x23c44e2403b8a16 0x1afc01f815f0ba3 0x1f143cbc50b0a32 0x8cc09747c5847e)))) (q (q (q (w 0x26f60048b489057 0x1e5c08389e5042d 0x1e5e3e2823f007e 0x306c03c8075145d) (w 0x332a03ac1f91286 0x1e60af85c90b86 0x1bd23e2c03f1565 0xeb42cf415382a6)) (q (w 0x26dc32d85610fc2 0x17ac36e8647058a 0x17ac35e85290962 0xb1428f85a08a53) (w 0x27604e89bc8ac3 0x4dc45683cd1125 0x181431a84a90d56 0x308c23e46ab8b8e))) (q (q (w 0x30fc60649b788fe 0x20160b388050fea 0x181c61f861d0915 0x6ec0df85db024e) (w 0x181e0b38bfd100a 0x1f42127c393049d 0x128c3864805810a 0x1bfc18286f2938b)) (q (w 0x1a8c2af8b30860b 0xc7418d85dd129e 0x279667c879c8abf 0x19fe3cf867f0f01) (w 0x159e53486cf0acd 0x3c6042886501e1 0x26a2432c243169d 0x4cc4f749a981a2))))) (q (q (q (q (w 0xa0c14388dd035e 0x229446f8855085e 0x1642fa85f91162 0xa0e05b816718b2) (w 0x34ba143c2e115d1 0x240a217c04b1206 0x22c661684471876 0x1032512c4550161)) (q (w 0x1a4405d89d300ca 0xf841ea4a3f8ff2 0x9641114a5385d2 0x181431a808513a6) (w 0x2b361b8843a9543 0x26da30ac0630c29 0x7c04f4ae98242 0x23c4ea4aff82e2))) (q (q (w 0x27f45d949d5872a 0x2cc61e689ff1613 0x2cde33e837118ed 0x211a59ec01514f5) (w 0x62c18083e9041a 0x1f5c16388ad0b16 0x211e2f586470dd2 0x274c4ec82590ca1)) (q (w 0x34a212cc2c102be 0xc5412e4b498242 0x251422a8389083a 0x10743e5827284bb) (w 0x2584266831502c2 0xe442a347cb89be 0x1adc2e9865503be 0x147c27889ef0d6a)))) (q (q (q (w 0xcc00a818d02ae 0x2e1c0d78aed05fe 0x16f435486050c42 0x315419c89730d86) (w 0x37431f41df890e 0xa2c370439181be 0x25862ac86de8d6f 0x2202418c8311681)) (q (w 0x11f222dc33508b6 0x121c4e74b4188be 0x32e4530848e939f 0xfc22d856d14a2) (w 0x137446e4a618486 0x1a3c13c88d70b66 0x59c18d8b69107a 0x108c21288748d1f))) (q (q (w 0x10941b4846c907b 0x103e207870888db 0xa1240fc455103d 0x784303428582ce) (w 0x188446b81e303b2 0xa1630285bd050a 0x173439280e50e41 0x170c39386078b92)) (q (w 0x23765e3834a8b87 0x75c3888a950ded 0x41c02681b304de 0x140c16c82f48367) (w 0x154c00689cb004a 0xbd6150826d0ce6 0x1c1c2e38bb71029 0x1a1436983d50e16))))))) (q (q (q (q (q (q (w 0x1bdc4cf86330c5a 0x94170803f0ea6 0xbd443981d71016 0x155c429803f0142) (w 0x5740ac834b0ada 0x5dc1508bed025e 0x4bc0ac81b3036a 0xa8428982d310a6)) (q (w 0x22ec5f6850d0a32 0xeda012c03f0a2e 0x23b2050cc31076a 0x1a220acc3b50a96) (w 0x4840ac854d0aae 0x24c413780a1113a 0x22ec0128171179e 0x41c01f85170a1a))) (q (q (w 0x2d5a012c2a105a6 0x724097829b0aea 0xa8401281cf039a 0x5e428688dc804b) (w 0xa8401f849f1746 0x5c404f40a1804a 0x9601f80250142 0x2cfc51d866f06b5)) (q (w 0x31141708c3311aa 0xfc37a87530a36 0xe2c38340a1804a 0x576384857702b3) (w 0x5c63a885cd0e95 0x194436286790a85 0xf8c05341798dd2 0x1b0c2a180e30c0e)))) (q (q (q (w 0x88c319862f0bde 0xc4c013817902e2 0x107c436835f06c6 0x41c384851502ba) (w 0x9443981d71442 0x290c050803f0ea6 0x2d3c083855702ea 0x164c2c889cb0782)) (q (w 0x654594824b103a 0x53443981d7025a 0xa8404f8b430012 0x9e0948025007e) (w 0x2aba050c5c30e35 0xf8c3c38863050e 0x3112053c6070b9a 0x4c4069886d05e6))) (q (q (w 0x5845fa85f112c6 0x53637a80ad0842 0x274c01f80a702e1 0x146c3a986f5029a) (w 0x5d40128a4302e6 0x16444e58b4f020e 0x654594824b103a 0x9c05682a1025a)) (q (w 0x2a3a053c03f013e 0x28041708131188a 0x181c2e683e310c6 0x145457b414d807e) (w 0x274c0b8814d1402 0x29c37a803f0ea6 0x945218027015a 0x20742c88b4f020e))))) (q (q (q (q (w 0x4b40ca8b290496 0x9e150803f013e 0x11e4170887f0811 0x10840568ca50056) (w 0x1a1434340a78892 0x151401586c708f2 0x21cc5a181d70012 0x1d4c37f8393014e)) (q (w 0x92c013811f0892 0x155c4e58b290b22 0x27c40e8195169e 0x4b4150803f0e12) (w 0x15b444e40278252 0x2d32015c03f103a 0x123a053c7530ada 0x29c57283b708b6))) (q (q (w 0xe8c056803f08ee 0x24c41508ad7077a 0x2492053c0270056 0xa8401f82d309b2) (w 0x30c444e414d825a 0x29a0aec2a1007e 0x9c0a6815d020e 0x29c2098548814f)) (q (w 0x5340ae844901c2 0xa84015893104de 0xc3c03640a7804e 0x2945a4884f07ea) (w 0x117c2248ad7194a 0x4840fa8851169e 0x9c09682a1007e 0x39444e406d95f6)))) (q (q (q (w 0x1b601f806d014e 0x1bdc2c687e3133d 0x155c385870107c2 0x9bc44285b303ae) (w 0x188c5a7824b0332 0x1b409682a105a6 0x31a437b40a7807e 0x108434d870081c3)) (q (w 0x9bc0aec1951396 0x1b415080e103ae 0x5e601f80a7020e 0x5e4056815d140d) (w 0x576053810700da 0x75c49880ad01c1 0x5742ab8741103a 0x29c083803f004e))) (q (q (w 0x30c2053c24b0e16 0x4a4096825116ce 0xac0a6806d1262 0xfc1508027014e) (w 0x1e3a015c9d7004f 0x2c8a036c7950b9a 0x1ac438140a7807e 0x1bc43858a1917ae)) (q (w 0x1bd437b803f0e0e 0x38601f802b004a 0x17dc0b085e31979 0x4b609d81030be2) (w 0x4b40a6c50b11a9 0x3841508b270e06 0x1d4c01286f5020e 0xd34492412d807e)))))) (q (q (q (q (q (w 0xa8401f80e1025a 0x1e62070c02b004a 0xf5c1c9871907ce 0x255c593412d87aa) (w 0x145446a8753020e 0x9401f86f501c2 0x143c5d3415d83ae 0x5740708025004e)) (q (w 0xd3405340e18542 0xac01f8925004a 0x9c42982a101c2 0x1c2c0728706804b) (w 0x9e38085c90b9a 0x3c2015c5cd00f1 0x1d3c08f87370182 0xac3cf815f007e))) (q (q (w 0xf64045824e80f3 0xac3cf80790cc2 0x57c01f874f03c6 0x142c06b866080f3) (w 0x945ee408b8892 0x26b40af40a782be 0x57c1218c9281af 0x165466f815e81c3)) (q (w 0x57c0708c930492 0x32cc3c640a7814e 0x1c140538bd281c3 0x57c0128a9a814f) (w 0x576012815e81e3 0x1c140b386f90b2a 0x75c0568c6682f3 0x41c0af8947140e)))) (q (q (q (w 0x29c5ee88cf032b 0x53c64941b382c2 0x2f740ca81b3039b 0x29e0bc80a702c2) (w 0x29a0bccb2702bd 0x233a053c179012e 0x2840af419581ca 0xae015879e8143)) (q (w 0x2632013c02702bd 0x6ce0af81d303a2 0x73e3ab85bf0ea9 0x802127c1b30b29) (w 0x57c01f8c89154a 0x93c0d981a11432 0x6ce127815f004a 0x93e1fc883f115d))) (q (q (w 0x802143c0e51941 0x83c0af803f004a 0x11dc0128a6085e7 0x57c50c82f59862) (w 0x1bc454a8178861f 0xbcc187850b11aa 0xb4c08380270242 0x9e0d981d702be)) (q (w 0x233c649814f0b29 0x9c0af81b305a6 0x6ce1248a18804f 0x57c2ca82b3025e) (w 0x802179c0270422 0xfc07d853b1556 0xbcc013821102be 0x384451857a861f))))) (q (q (q (q (w 0x11d21a6c00b0a16 0x1a441a6435f9a5a 0x1dc03d825f0c7a 0xa7415888e300e6) (w 0x29c0af803f025e 0x9c108827903ae 0x66a039c30f05e6 0x47c2c1893d05ba)) (q (w 0x2c03b807b00de 0x84401f88e3057a 0x57c284848f0252 0x57c01f81ce857b) (w 0x1cd4084871c839f 0x16468f885b12ae 0x91c0e7850b01c2 0xaf4070c29f02be))) (q (q (w 0x142401381d7014e 0xc3c179815f00e6 0xaf40708200857b 0xfc18780730a12) (w 0x8440eb80a702be 0x106a039c2f3004e 0x19ac34640e18892 0x17e43b1875d0eb6)) (q (w 0xfbc696835f114a 0x249c4278573078e 0xe141c08367014e 0xc3e42d8462857b) (w 0x14e409084bf07f5 0x16ac2b9847b08fe 0x1424247854d0b5a 0x1bc0728279057a)))) (q (q (q (w 0x1dc06b812f01c2 0x804471807b056a 0xacc179803f0542 0x9c108815f00e6) (w 0x233a037c2f3029a 0x1ce037815f050e 0x2a6c03dc2b313ad 0x1bc039815f110a)) (q (w 0x178c5774027804e 0x4ec0f1825f0c76 0x1bc408870880df 0x123c01380a7039e) (w 0x142c3a34073892a 0x22c4394874909aa 0x1c140378757055a 0xfc03980fb0492))) (q (q (w 0xb3c13c88cf014e 0x57c55586f902be 0x1424381406f9926 0x734169406f80de) (w 0x1be03788cf02be 0x57a039c0850e25 0x7440e9812f0486 0x1be649815f00de)) (q (w 0x1ba06bc5550e11 0x133a07dc15f050e 0x1abc266414d8d66 0x73609d8487035e) (w 0xfc169812104a1 0x57c07281cf82be 0x57c54c89a51532 0x34b43a9898e83a3)))))))) (q (q (q (q (q (q (q (w 0x3f422f8b4911aa 0xfc0db8537025e 0x74427c84fb02be 0x29c49b834f01f6) (w 0x296c453420180de 0x41c02c85f10ae2 0x14245a4875305a6 0x942a88389124e)) (q (w 0x24fc210845708be 0x29c01f857501fa 0x24dc1a7815f004e 0x804097806f01f6) (w 0x3ec0e884fb09f2 0x26d403740fd80de 0x8065a5806e83a3 0x30434780790e3d))) (q (q (w 0x1e4203cc93700de 0x1e43a487930a66 0x1e626e815f007e 0x1d0c3b08cd90399) (w 0x2d2403c8ba70ec6 0x115c2d489270a12 0xfc10084210892 0x9c05381a102be)) (q (w 0x13ec26e8937069e 0x74407d806f09f2 0x187a03cc0fd0e12 0x31342bf41cd9412) (w 0x3ec0728ac10b66 0x3f403c815f00de 0x1e60af806f1072 0x213c49384bf0a71)))) (q (q (q (w 0x74c07d84570a0a 0x3f60af806f00f2 0x4ec0e8c5090ec1 0x1d7466c831b0f92) (w 0x57c01f87630e86 0x80649b834f014e 0x94623f81071149 0xd9c38288350299)) (q (w 0x29c100805904a2 0xa8413c80fb126e 0x16c426e815f056a 0x5e20a6c06f01fa) (w 0xa0c3b042018276 0x229c100874d0f52 0x1bcc08381cd035e 0x1474053803f1426))) (q (q (w 0xad402c85090b32 0x1bc07e815f0542 0x1d8a07ec93701f6 0x229c1fc88a50396) (w 0x198408381cd035e 0x142402c80fd126a 0x29c01f814d0b56 0xa8413c80fb126e)) (q (w 0x3f60af806f056a 0x179c378881902f1 0x48408381af0c3e 0x142444a414d82be) (w 0x1bc404281d1183e 0x1640a681790276 0xad407e808b0242 0x29c0af82790542))))) (q (q (q (q (w 0x1be03780fb126e 0x3f60af81d305a5 0x57c0a6803f17ad 0x3ec03c806f01fa) (w 0x1424053893700b2 0x1e63d6870880df 0x3ee0af806f0365 0x29c37c81e3049d)) (q (w 0x205c290875081fb 0x1c2401283f901fa 0x313422481cf05ea 0x29c01f84dd0b6e) (w 0x20c07d810700de 0x1bf207ec15f05a6 0x237c28a84cf106a 0x29c45785f50e06))) (q (q (w 0x30a44c383ba829b 0x73c17a812b0b26 0x112449f85b70432 0x5320d9c15f05a6) (w 0x215438281af0276 0x3f40bc88af0bf2 0x6cc0418107014e 0x3ec0af82d302ba)) (q (w 0x1bc38340fd8716 0x288c4a340fd81fa 0x1d942e6875e829b 0x1ce42e687328397) (w 0x2cc0368945039b 0x151405683891326 0x1c240e581e304ca 0xac44281711912)))) (q (q (q (w 0x1bc5518557007e 0x6ac30c86c30c72 0x3f40a680a7036e 0xae0af81a1004e) (w 0x1c3c38480851561 0x1cac394824b1912 0x73e0af803f055e 0x1c4a0e8c0b30209)) (q (w 0xe0c12581030212 0x1ca084c15f03a2 0xfc1c187430496 0x92c36a407382be) (w 0x41c0ad82191a5a 0x187c2f3815f1992 0x1cc05381b70356 0x1bc55181cf0212))) (q (q (w 0x187c2f3861b0bc6 0x53405381b70356 0x20c0d0802701fa 0x2862013c15f0056) (w 0x1bc2ca402b80de 0x35a013c02700e7 0x29e1c484850a7e 0x57c013807b00e5)) (q (w 0x1652013c06f1432 0x1652039c8d51096 0xac037815f191a 0x2f5c53240fb81f6) (w 0xfc37b83f90de2 0x4a40ae81b302be 0x41c159824b0106 0x57c03988d50a2a)))))) (q (q (q (q (q (w 0x9c01580fb0b2a 0x11dc2db40fd80de 0x1cc07e8d13022a 0x3ec09485950566) (w 0x9c03781a102be 0x9e03781590056 0x75441b8a910229 0x57c168815b1a26)) (q (w 0x21456988048057 0x30c45488a6080df 0x68448d896a80e7 0xac16940fb82be) (w 0x16540d080fb0566 0xae013850702be 0x134a07dc50f004d 0x13dc4eb40fd8892))) (q (q (w 0x9c0af85b70213 0x426084815e822b 0x4242d985570f69 0x1d4c07e81150842) (w 0x47c01f80730e12 0x53c2ca815d0df2 0x57c0158027020e 0x11dc2d68af080e7)) (q (w 0x1bf207ec15f007e 0x136c18a87030ff6 0x41c013853b0922 0x4240b0830e8213) (w 0x16544c8870903c6 0xfc3a988d50df2 0x23f4578410982be 0xfc08484f50b56)))) (q (q (q (w 0x9c288815d023e 0x3ec2ca80fd04f2 0x1cc015815f029e 0xb8c013402b82f2) (w 0x6ec48e402b8056 0x213c5dd866080e7 0xac09084f30096 0x324c0138a1902be)) (q (w 0x9e0af802b0496 0x57c013819502b2 0x1bd2013c0271942 0x2a1a015c027046a) (w 0x2e6c097404b87b2 0xac07281c90492 0x3ee0af80270dea 0x14ec037849f0395))) (q (q (w 0x3940b880270dea 0x209a037c15f007e 0x17dc1c485e3141a 0x3c40e588051026) (w 0x1bc3848c310842 0xfc0b880a1010a 0x41c015824b01ca 0x1be0af80fb05a6)) (q (w 0x3f60af82f50055 0x347c2308ad30df1 0x127c38481070496 0x47c015803f01fa) (w 0x1bd407d82d300de 0x1be0bc815f004e 0x1d7207dc027175d 0x1d2439888831626))))) (q (q (q (q (w 0x28b2084c15f007e 0x112409585b709fe 0x3f424f87090212 0x92c037803f10d6) (w 0x1bd407d80830056 0x924097815f004e 0x57c01580e50af2 0x15b40eb89228107)) (q (w 0x2b4c2f187090446 0x2140e58beb0bee 0x9c37a824b0142 0xac072808302e2) (w 0x193207dc15f007e 0x18bc36185450712 0x155c27f81e31562 0x6742da85b70e12))) (q (q (w 0x72c07d81cd08aa 0x92c050808501e2 0x5c40368579025e 0x92401f806f0106) (w 0xac07280270dea 0x9c37a851302be 0x1b403d802a80db 0x9c5c4402b82be)) (q (w 0x20c2013c02b0b2a 0x184c176865514fe 0xc6c62a816d1642 0xae01386e90d4e) (w 0x1dda036ca750e11 0x1be3be877512c2 0x25fc4a586dd13b5 0x22b203dc0270bd6)))) (q (q (q (w 0xb12041c0270962 0x196c5348085804e 0xe00188a08143 0x60a072c0270bf5) (w 0x3c60838c030352 0x2c0a07dc0271405 0xc843ca40fd804e 0x42601387b30f7e)) (q (w 0x225a08ac0270fe5 0x2e643d94129804e 0xe4c2ac8a488257 0xa04130414d804e) (w 0x13a4373414f8182 0x10320acc027085a 0x27520adc0bf063a 0x25e43bb415d8176))) (q (q (w 0x5c64ee835882bf 0x1c220bcc54f0e11 0x202c38441838a9a 0x67601382ca832b) (w 0x11ca0d9c53b0405 0x15b438441cb804e 0x73e013858c839b 0x16220e8c0270b1d)) (q (w 0x9c2c541d3804e 0x8061ce870883ab 0x1c22101c53b0749 0x152c38442358742) (w 0x946013852a849f 0x167a12fc0270a4d 0x9c2d24261804e 0xa0e01385a084cb))))))) (q (q (q (q (q (q (w 0x168a143c02708e1 0x7e438442af804e 0x7f60fe870883f3 0x14b2159c027058d) (w 0x14ec48042b5804e 0xb1601387e8857b 0x1c22163c9430e11 0x9c32842cb8b06)) (q (w 0xb464c88708859f 0x2362171c9290e11 0x9c4be42f38a76 0xc3e1de870885eb) (w 0x17aa1a6c0270da1 0x9c3f0435f804e 0xe0e013860486c7 0x25ca1c2c0270dd1))) (q (q (w 0x9c3fc438b804e 0xe8601385bc873b 0x1c221d1c0271299 0x26cc38443a5927a) (w 0xf0601389d2877b 0x28421e3c0271089 0x14ec18543e38a76 0xfbe4df87088617)) (q (w 0x27c2204c0270dd9 0x2b1438444138a76 0x81629d820488af 0x1c22230c0270fd5) (w 0x14ec513446395aa 0x11ce01387ec88e3 0x292223acacf0e11 0x21f43844477804e)))) (q (q (q (w 0x1246491870888f3 0x1f9a24fc8f50e11 0x14ec5d844b1804e 0x134e5de8708897f) (w 0x1c2226ac53b1509 0x9c5f844d995be 0x13a60138bcc89b7 0x131a279c53b184d)) (q (w 0x9c47344c7804e 0x13e601387ce89ef 0x1c2227dcc310e11 0x306c38441f183e2) (w 0xebe01383ae89ff 0x2bb2282c02718ad 0x9c641451b804e 0x149e01388668a43))) (q (q (w 0x31c2295c0271945 0x9c200452d804e 0x14ce29d889e8803 0x22b229bc53b1749) (w 0x14ec0774539804e 0x14fe013886081df 0x325a2a4c9fb0e11 0x14ec228454b804e)) (q (w 0x153629d857c88a3 0x30a2a7cba90e11 0x19cc38440c3804e 0x154e013861c8aa3) (w 0x231a2aac69f0e11 0x9c4a5456d8a76 0x130e29d84c28ae3 0x1a0a2b9c53b1659))))) (q (q (q (q (w 0x9c36b45758a76 0x15ee0138a6e8af3 0x1c222bec027168d 0x14ec024457f925e) (w 0x160e29d8a2a8093 0x2e8a1ddc53b0775 0x320438445898a76 0x163636c87088b17)) (q (w 0x1c221dbc3b70e11 0x14ec472458f9102 0x165601386ea8b23 0x2efa2cfc0270b5d) (w 0x9c19045a1804e 0x168e0138c548643 0x203a2d2ca590e11 0x9c36d45a9804e))) (q (q (w 0x52e013814a8b57 0x3fa2d6c0271709 0x9c53940ff8a76 0x16ce01389708b5f) (w 0x1c222dec0271959 0x14ec01140218042 0x7b601381ec8047 0x8e22dfc53b1881)) (q (w 0x28bc3844239804e 0x171e29d8a0a8b87 0x210a0c9c53b0325 0x7438445c9804e) (w 0x27e29d809e803b 0x1c222e6c53b143d 0x9c59d45eb954e 0x17c601389768bdf)))) (q (q (q (w 0x1c222fac53b0cad 0x294438445f79112 0x17ee50787088bf3 0x1c22302c9110e11) (w 0x9c4ec41f583ea 0x184e0138a768c0f 0x11ba30cc02716c9 0x9c10d446f804e)) (q (w 0x186e0138a148437 0x14a06cc02701b1 0x169c3844053804e 0xa6e14d87088b4f) (w 0x19fa30ec0271931 0x9c657461f804e 0x174601385d08c47 0x15da2e0c0270b81))) (q (q (w 0x26f22bbc53b004e 0x14ec04e462d8a76 0x15860138560813b 0x129219ac3350e11) (w 0x9c29444a5804e 0x157e013855e8a53 0x1c22317c53b1559 0xaec384437d86fa)) (q (w 0x159e01385668577 0x1c22259c4b30e11 0x9c550407580ea 0x18ee0138a3e8c67) (w 0x211a31ec53b15fd 0x9c404464d804e 0x77e01381de8ca3 0x1c2232ac0271061)))))) (q (q (q (q (q (w 0x9c236445b88b6 0xa16013828488db 0x321229dc53b11b9 0x20043b24027804e) (w 0x19862438ba08caf 0x19be3b9876f0eda 0x1b7223ac4751649 0x15640ea467386be)) (q (w 0xa2c26382628cff 0x305205bc0b70862 0x1e14131c3a1090e 0x2f7c266428b8f06) (w 0x10c61d088d70b52 0x131e3c783e10f31 0x1a0e3a785a90e8d 0x774625820d0b91))) (q (q (w 0x1cf20eec3830bd2 0x347a343c7a51856 0x12a45c346898242 0x1a6e3428b048d1f) (w 0xb3a34fc3751781 0x78c30946af83c6 0x1ace02b81048d63 0xf8a363c27909f1)) (q (w 0xa0a368c4170766 0x10fe2ac863f087e 0x2a1c31fc6810709 0x4040198b7e8dab) (w 0xbec41e85d3017e 0x23c04a819f058a 0xe7434885e70daa 0x1b5e5dc86f4833f)))) (q (q (q (w 0x60a36cc1071305 0x116448b46db8712 0xd242db4459823e 0x7d2373c2ab184a) (w 0xacc37d46e9853e 0x1c02375c3830c9e 0xe4c2e446ed8962 0x127624e87728e13)) (q (w 0xf02343c6870f31 0x9e4303470f812e 0x1c4e0db84f88e23 0x172a38dca31160d) (w 0xb9c24d471d87c2 0x26bc3d243038606 0x1d06416839c8e57 0x1eb61c1864f0109))) (q (q (w 0x1d2a3dac06f0ef5 0x23e43be452d8a5a 0x19cc47947c995e6 0x1f3e26f82628ce7) (w 0x2daa3f0c36704bd 0xf8429247e38896 0x1fa634f84b08fcf 0x34b2169c29f05a5)) (q (w 0x1bea3f5cab31692 0x321c1ce47ed80e2 0x1fe622589b68fe7 0x1f0a3fdc1130eed) (w 0x2e453d480196ee 0x2bcc3ac4805805e 0x2f5c11247c98f92 0x202e3e9877a9013))))) (q (q (q (q (w 0x2c82407c54b0dfd 0x242a408c4cb0312 0xa143864813839a 0x205e38386f90e0a) (w 0x1da22e8c5d10df5 0x8bc37646878d0e 0x59c2a9422f8e82 0xa7c3bc82728ddb)) (q (w 0x206646a85ae8ef3 0x1bd240ec1b50de9 0x271c1cd48279032 0x16843a083a700d2) (w 0xf04017805705d2 0x25c167439b8252 0x5c60b8835a874f 0x27821adc6a70709))) (q (q (w 0x9fc307444d889a 0x1e9c01287708c1f 0x11fc4ef8386905b 0x117c499884d0dce) (w 0x20c631a8be88dcf 0x20d602880bf0201 0x8ec35f80710c0d 0x9e415182a7025e)) (q (w 0x209438b483789a6 0x20e62258482904b 0x162a41fc369050d 0xb0c3f4445788ae) (w 0x7040de89ee8fd3 0x188c3c3418d831a 0x30440d388309087 0x211604b81290706)))) (q (q (q (w 0x12b424d82fd03a5 0x211e25481d0895b 0x194a425c2a904e5 0x101c206802f13fa) (w 0xf941ee894f09d2 0x25c1cd46538726 0x213e2fe8382909b 0xdb441a8c211079)) (q (w 0xe7423082c50bce 0x20f417e865490a3 0xc843d8446788ce 0xf7c1ed894e90b7) (w 0x1a5c3368c4e90c3 0x1ddc32b86068d2f 0x219e3bb87c110c7 0x16ce2d9835308c1))) (q (q (w 0x1eca435c44b15d1 0x2ecc544486d890e 0xffc50e487d8bbe 0x19b4342835710ff) (w 0x1e1c3d58a39073a 0xe7433681709103 0x26da442c3671107 0x222608e8af917fe)) (q (w 0x225e18d89e91741 0x1bd45478a9d0705 0xd44080489d8ea2 0x206e01f881a913f) (w 0xaea450c03f1249 0x188c37d42bb807e 0xfc55988a58e0e 0x142c28c86f5019e))))))))) (q (q (q (q (q (q (q (q (w 0xb2412d81aa914f 0x193c310810104b7 0x22b662783830bce 0x201e559844b100d) (w 0x201c28c89391821 0xcbc20e803f0d7e 0x2aca403c8a7069e 0x22be58388a79166)) (q (w 0x1072458c0970e81 0x1d5a459c32f088a 0x1d3c3a287290e76 0x193c36e85cf012e) (w 0x2acc1c1835f0e82 0xe2421084490896 0xd94170841f083a 0x142c5fc88b306fe))) (q (q (w 0x146437a8807065e 0x14642e8437f8a22 0xdfe285837f160e 0xe2437b8097045d) (w 0x107c403841d0842 0x1de440b422f865e 0x1bdc0928a7908aa 0x144428c86f5045e)) (q (w 0x201c285841d06fe 0x1d4c3a0422f865e 0x111c1b28b4905c2 0x10741c4822f1092) (w 0xdfc403832f083e 0xf8431f83d0845f 0x494125870b0e02 0xb861c482e1160e)))) (q (q (q (w 0x1fe083807f1a59 0x1fc41c82e1083d 0xbdc18382db0612 0x294083832f06c2) (w 0x8bc40380070016 0xd9c371870080ff 0x3b4210844f0626 0x91c38582b10982)) (q (w 0x142c583824b10a6 0x8bc01c812514f2 0x39a03fc07f020e 0xa601482ad0152) (w 0x17344fc881b093d 0x14441f8848f1236 0x199c16c802900fe 0x49453c881f0a16))) (q (q (w 0x1464197800b160e 0x41c11780390082 0x11641dc8aca8017 0x1fb420c80e90faa) (w 0xe419787f90896 0xa60058107045e 0x2ba442484471691 0xa455980399a5a)) (q (w 0x4a2005c5150016 0x106026802998c2 0x2e403800b045e 0x9a03fc0970251) (w 0x33c40380a598c2 0x29e2054c00b01aa 0x2acc01c800b019e 0x17c2005c00b019e))))) (q (q (q (q (w 0x2c0544039815a 0xf7c1ed84408017 0x19ac25887db13fa 0x2a61af86990742) (w 0x30441b6820d0969 0x19441b185391832 0x13b412f40e78226 0x1b2c1b382d70c06)) (q (w 0x48410585690902 0x1aa43938c350d56 0xf941ee86bd0da6 0xe8416783d907ce) (w 0x1ec45c885cb06be 0x2e82074c5850eae 0x2e1a076c31b1022 0x244598420b86b6))) (q (q (w 0x73c29e82228123 0x28742ab86da839f 0xc7c540420d8fba 0x133424b83ae8447) (w 0x17840c686cf04c6 0xe8446b828104f6 0x2dbc15784f0845f 0x7541b18497075a)) (q (w 0x2b9c35a88750aca 0x13dc30e80670ba6 0xe8446b835f0dba 0xa241cb8264855b) (w 0xabe089877c8513 0x98a158c4210af9 0x101453e41df83be 0x2a1c234857c85af)))) (q (q (q (w 0xd32170c0f701ea 0x10241c9815d10c2 0x1a4434285e705d2 0xa5430342f7873a) (w 0xc2617484e8860f 0xc4e46d86370565 0x4a2166c4210599 0xcdc258432f91aa)) (q (w 0xe74336836906b2 0x15c176835c86b7 0xd962e9883c86c3 0xd5c1ac801505fa) (w 0xdfe41a80bb0806 0x20d46108c9510a1 0x71a1cbc39d0bce 0x88413d827d02aa))) (q (q (w 0x14ca1f3c2b31482 0x4443924403969e 0x1fd431882248833 0x9e41208402889f) (w 0x1c3435b86e10df2 0x100e01f81070e16 0x11a63d0810d0e71 0x1e9a25ac9690f39)) (q (w 0x75c16742af855e 0x13a62b081d48983 0xb42276c2810c0d 0xbc57344f189ea) (w 0xd7c323851b04b6 0xe5a27ac3830c42 0xd7c34c854b0af2 0x14e61cb83c089ef)))))) (q (q (q (q (q (w 0x14f601a80370b45 0x158604783cd13fd 0x6c619a81b10b1d 0x89c053c1d7014d) (w 0x266a2b2c13b18d6 0x3044ca88030d66 0x29e05387408ad3 0xb122e7ca870f31)) (q (w 0x16cc09445d1859a 0x106620c87a48b67 0x1e2a301c4550e65 0x1e643db87c30642) (w 0x177c5c583028c63 0x73c1e943039336 0x73e3eb85e30d02 0x67e568819f16b1))) (q (q (w 0x541628be308c1 0xf4c1e08129005e 0x1e041ea839d0d0a 0xf4e1ce85a10d0a) (w 0xf4c3c185b30f39 0x199e36a8c628c6f 0x14408080370611 0x27f41b68a1d018a)) (q (w 0x2542fe86810cd6 0xe141d082c508c2 0x1aae17485a10706 0x40235bc7d90f1d) (w 0x179c2958b7f064a 0x173a365c39d0d22 0x29120e7c681039e 0x230c1b882e913fa)))) (q (q (q (w 0xf8421e87af0b9f 0x1a14336867d0d03 0x1aac3d546db873a 0x1a1433686db0d02) (w 0xf7c2294681873a 0xba4461837107b6 0xf840cf44538f8e 0x1b8e0f183a68db7)) (q (w 0x1c963ad86690d55 0x1cee04b86ab0e8d 0x15c3a089fd0189 0x10f43c588c305d2) (w 0xe74336835f0d32 0xf0401783df07c2 0x19f43d5402f8252 0x2c2446140c58f06))) (q (q (w 0xdc41e687798ac2 0x1a6421e802f0f16 0xf841ce866d06be 0x23c04a803c805f) (w 0x1edc1c98521107a 0xf8433484c71016 0x67c3ca403d87be 0x75c2bb419f8eee)) (q (w 0x27ac580443d8aae 0x173c4fe8a35063e 0x230c17487c706e2 0x19a61ba84608b9f) (w 0x1cee31b873b0189 0x1e6c3ab87ff0ed5 0x1f5604b84bc8f8f 0xf6407982b10905))))) (q (q (q (q (w 0x1a140838a890e82 0x24323ebc393073a 0x2041e047d9930a 0x131c2e587948fb7) (w 0x16aa3eec7910f32 0x1ebc3db87f986e2 0x1ffe3c587990f7a 0x170236fc6df0e09)) (q (w 0x52c3c545678ace 0xe6c3c548039186 0x21343a548078f5e 0x2eca405c79d0f02) (w 0x1be22b0c66d0ac2 0x206e386881189da 0x207e25883510815 0x1da43a1896f072d))) (q (q (w 0xe5e1ce869d0af2 0x2144426cc2108cd 0x179c41a87550f6e 0xe5c3af4861873a) (w 0xc6c31d85d2872f 0x179c41a874f10ea 0x108c4b784f7073a 0x1a742bc881f10c2)) (q (w 0x179c08080570782 0xd44352481f873a 0x5ac3f2486192ce 0x2bbc049827d02aa) (w 0x18641898a410b3e 0x1e2c3c287470a96 0x18d43b6875b1116 0x25243b5416b8706)))) (q (q (q (w 0xfac42843138ed2 0x22243f644f789ee 0xb8421181708b3f 0x13dc2a542e186e2) (w 0x214631186f489ef 0x142438388b38a2e 0x1bf2467c6fb118f 0x145c37a8705079e)) (q (w 0x1bfc37c80c10a1e 0x237658388ce91b3 0x2374471c59f1565 0xa1a467c8d9119e) (w 0x22b2143c369086e 0x27438b443791aa 0x51401a81ae813b 0x39e1f080e691b3))) (q (q (w 0x1a6455a82871765 0x16cc1af83c100ae 0x19f407345b38252 0x71460440e787c2) (w 0x237660881290386 0x962472c0e50df9 0x1be2473c6f7012e 0x200c3de48ed8d5e)) (q (w 0x2ecc23748038296 0x1cf40f1860e91eb 0x29a2307c7690eaa 0x11ba47cc435051a) (w 0xa1c4b7865b07d2 0xd7c323859488df 0x1bd407388429203 0x142438584950a2e))))))) (q (q (q (q (q (q (w 0x39c45987a081cf 0x40a073cb070a12 0x3ec0a141038126 0x176c33d860b0006) (w 0x1eb40e181c514d2 0xe74342835f0c8e 0xf0405685ac8007 0x1bec28a80e68287)) (q (w 0x176e311876481cf 0x96e0808c1704b5 0x1bd42ed88f1086d 0x10de35f85170a12) (w 0x22c0c9890f0621 0x33c3b3408b8892 0x11fc23e8b810da2 0x64e55980cf8896))) (q (q (w 0x41c073850f119e 0xae44fb467b886e 0xb7c1fd83490b6e 0xc444998b410bf6) (w 0xae6559844b020e 0x11fc0e083670c2d 0x145c37a81070e0e 0x112c2aa82b9115e)) (q (w 0x39c21b867b1566 0x145435f850f119e 0xb7e1be83108573 0xae4188c8e70df1) (w 0x25c47643498df6 0x10de15c86f706fb 0x217c1ce83890d35 0x15565a0830f07b2)))) (q (q (q (w 0x1c1c38682810005 0x2fa437c81d90dfa 0x12541c282cf0bc6 0x22bc2aa809707fa) (w 0x41c37b84371566 0xae446780e70692 0xd24559859f0a1e 0x1d7a001c6fb01ce)) (q (w 0x39e3ae875b197e 0x187215cc61f0f1d 0x2dfa1a4c0e5110e 0x323a21bc78f17c2) (w 0xb444b863b001e 0x17942bc831b106a 0x1da43af87630e86 0xd7c34c875d0eb6))) (q (q (w 0x1bd22aac39d0bce 0xb462c80810c5a 0x1e7c3c287b70a96 0x17ee1ce85e70f26) (w 0x131a218c4310515 0xe742f386370fa2 0x13c17d83648c2f 0xe7434286191512)) (q (w 0x1dfa1b2c461058a 0x1bd41b287910d56 0x179c01e80c30c5a 0x254040839d0d22) (w 0xf60018617011e 0x17ec01e86b7086d 0x141c001839d0d22 0x1d1c5a2881e807b))))) (q (q (q (q (w 0x155401e87490e96 0xe745e8869111be 0x14742cc80030a0e 0x1d7c3928760807b) (w 0x8bc09e82ac8187 0x6f40b388bf12de 0x22b439b873d0372 0x225405980bd06b6)) (q (w 0x1a6400180e500b2 0xe0c310835f0da6 0x1e145868348845f 0x3941178b10855b) (w 0x30c28e8b89055a 0x2ae2117c0030a0e 0xb42e987b703ba 0xcc45f280070032))) (q (q (w 0x2e4456841d062a 0x39402c80ad017a 0xab61ce866d01fa 0x59c24388cd04c5) (w 0x1b1415687850f06 0xab64aa8389070a 0x77445f813d04b5 0xab43cf879d17ea)) (q (w 0x25541c4850d0dea 0xd7c323822f08aa 0xe0c310839d0bce 0xf422885070186) (w 0x165439441dd8006 0x16d2117c35f0c8e 0xe242a08557139a 0x19e4117845512aa)))) (q (q (q (w 0x1b1406181dd0e96 0xf42288507070a 0x13dc398403d8006 0x183c46d8901110e) (w 0x8741fc80e70a62 0xe74348835f0c8e 0x1902061c3830bd2 0x198453582cf030a)) (q (w 0x17941cb8a410566 0x1d6c3b487630ec2 0xd7c323821d0eba 0x2f4446f83850d4e) (w 0x30e06180db0006 0xe7434880c1103d 0x39c1f3879881cf 0x178c1af8647043a))) (q (q (w 0x1dfa0eec1e3070a 0x164376416b82d6 0x39c0ee87910f26 0x27441f340e7843a) (w 0x78c0b580e70f4a 0xd7c323821d0186 0xe142f1839d0bce 0x10d441f40c38006)) (q (w 0xa3409385e10cb2 0x1574104854281cf 0x62c1f480e7052e 0xacc4b785d114d6) (w 0x1d7c3b085e51482 0x191c2cc875b0ed2 0x1b14353835f0d32 0x23445e4127870a)))))) (q (q (q (q (q (w 0x9f409b813f0446 0x884243825904f6 0x191c39a87370566 0x78c1c285e306be) (w 0x1c442da41379202 0x25541c485450aae 0x1cba0b5c3850d8a 0x24040b58455026e)) (q (w 0x30c228812703c6 0xf42838bd111be 0x142c28e85990006 0x30e0b081b4807b) (w 0x1cca093c3e10ba1 0x4de05680b304ba 0x14fa0b5cc1d0de9 0x194a0dac003007a))) (q (q (w 0x23c1c98a1d05d2 0x1e0430c854b00ae 0x6d43c787a50f3a 0xe7434886850cda) (w 0x23c36541dd8006 0x1f4c06086190022 0xd3c1ce85e70f32 0xf84292819e845f)) (q (w 0xcdc192419f845e 0x442be88b5011e 0x1adc30c854b045f 0x7741a7819f0f1e) (w 0x131401e839d0d22 0x1a043c3419f8df2 0x776001835f0d32 0x1e0c1e980870139)))) (q (q (q (w 0x276016868107c2 0x714049827b1825 0x237415982210386 0x1e0c3a681e31482) (w 0xe142f1835f0c8e 0x25bc1f484ee84b3 0x96e1b8867d1186 0xfac3f4869f09dd)) (q (w 0xacc292827b07d2 0x1bd404e82591482 0x13142cc81dd0c46 0xf40cf870b07fa) (w 0xd7c35e86990c8e 0x27628880030df2 0xc543a080f90611 0x11544a2841d0712))) (q (q (w 0xba405680b30e66 0x13745da825e83bb 0x156c13c85b914d2 0xacc22a85570aba) (w 0x1e0429889511482 0x67c385879d0952 0x1af4323803d0f42 0xc04e835f0da6)) (q (w 0xc29f409d8a22 0x174c1c78874833f 0x226417289970c76 0x1e0415c8be10446) (w 0x1e7c3c7839d0d22 0x9ec0f38ae68447 0x31fc4c9804f09c6 0x6c1118baf16be))))) (q (q (q (q (w 0x1e844c586190d1e 0x1e7c3af87a50f3a 0x6d4071878f0d6e 0xe14353835f0d7a) (w 0x2f4446f83830bd2 0x79e001803d013a 0x168c13d804f031d 0x6dc0614135826a)) (q (w 0xd5437a82b509a2 0x1af43c0862306a6 0x31fa061c04d06be 0x1af45af8167026a) (w 0x30c1a78baf06be 0x1a3c3e681010262 0x1e743d081371316 0x38c3cf875f0f4a))) (q (q (w 0x237c0f383fd036a 0x2f442f386a70d8a 0xf404e839d070a 0x128c3d3403d8006) (w 0x2761af86470ebe 0x752061c03d0e19 0x12a42ac835f0da6 0x1d943b58761026b)) (q (w 0x141c0cf41378ed2 0x1e8409a87a6831f 0x141c0c787a50f3a 0xde209ac03d0006) (w 0x11bc32584b109ca 0x18a4315865d180e 0xcf4258418f8c4e 0xa4c65383e90dde)))) (q (q (q (w 0xacc535831303aa 0x150c035818f03d2 0x1b1446f8ab7095a 0x193c34e86d30d4e) (w 0xd7c1c28bd10a3a 0xe0c2ac839d08ee 0x1dac3b085e5026e 0x30a09bc7690ec6)) (q (w 0xf409a813709da 0xf601e809d0006 0x95c2668c510b45 0x178435c86cf0ad6) (w 0xe14362827b04fa 0x55c0aa820a813b 0x121c3038c11013a 0x30e68f8ab0813b))) (q (q (w 0x17845b78c530b45 0x1c14381848702ce 0x304428686f5037a 0x141c28e827b04fa) (w 0x1be40018bd111be 0x1fdc47541358c0e 0x23bc0e341378cae 0x155c61a81d5095e)) (q (w 0x1c0c09b845f0b6a 0x9e41af86d30c8e 0x4de608827d04f6 0x181a0c7c4dd0fc1) (w 0xc09a870b026e 0x15f209bc6f9007a 0x30043ca88891102 0x126c00d8b94833f)))))))) (q (q (q (q (q (q (q (w 0x71434784870bfe 0x223c39b84a90fee 0x63c2dd41b58cae 0x30d41ec855708f6) (w 0x1c1c38184a90b96 0x191c06181b508be 0x178c1af86d30d7a 0x9fc13c83850d4e)) (q (w 0x30e608827d04f6 0x1c0c1ec85cb033d 0x3094045847d06ce 0x30c379845f023a) (w 0x1be409b860704fe 0xc09a870b007a 0x138412f403d8e1a 0x204401e40c3867a))) (q (q (w 0xdfc461403d8df6 0x13d209bc371026b 0xde20c7c27b04fa 0x67e50e83d105ce) (w 0x6d607089450e65 0x1c020e3c4490c05 0xe2429a86f30f12 0x2cc0568127036a)) (q (w 0x67a093c39d0d0a 0x106c4d183890cea 0x16b4210833b01f2 0x119440086510296) (w 0x179c1af8699015a 0x1ec428e839d0d0a 0x106c1c48534833f 0x1e9c4ef844b0e4e)))) (q (q (q (w 0x2cc093873f033e 0x1c2c1ce8685017a 0xc68580ad0df2 0x11041d88362824f) (w 0x106c1c483d105f6 0x19440a584210676 0x1a6405983fd07c2 0x1c2c1ce868506be)) (q (w 0x52e68580ad0df2 0x31fc0e08167031d 0xcb43cf85190dea 0x1e843ce81dd0f02) (w 0x2cc0e3841d0172 0x474378418f815a 0xc66d818f1702 0x2cc0da83890a6a))) (q (q (w 0x52c1ce8685015a 0x49c68586f90e16 0xc2407c839a8167 0x2ce059870c824f) (w 0x1bd20a5c3451225 0x63e285850d11ca 0xd7c32387f713cd 0x67e427810111d6)) (q (w 0x1a641f082cd1005 0xf2c10641b586be 0x1e743c0878f1132 0x71e247879f0f42) (w 0xc3838c350e05 0xfbc2ab835f0da6 0x123c0da81c7061e 0x1b4c3428691033e))))) (q (q (q (q (w 0xc1af839d0782 0x1be4385818f007a 0x146442841c78166 0x2cc0c781dd8e0e) (w 0x7aa0e3c70d038e 0x30fc309861d0c52 0x1c1418c865a83cf 0xf7423d836706ae)) (q (w 0xba450e83d907ca 0x40402887030bbe 0x2ed40e2811483d7 0x224c1ee860d0282) (w 0xba410685df0bae 0x2fd43ce87cd00a2 0x45610e87810f42 0x1c0c1e5820d0e0d))) (q (q (w 0x23c080801103d6 0x45437e8449091e 0x67c247870b036a 0x1a14336835f0da6) (w 0x40400883850d4e 0x63c047839d0bce 0x79c3d941158782 0x144428c86f50c46)) (q (w 0x179c080808f022a 0x8740c7839d0782 0xf400186f90e1a 0x2cc2f881c70166) (w 0x256c063403d9022 0xe6c01b8061012a 0xd7c32383fd024e 0x30fc55e8c108167)))) (q (q (q (w 0x4561af8647156e 0x254580832706b9 0x4a40338c6c824f 0x3640804141859e) (w 0x63e026810081b3 0x194a01ec03d0df5 0xba40ae84bd012a 0x1a1433685e70812)) (q (w 0xf20cfc39d0d22 0x12f43cc41b5960e 0xa0421f41c78f5e 0xf743ef84bd0eba) (w 0x2d0468481c707ca 0xfe44458d3307b2 0x44c085810701e6 0xe74342835f0dba))) (q (q (w 0xeb407b8884838f 0x12f40ae84090fae 0x1e643c582e90afa 0x1a4434285e70f5e) (w 0xc38141e7873a 0x8360cf86fe83d7 0x6d40e381e703d6 0x71e37e8003007a)) (q (w 0x108408389b70fd9 0x71c68586ff0afa 0x1c1a0e3c1b5007a 0xf944114223915e) (w 0x3dc02b80510b42 0x286a12bc40d0612 0xffc50e874107ca 0x574216842b04ae)))))) (q (q (q (q (q (w 0xe7434885e70d0a 0x1aec0e8425985d2 0xd7c369840b062e 0x746351839d0d22) (w 0x27f412b86bb10fd 0x1a1433686a303a2 0x746174839d0d22 0x2da418d89fd04ad)) (q (w 0x4c449425d85d2 0xf941e481051046 0xf9404140138796 0x9fe2b184e88107) (w 0xba4184840507ad 0x2541818b008527 0x9742d0831d01ee 0x1a9c1ce86910cda))) (q (q (w 0x172a156c395070a 0xad60838b4107b2 0x19b412e81d10919 0x2e3c4c5839d0d22) (w 0x1c1c25482b50f1a 0x7461c286a71566 0xab2111c2230079 0x1af4255831d0026)) (q (w 0x1a9c25485e706be 0x1a442058571070a 0x22bc0e886fd073a 0x6d40f5870b1952) (w 0x88c001803d038e 0xa0413f80a08027 0x9642e5875b07ca 0x191c009842d0856)))) (q (q (q (w 0x7441af86dd0da6 0x71c0da8ca9115e 0xf40f5870b0446 0xad438640038006) (w 0x1c2c4578ab30e0e 0x4e01e81b503d6 0xb9c1f282f51019 0x53c055828904fe)) (q (w 0xe5437c8281142e 0x1b7436986470ae2 0x2861c185e906be 0xddc12f859b03a9) (w 0x10b421585cb07ca 0x1b4c35e81130142 0x1c1c254834f06be 0x32a445780030026))) (q (q (w 0xf40f581c70e16 0x14bc20b40038dfe 0xf5c1ec83891072 0x542009c44b07aa) (w 0xc5441c841707b2 0x3dc580830906ce 0x19b408382e90026 0x1bf4225839d0d0a)) (q (w 0xf40da8ab303d6 0x6d4559859f0006 0xab412b4003807a 0xf840cf846d143a) (w 0x1a44342835f0d32 0x241c0af4013873a 0xe00186fa807b 0x1c1437f86550df9))))) (q (q (q (q (w 0x1be41e6880e8143 0x143c38084610142 0x672050c5091866 0x2a5c3ad40ab838a) (w 0x5464278c58829f 0x40a0afc70f0e95 0xbb45f2410380ae 0x1ad430885d302da)) (q (w 0x20d426588970312 0x19b42d188df0af2 0x2f4431d86990bce 0x1d8c1af839d0636) (w 0x6263b0875b0bca 0x1e145e888df0139 0x27600185850f06 0x30404e80e51711))) (q (q (w 0x14742cc85070312 0xe7434284bc813b 0x62404a82f68313 0x1ea0c4c7610eb6) (w 0x3043868281084e 0x1d8a03dc09d0312 0x3364184831b0a0e 0x115a04ec7610eb6)) (q (w 0x108419a88d1091e 0x143437a809d0a42 0x1be42de870d039a 0x1bfc00180a100f6) (w 0x2762ed88ea80f7 0x174a0a8c15111d5 0x119c176863b106a 0x1954258831b0bce)))) (q (q (q (w 0x53c3b1839d08c2 0x21f20c4c7610eb6 0x44047822f1372 0x186429584230066) (w 0x30429088b50a96 0x1a4434284c5013a 0xb9c544409d873a 0x177c32d8bb3018a)) (q (w 0x108c0198011011e 0x22d42a586190a56 0x2740c480c10a42 0x2841ce86850d22) (w 0xf7c2e7409d80f6 0x1a641d6866d0d0a 0xd7c23084b1073a 0x25d43bf87950313))) (q (q (w 0x1ec050809d0f22 0x152c2b0867c813b 0x16f43df8371073a 0x1c5a0dac521084a) (w 0x13c419a840107e2 0x148421081510f1a 0x27400186f90b7a 0x53c2d5876282a3)) (q (w 0xcd20e3c7610eb6 0x6d43c641d188ae 0x16f4290842103a2 0x2840a8848f038e) (w 0x1bfc04e807b0006 0x36439c407b8e02 0x23d204ec455161e 0x16cc1438095156a))))))) (q (q (w 0x225406c40a18f7e 0x2ecc16240d98e6a 0x22fa0dac42102a3 0xc5418487a9028a) (w 0x175c30681b5083a 0x2e404a81bd1346 0x179c31080ad017a 0x39407e88ad06b6)) (w 0x164283839d0706 0x1be410e850d0dea 0x38f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16644571322),(2,220453289410566),(5,14698537099),(9,36573806509520913638367258),(14,842273745229897842),(15,1139534413333717165),(16,102816619053134),(17,916146359718113023418067058738),(18,16980123835),(19,102265050628118),(20,12214075406),(21,1193230080741448620356065272052773300587347978),(22,1035928528602734689),(23,5030631860631917722619060524097568),(28,12215083040),(29,13893066935),(30,7261696920056801808792437280784448),(31,1581239),(32,12214984736),(34,927847086555775009),(35,123158188458017),(36,8634062610483520036979),(37,1540350377290588182),(41,3800385095994014294027),(54,842266599142613106),(55,623994323982949520452337795132),(56,10201079841),(57,2292058378761886241077369967296518),(58,1017933375104016498),(60,70730462468694406227099762),(61,67707889606682459985420320),(63,3691249678),(65,8121098313),(66,175926223011888),(68,106114751733806),(69,9335106467319594090611),(72,826973266125254940452681342999),(77,100615582834826),(78,42041703692238533796939862390708895758),(79,9334894774494520754291),(80,7140032174804869505330841557139483),(81,13577312604388663763017),(82,102266796474400),(83,54430523613206),(84,2515258978424211272546597380292636),(85,1441214007527940128),(87,15090724712026558668814),(88,990912328102273181),(89,4442157222667723412029397042200603),(91,940939013525403961419945697309),(97,111234531356220838533414989),(98,72544035606949261717733408),(99,27202970889757340920266758),(103,70730462468690554849042547),(107,124258908258418),(108,569508638877730560607680462862),(112,1139534415481421978),(113,8634112177563386011744),(114,43433863675930),(115,479133691218048271657400916156215307010077),(116,41875347378565044945058315541087658006),(118,60149737269758787654810196241998233606),(119,103371644007129452095668246),(120,8264929570074625835041),(125,1441214007528095791),(126,43433863675926),(127,72544293987523164351414387),(129,1288072927828508679),(132,76171182126839185881825359),(138,37783396267782815871025167),(139,6774564994888830606675161727033362),(140,1013430326641827997),(146,15033630753),(147,55497419014481076609429379425966899214),(148,2147663886),(149,9150666053128802877545),(150,103372308143979643743551510),(154,479173073694554327207190252340262643957787),(155,58492806847479776270408966350062223387),(160,222853085496375866531921485846),(161,986341650613927958),(163,100616656707630),(164,100616522227758),(165,76473561182727483963441355),(166,563016481593114715),(167,8855364999164914704442),(168,1837521980455747616),(169,55012618812083878371573806),(172,563013732679770189),(173,1558295504352829451),(174,12766687287315840753683),(175,1008906378531831834),(178,1396148323769171987),(180,32340684347767820887670790),(181,792727002435403815),(184,100948663623589305692340238),(188,134155586650226),(190,11142887295272188502030),(191,100953607963565375965708302),(192,544988887400448032),(193,134155586912370),(196,284760364990507754332399198240),(198,37480722140570882396266543),(199,157239759601690),(201,579423948543513042915743916065),(202,842271545871089778),(205,66498447071048940483936394),(206,175926222913568),(207,544998783743385679),(212,869290946961080477),(216,9335174024612539990130),(217,819754100241612915),(218,1837590150512214048),(227,40047658869505203064775765648321552416),(229,1585320401054597152),(230,139104933027954),(231,127248593081348227166822422),(233,1693419988130267224),(234,206716307144808),(238,131955287400480),(239,307043890308155370335036063782),(243,5030607102133806601611902011580442),(246,130870426123698279247249437),(248,1139534962821079154),(250,7121289991996908454002),(252,102816619585650),(253,9298023790046486437952),(254,102816350888050),(255,950361788171845811),(256,120410819158130),(257,116562393710707),(258,6863013045421294633075),(261,517972787999858726),(262,981851246938611791),(265,139102986346675),(267,105563586494497),(269,123323420545413216026755101),(282,120410684416114),(283,1139544861915750605),(284,9297861658260877738016),(295,134704335839346),(296,1657386792527724592),(297,1139531114798792861),(301,61151627521332319459823603763085172768),(303,1657386792527921232),(304,1711436585663037532),(305,517973337956999210),(306,1711436585126035516),(321,1711436585663037500),(322,4612194984013112729647),(323,12987070831176561827872),(325,70730646877534465519370282),(329,103366958016200977217142798),(331,37478951172067865624117276),(333,869297544567799922),(343,1135030264285593633),(344,121503753134106),(345,175926223011872),(349,76473745587108477003858034),(350,9298280537014675341427),(354,53332488683552),(355,1017928977057505394),(356,1441187618913386528),(357,9298276030116244635762),(359,3691397142),(360,1139547610761887858),(361,869297544232173725),(362,12027736546106740891654),(363,111832242766699426004688923),(367,76473192180282117944770674),(368,56831271429373137993688161807977685010),(369,842273746773524594),(376,986391134678147211),(377,9335169523761758765171),(378,5906153527),(386,8043483046405892333627),(387,68723839074333),(388,56630151036942),(389,1135044009322422387),(391,9335133493865563725938),(392,102266795728928),(400,563013182521303119),(404,1139531116141191322),(405,990912328303599755),(407,113252852039702),(410,1139547609688113266),(417,120410617782426),(419,1558308699163549722),(421,9335151511563211866284),(422,409872651369660486),(429,436892599731879950),(431,413),(432,1504258905692782599),(445,100953940049995798590119950),(446,12483190839),(449,432),(450,420),(453,416),(454,76473192009125538680750227),(456,114852565094406978030247963),(461,4206321569050722041878),(462,428),(464,424),(465,481935743771099215),(466,124259646742642),(467,450610),(471,113652751979878864227467316),(474,14832787611),(475,1139547610090717298),(477,626468390340871112955428175987),(478,124259109585010),(480,2147696662),(481,1008926173768187931),(482,6936818045462168944774),(483,7707625170669437038695704552898632),(487,7084031659497677512730),(497,990912328773484659),(503,1099002568523808882),(506,123709622419609),(508,119859250954267),(513,623996740321780091980957884445),(519,9335174026812032729202),(521,9335169523761758806131),(522,12987070831177165439005),(524,1117015863091724321),(532,1035941176878358592),(535,1085491219952566425),(536,579425459663894030720105799722),(538,1837521980522823709),(541,563003285104230429),(542,9039958564888953380979),(545,37480242601796606584487964),(550,626472924366164547869290889416),(551,31131869213123432755281942),(553,58492806419150407278871016666615636000),(556,1121520016166494365),(557,9335174024612942643314),(558,1121520016233332893),(561,1121520564580032626),(563,117269752542751101043810383),(564,1080987066341130273),(567,123323420671536547729367072),(568,6899902034917157068915),(569,517972787932479526),(570,6936818041062712983666),(571,63779392733266),(572,1139547610090455154),(584,134152365400178),(585,1121520016836534305),(590,886434588446978270551398080559),(591,9298276030114096889970),(593,1441220604597854240),(594,13577312604387119996975),(598,113652235457531251960594505),(600,53332488618016),(601,1117014216508588065),(602,1035951072483262497),(603,297139463225581012236298698758),(604,12987070831177367224352),(605,12987016787981637378080),(606,12618090917005437296662),(607,9298239943588489093232),(608,12012937238),(609,623997044287575774020696080499),(611,1117015867520663641),(617,846779546565165170),(618,626472622134709627167352127603),(619,130305953980587),(620,8338874179505261527154),(621,175926223011865),(627,309517956997911143298609086504),(629,7626495532557135621407211329585192),(630,68723839295520),(633,76473708689116178658041971),(636,35738154827808),(637,1139547609687883890),(638,104581381537576552160452686),(639,1017933374499733618),(640,940910601039015841510602686524),(642,517972787932512298),(653,26391433527334),(658,4464621025927824416800),(659,463901001410535438),(660,309521583996839002461234921512),(662,871585959134137402109486088224),(665,6936818044912748806259),(666,188024609194009),(667,7505115550093174195750185911320626),(668,2454411749915450809180565459435546),(669,76473708756678421285011571),(670,58830448975883),(671,136355549855841),(676,1017933924591100018),(678,7785363769252576936051),(679,9298276030114566692978),(680,124255217016946),(681,463901001343385614),(687,20771520163811004558456401839370944518),(690,886458763679755531976452726806),(691,309521281802300122541683335220),(692,856740948776196376780375285782),(694,851280397144834163),(695,1540287702913114167),(696,50583642456090),(697,9298276019114752237646),(698,9335169526510873321587),(699,8634112174264918368306),(700,12986944727088460570656),(701,238048629882912),(702,63228093358106),(703,842273747041992818),(704,842273747645841542),(705,70730241049186286936604787),(707,37783396483988587696324687),(708,846779546498056307),(709,9335174021863693779058),(710,75263971181233261386203250),(711,1139547610493419634),(712,1103481976277581939),(719,1013423728498024481),(720,56630755057686),(721,58830449360938),(722,846779546565034098),(723,869297544567668850),(724,486447589735653418),(727,1745010702),(735,916146359718113031114648567858),(736,68723839295536),(737,842273745968218226),(738,563013732679901276),(739,6899902032168378056819),(740,63779392602162),(741,66528037625944),(742,986399379404505203),(743,3925396716716939097658544245706516263925776416),(744,9334597490184165007392),(745,213856219643910),(746,13651153631026661179442),(747,216055242899462),(748,218254266155014),(750,222652312666118),(751,224851335921670),(753,3449143),(755,3514655),(756,3547451),(757,1139547605325471858),(759,8634112174262502154254),(760,12214075418),(761,3383583),(762,70730204155719028157448218),(763,9334894770645156020338),(764,9335174016363585175666),(766,3547423),(768,9298194926832661831741),(770,9335174018562608398450),(771,4362567712),(772,106114953125934),(773,3186983),(776,3186987),(777,481917599077490714),(778,1346604327673872390),(781,7464550728467797728579036809797680),(782,481918149437284378),(784,3547439),(785,62126769430560),(786,3186995),(791,950359589014364275),(792,76171477274744371341623411),(793,274752016553869337),(794,3547447),(795,8486511193478528237590),(796,3416379),(797,50032745381907),(798,9335065914029274144883),(799,343),(802,136355885244595),(804,37783396483986388673036367),(805,563016481593196636),(806,2454429082889463320898803954155552),(807,3547457),(810,481935193277063238),(813,224306009833544),(816,109412029908202684592807978),(819,103371644061222677013790742),(820,508960090112991264),(821,3481935),(822,3514703),(823,7342801794834034060705374474338346),(824,16174923791),(825,563012083009683516),(828,8634112154473641828406),(830,508960090113040416),(831,1693422187489157224),(833,70729761325728686972256298),(834,3514711),(835,856729468851422489244722987090),(836,1013416029835419671),(837,91277847448039477437923375),(838,12322906976431257542670),(839,108203325485551235583762470),(840,3514715),(841,108203325485551235583762511),(842,827043686533867342118183862342),(843,864735114222420015),(846,3514721),(848,563003285842821152),(850,563016480385097808),(851,3449191),(852,3481959),(853,4243215061047036207136),(854,927825094242934862),(855,63225878470678),(856,4243233054552609906714),(857,1288072925882269703),(861,222659225526348),(863,1499200),(864,1139540460647653546),(865,3416435),(866,3449203),(867,103908211294240),(874,63228026224662),(875,6715177854913420378158),(876,869290945887281185),(877,4464630033127280484384),(879,1053911040066986044),(880,563016481593065532),(881,7718002743),(882,3416411),(883,9335065914028267380889),(884,7121285473553672781938),(885,12885393440),(900,63779392675890),(903,3691249690),(904,12684107808),(905,97311141625888),(909,15033868321),(910,66528037625953),(913,9334894775043940892811),(917,9298276029017134923869),(925,4868347825001918953369756634906656),(928,5503500310),(937,12215058455),(947,1053957225595887754),(956,58492806419147686679191482444850397207),(971,16711803063),(977,17531416866987303042629638),(986,623996742056138868812214173756),(989,1085491215791038497),(992,10469515297),(994,12282200097),(995,86447494243346121168486432),(996,1135012671697158205),(997,7708211984171665776226566818062434),(999,4612203994514123972650),(1002,12618090917005437296695),(1004,7018421895296153359916521843064858),(1005,10133700634),(1006,9150666050929377886298),(1007,1035947773545725979),(1009,1013430326775996573),(1010,160950038792278780000107315206),(1011,544997683828891680),(1013,1013424279059136545),(1014,12886147105),(1015,544999334170386520),(1016,68727597858920),(1017,119859249938454),(1018,11142297321521979711530),(1019,1441214007527989280),(1020,4169446102449846444111),(1021,1080969471202172961),(1022,129205167022126),(1023,614090803668837668371406192737),(1025,106394622792125094088638496),(1026,2877957813167284412422),(1027,614087780320775510529333788694),(1028,11438017253673466716182),(1029,569520125518051621866503356448),(1033,76473745650164371560136818),(1034,1035911485299933273),(1035,9298240005715526082607),(1036,113252851990550),(1037,138550947880992),(1038,792727004046802990),(1040,1013430325634900122),(1042,10552465435253220581402),(1043,113261374816278),(1044,851266649557827642),(1045,136901479989416),(1046,1008909129190473792),(1047,1139513522008596634),(1048,29058588710),(1049,93693927983656080322551830),(1050,1288079526508888075),(1051,842273747042017394),(1052,8302021240248908120221),(1053,2351296),(1054,1747449987975569480),(1056,8264992611671437213754),(1058,35737819275296),(1059,1693419987928932440),(1060,1013431426891784399),(1061,1139513521673158810),(1062,2170458016069233113461031004463114),(1065,12953419929),(1066,3481903),(1067,1914056233065988110),(1068,1008919579114192929),(1069,76170812655968332265775183),(1070,2914833287466688184342),(1072,856692290581895072426550837263),(1073,8855301948774091194400),(1074,1121502422705201312),(1075,1080969476168712304),(1076,8043645193034236928064),(1077,8302021235300099137689),(1078,8855491060922825105507),(1079,1117015865104736310),(1080,3416445),(1081,1139516821147631770),(1082,213310893555784),(1083,106114953085081),(1084,842267148361449518),(1085,1053965470992777249),(1089,3357685767769604374542),(1092,123708950945945),(1093,981897980947316763),(1094,1008926176184057889),(1096,12765664871794136965146),(1097,13208413754460270542886),(1101,7708226831593123118503808989888592),(1102,8855473083362115977238),(1103,10551902445167423258650),(1104,9150454358654194024600),(1105,8634062630277010899082),(1106,131954280620064),(1107,132506252214305),(1108,12765664871794136965179),(1109,7261716727097430491967127309467727),(1111,16174809121),(1112,5503500343),(1115,9298212975317508284491),(1116,8633918497494601515146),(1117,1859759),(1119,11142315338119445266446),(1120,1751939288917991434),(1121,12987016787981905813536),(1122,103916399558813),(1123,15502680096),(1124,13208332681418425950255),(1125,14020088509751603503133),(1129,13651725658005238079538),(1130,13824811023),(1131,3481963),(1132,50184320121860138040179832348880232454),(1135,3416427),(1136,11437499296285878313007),(1137,123708951232545),(1140,9298086821201158496334),(1141,1925166),(1143,131945757810735),(1145,14020088508102268911676),(1146,123323420671523352381849632),(1147,111225787599529898595065903),(1148,279803768761040289506057920541),(1149,5755947167478973161532),(1150,136904298930380),(1151,14315155332543531278408),(1152,4362559517),(1153,123709890977992),(1154,123158188490785),(1156,8080516178031825715357),(1161,9335151511563212128460),(1162,1139547610761625714),(1163,1121520016233603229),(1164,106115020226720),(1166,17833685210871661313736710),(1167,1135043461982617789),(1168,1892398),(1173,123709555318944),(1174,1117016416404635800),(1176,869297544030929050),(1177,123709823721632),(1181,12081004711),(1184,1288072927291588630),(1186,1139531116342124698),(1187,1139516821147631786),(1192,113648177709826071799431264),(1193,1035943925054292115),(1196,74962256262181963698995232),(1197,1441220604597633053),(1198,8634062628076712738963),(1199,8855450584058294812829),(1200,4612231017211802509372),(1202,1288061931168702486),(1205,136902151143596),(1206,9298240005718076661856),(1207,12987052816778052313120),(1210,8855419053355559501905),(1213,1139534414675976345),(1216,103375628089504462335557650),(1217,869290946088640665),(1218,157233854021658),(1219,130307229155533),(1220,16711606444),(1221,13208413754460270772294),(1226,1558296054712582203),(1228,27506124911574656590430214),(1230,106114617417881),(1231,20804198450),(1232,131955691233486),(1233,1842129479904903178),(1235,563012083009585200),(1236,986394433817034909),(1237,1139544861982859464),(1238,132504104632497),(1240,1288079524898275357),(1244,3099408830539973672970),(1245,869293695673008161),(1248,4206335084793312657414),(1249,4206317070394803175430),(1250,1441290423586218016),(1252,9298140911124588765262),(1255,896306371617738378730550288463),(1259,16711688364),(1263,132506251927705),(1265,10201784459),(1266,1035951069798907993),(1270,508960090381549647),(1271,37480832969660159670714408),(1273,1693419988130340905),(1274,114852565094406983399596124),(1276,869297543829495962),(1278,1504253408134668358),(1279,123624987840968476690931730),(1282,76473192009122789901680778),(1283,1139516821147566234),(1286,170436315242518),(1289,1085491220020101280),(1294,1540287703315791951),(1298,1139531115805499549),(1300,120960977158219),(1305,120960977551443),(1306,188024206442515),(1307,16711516313),(1308,1080990368231456839),(1310,1139540462862344349),(1312,66524815949856),(1315,17531343052985563827470346),(1317,10403111055),(1318,842273747646120104),(1319,9335133493862006169661),(1321,12618117938603604172822),(1322,8855364996965891448886),(1323,130306826453197),(1326,28110587807869520008265734),(1327,921139219441970303187357958226),(1329,1121530462131069129),(1331,76473708738656327737770163),(1333,13208413748962376736809),(1334,157233854021646),(1336,126456051843095),(1340,15033663521),(1341,2877899250978160459782),(1345,8855365002463449587776),(1349,896344759624742151614636867626),(1350,9334894775044209459368),(1351,8855473083357954695207),(1353,1139547610023592096),(1359,1630433370859986986),(1364,136902150946849),(1368,1396179110363324438),(1369,12886179873),(1370,224854087524358),(1371,11806479223652350337056),(1372,1747432393037717551),(1373,123709890822301),(1374,1819489987075645487),(1375,102816485294234),(1377,986394433816969373),(1379,119861331779730),(1380,1117015860943790113),(1382,4612194978516896579613),(1387,103366643761299),(1388,1288079523354746894),(1389,41874576557865098696580131602163679366),(1390,9298023808193931911324),(1392,12618608887593540714578),(1393,1013430325232271517),(1395,31131758528153741401669642),(1397,1013430876934242385),(1399,1396179110363324454),(1402,1139516820342177945),(1404,1013428677307007133),(1406,13651113095330943262770),(1408,1504258905759932430),(1411,15033958433),(1413,1504246261309063215),(1415,1080966175620202523),(1418,10552618574135507025946),(1419,103371201222221288081719318),(1420,12322934001327489499150),(1421,100954161410918088182415374),(1422,8855365002462174257199),(1423,927847080649941007),(1424,17531121683048928624328710),(1427,1581110),(1429,824256600088977543),(1431,6715407572583371096198),(1433,121510666330258),(1434,9335151508261589835914),(1435,100949475338874791158538254),(1436,102815948431406),(1438,2878011856362208878602),(1440,1139534415279685789),(1447,869298094256513184),(1453,7084400972809869197339),(1454,13577348635934797389872),(1456,1139531114798727325),(1460,12765628834750780792858),(1463,13355929156955920621615),(1466,1116992773347287094),(1468,136354475475033),(1471,1558308699096301594),(1473,9150638968851158327395),(1476,1974318),(1479,1135033563760001095),(1483,307042983687456023622700843014),(1485,9335174029561348718773),(1491,8633923006042299809964),(1493,1139540463198101692),(1495,1695790),(1497,224306882355276),(1508,120410617364555),(1511,846779546028318867),(1512,3408064),(1514,126447528566823),(1515,126456051392551),(1520,8265123242997524987979),(1522,1504245711217672239),(1523,9298212941231439978587),(1524,20804198438),(1530,1008919572671488015),(1532,131954280636463),(1533,12618554831199376441414),(1536,1080983769819512859),(1541,1837537373954220104),(1544,4362469408),(1548,6510092348),(1552,213858702778378),(1559,869298094189404320),(1561,131956429406289),(1562,1693419988130340967),(1563,4612194984015663063088),(1564,767614100285683728870908674075),(1566,61479310120983581885907971940762877992),(1567,222654258888719),(1571,1035951069798907937),(1572,1288142746280001558),(1573,11585037196439035723823),(1575,3506368),(1583,76169411027718040785748122),(1584,1490967),(1589,13208332681419029930031),(1591,1288149350664822816),(1593,2454461274771610029127131088437254),(1597,1288072927291637782),(1598,1288072927291637785),(1608,25390246441301327309316143),(1613,119858981978135),(1614,1288115259294613518),(1618,119857237680263),(1619,37782510950181813489213480),(1632,104584701487576381735501857),(1633,170431214968879),(1634,231454110310447),(1638,10469777441),(1654,74962256266685568695664792),(1656,9298275991627162722397),(1661,9298240005716868702286),(1668,1135026965348057115),(1672,9298212957725321977899),(1676,1053939631262097546),(1679,10200997911),(1686,10470228001),(1689,103371644061172647422713878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec20e8c8f50f61 0x2ecc35541eb89da 0x8be51483088447 0x5460a881d10842) (w 0x71e46381c700f5 0x1d843b2814f0311 0x115406c418987fa 0x19b459b812881b3)) (q (w 0x8fc4f241d1873a 0x2ad411140c5818a 0xd6c0948101012a 0x2a212bc39d0bce) (w 0x219c11180db06d2 0x86c054425985d2 0xd7c34c825906e2 0xa1c11140a985d2))) (q (q (w 0x15c02885df0152 0x1a641748a3504ae 0x3141ce868506be 0xff400181c70312) (w 0x15e37e88c700f6 0x23e4fe808f022d 0xba41cd87790cf9 0x1a643b08765029e)) (q (w 0x2a61ce866d06be 0x28418a809d0839 0x7440808b1b015a 0x19b42f3835f0d32) (w 0x8fc390409d873a 0xc3d5839b010e 0xba4047839a8143 0xf64210833503d6)))) (q (q (q (w 0x2841b8867d1186 0xe7434c866d0152 0x143446383fd06be 0x23e001807b00ae) (w 0xaec15b823d0c09 0x141c06c85b5091e 0x6d411740a1839a 0x54404e835b0142)) (q (w 0x1a640568095156a 0xd7c07280fd06b6 0x23c37a80590df2 0x1ec02b88c70006) (w 0xf0202bc7010dfa 0x15c188407b8282 0x244c52b85b0811f 0x150c2a385570712))) (q (q (w 0x1bdc04b87f2813b 0x2b441040a1807e 0x1e1405b872e8153 0x72c25c8974816f) (w 0x3661f08142818b 0x1bd408bc097065d 0x168a0a0cb270a2e 0x5020a1c1671386)) (q (w 0x48421741418a2a 0x546356878a829f 0x21c43728639016d 0xfc37186f6816f) (w 0x90c078812e8313 0xe1a078c24b0492 0x267a0dac47f1266 0x5540dd8139123a))))) (q (q (q (q (w 0x2f40d58155917e 0x18841c285e301ea 0x5f20d5c1670706 0x3d405e8c0102aa) (w 0xe0c31083850bc6 0x556382803f0dee 0x107422a81ab08d1 0x22fc09c8143062a)) (q (w 0x2b407a80bd0172 0x1c1205cc3830c42 0x25c41387070356 0xfc0a086f70dea) (w 0x142428785170a2a 0x115451e41398df2 0x1ac45ea8c388283 0x178c0b38b2703c6))) (q (q (w 0x4e41c18621070a 0xa143d8417d8e0a 0x6ec48e82268357 0x6ac345813b037e) (w 0x1c1401f889d017a 0xe0c31083850bc6 0x29b402a8985012e 0x6ee37a839d0bce)) (q (w 0x11540a08a9f0839 0x1ce0df80728283 0x1a2c09d8227161e 0x1540dd81410e6a) (w 0x29b44b280ad017a 0x59c5938097130a 0xe742f386f50e0a 0xe0c31083850bc6)))) (q (q (q (w 0x50609c838b11be 0x8920d5c1ab0f55 0x178c0d581bb8276 0x6ae01f86f7070a) (w 0x59c07a85530171 0x260416a83228173 0x19dc331865f0286 0x142ec85d70376)) (q (w 0x184c02a804f03c2 0x6ac05c89410b5e 0x178c0a086f7012e 0xe741c285e70d0a) (w 0x1c1409c803f07fa 0x3422002c6f502fa 0x179c4c28c01050a 0x15403940b9873a))) (q (q (w 0x1a2c09d85531872 0x59c3ef80bd1802 0xe0c31083850bc6 0xebc0ab891c80e7) (w 0x62c14c80db0d0e 0x146c32186cd0712 0x13c61f847901ae 0x24c0eb81d9043e)) (q (w 0x184c30e8101011a 0x2e42cc80730782 0xe7436985e70d22 0x123c1608b2706be) (w 0x5f438281670272 0xa62039c0050dea 0x122c0868b6f09c6 0x1a8c321879d0f56)))))) (q (q (q (q (q (w 0x237c2cc8c3f0376 0x16bc0ec81e10bc6 0x18741c2838b0356 0x1bdc0aa80970c26) (w 0x1bd40be800500e6 0x1c1409c803f0582 0x302c461805a800b 0x16e2ec85df0bda)) (q (w 0x2012039c1390e05 0x128205cc0c10736 0x4fc1778227014e 0x2e41c286a70bc6) (w 0x179c371809714da 0x26140d08073073a 0x14593839d0bce 0x29e16080f080e7))) (q (q (w 0x29c20c86d90e79 0x1c8205cc10d0e3a 0x2e408384691306 0x1cc38087030222) (w 0x224a002c139000a 0x24c09f8129002a 0x19a200ac3850d4e 0x20cc2a9407387d6)) (q (w 0x6ec38140938276 0xe142f185130dea 0x1bdc04b8139000a 0x2022002c50d007e) (w 0xe142f1803f012e 0x1437b86f50272 0xea41624005807e 0x3c61d386f68173)))) (q (q (q (w 0x2c62002c0050df1 0x1460288101006e 0x211a088c6350375 0x1e1c3c1878b02a2) (w 0x50640486f4827f 0x25c1c186350a26 0x50e09c803f0dee 0x26520aac8531a59)) (q (w 0x108435985711332 0x6d4060815d05f2 0x24b437f813f19da 0x1a142f38097020e) (w 0xd7c369839d0d22 0xf04056819a8183 0x2a41e0417d877e 0xfc00286f7012e))) (q (q (w 0x24b40be83fa8153 0x116457c80971266 0x1bdc08f844b10d6 0x2e005803f000a) (w 0x2e005803f0149 0x1be40c482df102d 0x1bdc0838143000a 0x2c28c86f5007e)) (q (w 0x31840548026814b 0xe2457040a9807e 0x11f406583d909b2 0x1a142258821019e) (w 0x50c09c848f073a 0x41c0528005007e 0x28cc570417d8152 0x11fc0da83d90682))))) (q (q (q (q (w 0x3a20c4c03f08fa 0x226c12587c31562 0x111c22487eb06ce 0x1c1469681890842) (w 0x1be404b817d0e0e 0x29405481070dee 0x1a1431a86bd0dba 0x141ce838306be)) (q (w 0x29609c803f0286 0xe0408c8d2d0015 0x2e00280a5029e 0x24cc50980cf00f1) (w 0x14052811f0896 0x2a2005c1430016 0x2940a7800b1a5a 0x14640a0400b800a))) (q (q (w 0x222468f83830c6a 0x4e4002803f0dee 0xfe401f85f080f3 0x2eba052c00b00f2) (w 0x1c1437c897b0356 0x29437b80971a5a 0x4e4002803f00f2 0x2c05040798286)) (q (w 0x235404987de8143 0xe0c31a86f5104e 0x2684124858c8127 0x267406089170dc6) (w 0x25c37c80930352 0x123c37b811f0142 0x4e40058005007e 0x1c3a049c0790286)))) (q (q (q (w 0x1bdc005809307f2 0x2dc3c640a1807e 0xc1438640a58efe 0x1be44138af5014a) (w 0x25c1c58d2d0e0a 0xfe405081070dee 0xfc0a180790126 0xa4c44540798016)) (q (w 0x16ba049c0f50fbe 0x1bfc04980a18ce2 0x142c1ce86850fe6 0x4e437b89df1a3e) (w 0x1e40058005007e 0x1bdc04b80a0800b 0xfe403c803f0a16 0x1efa002c00b000a))) (q (q (w 0x1cac1f080c50cfa 0x2bf2005c8031392 0x1e63c1878b11d2 0x270404c85650e81) (w 0xba4635805302ca 0xe0c31a84c50276 0xeda029c3850d4e 0x168a049c47903fe)) (q (w 0x1b142a383891792 0x28e44644099870a 0x2961ec85a08143 0x1bd2054c1770de9) (w 0x22ec37a40b78392 0x3160d089528183 0x2812074c4710de9 0x2cbc37a41198342))))))) (q (q (q (q (q (q (w 0x4e659586f4823f 0x1bd20a0c4910de9 0x6a437a4143979e 0x5961e286f4829f) (w 0x1220bbc1a11171 0x2b6c37a40498342 0x62e0d0838c82fb 0x25720cdc1a1174d)) (q (w 0x68468c41a98342 0x6ae17886f48343 0x1bd20dac63d0de9 0x11d437a41bb8bee) (w 0x29e05386f4837f 0x214a0e3c42113d9 0x14001414f829e 0x72600286fa8007))) (q (q (w 0x72e0838b411565 0x89a0e8c7bb1565 0x4ec33e88c30122 0x1ddc3b68a8303c6) (w 0x143ac87730ee2 0xe0c31a835f0d32 0x246311839d0cda 0x1d940f0ca8f15dd)) (q (w 0xe0c31a821d0122 0x1dcc029876c8123 0x1eaa029c0050eb2 0x121402986230142) (w 0x8742888091081e 0xc47583850d4e 0x61c30a816e80a7 0x88411280310022)))) (q (q (q (w 0x4ec29387f515de 0x9ec0998c3c8123 0x1d840f1827d15de 0x2460e080fb0122) (w 0x14c050c005160d 0x72c1fb87ec80a7 0x7ae00288a483c7 0x1be437d809103c1)) (q (w 0x1614262821d000a 0x18841af86470b32 0xe1436283830c6a 0x1272048c00311d6) (w 0x2a4c08388630c46 0x163c22f84a7061a 0x121447e83351026 0x2440e6840f046e))) (q (q (w 0x14c47583850d4e 0x14e001821d000a 0x13e02780550fc9 0x206a02ac30b0985) (w 0x238a029c1c900a6 0x2840294091800a 0x784048805283c3 0xbe404b856883ff)) (q (w 0x10842258abb0dfe 0x1c437e83f708fa 0x41c0028ab30df2 0xe7434883830bfa) (w 0x78402981ff0392 0x136a029c5070006 0xd7c32387270c66 0x14e287805280e3))))) (q (q (q (q (w 0x199432d82fd0d29 0x7fe16d844c83c3 0x1ea2047c005011d 0x1ecc3db878504b6) (w 0xd7c35e86990f3e 0x88643687aa8437 0x181a038c4ed00e1 0x1b1c2dd42258f92)) (q (w 0x2da41ac84210a46 0x155c015853d0062 0x151c2a183ab0732 0x1b141ce86910cda) (w 0x138c26e8661070a 0x237c18d84cb09c2 0x273c3ba402b8716 0x1df43bb876d0ede))) (q (q (w 0x29c4357422f8ee6 0x1f4101423791c2 0x11544a280eb0772 0x24c1088b9a80fb) (w 0xdf4029821d08f2 0x844490848e8423 0x123a12bc00300a6 0x14c00182110a2a)) (q (w 0xf640d8876e84b3 0x1dc43b689ed0636 0x63404241b18eee 0x312c0ec82590362) (w 0xb4448a842104f2 0x237c5b784dd0672 0xe2c2d186470bd2 0x1c140b3835f0706)))) (q (q (q (w 0x844242848f04ae 0x14c00285990006 0x13b438686f906fa 0x1702042c6f90392) (w 0x2120b3c7bf11de 0x128c3e340858142 0xfdc08e847d0896 0x6c6276873e831b)) (q (w 0x1be410e8901031a 0x191c00181c9010a 0x95c1c185fd06be 0x1be40e4825700e2) (w 0xfdc3a98c48831b 0x844247845b0a2a 0x179c042837d043a 0x6340028053189e))) (q (q (w 0xa143be42598006 0x1c212dc7770eea 0x45c48081b11112 0x1be4002825904b6) (w 0x1c60428053031a 0x11f416783f70ea5 0x9942b3842103b2 0x1c34382828109be)) (q (w 0xc2c287070df6 0x8740028bd110e2 0x41c04286f906fa 0x45e029825700e2) (w 0x12941f984dd1355 0x2a4c247836708b6 0xdf40018211039a 0xd7c35e81c9020e)))))) (q (q (q (q (q (w 0x14c08b8071010a 0x170438640718e0e 0x45c03886f90382 0x72403881670392) (w 0x8da038c6f9022e 0x2161c18635043a 0x45e0b181b90fe9 0x2140b1cb8900e1)) (q (w 0x83c04940858df2 0x874247808508f2 0x1c4284800300a6 0x24e00288ae810b) (w 0x154c08b81bd009d 0x1ee468887b10fea 0x14c04283830c42 0x128c0e481630df2))) (q (q (w 0x72437c835f0c8e 0x742029c0a1009f 0x13c0e48071000a 0x1424038404f80a6) (w 0x14e37b804f809e 0x722038c2dd03fd 0x2ccc19a408583ba 0x2840424117958e)) (q (w 0x21628580850122 0x1402980570391 0x1fc43c64057810a 0x1aa425486930ae6) (w 0x21437e40918742 0x58e34987048143 0x3be3bf815101dd 0x1dc30380e10f91)))) (q (q (q (w 0x14102854d045a 0x32c4a289c480ef 0x11cc09882050a9a 0x21437e82e90e0a) (w 0xaf2065c3830c9e 0xe24056895f01c2 0x16843a083c107b2 0x129c02b80cb0102)) (q (w 0x1aa438284870936 0x21437e82e90742 0x1dc04080268197 0x1c1423981310196) (w 0x72437c86fd05d2 0xc042805311d6 0x1c12013c70300ae 0x23ac37e86ff1152))) (q (q (w 0x1be41ce8691010a 0xfdc19a4027804e 0x13b4043870d0de2 0x112411240778736) (w 0x1be405080770896 0x15c1fe80050392 0x1de38180270006 0x206c043c30f0b15)) (q (w 0x23ac24780770392 0x229401380570006 0x9e0f58921000a 0x1fb202bcc7d0de1) (w 0xc0028077847e 0x9e02780270dee 0x214047404f9712 0x196c05c8a1c811f))))) (q (q (q (q (w 0x2c044d1836d1766 0x17f43358685017a 0xe841ce80e506b6 0x1dc458f87730706) (w 0x1404787590eda 0x16464e408f810a 0xe0c2fe86f90142 0x9c027808f13be)) (q (w 0x313c2f38056811f 0x1604280050dfa 0x12027c08f009e 0xc4908053047e) (w 0x24c0134003809e 0xba440a40038006 0x16077812d1a66 0x9e1ce86850ccd))) (q (q (w 0x13e20f80c50b99 0x1ec43dc8b8f08e5 0x15e12a800280a7 0xc1508b390a75) (w 0x23e2c8834a810b 0x21404f894715ae 0x1352042c0030542 0xaac12984550426)) (q (w 0xa344f740938006 0xacc14885a30672 0x1ecc1108a6b04c6 0x1d443d587bd0e72) (w 0xe84354835f0c8e 0x191407f85ba8143 0x94c22a89450652 0x2e600180d10556)))) (q (q (q (w 0x230c1aa80af0869 0x32e47c88c2817b 0x191c4a88a4f0565 0xbc3d740ef8da6) (w 0x284077873b0fce 0x5841af80930df6 0x135c533402f8b32 0x28941298455128a)) (q (w 0x24e00180d10556 0xba050c0cb1481 0x2ce44758085175e 0x2e4049402f8006) (w 0x23ac042802f120a 0x1b043888532805f 0x193205cc00309ba 0x2e412f8b5d038a))) (q (q (w 0xd7c35e84a90186 0x2e624383a111ae 0x1cd43c180a10565 0x191c38580730172) (w 0xc5b0835f0d32 0xa441f480e68143 0xacc535896f0ba2 0x1eac3de87390442)) (q (w 0x3bc05087510f0e 0x1aa41af86990c8e 0x86c37d809f0742 0xc5b089050b32) (w 0x23ac042802f175e 0x108418a80b0805f 0x1ec426f864b099e 0x14dc04c84870f5e)))))))) (q (q (q (q (q (q (q (w 0x235c06889a903ae 0xc1c286c50742 0x1ebc3e787c2810b 0x1ee4095867e813f) (w 0x2861af86d30f6e 0x168c4c580bd0ead 0x1a6424387cf1516 0x1aa41c185fd06be)) (q (w 0x2e603983a111ae 0x2f63d88acd0f05 0xd4405740c38172 0x884237843b0b46) (w 0x30c3a887870f7e 0xe0c2fe835f0d32 0x30e04f87bc815f 0x1bcc0618ccd015d))) (q (q (w 0x5843828701010a 0x87c04c4085975e 0x1ec4243868f00f6 0x1aa41fe87570f1a) (w 0x329a03dc0570742 0x27d44b087730156 0x191c039807b0f9e 0x11da03dc35f0dba)) (q (w 0xe2403d8221097e 0x2bc37980d11146 0x1ee00180a10186 0x32e3ce896d04c5) (w 0x216425a86930e0d 0x28406180cb00f6 0x5840548baf010a 0x1ee00183a10d52)))) (q (q (q (w 0x2c82042cac30005 0x40409480610a7a 0x6dc0c2881d009a 0x262c30d81310036) (w 0x1af424384a90d1e 0x1aa41c185fd06be 0x2bc05e80570742 0x232c1f484e68037)) (q (w 0x25bc20a8a6b03b6 0x88429b84bf050e 0x1d443c387ab0f7e 0xd7c36e86990036) (w 0xe1436283a10d52 0x1ef467888c28037 0x1bcc666801b0f16 0x1c143808baf010a))) (q (q (w 0xbc03d835f0d32 0xacc037401b91d6 0x2ac0288a4680df 0xa5430087a70172) (w 0x1bcc37d80790522 0x14cc06881d7040e 0x1bc13c827304de 0xe0c2fe835f0c8e)) (q (w 0xe1436283a10cd6 0xc02b80a100f6 0x216434984b480df 0x2841d086a900de) (w 0x6c5d787070e16 0x26200dc8eb005e 0x26a40eb8703090e 0xa017c00301a2))))) (q (q (q (q (w 0xbc3824025804a 0x2b3439a402f82c2 0x1c34037c7cf0f06 0x30cc21d407982c2) (w 0xbc03c87bf0e72 0x1c040538705004a 0xbe5d7801b11d6 0xf0452f8c210d91)) (q (w 0x107420b80ad0712 0x10841d685a3062a 0x19f44618051090e 0x1a643ab878d0f62) (w 0x19ac1c185fd06be 0x1e61c286c50742 0x18bc451406f80de 0xc55f827701d2))) (q (q (w 0x16e046805a80f7 0x1d1a055c0110e52 0x440558acd00b6 0xdd421d873480b7) (w 0xc426f805b0146 0xd7c35e869900de 0x4041e0870d0e0e 0x214012807b015a)) (q (w 0x1c040538baf005e 0x23ac1c185fd0e0a 0x1e7a017c01b0b0a 0x7bc001405b8196) (w 0x2be0f980028157 0xa05cc2a50005 0x5d400140bd8546 0x32e0bd80028187)))) (q (q (q (w 0xa073c7fd0005 0x35400140ef832a 0x34e069800281ab 0xa068c0d10005) (w 0x9a400140ff84da 0x33606680028257 0xa096c29f0005 0x9bc00140c98192)) (q (w 0x59e139800282a3 0xa0bac2750005 0xaac001417b84e2 0x65613b8002831b) (w 0x7a20b7c05702dd 0x15c0b641b180ae 0x7160fc800282db 0xa0e4cb390005))) (q (q (w 0xa7400140a98152 0x7660fe800283a3 0xa0eec1f70005 0x5cc00141e984ce) (w 0x7ae154800282e7 0xa0f7c2a70005 0x15c42041f384d6 0x7e602b882883ef)) (q (w 0xa0fec2c70005 0xb8c00141ff9262 0x1b60368002840b 0xa103cad70005) (w 0x3a4001420f88c6 0x846503800281d3 0x2c8208cc1190005 0x2d84001421380ae)))))) (q (q (q (q (q (w 0x8de5268002844b 0xa129c4d30005 0x15c14b41438286 0x31e02b80c684ab) (w 0xa12bc8c50005 0x153c00142598e46 0x5960b2800284b7 0xa12ec32b0005)) (q (w 0x5dc001425f98be 0x2c6058800282ef 0xa132c57f0005 0x242400142678b12) (w 0x62e0c5800284d3 0xa135c9f90005 0x1694001419b8336 0x6a60d4800284db))) (q (q (w 0xa010c0210005 0x15c0f641ab8356 0x9be2e1800283db 0xa138c5c70005) (w 0x7c001401d803a 0x7d60fa8002803f 0xa139cae30005 0xa6c00142758b4e)) (q (w 0x9ee439800284ef 0xa13ec0570f45 0x1d4001427f9352 0xee01d800280eb) (w 0xa0dac1b50005 0x2afc00142818f96 0x6ee0dd8002850b 0xa144c8790005)))) (q (q (q (w 0x6fc00142918dd2 0xa4e3f18002837f 0xa14bc2d30005 0x20b400142998b02) (w 0xa7637380028537 0xa14fc8370005 0x212c00142a1944a 0xa9654680028547)) (q (w 0xa076c05701d9 0x15c0594003905e 0xae02b802a8167 0x304202bc8eb0e09) (w 0x230c258876d0a46 0x168c18a83e30842 0xd7c34c848704c6 0x15c017870302c2))) (q (q (w 0x2ebc00d88eb00e2 0xf5c1c488a280e3 0x261404b82e9015a 0x1c43a5879d0f02) (w 0x1a141c185fd0e0e 0x2ebc05488eb073a 0xc5421080b080e3 0x137c14584cf1186)) (q (w 0xd7c34c806f00f2 0x227a037c3a111ae 0x10840f284b1018e 0x36c06880b10132) (w 0xe0c2fe810307fa 0x1e62d1831f062a 0x88403c895b0e71 0x1d443bb87870f7e))))) (q (q (q (q (w 0x16c1af864700de 0x1614475805700e2 0x2ebc0b0802f0036 0xc5415082ae80af) (w 0x241425a85050f9e 0x58402b87070e0a 0x78202bc02f11d6 0xeb421c808d0bbe)) (q (w 0xdc408180510782 0x1e14056867d1186 0x1ecc39b8baf00f6 0x1a641fe874f0f3e) (w 0x19ac1c185fd06be 0x27202dc2250742 0xd542108473043e 0x168c0198a7b1186))) (q (q (w 0x1b141af8699090e 0x17f40808011070a 0x2b41e0808d0706 0x1c637b870300f6) (w 0x61c12884f91505 0xd7c35e84e3030a 0x19433c854680f3 0x84a04cc08d00c6)) (q (w 0x1c403cc03100f2 0x17f4080801100b6 0x2b41e080990706 0x8944828baf00f6) (w 0x57c58a83850d8a 0x1ec05683830bfa 0x16e1128905175e 0x1ee439b8acd0f09)))) (q (q (q (w 0xc6018821280e3 0x57c038807900dd 0x44068805b0b0a 0x2641c185fd0202) (w 0x1b1403d80ad0782 0xc1c39c406f870a 0x34403787770f7e 0x15c02d8baf00f6)) (q (w 0x6e475801b005e 0xabc06884870501 0x1c1c3828905096a 0xbc02b805b0036) (w 0xd7c1d086dd11ae 0x7b4399401b91d6 0x35a017c74b0ee2 0x15e14480ef046a))) (q (q (w 0xbc02dc0d9100d 0xff41c186f7012e 0xff404b805a805f 0x1e9c059898480b7) (w 0x1be3ce87710f02 0x2ebc37b805b0e01 0x7a41a5405b8036 0x25aa038c1cd08f2)) (q (w 0x1e624781c9041e 0x2663d484530f09 0x133c24c83550f05 0x20c404c84df0502) (w 0xe243a08a39171e 0x29b431b80ad1146 0x1a641fe8097130a 0xe0c2fe835f0dba))))))) (q (q (q (q (q (q (w 0x1bdc1d088d70cd6 0x264037874a8133 0x5841c185fd00f2 0x123c0e480710152) (w 0x6c4758baf00b6 0x1e0c61a878a80b7 0x17e41da82a280df 0xe2457083d9066a)) (q (w 0xe7410783b70d0a 0x23ac2478025005e 0x16c1128baf0036 0x1b4c25d806e805f) (w 0x104427d406f8d32 0x1340b540798256 0xf8404b86368133 0x27637b870b0e02))) (q (q (w 0x25c5368099044d 0x1ca204cc6350bfa 0x1d443a38757159a 0x75c04286090132) (w 0x1ddc61b876c8163 0x2b7416481f90eea 0x1d12059c279036e 0x2c405980990c0e)) (q (w 0x59c0ca827903ae 0xe0c1af86470072 0x27410783fd1016 0x123c02d8baf005e) (w 0x2de2017c01b11d6 0xe240978ae1048e 0x2a40e488a304ea 0x16c0688ccc80b7)))) (q (q (q (w 0x2ebc475863f0e02 0xbc583801b005e 0x1cf438e87348037 0x1c04042810d08d2) (w 0x6e017801b160e 0x6c02dc0a7160d 0x7ac152401b805e 0xe0c2fe818e805f)) (q (w 0x6dc0ce86fa813b 0xd7c323809d103a 0x1e04349879e814f 0x1aa429f87a50f3a) (w 0x2de2058c7070742 0x1e740068a1d0272 0xe241ce86850a7e 0x7142a481fd0356))) (q (q (w 0x123c01d80b10042 0x20aa058c8eb0036 0x2c4059c23d0392 0x30cc11c40d98036) (w 0x8f40068139005e 0x5440ca81ab01a6 0x3643cb823d04d2 0x1bf2017c01b0162)) (q (w 0xa8c379870d159a 0x8dc3cb82690e0e 0x16dc0fd410d847a 0x10840db8199033a) (w 0x30cc04e84b1103a 0x35409582990292 0xd7c323810d015a 0x3643cb8269007e))))) (q (q (q (q (w 0x2c411e802f046e 0x2072017c7010036 0x340cb8149003a 0x11c11f80b0803b) (w 0x2e2400d803f005e 0x1ebc2b7878a8037 0xbe570886f07c2 0x4ba04ecb830f5d)) (q (w 0x2bc26a40b18172 0x326c01340af83d2 0x1c0401783e10726 0x2ebc385839d0d0a) (w 0x2e613c8166805f 0x29ea017c01b005d 0x102c1e08033011a 0x1cb400a8b5b15b2))) (q (q (w 0x1d143b7877310d2 0xe7434883830bfa 0x166413c818d1832 0x230c159886881b3) (w 0x193c13c818d01b2 0x3661af86990706 0x172c09b85790a71 0x1d143b6876f0ee6)) (q (w 0xd7c34c83830bfa 0x436039839d0cda 0x2cd42ab83e100dd 0x9407380a901b2) (w 0x2ebc00d870706be 0x230c42683c080df 0x1e2c3cc8051026e 0x1bc3de875512b2)))) (q (q (q (w 0x86c2fe86990cda 0x6c1c1835f073a 0x1be0738baf0b32 0x12d444687f90ff5) (w 0x94037870510b2 0x1c040738baf0036 0x193c159877680df 0x36613c838301b2)) (q (w 0x63410889050e16 0x1c0403781670036 0x7a448f814080df 0x1d2435087568283) (w 0x1a64005415f94aa 0x2ebc00d806f06be 0x1d4c529813e82d7 0x9d443b413f988e))) (q (q (w 0x192442c418f8392 0x6661578707096a 0x1ffc1f0813f031e 0xe74369868502d6) (w 0xbc00d80e706be 0x3332017cbaf00de 0x5ac1f0819904d6 0x2ebc037802f0e16)) (q (w 0x19843a3402f8e02 0x16e2037c74d0e92 0x7540c085570842 0xd7c369851f0a46) (w 0x54209fca4109ba 0x29ea0b5c207011e 0xcc1f48c2111fe 0x4fc04684cf0a4a)))))) (q (q (q (q (q (w 0x4403983a111ae 0xcc0e180308067 0x1bdc0088a41011a 0xe0c2fe83c10202) (w 0x166410d80d9021a 0x14442640318e0e 0x1e2c3cc83c11186 0x1c1c018875512b2)) (q (w 0x86c2fe86990cda 0x16641c1835f073a 0x2b44758baf004a 0x1a64005801b005e) (w 0x2e5d7801b06be 0xc63bf88ab0f29 0x1e0a019c39311d6 0x2e3c38e879110c2))) (q (q (w 0x1a4404b82f50b5e 0x1e1a039c3e1073a 0x1cc3d587950026 0x9405688eb0ffe) (w 0x2ebc00586f7160e 0x2e380802f0036 0x121c00182d70b45 0xe1436287850e5e)) (q (w 0xdc409a867c8027 0xd7c34c83830bfa 0x4a017c39d0cda 0x6340b3878302c2) (w 0x173c3c840138e5e 0x1d42039c77f0f2a 0x4c09b87ab0faa 0xf7c1ed8073016a)))) (q (q (q (w 0x1a14348873b0fb2 0xe742fe86990cda 0x2ebc475838306be 0xedc0ec81168027) (w 0x23ac247801308f2 0x1f62009c01b0016 0x1a441c185fd015a 0x2365d788eb073a)) (q (w 0x2341db85eb022d 0x6c475848f0026 0x18ec07640138016 0x121c0288103011b) (w 0x1ec43dc878d116e 0x17f447587bf0f36 0x235c1ce866d0706 0x18440b640d98742))) (q (q (w 0x10cc051818510ea 0x1443e784df186e 0x1e443c982871186 0xe0c2fe877f0f2a) (w 0x19b41af86bd0d32 0x33ec1454051873a 0xf5c1a88b3c8147 0x29b405d80bf080e)) (q (w 0x109c3ec8393012e 0x1a4406c80510d42 0xe740af85fd0d0a 0x119a05dc8eb0706) (w 0x40c461863b0ba6 0x1e3445b867d106a 0x1a641c185fd0f72 0x33ec1e340d986be))))) (q (q (q (q (w 0x109c180837106e6 0x1bfc06c84b90d42 0x1b7434c85850e0e 0x2ec475815f06be) (w 0x2c00d8013175e 0x2e24380800b00b6 0x22dc243808c8017 0xe8446b87b10f72)) (q (w 0x4e1c185fd106a 0x1db202dc03b0015 0xe3c1d1408d8db6 0x177c2e9865b107a) (w 0x15e441a896f0c76 0x1c1437f808d0636 0xd7c34c83830bfa 0x2c1c01f802d001e))) (q (q (w 0x2c01f801b0e16 0x1e02007c05b11d6 0x1e743c787a5033e 0x1d400d805b001e) (w 0x2c00d88eb091e 0x9e40568174801f 0x2b40ca405b82c2 0x236040822b0782)) (q (w 0x2ee09781eb0285 0x12f4111815d13fd 0x1e141b8857905d2 0xe0c2fe87a90f26) (w 0x1a44342866d0d32 0x1ca06cc35f073a 0x1dfc33e83db07be 0x75c01585be80e7)))) (q (q (q (w 0x2b40f585f502a2 0x1b1401f8259025e 0x2092086c487070a 0x2b40eb85f50056) (w 0x52411f82a3045a 0x121c086800d1312 0x2341c185fd007e 0x36411e80bb0166)) (q (w 0xbc448402b91d6 0x364039802b0f06 0xd7c34c82330e0e 0xe7434886850cda) (w 0x1443cd402b91d6 0x140402d8346805f 0x16fc4e480a303ae 0x119c31d88c080a3))) (q (q (w 0x195441a88c30d1a 0x1441b8867d0636 0x1b7433686910d8a 0x36401785fd0d32) (w 0xe0c1af839d070a 0x2ebc00d87070056 0x3e005800f11d6 0xc6c243836101d9)) (q (w 0x3e5c4800e8057 0xba41c9831b0699 0x1c1425a888d10b2 0x14641a802a805f) (w 0xe842f3866d11ae 0x2f843c0839d0c76 0x3c3ce878f0f3e 0x6c4758baf005e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2007c00b007e 0x3c00d88eb091e 0x724038400b8016 0x261c179400f9712) (w 0x1c2a00dc4490776 0xe84354870302c6 0x6c5c487070146 0xe7c3428ae107b2)) (q (w 0xa24451839d0712 0x2ebc074816101ce 0x23ac03d401b8016 0x160a00dcbaf0036) (w 0x6c004827101ce 0x106a00dc0e9175e 0x15a017c4450402 0x2e2448940578152))) (q (q (w 0x1124070825d0c8a 0x2645ba8ae080b7 0x91c1ce83830d0a 0x2ebc0ff8609025e) (w 0x6541c481d7050a 0x6c475848f00ae 0x4743a982ce80e3 0x1c40be86f704e6)) (q (w 0x1b4006805b03ae 0x23ac2478057032a 0x104005801b037e 0x3402d891f0306) (w 0x6fc02b806d032a 0x23ac247800b005e 0x1a1457040418036 0x11ec02dc39d07b2)))) (q (q (q (w 0x112420e83310682 0x11ea038c8a30712 0x5e2039c41d0ece 0x75c078408d923e) (w 0x1c40a0817b0177 0x104003800b005e 0xbe00d8baf11d6 0x2e242d8814b0839)) (q (w 0x2ec0ca40418892 0x7a426a402f805e 0x366337877480e3 0x5ec13d82790566) (w 0xe8446b835f0c8e 0x2e240b080af01db 0x2be0e488eb0512 0x2e24076856d011d))) (q (q (w 0x23ac5d780af0012 0x23e0e48161005e 0x1e443cd87cf0f25 0x4c4e78702815f) (w 0xe742f381030e0a 0x28c37b83a111ae 0x23c38380af175e 0x23e01788eb02c2)) (q (w 0x23a076c1b70339 0x2bc3ca408f9712 0x224142812e815f 0x172044c11f016e) (w 0x9c202ec08901d2 0x23c5d7805d0012 0x1dcc028877480bb 0x9e4303876d0ede))))) (q (q (q (q (w 0x23c138816700be 0x235c1ce866d0bce 0x17401788eb0742 0x1a241674051975e) (w 0x1d4436b868280bb 0x30bc02e87490eae 0x2ebc24f81d703d2 0xbc0058275004a)) (q (w 0x39c247816100a2 0x1d144d8872c80bb 0x6ec13c86070ede 0x2261ce85e7037e) (w 0x24047c0bb09fd 0x39c247805d0112 0x50202ec051005e 0x2a40df80ef077a))) (q (q (w 0x2ee0f4808c8113 0x24073848f011d 0x17424780510112 0x1465c480e7005e) (w 0x17613c82110dd5 0x2d7431d81850425 0x5426f831b0b52 0x1df43ba876d106a)) (q (w 0x191c159876f0ee6 0xe742f3835f0d7a 0x1bdc04c8382802b 0x23e0ca808983ae) (w 0x23c30480150eed 0x2ebc14286f70566 0x59c13c835f0c8e 0x1c2c01788eb00ba)))) (q (q (q (w 0x565c4805102ce 0x1c1c38287cf0e05 0x1bc3a7402f8e1a 0x176046815080a3) (w 0x1fb200ac0390029 0x26ea037c107053a 0x552046c2750522 0x41c03d80cf0392)) (q (w 0x22ac07a857c811f 0x53c27e810906f6 0x10841b3870b000a 0x9c1ec847d0902) (w 0x2e240128097011e 0x5437b81070016 0xe7434886850cda 0x23ac5d783a10d52))) (q (q (w 0x23e0838192800b 0x28c057866110b5 0xf640e588af0142 0x1bdc0058097039e) (w 0xe8446b8385002a 0x6c00288eb175e 0x5ac0c68ab2819f 0x5400581b51712)) (q (w 0x33c0b0800511d6 0x1e4442d8782819f 0x24605087070122 0x6c5d788eb019e) (w 0x5400288a70e16 0x10840c440058016 0x3443798d2d0806 0x41c5c4839d0d0a)))))) (q (q (q (q (q (w 0x2ebc0058015004a 0x76c275401b800a 0x1754210826113e6 0x28e45c7847d0ab2) (w 0x9c3a083d907ba 0x25c00d81e70066 0x41c0058b89004a 0x1b7436980150dee)) (q (w 0x1b141d086a906be 0x140568baf070a 0xf6214803c8037 0x242050c0d11565) (w 0x79c57083d90396 0x6c45380a10066 0x1a143548005015a 0x54005839d0742))) (q (q (w 0x232002c8eb175e 0x6e08381f503a2 0x12cc38180a508f9 0x1bdc08380970dfa) (w 0x54005801b011b 0xb2a00dc005175e 0x1a140c48445076a 0x2e245d7848f073a)) (q (w 0x41c4758005004a 0x24600d80150016 0x7cc5a7821902f1 0xa5a052c10701fe) (w 0x2dc0a940cf8c12 0x32946968247025e 0x1340528277019e 0xe742f38097020a)))) (q (q (q (w 0x5437b81070122 0x2b400288eb091e 0x2ebc002808d0036 0x275a002c00b002a) (w 0x4ba00ac0050392 0x54121824903fe 0x1b7c5c74015800a 0x5200dc7411472)) (q (w 0x1e41db40158072 0xf64570407988f2 0x584224802e811b 0xe24046807300f6) (w 0x3a41ce86851146 0x2e240058baf11d6 0x10f41a5407b8072 0x634637409182f6))) (q (q (w 0x237c0b080510122 0x23ac1ce85e717a2 0x6d45d7807b002a 0x26437b40518016) (w 0x9e401184f9036e 0x1440ca816703ae 0x23ac5e886c30706 0x1ea2028c07b002a)) (q (w 0x2bc05184bd10b6 0x9e438980988123 0xe0c0ca816703ae 0x1bdc04b809102c2) (w 0x237c117839d0d0a 0x23ac5e88baf00a2 0x2e2401c807b002a 0x73403c804080a3))))) (q (q (q (q (w 0x298a03cc0c111d6 0xd040d58387049e 0x2e2420d841d00e6 0x6fa03dc8eb175e) (w 0x1c054804302fa 0x165c127841f1146 0x112c481825f061a 0x83c4758baf00f6)) (q (w 0x28da03dc0790182 0x2b7404440998392 0x97c091809902ce 0x1ec23d84810896) (w 0x30403c820f002a 0x56005800500a2 0x23f41a1838900b5 0x2c0028baf002a))) (q (q (w 0x1b459940158072 0x23ac00783b7066a 0x9e400d400f8182 0x283406b817b0712) (w 0x268400dc3ef0aae 0x1bdc1c1863508f6 0x3c01485f101f2 0x2ebc060801511d6)) (q (w 0x2c00280511712 0x16c1d2801a80b7 0xe0c07c86350dee 0x2ebc5c480290be2) (w 0x5400788eb0182 0x59a007c00500a2 0x283437b401582c2 0x18d4046838901ae)))) (q (q (q (w 0x1d4c1ce83830d0a 0xe4007401b87ee 0x1445d780c10036 0x23a007c00b000a) (w 0x11f442488eb1552 0x6e08382730902 0x9cc00d83f71a59 0x1164554401b820e)) (q (w 0x2c002800f11c6 0x14601280548073 0x1c344d382c30ce5 0x78c383822f0e0a) (w 0xd9c02883a111ae 0x41c23e84210902 0xe44758b8900a3 0x2c002800f0036))) (q (q (w 0x1d4c5d780268073 0xe400d83d907ee 0x9e007800b000a 0x41c1398aa91565) (w 0x1c342e287048073 0xe941f785570e0e 0x21c083847d0842 0x2c47580c10072)) (q (w 0xfb42c983ee80ab 0x9c060803900aa 0x2c002800f1712 0x2dfc18d8be6800b) (w 0x8dc0ca400f8afa 0xe609c83fa804f 0x104c16c81e900ae 0x135c19883b30b6e))))))) (q (q (q (q (q (q (w 0x2c224841d00e6 0x2a4451848f000a 0x9e430387b480ab 0x154002803f02ca) (w 0x2aca02bc48f00ae 0x1b6083805b84e6 0x1401f800b00ae 0x96a02bc8eb175e)) (q (w 0x15402b80090b06 0x2ebc24780050152 0x1914020400991d6 0x1b4303404181c2) (w 0x65413c80410f6a 0x2c004826502ce 0x2600288eb007e 0x10605580710389))) (q (q (w 0x235c06c87c10c0d 0xc13c80750742 0x123c01f804102f6 0x244758baf000a) (w 0xba001c1c902c2 0xbe001816111d6 0x71413683bd0175 0x23ac2478005005e)) (q (w 0x67c2af40038006 0x10340f3836f116e 0x3dc07980950bde 0x1a4434280910726) (w 0x57405780a3073a 0x1a142f380a3015e 0x32017c39d0d22 0x75c469400d8292)))) (q (q (q (w 0x1560c687c08083 0x6540eb80230e22 0x1b14004803f02ce 0x140018265070a) (w 0x2e4303402391d6 0x8c020819480af 0xc13283850d8a 0x12001c0050012)) (q (w 0x8a440e40098166 0x65c2e685830086 0x59c0ca81dd046e 0x9a011c265047a) (w 0x124c0284027803e 0x15c020c8eb0016 0x9c1d088d7045e 0x8f400482650046))) (q (q (w 0x1401f800b0006 0xe5c488eb175e 0xc6c41a863b0055 0x1dcc3ba876d0ede) (w 0x235c1ce866d0bce 0xe44c340238742 0xa2428182d905ba 0x23ac00280d31756)) (q (w 0xc0f980ff0392 0xf643f740278016 0x10c44c387b70f52 0xf02015c4dd0a06) (w 0xe742f381010022 0xac15885b68023 0xe843548baf0062 0x155c3838161015a))))) (q (q (q (q (w 0x7cc0e488eb0696 0x1d4013800b0006 0x23ac2478005004e 0xae01e877a804f) (w 0x2841e080810459 0xfc06982890292 0x1400180ff015a 0xf604f87b68073)) (q (w 0x10e379829511f5 0x32414481490459 0x4404080130086 0x364051802f0782) (w 0xe4057803d175e 0xfc00583a111ae 0xc07f8161015a 0x9c47580050e0e))) (q (q (w 0x123c002802704b6 0xaa008cb8911d6 0xfc0a882790566 0x1aa41c1864f0022) (w 0x4e47580050742 0x9e055812b09a9 0x41c015c03b0025 0x2c00f80270116)) (q (w 0xbe00288eb0006 0x8e01f86070045 0x2ebc01180550be9 0x9c0a88279005e) (w 0x4400180ad007e 0x2c002801f11d6 0x9e3ed82048047 0x2acc0138147025d)))) (q (q (q (w 0x7c011829f03e2 0x2b4247803f0016 0x23ac00280110006 0xec05080128047) (w 0x4e0028003007e 0x1fb2013c02b0009 0x2f40f7812f0476 0x1bcc0a88005007e)) (q (w 0x2ebc11780270216 0x8c008803f0026 0x23ac00283a111ae 0xfc0a480a68027) (w 0x193c076881c804f 0x179c080804d0706 0x3c27e402b873a 0xa6406a80cd0062))) (q (q (w 0x1a4400880ad004e 0xc1d086a9073a 0x23ac0118013175e 0x175445b400f800a) (w 0x16fc0198b7f03ce 0x2ebc00780a10062 0x1aa4362801303ae 0xe741d083850d22)) (q (w 0x2b4002803f0016 0x3e01188eb0006 0x3c0e283bd00b9 0x23ac24780050046) (w 0x2c40a8400f8022 0x2e240074011803e 0x42004c009001f 0x65c40e4011847a)))))) (q (q (q (q (q (w 0x85411682bf1496 0x34406980d5001a 0x181c117400d807e 0xc01f8279001a) (w 0x2c00780090022 0x23ac00283a111ae 0x360048151175e 0x238c00d80410be9)) (q (w 0x1401f800b001a 0x3c00180ad11d6 0x4600e8252801b 0xafc00881ab00e9) (w 0x83c23c829f0aa2 0x123c01f800d04a6 0x14007800311d6 0x6c053400d8012))) (q (q (w 0xc00480ad007e 0x2c00781c50452 0xaa005c00d000a 0x8a400585f50082) (w 0x2400681c5175e 0xc05688eb007e 0x24845c48005001e 0x21bc1c988b08007)) (q (w 0xe743428bfb098e 0x261908704800b 0x1db2005c99f0e95 0x363ba876f0642) (w 0x75c0ba400f8efa 0x2fa45eb80028023 0x4e1c285e30dee 0x11c00dc18d00f9)))) (q (q (q (w 0x7608381e3120a 0x4200fc1df08e5 0xce45cb401182c2 0x6bc13185a3027a) (w 0x2972011c3a110aa 0x8243708283067e 0x11ca013c06b04fa 0x14f4013813d0032)) (q (w 0xe742f381290202 0xe1436285430dba 0x1b4c1d086a9095a 0x33141c2402786be) (w 0x12da015c7030006 0x6b400c82ff02ae 0xe82017c4730416 0x145446a403190ae))) (q (q (w 0x1c1a019c0130006 0xcc03f40398fee 0x5a40d740338dee 0xf604982248077) (w 0xa020c6bf0065 0xcc35f87070c46 0x13614682b28087 0x10a013c02708ed)) (q (w 0x68c01740518a12 0x184243853d0046 0xea02ac3830c42 0x6f455c860b028a) (w 0x181c2ce82628077 0x8b40eb85430346 0x15429e802f0262 0x6e43818705090e))))) (q (q (q (q (w 0x1884362808100c2 0xe1407e80e51822 0x1afc02c85850706 0x1bf4001851d0a0e) (w 0x15e021803300a2 0x2ae42ee860b11b1 0x150a02ec1bd157a 0x6c45f281af0992)) (q (w 0xec3128019002e 0x5bc0d7403b9572 0x1844000801700d7 0x6e40308ab900ba) (w 0xe74336803a8003 0xe0c31083850d8a 0x19c2ea401780b2 0xf04094811500d2))) (q (q (w 0x172201dc3850d8a 0x324202ec06300ca 0x10a031c55d0ab6 0x6e402a40658a0e) (w 0x3f43db87af0af6 0x1561c1805901ca 0xe242e480631821 0x1c08c88a303ae)) (q (w 0x1a74016835b12de 0x3940568059073a 0x5a4176847280cf 0x6e40de802315ce) (w 0x1ccc2bd853d009a 0x19c3cf879d01c6 0xe0c02c864f007a 0x15407e80e500c2)))) (q (q (q (w 0x15ec0318576807b 0x25bc003811903ae 0xe7434e802d06b6 0x394056838300b2) (w 0x63400a8660800f 0x1e7c3ce83c30f1e 0xe2c46f803d000e 0x1e02a80e5015a)) (q (w 0x17341d9831502fd 0x15d407084490776 0x541068702802b 0xe74336818b000e) (w 0x15407280ad00b2 0x14a003c0030a3a 0x6e429e80230346 0x1ec43dc857b090e))) (q (q (w 0x3f40728061000e 0xc1c1851d00b2 0x646398542800f 0x68c0ca847303ae) (w 0x6e40de802302c2 0x15ec05680610a7a 0x179c1c181290202 0x121c1c286c5073a)) (q (w 0x6940d3801e802b 0x1e2c3c280151822 0xcc03280070f06 0x14400180430a3a) (w 0x2003c04100ae 0x193c3d7857b156e 0xba409340018c42 0x1641ce866d00c2)))))))) (q (q (q (q (q (w 0x1aa00ac0fd01ca 0x6e455c8ae70c22 0x20d400cc6210af6 0x43858ab7002a) (w 0x16407e80e500c2 0x193c1ce85e7043a 0x626280030706 0x150c1e5849703a5)) (q (w 0x18940d781b10baa 0x15ec00c8ab9006a 0x18841ce85e70202 0xe14362835f0da6) (w 0x1741c1864f156e 0x17408a80158076 0x1e0c3c585730076 0xc10e84c50002))) (q (q (w 0xa3c30340018b32 0x14f40dc802f15ce 0x1edc3d7809d0af6 0x1841c1862100b2) (w 0x15ea00cc0fd01ca 0x1841c187a9002e 0x9a00bc0fd01ca 0x562ac8015090e)) (q (w 0x642ac8ab7002e 0x5e1c1864f00b2 0x5401d805d0229 0x5c3c1878b0ae6) (w 0x10400385990002 0x874001805700a2 0x6021851d0066 0x6000850b0085)))) (q (q (q (w 0x78c00e80d11209 0x173402f80c6800f 0x1a5c18a803705d6 0x1dc406d83711632) (w 0x5605683fd120a 0xb3c01880ad0021 0x21640fb8bf51282 0x25c2cc81e3120a)) (q (w 0x6a008c39d0bce 0x9cc10b401781a2 0x4083802509e6 0x1ddc00a89408033) (w 0x19b42f3876d163e 0x4b46174015873a 0x206200dc27f010a 0x1bcc386870b0722))) (q (q (w 0x7e0ac89b8803b 0x220c3a0836b1371 0xf741c9815d017e 0x1ddc0e7876f1282) (w 0x25c3b68b1f0ef6 0xe7434886850bce 0xdac4414023870a 0x1d040ad83dd1372)) (q (w 0xe4c36a815d00b2 0x1e6c3df87c30f1a 0xe7434886850bce 0x241400b8046804f) (w 0x5e00081070032 0x4cc018818704a9 0x2fa40e080fb03b6 0x72c3d08bf50016))))) (q (q (q (q (w 0x44c16086f70b32 0xe0c31a864f0216 0x57405f801e8017 0x22342ac83dd1282) (w 0x2b2400288590e0e 0x1a4434285e70582 0xf640058027073a 0x1bdc04b8385039e)) (q (w 0xd642108aea800b 0xbf4175855f080e 0x1bfc1c9815d0e82 0x19b42f3810700b2) (w 0xc1ce86910d0a 0x25c1c281cf07b2 0x6cc13f8aa88017 0xc37d82430352))) (q (q (w 0x12200cc50f0002 0x344042858302e6 0x1bec012801d0352 0x1b7437b80970032) (w 0xc000850f06be 0xa6c235868c8033 0x343b78b1703c6 0x3c3b68b1f0eea)) (q (w 0x761258124801b 0x7e3cd80b50e7d 0xb639b83210e61 0x37406f88f30f25) (w 0x250400f802d016a 0x1a442f384fd0212 0x7e1af86dd073a 0x1bfc1c3804b1255)))) (q (q (q (w 0x7400f89170616 0x25c083800d004a 0xe74342866d0dee 0x6400180010a1e) (w 0x66c0c88266801b 0x4b414b82cf03ae 0x340118025003e 0x1bdc04b81070032)) (q (w 0x3628780030002 0x1e0008007002d 0xc40b081a904e1 0x16c4828bf501a2) (w 0xb0408387070382 0x4287800d0226 0xc8444640178006 0x23dc1b3845d10b2))) (q (q (w 0x704008801f0e1a 0x25c08387070e0a 0xb04001835f0d7a 0x14a2008c0010226) (w 0x1e1c3bf8cfb02b2 0x2fa4099800b163a 0x72c31880270ab2 0x440e7800507b2)) (w 0x18d400682c1002e 0xc2878383070a 0x125400086f7012e 0xb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,942112),(1,46),(2,1080990917987844211),(3,139102919327859),(4,1053911039999696975),(7,76170960693846115426918464),(9,1884342),(10,39881383675578698132063563250154086422),(13,120409476563101),(14,136904231624737),(16,12281856078),(18,2072769),(20,12214075406),(21,1884215),(24,26391433527310),(28,1441283826516353056),(31,1581239),(34,927847086555775009),(35,123158188458017),(39,69521315211573202707701807),(45,1013430325567815713),(55,1139534413669048353),(59,136902084059169),(65,8121098313),(77,100615582834826),(80,120409409413153),(97,15772000427),(98,1035943925054070831),(101,15771984011),(102,10537361547),(104,14698127515),(114,43433863675930),(126,43433863675926),(136,1950115267191627798),(150,12953559197),(166,563016481593114715),(168,12617924778),(172,563013732679770189),(173,1558295504352829451),(174,12766687287315840753683),(179,12617859226),(184,100948663623589305692340238),(186,103366039781530),(187,1053940179675463727),(198,16980091037),(208,1053939631060500527),(226,12282388594),(227,995357646566129743),(232,12953559213),(241,1139547610023460897),(247,12684992669),(250,869298092914196594),(257,116562393710707),(258,100616455241842),(262,981851246938611791),(299,12684951709),(308,986388935117963421),(311,100615649935474),(313,123709756276893),(315,106115020177522),(328,869282699550081138),(329,123709756686493),(331,106114684551325),(334,1139534411521564825),(335,100616723734642),(343,1135030264285593633),(368,56831271429373137993688161807977685010),(388,56630151036942),(400,563013182521303119),(431,413),(449,432),(450,420),(462,428),(487,7084031659497677512730),(506,123709622419609),(545,37480242601796606584487964),(551,31131869213123432755281942),(601,1117014216508588065),(602,1035951072483262497),(608,12012937238),(660,309521583996839002461234921512),(662,871585959134137402109486088224),(666,188024609194009),(696,50583642456090),(707,37783396483988587696324687),(719,1013423728498024481),(727,1745010702),(750,222652312666118),(753,3449143),(755,3514655),(761,3383583),(794,3547447),(822,3514703),(834,3514711),(840,3514715),(843,864735114222420015),(850,563016480385097808),(861,222659225526348),(874,63228026224662),(900,63779392675890),(909,15033868321),(937,12215058455),(992,10469515297),(994,12282200097),(1006,9150666050929377886298),(1014,12886147105),(1052,8302021240248908120221),(1053,2351296),(1058,35737819275296),(1068,1008919579114192929),(1070,2914833287466688184342),(1074,1121502422705201312),(1083,106114953085081),(1085,1053965470992777249),(1094,1008926176184057889),(1104,9150454358654194024600),(1111,16174809121),(1130,13824811023),(1137,123708951232545),(1147,111225787599529898595065903),(1154,123158188490785),(1164,106115020226720),(1181,12081004711),(1200,4612231017211802509372),(1238,132504104632497),(1263,132506251927705),(1265,10201784459),(1286,170436315242518),(1334,157233854021646),(1340,15033663521),(1345,8855365002463449587776),(1369,12886179873),(1380,1117015860943790113),(1411,15033958433),(1413,1504246261309063215),(1420,12322934001327489499150),(1423,927847080649941007),(1515,126456051392551),(1524,20804198438),(1530,1008919572671488015),(1532,131954280636463),(1561,131956429406289),(1597,1288072927291637782),(1632,104584701487576381735501857),(1633,170431214968879),(1679,10200997911),(1686,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2e14b871b1359 0x1600985090009 0xc541e681c70839 0x3445418b190d2e) (w 0x1db400a89050ee2 0xe743368777163e 0x9cc3e28000801b 0xc0008107001a)) (q (w 0x21ea006c005007e 0x2b244b080118a1e 0x9a40b3823d04f2 0x2fd40e0803102c2) (w 0xfc48287a1055e 0x34050805b0226 0xfc0008107000e 0x3302003c003000a))) (q (q (w 0x2a0c170817107b6 0x3a006c7770eda 0x3e01f81e30a1e 0x177435d80950da9) (w 0x53424481590d46 0xa743be83210ab2 0x3c3bd85350e2a 0x56c00687711566)) (q (w 0x1ddc3b7839302ba 0x1254083876d163e 0x1a44342866d0bce 0xc002803f073a) (w 0x110a006c001000e 0x15c438483170762 0x54405681d7081a 0x1a442cc818d02ce)))) (q (q (q (w 0x42007c393073a 0x20c00782af0642 0xc40b0823f1592 0x22343d08bf50382) (w 0xfc4828859008e 0x2007c10b0226 0xfc03740118f82 0x1c3400486fe802b)) (q (w 0x3c00880150a1e 0x140018007001a 0x445786fd0002 0x13a003c005007e) (w 0x34402c8309062a 0xfc25a890510b2 0x43e280048013 0x8ec5858044801b))) (q (q (w 0x20e4075836704ae 0x80c18a83b30772 0xa4c225804f018a 0xe74336800d01a2) (w 0xfc00081070012 0x260018007000a 0x1da006cab30001 0x834385400f807e)) (q (w 0x1c004800f0e06 0x1637e8001000a 0x32003cb070001 0x1c00280010b3e) (w 0x4c28a80048003 0x682000c001007e 0xfc0094005819a 0x265fc8030800f))))) (q (q (q (q (w 0x40404080ad04dd 0x4010800318f6 0x4010800300b2 0x1bdc5eb885c801b) (w 0x143c37e80030ea6 0x191c01c400f8fda 0x1bec001800d0be6 0x1fb400780118a0e)) (q (w 0x1bf468f80fc801f 0x1fb4009c0030dee 0x9bc4f18176802b 0x5e00081c50006) (w 0x401080e50005 0x1c7c1e787188033 0xc00c810f0142 0x5c05680010042))) (q (q (w 0x3e37d800f002a 0x1bdc00ac8450005 0x1bec000834f0042 0x444381400f801e) (w 0x3a00bc3830006 0xfc009400f8fda 0x5a009c515001e 0xfc37b80131a3e)) (q (w 0x13040a84013801e 0x34b40968865002f 0x4c3a986f7020e 0x113a00cc00f007e) (w 0x246413b81b702c2 0x4ec3a981070002 0x3c01f80130dee 0x34b4009401f8006)))) (q (q (q (w 0x228400f87028047 0x41c2878023025a 0x6600c800f0026 0xa4414b8005002d) (w 0x40018023025a 0x4c3a986f7020e 0x1600c800f007e 0x3e37b850f0055)) (q (w 0x26c00240118022 0x814118893a8027 0xa7c06580c30026 0x2acc00780050002) (w 0x5437d400f8022 0x20ec00640118dee 0x4e583800d8022 0x5842f18a0d02e9))) (q (q (w 0xc41c280ad03de 0x9345fc85af025e 0x277c471824511aa 0xc00980051566) (w 0x5600886f7012e 0x14a4241833307e9 0x23dc26f813306ce 0x1c14385870d17d2)) (q (w 0x1bec38384b317f2 0xd7c1c286bd0bc6 0x277c083829d002a 0x4c00280011566) (w 0x4437b800f0006 0x5840048002801f 0x3455989df053e 0x84002800300b2)))))) (q (q (q (w 0x26009800f0002 0x46c00d400d804a 0xa2007c009000a 0xc46a803f003a) (w 0x29b429640118012 0xe7434c800f0bce 0x4400188d506be 0x3e004803f001a)) (q (w 0x3c083801b14f1 0x92c002400f8012 0x1a943ee40118012 0x44386870b0e02) (w 0x3c0068c330a1e 0xfc01440118a0e 0x4e00188d50012 0x1bfc37e84270b0d))) (q (q (w 0x1c3438587070e02 0x24009801d0e0a 0x2c006800f0022 0x24009810714f2) (w 0x1c004400b8a2a 0x74443b40078016 0x23542d780ad03ea 0x25c00182410a2a)) (q (w 0x400381210dee 0x6004803f000a 0x1bdc0008cc30e05 0xfc00183830c6a) (w 0x12 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h107 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1283 u81 81),Z2283,Z3489⟩,⟨Z512,Z1504,(R (R Z2486 u111 111) u128 128),Z3719⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1810 34),(R Z2800 u114 114),(R (R Z3909 u8 8) u72 72)⟩,⟨(R Z1075 u81 81),Z2045,(R Z3016 u114 114),Z4105⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2329,Z3543⟩,⟨(R (R Z561 u79 79) u107 107),Z1530,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z822,Z1872,Z2874,Z3936⟩,⟨Z1129,Z2109,(R Z3199 u61 61),Z4137⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1432 92),Z2354,Z3602⟩,⟨(R u15 Z634 15),Z1606,(R Z2695 u114 114),Z3830⟩,⟨(R Z938 u17 17),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z4019⟩,⟨Z1191,(R u98 Z2160 98),(R u63 Z3266 63),Z4166⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2377,Z3661⟩,⟨Z701,Z1746,Z2756,Z3875⟩,⟨Z1023,Z1991,Z2977,Z4059⟩,⟨Z1247,(R u43 Z2229 43),Z3328,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R (R Z2299 u47 47) u61 61),Z3496⟩,⟨(R u43 Z521 43),Z1509,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u15 Z778 15),(R u98 Z1829 98),(R u127 (R u119 Z2837 119) 127),(R (R Z3915 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),Z2064,(R Z3092 u59 59),Z4111⟩⟩,⟨⟨Z187,(R u92 Z1369 92),Z2333,Z3560⟩,⟨(R u92 Z605 92),Z1535,Z2652,Z3789⟩,⟨(R u82 Z906 82),Z1880,(R Z2881 u55 55),Z3944⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3220,Z4153⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1438 92),Z2358,Z3616⟩,⟨Z650,(R Z1630 u31 31),Z2719,Z3842⟩,⟨Z960,(R u98 Z1943 98),Z2947,Z4040⟩,⟨Z1210,(R u43 Z2172 43),(R u63 Z3270 63),Z1210⟩⟩,⟨⟨(R u1 Z424 1),Z1479,Z2448,Z3683⟩,⟨Z719,(R u43 Z1763 43),Z2767,Z3883⟩,⟨Z1039,Z2013,(R Z2990 u50 50),Z4063⟩,⟨(R Z1256 u17 17),Z2235,Z3339,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),Z2309,Z3517⟩,⟨(R u43 Z528 43),Z1514,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u15 Z784 15),(R u98 Z1839 98),(R u127 (R u119 Z2846 119) 127),Z3923⟩,⟨(R u82 Z1103 82),Z2074,(R u92 Z3112 92),Z4127⟩⟩,⟨⟨(R u1 Z206 1),(R u92 Z1423 92),Z2339,Z3575⟩,⟨(R u15 Z620 15),Z1540,Z2664,Z3806⟩,⟨Z917,(R Z1901 u97 97),(R u119 Z2891 119),Z3951⟩,⟨(R u119 Z1168 119),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),Z4157⟩⟩,⟨⟨(R u15 Z315 15),(R u92 Z1444 92),Z2363,Z3620⟩,⟨Z654,(R u92 Z1649 92),(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R Z966 u81 81),Z1962,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨Z1223,(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3274 63),Z1223⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),(R Z2459 u47 47),Z3691⟩,⟨Z723,(R Z1769 u33 33),(R Z2779 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1051,Z2019,Z2995,Z4070⟩,⟨Z1265,Z2265,Z3445,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 (R u82 Z1329 82) 92),(R Z2324 u111 111),Z3538⟩,⟨(R u43 Z532 43),Z1526,Z2610,Z3758⟩,⟨Z796,Z1855,(R u127 (R u119 Z2852 119) 127),Z3930⟩,⟨(R u82 Z1115 82),Z2083,Z3177,Z4131⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1427 92),Z2344,Z3591⟩,⟨(R u15 Z630 15),Z1546,Z2681,Z3817⟩,⟨Z934,(R u34 Z1911 34),(R Z2911 u128 128),Z3957⟩,⟨Z1184,(R u98 Z2152 98),(R Z3228 u125 125),Z4161⟩⟩,⟨⟨(R u15 Z320 15),Z1453,Z2368,Z3639⟩,⟨(R Z666 u79 79),(R u98 Z1735 98),(R u119 Z2739 119),Z3866⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z1982 u47 47) u55 55),Z2966,Z4050⟩,⟨Z1236,Z2223,Z3321,Z1236⟩⟩,⟨⟨(R u65 Z450 65),Z1500,Z2476,Z3704⟩,⟨(R u15 Z735 15),Z1799,Z2793,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1064,(R Z2034 u8 8),Z3004,Z4076⟩,⟨Z1274,Z2269,Z3464,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1285 u81 81),Z2285,Z3491⟩,⟨(R u43 Z516 43),Z1506,(R Z2487 u128 128),Z3721⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1811 34),(R Z2802 u114 114),(R (R Z3912 u8 8) u72 72)⟩,⟨Z1076,Z2051,(R Z3017 u114 114),Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2330,Z3546⟩,⟨(R (R Z563 u79 79) u107 107),Z1532,(R u119 Z2633 119),Z3773⟩,⟨(R (R Z824 u72 72) u79 79),(R Z1874 u33 33),Z2875,Z3937⟩,⟨Z1130,(R (R Z2112 u97 97) u107 107),(R Z3200 u61 61),Z4138⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1433 92),Z2355,Z3603⟩,⟨Z637,Z1620,(R Z2696 u114 114),Z3835⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨Z1197,(R u98 Z2161 98),(R u63 Z3267 63),Z4167⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2380,Z3665⟩,⟨Z704,(R u43 Z1751 43),Z2757,Z3880⟩,⟨Z1027,(R u119 Z1996 119),Z2978,Z4060⟩,⟨Z1248,(R u43 Z2230 43),Z3333,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3498⟩,⟨(R u43 Z522 43),Z1510,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u15 Z780 15),(R u98 Z1836 98),(R u127 (R u119 Z2840 119) 127),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),(R u43 Z2065 43),(R (R Z3093 u28 28) u59 59),Z4112⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R u92 Z1370 92),Z2335,Z3561⟩,⟨Z613,Z1536,Z2653,Z3794⟩,⟨(R u82 Z907 82),Z1887,(R Z2883 u55 55),Z3945⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3221,Z4154⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u92 Z1439 92),Z2359,Z3617⟩,⟨Z651,(R (R Z1631 u28 28) u31 31),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨Z963,(R u98 Z1948 98),Z2948,Z4041⟩,⟨Z1212,(R u43 Z2174 43),(R u63 Z3271 63),Z1212⟩⟩,⟨⟨(R u1 Z426 1),Z1481,Z2453,Z3684⟩,⟨Z720,(R u43 Z1764 43),Z2768,Z3884⟩,⟨Z1043,Z2014,(R Z2991 u50 50),Z4064⟩,⟨(R Z1259 u17 17),Z2240,Z3341,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),Z2311,Z3521⟩,⟨(R u15 Z529 15),Z1515,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨(R u15 Z787 15),Z1850,(R u127 (R u119 Z2847 119) 127),Z3924⟩,⟨(R u82 Z1107 82),(R u43 Z2076 43),(R u92 Z3113 92),Z4128⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1424 92),Z2341,Z3578⟩,⟨(R u15 Z621 15),Z1541,Z2665,Z3808⟩,⟨Z922,Z1905,(R u119 Z2895 119),Z3952⟩,⟨(R u119 Z1171 119),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128),Z4158⟩⟩,⟨⟨Z316,(R u92 Z1446 92),Z2364,Z3632⟩,⟨Z663,(R (R Z1656 u95 95) u128 128),(R u119 Z2729 119),Z3858⟩,⟨(R Z967 u81 81),Z1965,(R Z2962 u123 123),Z4047⟩,⟨Z1226,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3317,Z1226⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),(R Z2460 u47 47),Z3692⟩,⟨(R u15 Z725 15),Z1782,Z2781,(R (R Z3896 u8 8) u72 72)⟩,⟨Z1057,Z2025,Z2997,Z4073⟩,⟨Z1267,Z2266,Z3460,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨Z541,Z1527,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z815,Z1866,(R u119 Z2855 119),Z3931⟩,⟨(R u82 Z1119 82),(R Z2089 u33 33),Z3194,Z4132⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1428 92),Z2345,Z3593⟩,⟨(R u15 Z631 15),Z1547,Z2690,Z3823⟩,⟨Z935,(R u34 Z1916 34),Z2912,Z3958⟩,⟨Z1186,(R u98 Z2154 98),(R Z3229 u128 128),Z4162⟩⟩,⟨⟨(R Z323 u8 8),Z1455,Z2369,Z3641⟩,⟨Z671,(R u98 Z1736 98),(R Z2751 u125 125),Z3868⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z1983 u47 47) u55 55),Z2968,Z4053⟩,⟨Z1239,(R u43 Z2224 43),Z3323,Z1239⟩⟩,⟨⟨(R u65 Z452 65),Z1501,(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1800 34),Z2794,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1069,(R Z2037 u8 8),Z3010,Z4077⟩,⟨Z1277,(R Z2273 u107 107),Z3465,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),Z2294,Z3493⟩,⟨(R u15 Z518 15),Z1507,Z2488,Z3722⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1826 98),(R Z2804 u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),Z2054,Z3071,Z4109⟩⟩,⟨⟨Z139,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2331,Z3553⟩,⟨(R (R Z564 u79 79) u107 107),Z1533,(R Z2644 u123 123),Z3774⟩,⟨(R (R Z825 u72 72) u79 79),(R Z1875 u33 33),Z2878,Z3938⟩,⟨Z1132,(R (R Z2114 u97 97) u107 107),(R Z3201 u61 61),Z4139⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1436 92),Z2356,Z3613⟩,⟨Z638,(R (R Z1628 u28 28) u31 31),Z2700,Z3837⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z4035⟩,⟨Z1200,(R u98 Z2163 98),(R u63 Z3268 63),Z1200⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2435,Z3670⟩,⟨Z712,Z1752,Z2761,Z3881⟩,⟨Z1037,(R Z2006 u111 111),Z2981,Z4061⟩,⟨Z1251,(R u43 Z2231 43),Z3335,Z1251⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3500⟩,⟨(R u15 Z524 15),Z1512,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3737⟩,⟨(R u15 Z781 15),(R u98 Z1837 98),(R u127 (R u119 Z2841 119) 127),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),(R u43 Z2067 43),(R (R Z3094 u28 28) u59 59),Z4113⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),Z2337,Z3572⟩,⟨Z618,Z1538,Z2655,Z3800⟩,⟨(R u82 Z910 82),Z1892,(R Z2884 u55 55),Z3946⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3222,Z4155⟩⟩,⟨⟨Z300,(R u92 Z1440 92),Z2361,Z3618⟩,⟨Z652,(R u92 Z1643 92),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨Z1213,(R u43 Z2179 43),(R u63 Z3272 63),Z1213⟩⟩,⟨⟨(R u65 Z437 65),Z1490,(R Z2456 u47 47),Z3686⟩,⟨Z721,Z1765,Z2769,Z3885⟩,⟨(R Z1044 u17 17),Z2016,Z2992,Z4067⟩,⟨(R Z1260 u17 17),Z2261,Z3385,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 (R u82 Z1325 82) 92),Z2320,Z3524⟩,⟨(R u43 (R u15 Z530 15) 43),Z1516,Z2594,Z3745⟩,⟨Z789,Z1852,(R u127 (R u119 Z2849 119) 127),Z3925⟩,⟨(R u82 Z1109 82),(R u43 Z2077 43),(R u92 Z3117 92),Z4129⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1425 92),Z2342,Z3579⟩,⟨(R u15 Z622 15),Z1542,(R Z2670 u50 50),Z3810⟩,⟨Z924,(R u34 Z1906 34),Z2897,Z3955⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128),Z4159⟩⟩,⟨⟨(R u15 Z317 15),Z1447,Z2365,Z3635⟩,⟨Z664,(R u34 Z1719 34),(R u119 Z2730 119),Z3860⟩,⟨(R u18 Z971 18),Z1971,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨(R Z1231 u72 72),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3318,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1498 u125 125),Z2472,Z3696⟩,⟨(R u15 Z726 15),(R (R Z1793 u97 97) u107 107),Z2787,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1058,Z2028,Z2998,Z4074⟩,⟨Z1268,Z2267,Z3462,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z546,Z1528,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z816,Z1867,Z2859,Z3934⟩,⟨(R u82 Z1120 82),Z2096,Z3195,Z4135⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1429 92),Z2349,Z3595⟩,⟨(R u15 Z632 15),Z1551,Z2691,Z3826⟩,⟨Z936,(R u34 Z1917 34),Z2922,Z3959⟩,⟨Z1187,(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4163⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1464,Z2370,Z3642⟩,⟨Z674,(R u98 Z1739 98),Z2753,Z3873⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z1984 u47 47) u55 55),Z2969,Z4055⟩,⟨Z1242,(R u43 Z2226 43),Z3325,Z1242⟩⟩,⟨⟨Z486,Z1502,(R (R Z2484 u111 111) u128 128),Z3716⟩,⟨(R (R u15 Z746 15) u47 47),(R u34 Z1801 34),Z2795,(R (R Z3906 u8 8) u72 72)⟩,⟨(R Z1071 u81 81),Z2039,(R Z3013 u114 114),Z4078⟩,⟨Z1280,Z2276,Z3467,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,(R (R Z2297 u47 47) u61 61),Z3495⟩,⟨(R u43 (R u15 Z519 15) 43),Z1508,Z2499,Z3724⟩,⟨Z777,(R u98 Z1827 98),(R u127 (R u119 Z2834 119) 127),(R (R Z3914 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),(R Z2060 u72 72),Z3085,Z4110⟩⟩,⟨⟨Z141,(R (R Z1367 u31 31) u59 59),Z2332,Z3559⟩,⟨(R Z590 u28 28),Z1534,Z2647,Z3787⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1877 u33 33),(R Z2880 u55 55),Z3939⟩,⟨Z1135,(R u34 Z2119 34),(R Z3202 u61 61),Z4140⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1437 92),Z2357,Z3614⟩,⟨Z643,(R (R Z1629 u28 28) u31 31),Z2710,Z3840⟩,⟨Z948,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨(R Z1205 u8 8),Z2166,(R u63 Z3269 63),(R Z1205 u8 8)⟩⟩,⟨⟨(R u1 Z423 1),Z1478,Z2446,Z3680⟩,⟨Z718,(R u43 Z1754 43),Z2762,Z3882⟩,⟨Z1038,Z2011,(R Z2989 u50 50),Z4062⟩,⟨Z1254,(R u43 Z2233 43),Z3337,Z1254⟩⟩⟩,⟨⟨⟨Z88,(R u92 (R u82 Z1316 82) 92),Z2307,Z3506⟩,⟨(R u43 (R u15 Z525 15) 43),Z1513,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨(R u15 Z783 15),(R u98 Z1838 98),(R u127 (R u119 Z2843 119) 127),Z3918⟩,⟨(R u18 Z1094 18),Z2070,(R (R Z3096 u28 28) u59 59),Z4124⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1421 92),Z2338,Z3574⟩,⟨(R u15 Z619 15),Z1539,Z2656,Z3803⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,(R u119 Z2888 119),Z3949⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3223,Z4156⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1441 92),Z2362,Z3619⟩,⟨Z653,(R u92 Z1644 92),(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R Z965 u81 81),Z1958,(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨Z1217,(R u43 Z2185 43),(R u63 Z3273 63),Z1217⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),(R Z2458 u47 47),Z3688⟩,⟨Z722,(R u43 Z1766 43),(R Z2778 u50 50),Z3886⟩,⟨(R Z1048 u17 17),Z2017,Z2994,Z4069⟩,⟨Z1262,Z2262,Z3437,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 (R u82 Z1328 82) 92),(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨(R u43 (R u15 Z531 15) 43),Z1525,Z2598,Z3756⟩,⟨Z793,Z1854,(R u127 (R u119 Z2850 119) 127),Z3928⟩,⟨(R u82 Z1113 82),(R u43 Z2080 43),(R (R Z3118 u123 123) u128 128),Z4130⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1426 92),Z2343,Z3589⟩,⟨Z628,Z1545,(R Z2673 u50 50),Z3813⟩,⟨Z926,(R u34 Z1910 34),Z2901,Z3956⟩,⟨Z1182,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128),Z4160⟩⟩,⟨⟨(R u15 Z318 15),Z1452,Z2367,Z3637⟩,⟨(R Z665 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3861⟩,⟨(R u18 Z983 18),(R (R Z1979 u47 47) u55 55),Z2965,Z4049⟩,⟨Z1235,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3319,Z1235⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2474,Z3703⟩,⟨(R u15 Z729 15),(R (R Z1796 u97 97) u107 107),Z2788,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1063,(R Z2033 u8 8),Z3003,Z4075⟩,⟨Z1273,Z2268,Z3463,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1355,(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨(R (R Z560 u79 79) u107 107),Z1529,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z819,Z1868,Z2872,Z3935⟩,⟨Z1126,Z2097,(R Z3198 u61 61),Z4136⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1430 92),Z2351,Z3596⟩,⟨(R u15 Z633 15),Z1552,Z2692,Z3829⟩,⟨Z937,(R u34 Z1922 34),Z2932,Z3960⟩,⟨Z1189,(R u98 Z2158 98),(R u63 Z3265 63),Z4164⟩⟩,⟨⟨Z406,(R (R Z1469 u31 31) u61 61),Z2371,Z3644⟩,⟨Z675,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,Z3874⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u119 Z1987 119),Z2971,Z4056⟩,⟨Z1245,(R u43 Z2228 43),Z3327,Z1245⟩⟩,⟨⟨(R Z510 u66 66),Z1503,(R (R Z2485 u111 111) u128 128),Z3718⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1802 34),Z2799,(R (R Z3908 u8 8) u72 72)⟩,⟨(R Z1072 u81 81),Z2042,(R Z3015 u114 114),Z4104⟩,⟨(R Z1282 u81 81),Z2281,Z3488,(R Z1282 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
