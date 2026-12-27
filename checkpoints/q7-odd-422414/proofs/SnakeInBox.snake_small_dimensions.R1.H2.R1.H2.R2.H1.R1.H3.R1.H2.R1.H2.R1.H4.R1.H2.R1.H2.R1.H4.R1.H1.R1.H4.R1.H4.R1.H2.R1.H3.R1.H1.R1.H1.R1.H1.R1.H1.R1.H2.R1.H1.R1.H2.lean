import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2564240 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3539303) (lf 141838208024582) (lf 141838208024582)) (lf 10847144907794660253702) (lf 15503794375) (lf 1071984270166769830)) (node (node (lf 43432789794823) (lf 1245208) (lf 43432789794823) (lf 43432789794823)) (lf 15906218155) (lf 44535523106831) (lf 16040943791)) (node (node (lf 1253511) (lf 131956025983066) (lf 1253511) (lf 1253511)) (lf 102816619602099) (lf 1744981) (lf 136905574121656)) (node (lf 6936696433977169445004) (lf 1116994424628641944) (lf 1126020867820241050) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 15638012103) (lf 136904835915977)) (node (node (lf 113811198697607) (lf 113260301500446) (lf 113811198697607) (lf 113811198697607)) (lf 11142112669538808283150) (lf 1071971074416623758) (lf 132507057660081)) (node (node (lf 14563877013) (lf 136355146301546) (lf 14563877013) (lf 14563877013)) (lf 7852171315) (lf 16443482325) (lf 2048238)) (node (lf 87971601793166) (lf 138001260109995) (lf 8265136760400524181660) (lf 3359035))) (node (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 120410416455883) (lf 1630361895557480490)) (node (node (lf 7674638256168252850312) (lf 133052584837166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 132505178595533) (lf 134706483716275)) (node (lf 50031738707987) (lf 31339772796967) (lf 66526426767385) (lf 3482023)) (node (lf 6509830173) (lf 103916399665309) (lf 106390194929471083827036192) (lf 3227973))) (node (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (lf 129204361715851) (lf 7315497035) (lf 62129722712109)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 8265082710607389065360) (lf 136905641074869)) (node (lf 120409073901723) (lf 8120639543) (lf 136903761928345) (lf 3473695)) (node (lf 1008894837821472912) (lf 4094042145) (lf 16242229475) (lf 3473755)))) (node (node (node (node (lf 9799024774) (lf 3391851) (lf 9799024774) (lf 9799024774)) (lf 100616656707719) (lf 15503777927) (lf 62129454243913)) (node (node (lf 96216999387275) (lf 113260167282716) (lf 96216999387275) (lf 96216999387275)) (lf 12684992653) (lf 12322848423588720590862) (lf 8855513644349823500462)) (node (node (lf 1499283) (lf 126458870415456) (lf 1499283) (lf 1499283)) (lf 133603213615283) (lf 6241853525) (lf 16846315755)) (node (lf 8117414155484147122316) (lf 33539064487963) (lf 53332555817045) (lf 3522863))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 14027399305) (lf 132506789159081)) (node (node (lf 7600842263877932630150) (lf 128653464518686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524477583) (lf 53331750412361) (lf 1085498367919390896)) (node (node (lf 119309428072601) (lf 1966192) (lf 119309428072601) (lf 119309428072601)) (lf 12416622771) (lf 14564352199) (lf 8657969249)) (node (lf 2214846493) (lf 1126003273486450858) (lf 1008927826794610844) (lf 3522875))) (node (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (lf 58827026554891) (lf 120410282221707) (lf 131407411962027)) (node (node (lf 3422724115) (lf 113261912113206) (lf 3422724115) (lf 3422724115)) (lf 3288702993) (lf 114912858284177) (lf 133605898215603)) (node (lf 87421711769739) (lf 1396149973103861798) (lf 15101272265) (lf 3244303)) (node (lf 6509830161) (lf 103916332482716) (lf 123709890896033) (lf 3211591))) (node (node (node (lf 918828891648401546) (lf 85772107743256) (lf 918828891648401546) (lf 918828891648401546)) (lf 1053937981860438154) (lf 14027432139) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 1523770) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026295952) (lf 63227623530515) (lf 2039929)) (node (lf 8043492070650799079562) (lf 3825541145) (lf 12765570287955625001034) (lf 3195173)) (node (lf 1482921) (lf 11806492702015303843872) (lf 1612345848116297766) (lf 3342685)))) (node (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 7047028807) (lf 66528037642313)) (node (node (lf 96217938927759) (lf 128653330300956) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 114912858300559) (lf 13577380161132188991568)) (node (node (lf 1499271) (lf 136354475212896) (lf 1499271) (lf 1499271)) (lf 133603213598867) (lf 7852433429) (lf 16846250171)) (node (lf 10551960982613844549658) (lf 11584834534455804051482) (lf 123709890978005) (lf 3309875))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 756688309946753158) (lf 756688309946753158)) (lf 15637749927) (lf 8560262142083443769480) (lf 1117020816129196200)) (node (node (lf 44533509398543) (lf 1294366) (lf 44533509398543) (lf 44533509398543)) (lf 792729753094504590) (lf 62128917192781) (lf 64329148424243)) (node (lf 32437673631771) (lf 12685090997) (lf 14497235142) (lf 3187075)) (node (lf 53328528793625) (lf 1126002723126591642) (lf 6376087631) (lf 3408193))) (node (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 129207314768011) (lf 9224444023324234498250)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 7583703057) (lf 132506252353741) (lf 1099011914909499570)) (node (lf 120407060603027) (lf 12416639143) (lf 14564270233) (lf 3375385)) (node (lf 123705863954585) (lf 516143) (lf 123709823778976) (lf 3408207))) (node (node (node (lf 17043571204103) (lf 113259898847256) (lf 17043571204103) (lf 17043571204103)) (lf 4094009387) (lf 14832771277) (lf 130307833036972)) (node (node (lf 954862087519248530) (lf 128656685744206) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 14295916691) (lf 13872528070710125199448)) (node (lf 8043618172539877081226) (lf 136901614297269) (lf 121510733439179) (lf 3326245)) (node (lf 30239724216359) (lf 1745097) (lf 131407277777095) (lf 3490145)))) (node (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 1035923583082487942) (lf 7047159881) (lf 13282196226605859799080)) (node (node (lf 113810124955787) (lf 1277980) (lf 113810124955787) (lf 113810124955787)) (lf 25841409253391) (lf 131405532717199) (lf 132507192074449)) (node (node (lf 10330573028833030774804) (lf 133056342933606) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1089973376620322962) (lf 14295916693) (lf 1056831)) (node (lf 10805829787) (lf 103916399648923) (lf 121510733389981) (lf 3424567))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 6493974569610265067656) (lf 119858445107246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1071953480082833550) (lf 62127843385361) (lf 1666395090623021106)) (node (lf 50029859659795) (lf 16443220149) (lf 66526426865689) (lf 3293443)) (node (lf 2214830105) (lf 4094124061) (lf 53332555800657) (lf 3522881))) (node (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167038635) (lf 1053962173263995018) (lf 9224435015574619766954)) (node (node (lf 1728659) (lf 1490998) (lf 1728659) (lf 1728659)) (lf 97318524493969) (lf 123709085524113) (lf 66528306159669)) (node (lf 102815008776339) (lf 3825655861) (lf 136903762026649) (lf 3391773)) (node (lf 123705863938193) (lf 4228309039) (lf 63229100089443) (lf 3539279))) (node (node (node (lf 43433863553039) (lf 128653061865496) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 14832738445) (lf 16175194319)) (node (node (lf 10671562887) (lf 1687630) (lf 10671562887) (lf 10671562887)) (lf 63225610002451) (lf 14698569875) (lf 136905641238745)) (node (lf 121508719730843) (lf 136901614280857) (lf 138003407855819) (lf 3162411)) (node (lf 56628540203047) (lf 56630151028807) (lf 127008828350631) (lf 3342691))))) (node (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (lf 10847144912192706764806) (lf 15503843527) (lf 1071983720075411622)) (node (node (lf 43433863667727) (lf 86871887822876) (lf 43433863667727) (lf 43433863667727)) (lf 12685025453) (lf 43435743043599) (lf 16040911055)) (node (node (lf 1499289) (lf 133055537627226) (lf 1499289) (lf 1499289)) (lf 100617462112403) (lf 5973385299) (lf 136905573990584)) (node (lf 8117288054694580748428) (lf 1116994424494424216) (lf 1126020867820175514) (lf 3440943))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 3825541159) (lf 13490512009) (lf 136904835915945)) (node (node (lf 113811198828687) (lf 119857371365406) (lf 113811198828687) (lf 113811198828687)) (lf 97318524510375) (lf 1071970524325265550) (lf 132506789224625)) (node (node (lf 10805780617) (lf 1917034) (lf 10805780617) (lf 10805780617)) (lf 4094107701) (lf 14832803989) (lf 8658034801)) (node (lf 1318945) (lf 138001260109979) (lf 1008927827197329564) (lf 3391803))) (node (node (node (lf 5033385995) (lf 3441023) (lf 5033385995) (lf 5033385995)) (lf 58827026571307) (lf 129206509478091) (lf 138004616012003)) (node (node (lf 7674638256168252833928) (lf 136351119769646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 114912858316945) (lf 134706483585203)) (node (lf 50031738707979) (lf 11437260579666835947558) (lf 15101272277) (lf 3514795)) (node (lf 2214797329) (lf 103916399599773) (lf 106390194929469984315408416) (lf 3260741))) (node (node (node (lf 95118293049483) (lf 133050571571216) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 6241787981) (lf 1639370194860736556)) (node (node (lf 10182981059645553156114) (lf 128655343566906) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 797232803100295312) (lf 8855378520966094717072) (lf 136355885498580)) (node (lf 120409073868947) (lf 66524279136281) (lf 9150593986187708924056) (lf 3490079)) (node (lf 1008894837687255184) (lf 11806195463340117327904) (lf 16242262243) (lf 3490139)))) (node (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 1035941177416278150) (lf 62129454243881)) (node (node (lf 113809185431691) (lf 119857237147676) (lf 113809185431691) (lf 113809185431691)) (lf 15906349229) (lf 12322848423038629232654) (lf 1974385)) (node (node (lf 12282224775) (lf 128657893703776) (lf 12282224775) (lf 12282224775)) (lf 102816619585683) (lf 7852466261) (lf 16846315739)) (node (lf 8117414157133615890572) (lf 33539064422427) (lf 53332555817037) (lf 3211569))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (lf 11879653543) (lf 15638143177) (lf 136904835670185)) (node (node (lf 7600842271574581174410) (lf 131951999451166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96218744414351) (lf 62128917192783) (lf 1085498367650955440)) (node (node (lf 7969822190145161560200) (lf 1982578) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685058227) (lf 1777875) (lf 1056881)) (node (lf 53328528793629) (lf 1126003273486450842) (lf 6510338139) (lf 3277117))) (node (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (lf 10994520702001000833034) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 7583703085) (lf 132506252353743) (lf 1126034063570518226)) (node (lf 102815008792731) (lf 1396149973036711974) (lf 16711950553) (lf 3490065)) (node (lf 88521357631641) (lf 103915929829532) (lf 123709622460577) (lf 3342663))) (node (node (node (lf 918828892453707914) (lf 86871619387416) (lf 918828892453707914) (lf 918828892453707914)) (lf 1053944578930204810) (lf 14832738507) (lf 132507057627309)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 1080961228892078224) (lf 63228026183699) (lf 66528306077785)) (node (lf 8043618172539944263826) (lf 8120639529) (lf 12765570287955625000986) (lf 3227941)) (node (lf 1482925) (lf 11806492702015035408416) (lf 1612345848116068390) (lf 3318163)))) (node (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 5973352521) (lf 66528037642281)) (node (node (lf 113810124972175) (lf 131951865233436) (lf 113810124972175) (lf 113810124972175)) (lf 26941189349415) (lf 131405666967751) (lf 13577380161132188991536)) (node (node (lf 819742003801768070) (lf 1835104) (lf 819742003801768070) (lf 819742003801768070)) (lf 837769598330101906) (lf 14564368595) (lf 16846119099)) (node (lf 86441664369572614550798350) (lf 11584834534455803985946) (lf 123709890977997) (lf 3391797))) (node (node (node (lf 900803498022609030) (lf 3506553) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416589993) (lf 1663051) (lf 1117024664621220008)) (node (node (lf 82209907429036952849072136) (lf 100067235512366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1071953480082866342) (lf 62127843418129) (lf 1666395641519816786)) (node (lf 50029859676187) (lf 12416622741) (lf 1777753) (lf 3195139)) (node (lf 2214846481) (lf 1548349) (lf 6376087583) (lf 3440961))) (node (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 1053962173398221003) (lf 9224444023324234498218)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 1126033512673722546)) (node (lf 102814874558603) (lf 12282388647) (lf 16711884953) (lf 3490073)) (node (lf 123705863954577) (lf 516127) (lf 123709555343520) (lf 3440975))) (node (node (node (lf 43431850270727) (lf 119856968712216) (lf 43431850270727) (lf 43431850270727)) (lf 7315234859) (lf 15906513101) (lf 131957301805228)) (node (node (lf 10671562899) (lf 131955220676686) (lf 10671562899) (lf 10671562899)) (lf 63225475784723) (lf 133605361361107) (lf 13872528070710125199416)) (node (lf 1286173) (lf 101717107875993) (lf 138003542139091) (lf 3162407)) (node (lf 56628003282983) (lf 1745101) (lf 128108608413863) (lf 3514795)))) (node (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 1035927981128999046) (lf 7047028745) (lf 136905372803303)) (node (node (lf 113811198697611) (lf 95668115193886) (lf 113811198697611) (lf 113811198697611)) (lf 11142112670088899674150) (lf 1071971074416656582) (lf 132507192074417)) (node (node (lf 10330573028833030774792) (lf 136354877866086) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1482805) (lf 14832836821) (lf 778303)) (node (lf 88521357615247) (lf 138001394393267) (lf 123709890928797) (lf 3473719))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 50033081278475) (lf 1630362445917470794)) (node (node (lf 7674566190327676371080) (lf 123156980039726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1071952929991475342) (lf 62128917192721) (lf 138005152948451)) (node (lf 32437673615371) (lf 16443154581) (lf 66526963769417) (lf 3326211)) (node (lf 53328528777241) (lf 4094074909) (lf 106390194929471084095537232) (lf 3547567))) (node (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (lf 129204227498123) (lf 1679437) (lf 9224444022773874507946)) (node (node (lf 12013756563) (lf 113262180548666) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 132505178546321) (lf 1675405039931916340)) (node (lf 120407194820755) (lf 31339772813337) (lf 136904298930377) (lf 3359007)) (node (lf 123705863905425) (lf 4228309023) (lf 194620672491619) (lf 3342673))) (node (node (node (lf 25840603750411) (lf 131951596797976) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 15906480269) (lf 16175194287)) (node (node (lf 12282224793) (lf 123159932829786) (lf 12282224793) (lf 12282224793)) (lf 63225878437907) (lf 16309182611) (lf 136905641238713)) (node (lf 121508719763613) (lf 136901614182553) (lf 120410684874907) (lf 3244331)) (node (lf 56628003266567) (lf 56630151012359) (lf 1071984270166999238) (lf 3359079))))) (node (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 13893165191) (lf 1908841)) (node (node (lf 81605370723237347941498886) (lf 100066027552796) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879686285) (lf 12322848423588720623686) (lf 16040911023)) (node (node (lf 12282224787) (lf 136354072559706) (lf 12282224787) (lf 12282224787)) (lf 133602945179827) (lf 6241820755) (lf 1121530463204868280)) (node (lf 8117414157133615939732) (lf 1531963) (lf 1126020317460381850) (lf 3457327))) (node (node (node (lf 1630343) (lf 3277173) (lf 1630343) (lf 1630343)) (lf 3825606697) (lf 14564335817) (lf 136905372803273)) (node (node (lf 6420178585566483398790) (lf 123155906297886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524510351) (lf 1712209) (lf 1085498367919587536)) (node (node (lf 12416458905) (lf 133057014022256) (lf 12416458905) (lf 12416458905)) (lf 7852236853) (lf 16443416725) (lf 8658034785)) (node (lf 18144022470681) (lf 138001260044443) (lf 1008927827197264028) (lf 3473723))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 113813212455051) (lf 138004616011947)) (node (node (lf 1204243) (lf 1425454) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 123709085573321) (lf 138005018599635)) (node (lf 85231410240267290920763402) (lf 11437260579666835947558) (lf 16711885013) (lf 3547567)) (node (lf 53328528744465) (lf 103916332548268) (lf 123709890961617) (lf 3293509))) (node (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (lf 837765199746654346) (lf 7315529805) (lf 1639371844329504812)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 8855446076609772716176) (lf 134706416484532)) (node (lf 120409073868939) (lf 3825639449) (lf 1794139) (lf 3522847)) (node (lf 160532187676712) (lf 11806492702015303909424) (lf 1892455) (lf 3539291)))) (node (node (node (node (lf 1006706695) (lf 3539307) (lf 1006706695) (lf 1006706695)) (lf 127004935774343) (lf 5436416071) (lf 66527500755017)) (node (node (lf 96216999387271) (lf 123155772080156) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 114912858300615) (lf 62129722695729)) (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (lf 133603213631667) (lf 7852499029) (lf 16846315707)) (node (lf 1302559) (lf 32439015923739) (lf 53332555816989) (lf 3162419))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 14564270217) (lf 1117024664621465768)) (node (node (lf 7600842271574581174406) (lf 133051511095326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 131403384971431) (lf 53331750412305) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 2031736) (lf 1269787) (lf 1269787)) (lf 12148170901) (lf 1777863) (lf 1056865)) (node (lf 18144022437905) (lf 1126003273486385306) (lf 6510338127) (lf 3350935))) (node (node (node (lf 10403045515) (lf 85771570872336) (lf 10403045515) (lf 10403045515)) (lf 10994736874783114616842) (lf 120410416439435) (lf 138004481728715)) (node (node (lf 5570256915) (lf 123157516910646) (lf 5570256915) (lf 5570256915)) (lf 3288670225) (lf 123709085573265) (lf 1126034063570518194)) (node (lf 120407194837147) (lf 101717107957927) (lf 15101272217) (lf 3178773)) (node (lf 88521357631633) (lf 516155) (lf 123709823844560) (lf 3162443))) (node (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 15906480331) (lf 131957302051020)) (node (node (lf 954848893111279762) (lf 123159127523406) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 14698586323) (lf 66528306077753)) (node (lf 8043618172539944263818) (lf 8120639513) (lf 12765570287955624935450) (lf 3260709)) (node (lf 12081004712) (lf 178126521466952) (lf 1612345298024710182) (lf 3375457)))) (node (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 7047094345) (lf 13282160193960348811304)) (node (node (lf 113811198713999) (lf 133051376877596) (lf 113811198713999) (lf 113811198713999)) (lf 26941189349391) (lf 114912858267791) (lf 13577380161132188794928)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 1089971177462849682) (lf 14832804051) (lf 1130536563082215610)) (node (lf 10551960982613844549646) (lf 11584834533905444192282) (lf 123709890977949) (lf 3359031))) (node (node (node (lf 900812294115631238) (lf 3539321) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 50033081294923) (lf 1925227)) (node (node (lf 97317584773263) (lf 102266258800686) (lf 97317584773263) (lf 97317584773263)) (lf 8781442908838841073806) (lf 62128917192777) (lf 1666395641519816754)) (node (lf 50031738724379) (lf 16443187381) (lf 66526963769429) (lf 3227907)) (node (lf 53328528793617) (lf 4094124085) (lf 6375989279) (lf 3473729))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (lf 129204361732267) (lf 981897982156300426) (lf 8781713157805590528170)) (node (node (lf 1269907) (lf 133053121708086) (lf 1269907) (lf 1269907)) (lf 97318524526737) (lf 132505178579089) (lf 2007157)) (node (lf 120407060603019) (lf 101167352135846) (lf 136904298930389) (lf 3522841)) (node (lf 88521223381137) (lf 4228341807) (lf 1013430876934635680) (lf 3457359))) (node (node (node (lf 25840603766799) (lf 123155503644696) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 14027432077) (lf 16175194347)) (node (node (lf 12282175635) (lf 133054732320846) (lf 12282175635) (lf 12282175635)) (lf 32439284424723) (lf 133604958691475) (lf 13872528070710125068344)) (node (lf 85837127663781805736280076) (lf 136901614297257) (lf 121510733439131) (lf 3211559)) (node (lf 56628540153895) (lf 14228750536) (lf 131407143526599) (lf 3539297)))) (node (node (node (node (lf 1171591) (lf 3506545) (lf 1171591) (lf 1171591)) (lf 1035927981531652230) (lf 14027399367) (lf 132506789404873)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 11142112670088899674126) (lf 936862535504150670) (lf 132507057856721)) (node (node (lf 10805780629) (lf 1884262) (lf 10805780629) (lf 10805780629)) (lf 3825639475) (lf 16443449557) (lf 210015311609918)) (node (lf 10805829775) (lf 138001394393259) (lf 123709890863261) (lf 3506487))) (node (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 58829174300683) (lf 1630362445917470762)) (node (node (lf 7674638247921714299016) (lf 126455514972206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 101553310987325458780586000) (lf 138005152948435)) (node (lf 50029859659787) (lf 9002857885867424759956) (lf 53332287234073) (lf 3350935)) (node (lf 2214830097) (lf 4094009373) (lf 106390194929471084095537184) (lf 3178821))) (node (node (node (lf 86321394720907) (lf 126453501706256) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 5436448843) (lf 1941613)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 132506252353681) (lf 136905641320661)) (node (lf 102815008776331) (lf 3825655849) (lf 123709622395033) (lf 3408159)) (node (lf 725166411895472272) (lf 4228243487) (lf 133606435250403) (lf 3359067))) (node (node (node (lf 43432789794827) (lf 133051108442136) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 8707854109071898132620) (lf 16040943847)) (node (node (lf 1302681) (lf 126458467762266) (lf 1302681) (lf 1302681)) (lf 11289668611578937106450) (lf 133605361344659) (lf 136904835801273)) (node (lf 121508719730837) (lf 833265998702641304) (lf 1126020867820241098) (lf 3309867)) (node (lf 56628540137479) (lf 1468216364308684806) (lf 1071984270166999206) (lf 3424615))))) (node (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 127007486173319) (lf 66528037642343)) (node (node (lf 87420906365067) (lf 102265050841116) (lf 87420906365067) (lf 87420906365067)) (lf 15906250925) (lf 12322848423588720623630) (lf 16040714415)) (node (node (lf 1302675) (lf 1785946) (lf 1302675) (lf 1302675)) (lf 102816485367955) (lf 7852433491) (lf 136904768684216)) (node (lf 8117414157133615939724) (lf 33539064487979) (lf 1810525) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (lf 7046832169) (lf 15638077641) (lf 136905372803241)) (node (node (lf 7600770206283894702214) (lf 126454441230366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 131403519221931) (lf 53331750412365) (lf 1085498367919587504)) (node (node (lf 119307817394325) (lf 136355548954736) (lf 119307817394325) (lf 119307817394325)) (lf 93091568025198314593337364) (lf 9003002018649834406036) (lf 1056889)) (node (lf 18144022470673) (lf 846779546229620890) (lf 995415378645057692) (lf 3506491))) (node (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (lf 58827831894059) (lf 129207314784459) (lf 131407411962059)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 132505178595529) (lf 138005018599603)) (node (lf 87421711769747) (lf 1396149973103861810) (lf 14564368537) (lf 3383707)) (node (lf 6509830169) (lf 103916332548252) (lf 123709890961569) (lf 3342661))) (node (node (node (lf 112711552835723) (lf 1179664) (lf 112711552835723) (lf 112711552835723)) (lf 1053944579064430763) (lf 7315628109) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 1728595) (lf 136355885252788)) (node (lf 6862900449933387776138) (lf 8120639541) (lf 51133398212635) (lf 3178789)) (node (lf 1417385) (lf 11806492702015303909408) (lf 1612345848116297798) (lf 3244381)))) (node (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (lf 100617059360903) (lf 5973286983) (lf 66527500754985)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488486540) (lf 131405666967755) (lf 62129454063665)) (node (node (lf 1499295) (lf 133055940280416) (lf 1499295) (lf 1499295)) (lf 133602945163411) (lf 6241820693) (lf 16846250203)) (node (lf 10551816850933027127310) (lf 11584834534455804051498) (lf 12839352759550854397980) (lf 3277107))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 15638012041) (lf 1080992019110232232)) (node (node (lf 1187857) (lf 136350046027806) (lf 1187857) (lf 1187857)) (lf 131403384971407) (lf 62127843434513) (lf 1990771)) (node (lf 17044376608787) (lf 16443154611) (lf 1728711) (lf 3162371)) (node (lf 2214846489) (lf 9224218816401005428890) (lf 6510338079) (lf 3375425))) (node (node (node (lf 11476787339) (lf 86871082516496) (lf 11476787339) (lf 11476787339)) (lf 10994736881380184383498) (lf 129206509461643) (lf 138004481532075)) (node (node (lf 1220755) (lf 126456051843126) (lf 1220755) (lf 1220755)) (lf 7583703081) (lf 132505178595473) (lf 1126034063570387122)) (node (lf 102814874558611) (lf 12416639155) (lf 16711885001) (lf 3277077)) (node (lf 123705863954589) (lf 516151) (lf 123709823844512) (lf 3359055))) (node (node (node (lf 17043571204107) (lf 102264782405656) (lf 17043571204107) (lf 17043571204107)) (lf 3288703019) (lf 13758980237) (lf 131957302050988)) (node (node (lf 954862087250813074) (lf 126457662455886) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284441139) (lf 16309199059) (lf 66527500640313)) (node (lf 8043618171440365453450) (lf 101717107974297) (lf 12765570287405265141786) (lf 3309861)) (node (lf 1368103) (lf 1679561) (lf 128108608643271) (lf 3440993)))) (node (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 819750800968704134) (lf 5436416009) (lf 13282196222757367775272)) (node (node (lf 96217938911371) (lf 136349911810076) (lf 96217938911371) (lf 96217938911371)) (lf 26941189316623) (lf 131405666967695) (lf 13577380161131920359472)) (node (node (lf 48932092846089) (lf 131956831289446) (lf 48932092846089) (lf 48932092846089)) (lf 1089973376486105234) (lf 16443416787) (lf 1056863)) (node (lf 10551960982613777399822) (lf 103916399648939) (lf 121510733455517) (lf 3408183))) (node (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 114910844690577) (lf 113261375242286) (lf 114910844690577) (lf 114910844690577)) (lf 1071953480082866318) (lf 53331750363153) (lf 1666395641519685682)) (node (lf 32437673615379) (lf 12685058197) (lf 53332287332377) (lf 3260675)) (node (lf 6509830175) (lf 4094124077) (lf 1843297) (lf 3506497))) (node (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 1053955576194228362) (lf 9224444023324234301610)) (node (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (lf 132503030849709) (lf 132506252353737) (lf 66528306159701)) (node (lf 120409073885339) (lf 1515577) (lf 123709622493337) (lf 3244315)) (node (lf 123705863938201) (lf 4228341791) (lf 1859683) (lf 3490127))) (node (node (node (lf 43432789811215) (lf 126454038577176) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 15906611405) (lf 16175194343)) (node (node (lf 1253523) (lf 136353267253326) (lf 1253523) (lf 1253523)) (lf 63225878470707) (lf 16309248211) (lf 13872528070709319761976)) (node (lf 121506840682651) (lf 136901614297241) (lf 138003542139083) (lf 3309863)) (node (lf 30239724199943) (lf 1630279) (lf 131407143526567) (lf 3162467)))) (node (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 14564270279) (lf 132506789404841)) (node (node (lf 113810124955783) (lf 102265185058846) (lf 113810124955783) (lf 113810124955783)) (lf 11142112670088899641358) (lf 1071971074416656526) (lf 132507057856689)) (node (node (lf 10268876937) (lf 131957099724906) (lf 10268876937) (lf 10268876937)) (lf 4094074931) (lf 14564368533) (lf 2056431)) (node (lf 10671579279) (lf 102816351084699) (lf 1008927827197329612) (lf 3522871))) (node (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 12175328519691929477130) (lf 1630362445917274154)) (node (node (lf 7674638256168252850316) (lf 131953073193006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719405) (lf 123709085573325) (lf 134706483716307)) (node (lf 50031738740763) (lf 1499191) (lf 66526963769369) (lf 3449251)) (node (lf 53328528777233) (lf 11658617006051033448476) (lf 106390194929471084095471648) (lf 3195205))) (node (node (node (lf 95117487743115) (lf 128652524994576) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 6241755211) (lf 62129722712141)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 8855446076609906966728) (lf 136905641320629)) (node (lf 120407194820747) (lf 3825655833) (lf 136904298930329) (lf 3440927)) (node (lf 1008894837821505688) (lf 4094107697) (lf 15705358563) (lf 3391835))) (node (node (node (lf 25840603750407) (lf 136349643374616) (lf 25840603750407) (lf 25840603750407)) (lf 11611234445) (lf 1695823) (lf 16040943823)) (node (node (lf 12282175623) (lf 128657491050586) (lf 12282175623) (lf 12282175623)) (lf 11289920815357093109778) (lf 1089990970819895442) (lf 136905574121688)) (node (lf 121508719730829) (lf 1116994424628740248) (lf 990912328639266970) (lf 3359023)) (node (lf 10846928735012546469894) (lf 13893181639) (lf 1044962122311188646) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ea497c4f70a61 0x2142498c85b058e 0x1212428c2d1058a 0xfd2499c4ab0b5a) (w 0x107424f4935884a 0x1d414e49378946 0x24ee41f87fa9273 0x20fc3ad493d8f5e)) (q (w 0x64449fc7af0eb7 0x242430389109283 0x251629f88769287 0x21ea4a3c83f0f5d) (w 0x2526493890d0a7e 0x252e1e9813f0321 0x127a4a6c04f0149 0x1ee24a7c0950986))) (q (q (w 0x251448447b98e8a 0x1d0c3db49459236 0x20ba4a8c76307d6 0x25563d989539062) (w 0x17ea4abc2d107d5 0x15441fa49598bba 0x256e41f877e8aa3 0x25761e883cf1165)) (q (w 0x170441788310fdd 0x6dc2d785c08fdf 0x257e3ad87ec905f 0x20f438e4961832a) (w 0x20fc41649638e8e 0x259e41f87ec92cb 0x1fb44b4c83f1079 0x25b62e0896b8e3a)))) (q (q (q (w 0x213a3d0c83f0f41 0x1dba4b7c8ab0976 0xfb40f287c50fd6 0x25ce3a087fe92e3) (w 0x25a441649758bda 0x1dfe4a3877e92d3 0x15f24b2c9650f29 0x8c431949778896)) (q (w 0x25ee27b857c92f3 0x24d24bec01d0941 0x2606250897f88d2 0x20f44c1c83f102d) (w 0x130c26483f4930b 0x262622283f4930f 0x1d924c5c0db0da5 0x20ac40847658e8a))) (q (q (w 0x263e331876b131b 0xfb4331898d0f81 0x1d2e3f9874a931b 0xa6a4c8c25f0575) (w 0xb141f5499383f2 0x211e423871c932b 0x1d824cbc7630e86 0x224a4ccc7851036)) (q (w 0xf3c463499b8772 0x4fc0c9499d879a 0x26064c084a2933f 0x26862d585af1145) (w 0x268447d85b31149 0x2696123829c9347 0x216a4d3c89b113e 0x22d24d4c1b70366))))) (q (q (q (q (w 0x1a5a4d5c3d1079a 0xc4400446ef8dde 0x26be20188fc935b 0xd123c6c8370f19) (w 0x17cc31849b186c2 0x111424d49b38842 0x1b9a4dac71f0982 0x11cc35349b7866a)) (q (w 0x1fea4dcc71f0d56 0x13041fa47fb9306 0x26f620e840b1377 0x26fe1ed81b10329) (w 0x1eba4e0c3290625 0x144c4bf49c38f42 0x160c2c085cf0ba2 0x271e10885fc938b))) (q (q (w 0x1c824e4c5530e0d 0x24fc0ca49cb8e1e 0x174a4e6c3d307d2 0x1a1c39049cf8aba) (w 0x274e05181a093a3 0x22cc4eac0970011 0x27564ea88c493af 0x174a4ecc3cd07d1)) (q (w 0x1fcc3f849db8a92 0x16fc3dbc7b713bb 0x1f5640d87d493bf 0x135c2e949e1908a) (w 0x1f5e3f987d693c7 0x1cfc3cc49e58f0e 0x27a64af85be93cf 0x5444f5c1550011)))) (q (q (q (w 0x27be41f87dc93db 0x1d0c3d349f18fda 0x27d641d87a293e7 0x23724f9c9f30fc5) (w 0x54c00449f793da 0x27de4fb89f9829e 0x224efc9df07d1 0x13141fa49fb8292)) (q (w 0x27fe201849a93fb 0x173a4fec59313f9 0x210c38e4a018a9a 0x1542501c73f1087) (w 0x28c47545518a8e 0x2644754a059172 0x1d043c24a078012 0x1ed4505c29f1413))) (q (q (w 0x2404c88ec941b 0x28461ab8348941f 0x5ae0b6800702d5 0x241a0b6c4bf07e9) (w 0x1e52509c9130b56 0x285e3d78a15907e 0x1d0c3ce4a198692 0x28764f3875e9437)) (q (w 0x287e34b8745103d 0x286e3b18a1b0695 0x1c743c2881b1089 0x1e22510c29f0f0b) (w 0x1a143904a238e8a 0x1d0e3a18762944b 0x1c023b1c5530e05 0xd844884a27846e)))))) (q (q (q (q (q (w 0x2640d04a29919a 0x28b605182b69457 0x1dc2517c7bd07d9 0x1c8239ec1e50e7a) (w 0x11342c147718e26 0x28ce1e7889c9463 0x128a51ac0970341 0x13c1d84a378a5e)) (q (w 0x1fb251cc15d0342 0x1edc1f44a3b92b6 0x28fe12e8008947b 0x29060ae81590011) (w 0x290e388825f0cad 0x224c7c98f03c9 0x20fc3e74a4582b6 0x1f7a523c7ed0f9f))) (q (q (w 0x28740c74a499076 0x293630d89289497 0x1d82527c4cb1251 0x294e2448a518faa) (w 0x295639687271221 0x3c252bc3570e05 0x296619b852302fa 0x128424d80510149)) (q (w 0x164c0b5805894b7 0xf5c45a416b88d6 0xf5444f48b59136 0x15f21eac8b507ba) (w 0x1a1430048b5889a 0x84415d4a5d8422 0x29861dc889894bf 0x1c741f489471079)))) (q (q (q (w 0xf4c1e8889a94c7 0x22bc2da88f69137 0xf4c4a8819494cb 0x299e2ec88a892a3) (w 0x17644854a69915a 0xcb619680f094d7 0x29b6446813311f5 0x26c537c25d056d)) (q (w 0xa7c4cc819494e3 0x109c3184a7387ba 0x223a53ac6a90d4e 0x29de47088a70262) (w 0x1aaa53cc9970329 0x206253dc4250856 0x11cc3394a7d8e82 0xfc41f984e494ff))) (q (q (w 0x2a0e41f88069503 0xdfa542c4070941 0xfaa1bfc38103d2 0x28341f543818586) (w 0x2a1e38d87170586 0x2e2411c8311045 0x201a544c049009e 0x101425048079306)) (q (w 0x2a2e11982e29307 0x24c0fc8a8710b1 0x16b42d588eb140a 0x27c0044a0580da) (w 0x2a1e0fc8a86951b 0x1e5a547c4ed07e9 0x1bda3cbc8211076 0x41c0044a91905a))))) (q (q (q (q (w 0xeaa54ac10d1527 0xf9a54bc3290662 0x270c1c84a998f5e 0x23ea54ec3e71537) (w 0x1cba54fc8ed0b62 0x43b38aa1906e 0x90c1248aa383ca 0x2a9636b86f48493)) (q (w 0x283a553c53f0de9 0x20ec4104aa9813e 0xa743bf83e89043 0x1cc439780009557) (w 0x1cc629f85c28e5f 0x1e02556c27b04d5 0x21fa3c0c7a31076 0xe4a3d1c35f06c2))) (q (q (w 0x91c4614aaf9386 0x16b447a4ab191ce 0x16b446448f5921e 0x16b44894ab3919a) (w 0x16b44754ab591f2 0xfd254fca9f0b56 0x1d143d44ab7898e 0x1ea61b18aa68e8b)) (q (w 0x1e6a553c1f90bd9 0xec446f4ab98e82 0x196a55dc2ed05ee 0x128a55ec05300aa) (w 0x4340044abf8896 0x13c028865a9583 0x2b161b083ea9587 0x2b1e25d82c70d2d)))) (q (q (q (w 0x1ed2564c6070ded 0xee454e4acb8e82 0x206254ec71b0e2e 0xbdc54e48199596) (w 0x58c27c85849597 0xf9c50b8346959b 0xd8c5258346959f 0x2b4603a885a9497)) (q (w 0x58c2c04ad3914a 0x202e40d880a95ab 0x206e13e8283056d 0x1ffa56bc22b056d) (w 0xbdc1c84ab99572 0x202641d880895b3 0xe3a56dc5d90c81 0x2645464add8e8a))) (q (q (w 0x283c2d58a06951b 0x281e54f847f013e 0x237a56fc1f90689 0x564570c8dd0b56) (w 0x16ac47e4ae382b6 0x16ac47f4ae59212 0x1b5437a4ae79216 0x1f3641b87cc95d3)) (q (w 0x174c4fec59113f9 0x132c2e64aeb8b9e 0x1c6c38b895695db 0x22fc161886092af) (w 0x2bc614882c515df 0x2b22428c85115dd 0x9041d84ac98e2e 0x1a1c341821c95df))))))) (q (q (q (q (q (q (w 0x1c2c27b858495e7 0x1ff641887fc95eb 0x20c634184030945 0xfd24ffc68313fd) (w 0x164c1fa4af787fe 0x2bee28d83f495f3 0x2bf60518687093d 0xbaa57fc3ff0935)) (q (w 0x18dc3494b0183d6 0x18c231bc29b0bd2 0x2c0e35286a9046e 0x150c582c54907e9) (w 0x2c262ad83f4960f 0xfd21c1c1e70705 0xcd43724b0b8a2a 0x15f2586c6ff0e0e))) (q (q (w 0x164457c4b0f8a52 0xba40f382e69623 0x15fc38f8a3685cf 0x28de246853085d3) (w 0xd22589c23306f9 0x18da58ac5eb1572 0x1d0440b87830ffe 0x1e643cd87470e7e)) (q (w 0xd8c30383490f2a 0x18de0fc871b0e2e 0x18ba39fc32906f9 0x1d0637f87030476) (w 0x1c5c34b87fb0bd5 0x8cc11b87068f07 0xae415d825305d6 0x18de16386368ff7)))) (q (q (q (w 0x5b23ffc80b0c7d 0x28c251416d898a 0x132c24d4b178d0e 0x287c3c44b198cf2) (w 0x455087bc8f13 0x1a042ef47bd87da 0xbd45514a1f8d0a 0xce437342ef85de)) (q (w 0x23dc2d8890485eb 0x2c6e26b83f49543 0x232258ec0870341 0x21ca58fc8cb0b62) (w 0x173a590c8710b62 0xec2591c5d308e2 0x2c9e38f8b25861a 0x2ca62e884250b9d))) (q (q (w 0xbdc48c81f91181 0x1d1c3ca83470692 0x1c6c38b83eb0f5e 0x215c16188b68e8f) (w 0x682460c8510cf2 0x16f2595c08703a6 0xfcc2d24a3d947a 0x15425145a38b46)) (q (w 0x2cb627b85808b4b 0x1b2a40ec7f31039 0x13cc2c08b2f8a42 0x2a6e54d89d89663) (w 0x2cce33f844b0935 0x2cd637f823b0e05 0x285e1a38a1707d5 0x2cde459807510a5))))) (q (q (q (q (w 0x2ce623884790179 0x2cee0c8895f0b79 0x2cf62c2846b0b01 0x2cfe386830d0da5) (w 0x1bd25a0c83b0eb9 0x16f24b4c71d12d2 0x29244204b4392d6 0x2d1e38e8569168b)) (q (w 0x10d621a843b0f79 0x10ee213841d0c01 0x16042be805508ad 0xd1c50e81949693) (w 0x173c0ec84e29697 0x2d361f983f10b9a 0x1ae25a7c4770ce1 0xda5a8c641071a))) (q (q (w 0x8e400dc01b0846 0x2d5630d86aa96a7 0x252c3efcb410fbd 0xfd25a0c13f0ada) (w 0x1aaa5abc55d0aae 0xfac37b82bd0c0a 0x15545844b5986da 0x2c6e2688b1a9613)) (q (w 0x2d6e21c81330ad9 0x1aac3528287169d 0xcbc19c83a896bb 0x2d864af85c096bf) (w 0x2d8e1eb81310321 0x181c29f87ef0ded 0x2d9638687208fdf 0x30c05f8017006d)))) (q (q (q (w 0x2b5e56b82ba802f 0x13424f4b678d0e 0x27c42de4b6980aa 0x20743f84b6b8ad6) (w 0x207618686cc8fe3 0x1b3a5b6c14d0341 0x280c3cc4b6f85da 0x1b545b74799868e)) (q (w 0x2dbe4cb81909407 0x1a425b0cb610321 0x98c5924b718956 0x187c2fe4b258e12) (w 0x12a42e04b738416 0x2dde29f85bc96eb 0x1c725bcc22b0431 0x1f1c1f648419082))) (q (q (w 0x2dee38487208f8f 0x19fc3904b7d8cfe 0x1e564b3879496ff 0x16ea5c0c69d0dfd) (w 0x26b24b3c83d12ce 0x1d144244b8384c6 0x2e1e38e8395170b 0x1e7a5c4c1d11135)) (q (w 0x94298479f8f76 0x2e360e38b429717 0x2e3e24f80210935 0xd2a5c8c67d0e41) (w 0x102c2984b938f3e 0xdd43834b959716 0x2e662a58740972f 0x8625cdc54b0b99)))))) (q (q (q (q (q (w 0x2e7e1aa8b9d8046 0x2e761aa81e91739 0x15ac5d0c9f10b7d 0x17325d1c13f036e) (w 0x1c725d2c47708e6 0x181c2f34985930a 0x17f41168706974f 0x19f45bd4ba98c46)) (q (w 0x2eb610585fc9757 0x2ebe36f83050d99 0x180a3e0c7c107d9 0x25e43014bb1880e) (w 0x186c37f49798bf6 0x2ed628b86fe9767 0x20fc3f681b70b7d 0x2ea41ec71d107a))) (q (q (w 0x164c2be40298052 0x8c4317483f888e 0x2ee609f856c976f 0x1b9a3e2c7c507d9) (w 0x2eee36586d3065e 0x2e525dec67516f5 0x259c38e4bbf8a96 0x2f0633a872092cf)) (q (w 0x16123f1c7f30fc5 0x2e1438e4bc382ca 0x1f764a387dc970b 0x2c0a4a3c0690311) (w 0x150c5ca4bc58cea 0x194402b8454978f 0x2e141c84bc98ca6 0x25ae4b585be970b)))) (q (q (q (w 0x2d1638e8b450ad5 0x146c2e94bcb826a 0x16444bb4bcd8ba2 0x2f462018530979f) (w 0x29e25e9c61b0d49 0x278438e4bd580ee 0x2f5e03b819293c3 0x64a5ecc35f07d5)) (q (w 0x1152529c07714a6 0x34c1964bdb80aa 0xcb650389a281a7 0x20ba4d1c52105e9) (w 0x16bc4df482f8e5a 0x281e3438a70937f 0x252a3d4c7250f51 0x1a1c4a7494b8b66))) (q (q (w 0x26c61e789b0929f 0x2d32538c70b1661 0xf544d34b318b36 0x5ae2ce816a87ab) (w 0x292a4d0ca051341 0xf6c5a549a787b6 0x28f63968a3c940b 0x2daa525c5af16c1)) (q (w 0x16d45294b4b8b56 0x1fbe39287ee94a7 0x23fdc0970ff5 0x1cec00047398e72) (w 0x1cce39980008e77 0x239ac7350001 0x1d9c0f240018e6e 0x1d9e3b481e48e6f))))) (q (q (q (q (w 0x7923b4c76b03c9 0x1dbc0f2476b8eda 0xc9e3c9832683cb 0xfb23b6c7bf07d9) (w 0x212438e43ed8f86 0x1c76422871c8edf 0xc9a3acc83b0eb1 0x1fcc3a943279076)) (q (w 0x1d563dd87548ea7 0x1dca3c9c8370fed 0x20dc3bc4773906e 0x1cce41c87328ef3) (w 0x1db23b3c8390ecd 0x20ac39a476d9072 0x1da641587688e6b 0x23ddc82b0f81))) (q (q (w 0x20543b54001902a 0xfb640a83ec8ed7 0x1f1239cc7eb0e71 0x1eb439d47bf8fd6) (w 0x1eb611889b28e77 0x2d023e0c70f12ed 0x11e40b547c38b66 0x1f1623585cc82d7)) (q (w 0x1aaa3f5ca490fa1 0x19c414381e70c62 0x27023fbcb030fe7 0xee41f34815869e) (w 0x20de52488409057 0x1aa241cc439168d 0x183c4b8483b88ee 0x14c134460d8c1a)))) (q (q (q (w 0x212613e83ca908b 0xec41d5827d04d1 0x26ce4b187ae92ef 0x1e425a0c8c107d1) (w 0x145459747918e72 0x1b3428b86d2965f 0x2d365288192968f 0x2d86036812d0341)) (q (w 0x11625b5c6770e41 0x128424d8bdd80a2 0x14c42fa872097bf 0x1aac143867097c3) (w 0xb4434a4be38d4a 0x2f9e36e8bb297cb 0x2fa608581050011 0x61c067833701dd))) (q (q (w 0x278424343378306 0x134c0ec85d093c3 0x13c1344beb8b3a 0x2fbe4d983ea97db) (w 0x1bda5f8c6830e41 0x18144aac3eb12aa 0x2fce35486a5057a 0x2fd617684e70d9d)) (q (w 0x1dc2578b4d090d 0x2fde30d8b5c969b 0x25ea5fcc70b12f5 0x444004497b88d2) (w 0x15f25fec10917f7 0x25ec5cd4bff88d2 0x2f9a4bdc5930e16 0x19e43904c018aaa)))))))) (q (q (q (q (q (q (q (w 0x148428d87409807 0x301e4d983e6980b 0x19ca604c65d0d51 0x303632d8c0b8502) (w 0x7c0044c0f8ca2 0x304e0e183ea9823 0x2e5260ac6d50d65 0x200c30a4c1796d6)) (q (w 0x14400446158ece 0x30662768b949007 0x291260dc0d50011 0x150c2e74c1d82be) (w 0x2ed634c8bb4983f 0x1a5a607c44b181d 0x3ba40cc3eb1032 0x3460c5818701a2))) (q (q (w 0x15a41fb84e70a61 0x308e25589669843 0x204a612c4e70ad1 0x71c1f34c278e7a) (w 0x24ce61089329853 0x30ae29880d909fd 0x18742fd4c2d8802 0x30c62008677185f)) (q (w 0x17ea619c7110e41 0x10743524c358802 0x8543014c378842 0x19f44ac4c398812) (w 0x1c242ee8bba92b3 0x30f62ee86509877 0x13bc3654c3f8cfa 0x117c2424c418a3a)))) (q (q (q (w 0x1f9c2c74c4388c6 0x111c32847e78f76 0x11bc05d4c458cce 0x312627c8008988f) (w 0x312e233845f0c75 0x2daa626c73d1009 0x10042984c4f8e16 0x314e3db85bc98a3)) (q (w 0x17f262ac15515e9 0x2d9262bc6030842 0x26dc5ce4b27964e 0x11ac5e44b9d8dce) (w 0xc5262cc5dd187a 0x31761d68c5b8656 0x27a40c84c5f8762 0x318e4d683b098c3))) (q (q (w 0xeb2632c0550761 0x1ebc1f54c6782a6 0x31ae07b800898d3 0x2c6c2e84c6d8202) (w 0x30962198c2498df 0x30aa638cc1f18dd 0x30b2639c3f1083a 0x18745f14c2d87e2)) (q (w 0x1ada30ec3ef0cee 0xb4434b4c7589ce 0xc341aa4c77895e 0x16642cb83f498f3) (w 0x31f63878b9098f7 0x194432d84771815 0x1da43bd824c9817 0x1da63878bc0849b))))) (q (q (q (q (w 0x17f42fd8027042d 0x2fde33b8bf698ff 0xfd2622c70f1889 0x15141fa4c818c4a) (w 0x188461a4c838a9e 0x15842ac83f4986b 0x15862908b0c8ab3 0x24d2642c61b1766)) (q (w 0x2c3249ac51b08e2 0x2e52643c3f10c4a 0x1b943814c899616 0x20f6255883c9917) (w 0x85a646c1510b01 0x17fc011822d06a2 0xc52648c707191f 0x324e1d483ad01b6))) (q (q (w 0x2c3264ac67d0bc1 0x92a64bc3f1084e 0x1aca64cc7370ef2 0x17ea64dc8431046) (w 0x18142f54c9d8c0a 0x32861b88702993f 0x2e5a651c3390dc9 0x11ac5cd4ca58c46)) (q (w 0x7a43724ca788d2 0x27c42b64ca98c5e 0x328636f8ca093e3 0x1c82655c4250c39) (w 0x27bc4994cad8d12 0x11b42be49338f9e 0x11c41fa4caf88ee 0x32ce18683aa9963)))) (q (q (q (w 0x32d636f83090d9d 0x2e7a4c2c9850d2d 0x19f461a4cb7861a 0x7340d04cb98bba) (w 0x199c1fa4cbb8126 0x1a0c20185fa997b 0x330604981a0997f 0x992661c5130f81)) (q (w 0x17642f34cc58502 0x33263708702998f 0xb4e16987670f15 0xfaa3c5c40512f9) (w 0x22c251468f8d1e 0x332e28b83f492fb 0x3336313861b0431 0x333e29085170f81))) (q (q (w 0x272a668c4270dfd 0x200c2504cd38cfe 0x100c4ff878b19ab 0x336606b83aa99af) (w 0xeaa66dc3570e09 0x36466b4cdd8672 0xffc6154cd797a2 0x13c24f4cdf87e2)) (q (w 0x330e28d8cc299c3 0x1cf23b6c76d0f91 0x17a2671c2cb059e 0x2bea672c60f03ea) (w 0x113c24f4afb88d6 0x33a636e86ca99cf 0x33ae27e81630b09 0x27fc676c46d0d49)))))) (q (q (q (q (q (w 0x33be26086790c36 0x2ada678c4430935 0x18945f14ab78982 0x33ce33c83f5098e) (w 0x1aaa57fc4c715fd 0x2f742504cf58466 0x6825eec40313fe 0x1fca67bc4a300aa)) (q (w 0x33b45f147f388da 0x1fce3f98b0299db 0xec267cc4330945 0x11ac5854cfb8622) (w 0xbf63c782fc9617 0x1e3e34887f10b81 0x2a3a67ec4070945 0x2b3a547c4c1098e))) (q (q (w 0x8545d84cff85ee 0x1c2c27e8c8c9a03 0x340e28984fe991b 0x1c0a682c0d917a1) (w 0x10ac4bc4d0786a2 0xdec3834d098bf6 0x8ac10b4d0b8c46 0x343e23983f49a1b)) (q (w 0x1ebc2e0868f0ded 0x210c4b189dd12a6 0x1fc434b468f908e 0x34464d683aa8fe3) (w 0xe4a689cb070ba5 0x15c429849f393e6 0x14c268bc49b1a2b 0x346e27b8d1987fe)))) (q (q (q (w 0xe4a68ec52107e9 0x11dc3524d1f8e8a 0x186c2fd4d2187ea 0x349625f8b089a47) (w 0x1c02693c51d0dc9 0x4d42b54d298672 0x34b606c80089a57 0x1de41274d2f8046)) (q (w 0x9741d64d318e6e 0x34d61b688d69a67 0xec269bc0fd10d9 0x14fc69b4d3984be) (w 0x177432d4d3791ae 0x128c26184589a77 0x34fe29f88d69a7b 0x1cea6a0c2630761))) (q (q (w 0x1ce26a1c1370276 0xfd26a2c139027a 0x17346a3c59d0b36 0x352e3868b6a9a93) (w 0x35361da836507cd 0x1c1a4a7c443129d 0x353e00d8b53047a 0x35461d6832b0761)) (q (w 0xaa600f82a91a19 0x16ea686c2dd056d 0xada4f8c13f13e2 0x1b467c46a18d42) (w 0x354e16b82b699f3 0xaea6aac09b0945 0xaea6abcb670436 0x146c57c4d59804e))))) (q (q (q (q (w 0xae455682ba95f3 0x2b563898ad4955b 0x356e2c180dd0af9 0x6826aec2070bf9) (w 0x11626afc14b039e 0x11b422a4d6188d2 0x17a26b1c65b0ca6 0xc441d5493d927a)) (q (w 0xf4c39688469acb 0xb1430389549acf 0x8f4217801692ab 0x8c410d4d698186) (w 0x35b604580089ad7 0x303661e85dd1819 0x30f618486df0d99 0xea26b7c2070565))) (q (q (w 0x1a206dc3ad01b6 0x6160c181850512 0x35c609985b30325 0x21d26b9c04d0011) (w 0x35d61af8a290aa6 0x12720dfc1bf1105 0x12826bbc405011e 0x1b4a6bcc405011e)) (q (w 0x1ff42f44d7b8e16 0x24d4026857e9afb 0x35fe226849b0946 0x1d022b0c5610dfd) (w 0x22654cb0d1952 0x1c126c0c09b0142 0xcbc18a4d838daa 0x361e32e86949b0b)))) (q (q (q (w 0xd5c35987970691 0x1e5e37f87070daa 0x201e32088070d2d 0x244a6c4cd2f0a61) (w 0x226c5c8b10b5e 0x363e06b8d8d803a 0x2ae61a48ab90bd9 0xa7a5e1c7131785)) (q (w 0x2bfc4dd47898f12 0x2abc4ec49bb8936 0x1c5c1af8ace9b23 0xcac1e54acf8e36) (w 0x2b3a6cac2831b27 0xd4c1d84acf8772 0x285e1af8a169b2f 0x2b026ccca1907d5))) (q (q (w 0x6845718d9b82ba 0x22571c8df1b16 0x14546584d9d81ae 0x362a658c5850b06) (w 0x79c1354d9f821a 0x36865568d570436 0x1b4c365832f0625 0x355c0298da09b47)) (q (w 0x262e27d898a9b43 0x2ab26b0cd610941 0x78a6d2c2bb00a6 0x28641f34da781fa) (w 0x1c5c1dc835f1433 0x57c0044da98e36 0x41c6d5c1a1021a 0x1b4a6d6ca9f1b16))))))) (q (q (q (q (q (q (w 0xcbc3694daf89ee 0x2a8a6d8c4f70d96 0xc4c3694db384e2 0x317a6dac4f71b62) (w 0x1c5c50b4db784ba 0x43c6c54a178e36 0x15fc63d81e29b73 0xae405b80fd0a5e)) (q (w 0x107405181a10d0e 0x2ad42268b1715fa 0x1e8c50c4dbb9b16 0x23a250cc71b0e2e) (w 0x236450c8dbd94c2 0x2f0c2bf8c7b0ac2 0x100c297852d1ad6 0x6840d180fd15ea))) (q (q (w 0x2c5c57e841d0146 0x2ad46dd81ef089a 0x362c5498db91b16 0x226ddcd8b021a) (w 0x36ec0af815b1b3e 0x2c5a6cfca131b16 0x8b402b821b0806 0x1a1c05182b9056e)) (q (w 0x100c02b8d569b77 0x36fe34384a1093e 0x33da6e0c35f1b31 0x362c54a8cf78132) (w 0x2a7e54f84030d06 0x17ec3018231042d 0x1c6c38b8d989b87 0x21ca6e2c1f91b33)))) (q (q (q (w 0x37260e38dc781fa 0x371e6c5835f1b8d 0x52446e8da91115 0x3f454a8a4110e6) (w 0x4346e489a10342 0x23ec6c581f91b8e 0x2a7c5728d9f1172 0x1e063c083929343)) (q (w 0x26866dc89a11195 0x36a26dcc2471215 0x7e44468dc78372 0x2443a88cd0292) (w 0x2b8c08680fd021e 0x22ec6c5832d0342 0x2b946cf89a10b56 0xcb66c58107153e))) (q (q (w 0x26861dc81bd13b1 0x255a54fcd751199 0x70c6e24d758386 0x216a6e4c35f0586) (w 0xb14161890d099e 0x243421988069b97 0x1c5c04984cf0946 0x1902403c4a51b16)) (q (w 0x256c541829d19f2 0x216c0e183eb0f5e 0x18042eb8605100e 0x372c38d87170c06) (w 0x33e63418d9f1176 0x112c658819f0945 0x100c67c890b0e1e 0x1a0c21d832d1b16))))) (q (q (q (q (w 0x2404f8cfc99f3 0x112c658815f02b6 0x56e3418d8b0e1e 0x101c24a8c1d0341) (w 0x2267ec32d1b16 0x113407c8dcd81e6 0x373e1968d8b1962 0x22341dc8aaf1341)) (q (w 0x4b40b0814d11be 0x2abe6c5871b0e2e 0x373c43a835f19f1 0x1c2c403885b155e) (w 0x18042eb85e30c0a 0x56c4858cfd0c06 0x7e448486830876 0x22ec6e581ef065a))) (q (q (w 0x2aa40d048079b3e 0x2aa66c5847f020a 0x362c554810b1839 0x12445714aa9865a) (w 0x237c38581611962 0x242c30182470bc6 0x201c21d815b19fa 0x1a0c0f7832d1b16)) (q (w 0x2aa446681f91212 0x237a0adcd9f1176 0x1c4c38788079b72 0xec42258806955f) (w 0xa741208aaf0b0a 0x70c1f587af12b6 0x35c06c887506be 0xcb438d871701e6)))) (q (q (q (w 0x283c0368aa9119a 0x216c161847f013e 0x367c45d8d8b0126 0x2a12079cd8b0342) (w 0x56c0798c1d013e 0x362c0fc89090d06 0x23346cf88bb065a 0x1a0c542415b9552)) (q (w 0x3e46e38874900f 0x307446f888d1b16 0xcb46c58161029a 0x3cc0ad8aa9119a) (w 0x56e0cf8d8a81e7 0xbdc55d871311bd 0xb0c0e188f5142e 0x144027885b15ea))) (q (q (w 0x2acc43a8009010e 0x43c08680fd020e 0x362c0798dad02b6 0x3ce6cf88bb065a) (w 0x19420adc4770ce5 0x180a0cfc65b198a 0x107465848f58806 0x682542c4a3093e)) (q (w 0x10041fa4aa982be 0x2ace2018dc2955f 0x2a3255dc0990011 0x16b447c8d8b020e) (w 0xcb40838dab01e6 0x1c2c6da40f39b16 0x2b8e162829a865b 0x7ce0fd81f31545)))))) (q (q (q (q (q (w 0x362a0fdc2c710a9 0x1272662c0f30332 0x19fc6194cf98866 0x36ae1ff8ca899fb) (w 0x37023b6c76d07f9 0x160a6d6c1f9058a 0x11c427242e985d2 0x36d6251849f07fe)) (q (w 0x1c5c4628dad1101 0x3cc0d18d9f0e36 0x43c46c8d8b01fa 0x17643cb4dad9b16) (w 0x371e511829a9b73 0x372e43a85ab10e5 0x22ee45d85ab1171 0x226e7c2f70689))) (q (q (w 0x374e4188dd1889a 0x2384162835f0e8d 0x68c251852f1786 0x3f443b88bd119e) (w 0x374c004844d15ea 0x41c0868d9f021e 0x33146c580f31b5a 0xd8c383891a9bab)) (q (w 0x68c3a34dd786ae 0x285a6ecc8bd058e 0x68c0bd83ab05da 0x375c6ec88e103c6) (w 0x109c264885d058e 0x14ac297849d1962 0xba46ea871f0b0a 0x22f443b844d15ea)))) (q (q (q (w 0x4346e98009119e 0x3cc6cf810701fa 0x36b46c58cc5021e 0x37561628bd8917b) (w 0x91c320880d0f72 0x1c6c38b8b6515c2 0x3f46e584330346 0x178c57385d701e6)) (q (w 0x370c0838009089e 0x100c6c5810f021a 0x2b944188d9f0d06 0x232a406cdad117a) (w 0x22ea570c8cd0b56 0x22f4570880d1b3e 0xa6a406cd8b021e 0x111424f477f8efe))) (q (q (w 0x22f61af83489177 0xd8c2e187950691 0x109c6dc89271292 0x14bc24e84a51962) (w 0x24942c384e70a56 0x113457a82e90b0a 0x2443d891f03f2 0x24344698917117e)) (q (w 0x1c6c38b87210cf2 0x41c0868dd301fa 0x33144068cd3021e 0x362c6cf80f30346) (w 0x36a444945c39426 0x68c43d88e518f6 0x362c07e880d01e6 0x331450982e90e26))))) (q (q (q (q (w 0x170c38f84a307fe 0x277439889128f2b 0x1c5c1b183490f3a 0x161c07981a30e36) (w 0x25cc2f5891c8e63 0xd5c30283490f36 0x1cc449687030dfe 0xfdc4de85210e36)) (q (w 0x3f43ca8881094a 0x362c083810d1ba6 0x1c7c251849f0a5a 0x331450982e90b86) (w 0xba66c5810f11b2 0x367c48e81f91189 0x4346e982e911b2 0x284c6c5810f020e))) (q (q (w 0x284c083810d1ba2 0xdf2174cab51b16 0x170e3818b350662 0x1cc6140828d00b1) (w 0x180a3cac28b0ce5 0xeb2010c01f0042 0x674174480d8e26 0x3672079c0f31b16)) (q (w 0x2422174c3550216 0x108425048bf83f2 0x131e33c84c717c6 0x5b24dec61b0bf9) (w 0x1162509c5d30b36 0x29ec65e4ab58c9a 0x173c69285d095c3 0xbdc5674ae581e6)))) (q (q (q (w 0x2b9e14781ec959f 0x1ad265ec5210e05 0x18943524cc58bb2 0x194c236865a99a7) (w 0x1e4041884e9b17 0x228403a88569b3f 0x152c0794d9f9b3e 0x1e163c282a09b53)) (q (w 0x1e3e39484ab0f1d 0x28826d6c08314f1 0x22fc4664a2183f2 0x36e629586ca917f) (w 0x111e22385930b05 0x1b2a56fcadf1189 0x4c44444dcb89ee 0x224a6e9c8db1142))) (q (q (w 0x375e47288ab0262 0x194a6ecc1311119 0x26a26edc6750cd2 0x24a26eec1a30186) (w 0x21444a88ddf8e56 0x22c46eec0f31bba 0x367c6ee4de19b3e 0xd5c004804d017a)) (q (w 0x281446c4ddd918a 0x2f40c58d9f0346 0x40400e816901de 0xd5c4628ddd0006) (w 0x3776458859f01e6 0x17342e981770b4d 0xca41768ddc9bc7 0xa2c1d68de31b36))))))))) (q (q (q (q (q (q (q (q (w 0x37844624d9b9382 0xdf405e8b9b01fa 0x11541e180510b4e 0xd5c6cd8659051e) (w 0xfc41f7867f0d02 0x1d0427b8427085e 0x270412c8ddb0cfa 0x2cd4381832903da)) (q (w 0x1bfc36686cb01be 0xeb26cdc7211b72 0xa1c141865917b6 0x12c22a4bdb84b2) (w 0x2f6c6cd828d0cb2 0x1d041f7867f09ee 0x9646ed87210cfa 0x1c0c19481ed1382))) (q (q (w 0x1b3436580df166a 0x12ac2434bdb9b72 0x2dc63948b709b37 0x362c32987950759) (w 0x109421387048f2b 0x2b7656e876e9b73 0x92e12587390ef9 0xadc15886850435)) (q (w 0xacc0268c108efb 0x1c3418a4c11856e 0xeb26eec3ad074e 0x36c6084de182ba) (w 0xf4c5194de5875a 0x19ec16b8c109467 0x1b345a389b69bcf 0x37a61e988b0936f)))) (q (q (q (w 0x19c26f5c67b0565 0x37b635386ab08e6 0x37be04b809d0011 0xea26f8c5dd0c05) (w 0x8b41594df38662 0xf344744df58466 0x94440d83ac9bef 0x37ee38985829bf3)) (q (w 0x37ca6fec6811865 0xf3c46c4df38652 0x12b425d88f29bff 0x380e2c688989c03) (w 0x381638f8a1f0d99 0x381e44b853f10d1 0x3826482853f10e5 0x1fba705cb1b0d55))) (q (q (w 0x221a3f7c1c50976 0x121a706c8df0b1a 0x8b410d4e0f8f9e 0x384615b82b3013a) (w 0x62a242c4390909 0x62e2ce85d108ea 0x684709c10d1481 0x385e1e181ec9c2b)) (q (w 0x38662c28b3d08ad 0xa4404e83cf13ad 0x358a4ebc1071c2a 0x7b26b1c6810e22) (w 0x5844064e1586ea 0x386e33e8600901b 0x241a6b2c70d1ac9 0x183448e4e039c06))))) (q (q (q (q (w 0x13c1d64e1d8db2 0x177a70fc15d0342 0x169a710c6750cee 0x9a2711c5cf1646) (w 0x363c1d54e258e22 0x35c6ee4d8f8342 0x387c6c74e27874e 0x275e4eb895c9b1f)) (q (w 0x26426b1c25f1ac5 0x97c32d49918d02 0xfbc1f885a69c3f 0x38ae70189129c53) (w 0x44a716ce291651 0x84c15c4e2f9716 0x275c5194e318042 0x1c342f185fc93af))) (q (q (w 0x13641fa4e338e22 0x8c15c4e3589a6 0xb5c0f64e37803a 0x354a71dc2db1c73) (w 0x1c242f04e3d8d02 0x2eda71fc6570caa 0x390638087030856 0x14741f88bb70e0d)) (q (w 0x1382720ce410dca 0x12ac2df44e187e6 0xae4027826a9c87 0x8b40f38df51c8b) (w 0x181c3494e478466 0xb7c17081ec9c93 0xfc458d861c9c97 0x186c33b86a68c3b)))) (q (q (q (w 0x393e2f785309c9b 0x27862d8843913c1 0x2e320b3c05502cd 0x16dc079872d079e) (w 0x394e58d85cc9ca3 0x15b272ac67b0e41 0x136c1fa4e578872 0x173c2908e2289b7)) (q (w 0x30ac002840a9cb3 0x10ac3194e5b89fe 0x18f237ec6fd0476 0x188c2fe4e5d848e) (w 0x398627d86d29cbf 0x5c2731c62107e9 0x112c24f4e6580aa 0x133404a849e9ccf))) (q (q (w 0x39ae33c86aa9cd3 0xf1e1e381eb0791 0x2fba1e4c72d1225 0x39b60e3872d06be) (w 0x25d62ec89750e39 0x14c2737c4270c65 0x109c68e4e718ae6 0x34762e98b230b9e)) (q (w 0xcbc36180df062d 0xfc41f984e29ce7 0x248a73bc5cd1ceb 0xcbc1aa4e798872) (w 0x297e3428a5e9cf7 0x2e5273ec1090011 0xaca73fc5310842 0x35c18b4e81809e)))))) (q (q (q (q (q (w 0x26c6df4e8386aa 0x3a0674082b89b7f 0x3a161f78b5713c5 0x3a1e26584dd1b3d) (w 0x37b4380851d15c1 0x1c245ed4ae18e0e 0x3a0c1cd835497b7 0x8dc11882b89d13)) (q (w 0x131e1f784c69d17 0x1c1a746c6271bd9 0x29ba747c5310842 0x9746ce4e91812e) (w 0x2292749c3ab075a 0x26a64d4884f0392 0x2c1a74ac5951389 0x1ec39d4e978b26))) (q (q (w 0x7044ef4e998f8e 0x14846514e9b8772 0x30fe3848c3e9d3b 0x290a622c6751889) (w 0x19dc5e94a438d02 0x111e387844697a7 0x36ba734c6871cd1 0x1c3c41f4daf8e16)) (q (w 0x33ae3858cea907f 0x33c25dcc5b31771 0x1c3467d4cf18cfe 0x30f63868c3c99f7) (w 0x38f26b7c6851add 0x1c7c7194e3d84aa 0x23d634188f49c67 0x2d6a5e7c70f179d)))) (q (q (q (w 0x16d45eb4b5b8b62 0x31ce2128c7297af 0x35324cfc5b3133d 0x16bc6b34d4d879a) (w 0x1e3e2d6878e9acf 0x30a2721c7291c85 0x153c7474c298e5a 0x303e3878c0e9d1f)) (q (w 0x36ea6abc6871aad 0xc6df4dbb8006 0x30363848c0c9b7f 0x2b3a6eac3cf1ba9) (w 0x1a0c5594acf8372 0x3a360f38e8c9567 0x2d32611c7291845 0x1c2462c4b4d8b6a))) (q (q (w 0x2aae1e88aaa98b3 0x39b26e0c3cf1b81 0x1b5c70e4e6d879e 0x36863438da08daf) (w 0x2e324aac3d112a9 0x1c9c5f94b8d8e5a 0x2d663938b5897e7 0x2ae05580030159)) (q (w 0x36c2056c67915fd 0xf5c4cf4aff8e16 0x267e2a78cde87af 0x390a6cdc5ad1b35) (w 0x19fc6074db18b5a 0x2f763418bdc981f 0x36da606c67d1819 0x1cac6ea4db7800e))))) (q (q (q (q (w 0x308e2d68c229bab 0x316241cc5b11071 0x1cac4aa4c598cfa 0x38761dc8a6292ab) (w 0x21639a87490109 0x1d2648981ab1131 0x390e5a386e70d99 0x2a1274fc5d90bd1)) (q (w 0x197c4b84ea18896 0x17cc6b54ea38cc2 0x12b44334ea5804e 0x12b44444ea791f2) (w 0xa041354ea9909a 0x19c2755c2b31d02 0x11a422a4ead87de 0x3ab6756863088ab))) (q (q (w 0x18ca757c0531821 0x1742319c5fd18ae 0x181c4964eb195f6 0x68275ac91d1d67) (w 0x3ae604b8eb78292 0x173275dc70b0e41 0xfc41f9851509c6 0x3afe3ba81fe9d7b)) (q (w 0x1b3230bcc4d0c2d 0x186c3804ec18bee 0x216c25788ec9d87 0x3b1e04d80089d8b) (w 0x3b2634380a11305 0x21aa181c30306a9 0x362c3394ecb8206 0x1c242ef4ecd8ca6)))) (q (q (q (w 0x10e43204ecf8d9e 0x3b4e36a86d09da3 0xae4740801d014d 0x3b5e12a8dea9dab) (w 0x2f276cc42f006d 0x38941d54edb812a 0x389600380d5074e 0xea276ec6751865)) (q (w 0xc344db4edf8e1a 0x390c10585de9dc3 0x2bba771c30d18f2 0x16745834aef825a) (w 0x1db629c876c9dcb 0x3b9e65b822b18f1 0x1b92774c30103d9 0x1c0c73f8eeb8a2e))) (q (q (w 0x3bbe1388c989ddb 0xcf23d5c76b0f55 0x1a043904ef181da 0x3bd62208b069de7) (w 0x5a277bcca708b1 0x36e06d83ad00aa 0x38ba77cc5211951 0x181c3794efb8d86)) (q (w 0x97c3408de49dfb 0x3a946c44de58e22 0x3c0627b8b8a9dff 0x3432781c4511785) (w 0xf0c7744d0d8cf6 0xe9a782c3b1075a 0x1962783c3c10602 0x3b7a64ac657192a))))))) (q (q (q (q (q (q (w 0x8c63c4edf861a 0x3c2e67187c69e13 0x35ca786c7111721 0x194a6b9c01d01aa) (w 0x10943834f0f8e22 0xc043724f11884e 0x54c7834f13861a 0x3bb677687069e0f)) (q (w 0x3c5676682870ca5 0x3afa78bc2c7109d 0x3ab46f64ebf8ece 0x3c6621985849d5b) (w 0x22a278dc21106a9 0x1c1a78ec8ad1756 0x3c863808f1f9a4e 0xd1a691c71f1a45))) (q (q (w 0x37d40f64f2385ee 0xdc470a4df39be6 0x1b9428b8b8a9beb 0x337440e4f259a4e) (w 0x15c57a4cdd8e1a 0x1e0414e4f2780a6 0x341668280088f03 0xf5a794c08b03b9)) (q (w 0x23224cbc077132e 0x222a795c8ef03f2 0x176447e4f2d8262 0x23b421c88fa9e5f) (w 0xf341ec88c69e63 0x3cb609f8f2c9e67 0x31fe30d867718fd 0x25aa58ac1f91629)))) (q (q (q (w 0x1c944b64f358e4a 0x373e1e68dce9e6f 0x3ce609a813f1105 0x216a79dc133110d) (w 0xf5a0d6c1ad0362 0x3cf61e6829d1332 0x279614e89e5090d 0x1dba79fc0751e79)) (q (w 0x7e448d4dc79b8e 0x19dc2fe4f4191ae 0x3d162678e6a9e87 0x3d1e210842b125d) (w 0x3d2620e8425125d 0x35c004844d1cfd 0x3c0449786cf0bde 0xfd457d8521165e))) (q (q (w 0x160459e8af51e8e 0x1c827a3c4f70e16 0x25827a5c70b143e 0x36ca4b0cdb10106) (w 0x36ce14f829b007a 0xa6a5c2c3cd1709 0xb141f44f4d8482 0xd7c0d783e69e9f)) (q (w 0x3d4e23d86729ea3 0x44a7aac1010011 0x1c001837906e2 0x3d6604188ec9eaf) (w 0x254228ec51d0dc5 0x22c27adc2c300ea 0x34743834f5d87ba 0x74468ec55f0e06))))) (q (q (q (q (w 0x13c0228ae69ebf 0x23440fc891495cf 0xf927b0c29f134a 0x8cc1724f639bbe) (w 0x1cac39389269ecb 0x2ec11a82e49ecf 0xd845f742e5817e 0x3da618686ce97df)) (q (w 0x3dae50f864904d1 0xe0a4e7c1d1139d 0x27cc2b6438383d6 0x399e33f8e6693e7) (w 0x3db61468287017d 0x3cfa7b7c587030d 0x1e7c4d84f3f848e 0x30a61b68c289ee3))) (q (q (w 0x2dd27b9c4510cb5 0x1abc741453b8a76 0x2ec61098bb096eb 0xa6c14e80110405) (w 0x17f474586328407 0x3dde0a58cba9eeb 0x3de60a581cf1b1d 0x1dce39b87730405)) (q (w 0x682047c08f100d 0x119c4c648078122 0x3dee13082b6931b 0x18f2537c08914dd) (w 0x26c15b4f7d9016 0x2c760a48b1c9eff 0x127a7c0c44d1a5d 0x1cba7c1c08b089a)))) (q (q (q (w 0x157c3814f858276 0x397e1038e5e9f0f 0x3e2672682811bd9 0x1dba7c5c4dd0d51) (w 0x6dc6034d1f9a3e 0x110c32b4f8d8b5e 0x13342e94f8f8cce 0x173c2cd8e349f23)) (q (w 0x2fac5ab8f938ba6 0x132c0e885d29f2b 0x3e6603682b89f2f 0x1aaa5abc4bf16ad) (w 0x3c2a217c42f0852 0x1f7c5ad44b18962 0x35aa7cdcbd71e17 0xf344b14d6b803e))) (q (q (w 0x3e7e0b685cc9f3b 0x31d2283c5070db5 0x189470546db8daa 0x31bc2aa85ce98eb) (w 0x2b661e68ad89f43 0x173c2e885571c69 0x3bf63918efc9f47 0x17a42f684110c31)) (q (w 0x3e9e23b83f49f4b 0x34ea53dc6a914f6 0x4dc7c24d3b8e12 0x2b727d4c7371f0b) (w 0xd1a56ec3cd048e 0x2c244f14fab86ae 0x3ebe58485d29f5b 0x17442e9859d1611)))))) (q (q (q (q (q (w 0x1ad428386b89f63 0x1e4c41485db0a0f 0x1ce23c9c7370e7a 0x17427d9c07f00f6) (w 0x29ea7dac1d309ba 0x132c3554a7b8a36 0x3ee64cc829c9f6f 0x196c56180531509)) (q (w 0x9ec14386569f77 0x1aac3358c809f7b 0x135426d4c818d52 0xe3a26dcc8109ab) (w 0x38dc6ce4c81848e 0x3efe10883551d02 0x37aa7e0c5d90d71 0x2eb27e1ce8104d6))) (q (q (w 0x309c3324bad8476 0x3f162308664984f 0x3e927e3c8130cc9 0xd527e4c73d100a) (w 0xf5a195c32b0662 0x18a41fa4fcb8106 0x3f361028e828c53 0x3e8a7e7cb090b9d)) (q (w 0x91c3c04fa383b6 0x1a9e57086a68f03 0xbfa570c3611109 0xb0c56247918f22) (w 0x319e12e8c669fa3 0xec27e9c1531e09 0x249a424c3ab1092 0x26641504c099812)))) (q (q (q (w 0xae44624999832a 0x1e4606587909fab 0x3f5e1ae82cd07d5 0x27321dfc7ab077d) (w 0xd6439b47ab80ea 0x1b0c3648bda9fb3 0xa2c1418e4c9fb7 0x3f7e05082ba9fbb)) (q (w 0x21323d5c2c30f55 0x12ac4304fe180ea 0x2cea700ce0110ae 0x188c3004b3b8266) (w 0x3f962908f129fc7 0x1aaa7f3c4ad11d5 0x3fa6267862705c2 0x3fae12882d5056d))) (q (q (w 0x34d63d18d3510d9 0x298a7f6c0830329 0x1fc74c4fef858a 0x35c4275850308ba) (w 0x104c3b2856b0ada 0x25ac3b78b431492 0x104e099858d1082 0x2aaa275c58d1675)) (q (w 0x214a281c2c300f2 0x36c259dc86506c2 0x34a3f8c4ab0fe2 0x26cc1c040d38a4a) (w 0x224c09989009d33 0x36c43db89949fe3 0x3fd609f8b6e9fe7 0x3a0a7fbcea712d5))))) (q (q (q (q (w 0xedc0f24e838416 0x1efe3df836706d6 0x35c27fcc61b0e0d 0x11742b64ffb8e86) (w 0x162c420896b1492 0xc00281689ffb 0x5940b180089fff 0x400e069812aa003)) (q (w 0x3cfa802c3b3051d 0x2ac44904f3f8586 0x386e2048e1a9563 0x2fba803c3b91099) (w 0x2ea804c727058a 0x1cac7f7500b80ba 0x403678987029fdf 0x512807c2f71709))) (q (q (w 0x51606687350eae 0x1d5e0e081c91099 0x40461bc86df0e05 0x404e1e183c103d9) (w 0x23da570cae1112d 0x7b280ac8c906c2 0x199280bc37906f6 0x1b7c76150199022)) (q (w 0x5040a18738a037 0xfdc64e8b708283 0x2dc613d81ec8287 0x64a64ec1f91d3d) (w 0x4cc5a6501d8262 0x6d4426501f8872 0x3c5c45550218356 0x408e19c86cc9e2f)))) (q (q (q (w 0x23c2812c7291251 0x22c2813c8db134a 0x91c48f47498e92 0xf5c458502991ca) (w 0x6fc427502b91d2 0x20c44f41bfa042 0x7ec472502191b6 0x40b60d58b6283f7)) (q (w 0x2232817c1ef047d 0x4c44265031834e 0x1144004503390aa 0x6dc0e3886aa06b) (w 0x21bc7e5886aa06f 0x21a27e5c87110e6 0x220a81cc1b10356 0x40e681c886b0376))) (q (q (w 0x40ee438853f11ed 0x239a81ec4ab12d9 0x1d442a503f8a7e 0x220429f892ca083) (w 0x40fe81f886ea087 0x41168218ea70b81 0x35c2823c1331111 0x412644c88f90106)) (q (w 0x16fc81d84ab1291 0x21aa4a4c5b70b7a 0x212a0e2c1b5038a 0x7160e2884f0362) (w 0x412e43881bb1111 0x6ee43d81bb1125 0x41360c987df1cad 0x6040c3852301dd)))))))) (q (q (q (q (q (q (q (w 0x41463418ebaa09f 0x3d746d68dd316dd 0x31066208bbaa0a7 0x241a82ac5f10a61) (w 0x4fc4835057a056 0x40b4703505991d2 0x1d4433502da07e 0x4176238859ea0b7)) (q (w 0x215202fc05f0179 0x64403a8859027e 0x6c05e505f832a 0x418e0aa857ea0c3) (w 0x419647482471245 0x27fa4bec44f12f9 0x39bc5e88c2d1f02 0x100c65f8d0912f2))) (q (q (w 0x7a47414d098c66 0x3e066d688f89d07 0x100c5e885171855 0x41a61a78daea0cf) (w 0x23aa548c9631521 0x6440419021027e 0x2602835cf5d032a 0x2372836c4030d06)) (q (w 0x187c6f64e0d9c1a 0x2b1e3038ac6a0df 0x261262ac45118a9 0x252c44549858c0e) (w 0x1d453c507196c6 0x82c11b85fca0e7 0x41de753896ca0eb 0x2aa2515c1491455)))) (q (q (q (w 0x8541744aa9810e 0x11cc7b642e98012 0x412a7b6c66f0cda 0x6ee5a181bb1846) (w 0x3b62825c7ed2089 0xa347a94ed9847a 0x372e3858dca851b 0x2dca7a9c70d1ed1)) (q (w 0x19f469d4b738cee 0xe461e683909a77 0xe521c9c3cd0725 0xf341c74395879a) (w 0x26961e689a4871f 0x271a40ec70d1039 0x1c3465a49c78d0a 0x12162d88484996b))) (q (q (w 0x3e3a63bc72b18ed 0x1a1c7ef4f698cfe 0x3f7e33c8fe89f1f 0x389258ec1cd1639) (w 0xc0466e4e2581ae 0x3d461e78f5099bb 0x37ca4cac72b1329 0x16b429d4df3943e)) (q (w 0x3efe3428fbe8a77 0x1e02724c7231c91 0xf441c04781879a 0x3f5e1e78fd68703) (w 0x3b82563c723158d 0x144c75e4ee18e1a 0x27ce1e689f29d7b 0x31d27b1c3cd1ec5))))) (q (q (q (q (w 0x7547ca4c7587e2 0x3f461e88fd09f2b 0x1eaa510c3d91441 0x6cc7ad47ab8366) (w 0x3fa61ec90089eb7 0x2e1a804c1a7203d 0x1c443ca4b87879a 0x3a6e3968e9a8f2b)) (q (w 0x3d822d7c5af18c1 0xf6458a4c61879a 0x2fbe1e78bee962b 0x3e322d6c5ad12c1) (w 0x1cb47f949618e5a 0x13ae2d584ea9ec3 0x347a6d6c5b51b59 0xf3470e4d1f879a))) (q (q (w 0x3b8e0f48ee29c3b 0x1b2a209c5ab0825 0x2afa2d5c5dd0e12 0xf347914abf8cfe) (w 0x26561e889949e47 0x395a29dc7250a75 0xf346404e578b62 0x325e2128c969903)) (q (w 0x3f423f8c7290fe1 0xf3474d4f8d8e4e 0x2fbe3938bee9d37 0x25822d6c3dd0b59) (w 0xb7c26d496187a6 0x3d861e88f6089b7 0x36b2275c1ab09d5 0x1c347714dad87ba)))) (q (q (q (w 0x265e2d889969dc7 0x1382209c1ab0825 0xa040f644e187e2 0x3fce13d82689fa3) (w 0x16042be830f02cd 0xb1c42f501f8da6 0x2283cc2472052 0xbb41d3507b963a)) (q (w 0x41fe50489a4a0fb 0x2a42840c1351131 0x69c6b850839d6a 0x219c483889900ea) (w 0x22620d3cf5d1162 0x31ba842c8b1034a 0x3b322abc5cf0aae 0xc2c0044ecd8516))) (q (q (w 0x8443428632a10f 0x600082fca113 0xd217ecead14e9 0x40c44524035885e) (w 0x194a0dfc1bf10b6 0x24a2217c6810e1e 0x1a045bd4a75a106 0xbf41188fc29d5b)) (q (w 0x22027e1c67b1bda 0x6944465031a10a 0x420e3e583fc834b 0x1a0471f82a5093d) (w 0x422e6d688a4a10b 0x34aa846c4330ca9 0x1e844f7839117ea 0x38b47a485d297eb)))))) (q (q (q (q (q (w 0x7a47e64d2b8a92 0x423e34089ca9f9b 0x32fc47a82311a11 0x1c7c7604d098d06) (w 0x314662883f49d83 0x23a444c901d1161 0x42465978bbaa03b 0x407e27b870b203e)) (q (w 0x11f21eac3d51151 0x3914159447d80ce 0x3ce479688a29c8b 0x3860708326a127) (w 0xd52193c43913c9 0x81474050959b3a 0x3dee0448f7aa12f 0x255284cd04314e9))) (q (q (w 0x1740ef509b86da 0x160a060c0c1017a 0xdb4440509d8e3e 0x42860e3886ea13f) (w 0x390c63c82ad16bd 0xc3450f8e051dc2 0x337472142ad8e1a 0xc343868b250bbe)) (q (w 0x428e0878de899bb 0x4266851909f2131 0x38fc24f828714fd 0x984227809b056e) (w 0x6dc45850a58d02 0x42660819098a14f 0x42a6225870f1ab5 0x21a4439841310f9)))) (q (q (q (w 0xecc555441390d6 0x21f61d883ab0482 0x220a855d0870755 0xfa2856c15d02a6) (w 0x3fd447e477f8efe 0x23aa857c8e1114e 0x67a858c8db1fea 0x21aa0cfc44b0cfe)) (q (w 0x3822816c103205a 0x40c435903f1296 0x3dce1308f72a07f 0x128a859cb6f1d95) (w 0x6dc45050b58d0e 0x42e60db88a6a16f 0x183285dc14f0011 0x30a46a68a91076e))) (q (q (w 0x30a64b187af06da 0x12dc53187bf07d5 0x2c64b187af0162 0x24b225bc02f0175) (w 0xc6c0f647bfa132 0xc3c27e8d7aa133 0x3dee3408f7a9af7 0x6223f5c7eb0909)) (q (w 0xf4474c50bd8a4a 0x42fe08788b09d33 0x2d0c29f81030825 0x104e44d88c51c06) (w 0x4cc860c10310d1 0x380c5a18b6f0a7e 0x3382861d0bf07a6 0xffc3f94ce180ae))))) (q (q (q (q (w 0x431633c84a1093e 0x4062863c8670116 0x18ec32087bb0486 0x431c47c84390a76) (w 0x211c4ee868b0bb2 0x24ac48e88411012 0x162c25290731246 0x23145a18f370b12)) (q (w 0x431280cc18d1136 0x212c036903b099e 0x41cc0818a791b5a 0x226c46290190a7e) (w 0x406685f818d0f7e 0x38e2686c0891a19 0x1b415d82b7040a 0x1efc1e9867b14f2))) (q (q (w 0x406412e8f07217e 0x3c1e3df8edd2186 0x40666d6904716dd 0x39f44838cdd1e0d) (w 0xfac13a83e69e0f 0x1ebc2c5892b0dae 0x258c5a18a9112d2 0x41ce33c84a2a08f)) (q (w 0x309c13c85671a3d 0xdac2ec8e5d0c82 0x411c491891d06ce 0x202447490651256) (w 0x411e5a1858b1082 0x41ac7e58c29113d 0x3f2e4238743118a 0x42cc437813f10d5)))) (q (q (q (w 0x40c7e5867916b2 0x1ebc4218953021e 0x2d0c2c5858912c6 0x42ba7e5cf37094a) (w 0x1efc7e590af821e 0x430e087903e9f97 0x1d0c7e590c58a7e 0x3c1c8518fcb908e)) (q (w 0x227c614886aa18f 0x3fd45ac886ea193 0x254c08190af2192 0x16244b187af1086) (w 0x3cdc2528b430b16 0x40fa857c10f0cf6 0x211c3a190af0a7e 0x1efc78390a3021e))) (q (q (w 0x162c0584f07a18e 0x23a443390570b12 0x211c5a18f370e86 0x127c35086548163) (w 0x98433d844f0136 0x1a8608188808cab 0x430a81fc2db212d 0x425e4d588470e86)) (q (w 0x126c1f7846d1605 0xdac37b50af97be 0x1b5e36c86d70e7a 0x19ec16d82050565) (w 0x3c1e7838906a18f 0x248a699cd332155 0xbb448e892b1f82 0x160c27380570762))))))) (q (q (q (q (q (q (w 0x210c2c388230b02 0x3c1c3898e7d1686 0x3f063df8edd2146 0x3f04855c1032085) (w 0x3e067c088b09f83 0x2314783844d021e 0x160c6248fc11356 0x26ac5a185870b02)) (q (w 0x248a864cf071f82 0x2474495906515b6 0x14fc3504adb8866 0x42481a8584a197) (w 0x432686590c8a19b 0x14bc087849b1f01 0x2d0c2c388c50afe 0x1c7c56d896d094a))) (q (q (w 0x432438788411012 0x3f044d588c51e0e 0xdac6134adba156 0x1b641c3824507ce) (w 0x326c35c86410c76 0x16042c184e70866 0x208c404858708c6 0x2d0c4b685d90f5e)) (q (w 0x248c4b188431082 0x37dc48e892b11d2 0x11446244f818d16 0x2d0c2c385810b06) (w 0x127a7c0cf811bee 0x26c6244a8f951e 0x1b5a547c67b151e 0xb743e38fc304da)))) (q (q (q (w 0x2a3c47c8ea70952 0x15fc2738c9b0a1a 0x20b448e89230bb2 0x2a3e231858712c6) (w 0x9cc37886d71f8d 0x33b431d86410c0a 0x12942318a8f0866 0x25b42ec882d1012)) (q (w 0x248c4b188411686 0x1c3c6fb891d1256 0x2b6c33d868b1f02 0x1b5e3df8f071f82) (w 0x1b5a378c70f1ee5 0x337400446d7a156 0x1b5c3858b2c951f 0x268c7a94adb9e0e))) (q (q (w 0xc3454783ab09fa 0x165c5dd4b2d8e16 0x4334087902d0bbe 0x211c29f874309ee) (w 0x1b5c596870b1686 0x428c56d85871e0e 0x5740a984128daf 0x241a209c6d71cfa)) (q (w 0x211c3a190c5208e 0x1a2c20989ab118a 0x359c45844138f7e 0x2b6e70185bd13ba) (w 0x2cb636b815d02a6 0x240ac814f15b5 0x56685586d7165a 0x104c0ac87151ca9))))) (q (q (q (q (w 0x1d6c82541598f7e 0x347a209d0c30206 0x2b6e4748a6120ca 0x25b483b84a516d1) (w 0x231433d8d0d165b 0x57c0aa8de915b6 0x37a2624c12d00a6 0x1b480e4cdd948a)) (q (w 0x347c15e8241056e 0x23a43a18a6114c6 0x2b6c462867b108e 0x3374522800902a2) (w 0x2916800812d1892 0x37a429f812d2165 0x2914084800902be 0x56636b87bf02b2))) (q (q (w 0x1c44522cabd1cf9 0x17840ac87bf0cea 0x3f2c4834c498dae 0x241a66ecc491bee) (w 0x3374686810f0162 0x1efc0298c491bee 0x195420940b18dae 0x2c429f8cdd1a1a)) (q (w 0x5642f086d700a6 0x2c673e8c490f7e 0x19d4058870f1489 0x178436b87bf02b2) (w 0x5667f388588163 0x240298b5f1c85 0x1c3459f881d01ba 0x177c05886d7061a)))) (q (q (q (w 0x52461490b28827 0x2b6c474891d0b12 0x4b47fe80091686 0x104c48388c51356) (w 0x104c84b46558dae 0x39f2209c6550a7e 0x2cb2209c413000e 0x14c68690a32156)) (q (w 0x104c33d86d70012 0x407a209c1090f7e 0x307459f800902aa 0x104c385898b09ee) (w 0x104e36b80b10bbe 0x2c42098bbd0f7d 0x7240e3884a8163 0x43c85380b08827))) (q (q (w 0x19562ec8ed08163 0x24b236bcb2f0b3d 0x133c7c1498b8162 0x270c1c84a458cf2) (w 0x1c6c38b8a9a95b7 0x2bae57580f29537 0x2cb60798e531951 0x3c224e1c9c30725)) (q (w 0x2c1c0794b5f9dc2 0x2843438aac9853 0x16d447c4c49841e 0x229c2da88ee99bb) (w 0x359e0d988669a1b 0x23ca66eccdd1161 0x2062783c8ab0b6a 0x2a7444c4f73857a)))))) (q (q (q (q (q (w 0x298454d4a9d91d2 0x3e0603c88669537 0x254c2f3876d0ded 0x12e43d787b31276) (w 0xb4440c89570966 0xdb438d87170c0e 0x241c2d988b08967 0x241c2d888f88973)) (q (w 0x23f42d888ee8b67 0x24042d888f28edb 0x3f0633c90ae9f07 0x32027e1c5b110b1) (w 0x9741d84c8194c2 0x3f2e74783f49f8f 0x29c458387071775 0x13dc0798f47167a))) (q (q (w 0x3f2c80f4a718e16 0x5542be85930b22 0xd3c0048a7100aa 0x35ec3698b3f021e) (w 0x1c2c27b811101e6 0xfd41ff8cdc94e3 0x11442be892f0b22 0x43c08881090012)) (q (w 0x29c42ef883f160e 0x29c627b870b01e6 0x126a794cf290939 0x150c2968fcb82da) (w 0x1442504fe781e6 0x150c2958bba9ffb 0x14bc7e550018a96 0x20627e5c0f309de)))) (q (q (q (w 0x12e280ec60706da 0x4072538ca71021e 0x2e6280ec71b0e2e 0x6bc458501f8dba) (w 0x39861878e60a05b 0xf9c4ab900710a9 0x174c0e78e28a00f 0x426c46250478b9a)) (q (w 0x13b42958f9ea097 0x15f283bc0f30afa 0x113483b4a37946e 0x41fc3b0507797fa) (w 0x219c098818f058e 0x23a44588899118a 0x174c1ff8f28a0ff 0x3cc0b683f5160e))) (q (q (w 0x2ff4226810317fa 0x41dc2ca85910b26 0x11242be4f2981e6 0x306660c8ca8a0ef) (w 0x337a794cf2919b9 0x3ca425c50978a92 0x2c1c2208fe69e53 0x426e794871f01e6)) (q (w 0xaf4851c2b71189 0x205c0c7869700ea 0x2e9c400893b0eca 0x22c449588670bb2) (w 0x42ae303871b0e2e 0x1c7c15e82c72145 0x430e03a88c4a167 0x7bc3b282bb031e))))) (q (q (q (q (w 0x42cc34b8783103e 0x181c85588a910be 0x1c3c38f871b0e2e 0x4b45fd80531252) (w 0xfdc24684950afe 0x42453884ed0a62 0x68c2e684cd094a 0x426c0798f290b9e)) (q (w 0x426c07985cd02da 0x15cc57b85308f07 0x2bde07985930b22 0x426c57b87831259) (w 0x1e0e66e891d1e52 0x12342bf89eb03b9 0x5b427685310206 0x2e6c0848aeb099a))) (q (q (w 0x1e0c08880f30a96 0x152c6d5853093d7 0x3cc4f585910ae6 0x27ae3c18f2914e2) (w 0x2c342e685731cfd 0x36a460c83f1192e 0x29c4079878313d6 0x28c23c1c4b91e52)) (q (w 0x43c3c149eb82be 0x28c664b84e28f07 0x401a538c5171951 0x2c6257bc71b0e2e) (w 0x3452587c0f3161e 0x30661fa80ad07fe 0xffc58184770fed 0x1e0a68ac679215e)))) (q (q (q (w 0x1fcc7f34da99806 0x3cc265854b0a92 0x36a438787830cf2 0x15dc05683f49b57) (w 0x36ac57685930b22 0x12e46d4878301e6 0x17e16f805e8aef 0x15da3c1c08b03da)) (q (w 0xd443834577821e 0x11240b285829b53 0x15de2bb8cdc9b57 0x1c3c2b98e7f16b9) (w 0x15de08785769fcf 0x339a803c2c5053d 0x1445fe4ce78132 0x1a0c4ff84030942))) (q (q (w 0x13e456a509b8aee 0x426e84d8cdc95ab 0x426a83bd0771691 0x16c445c509b821e) (w 0x3f0c42b45b1916e 0x2d24228857c916f 0x3cc2658cdc9173 0x13b40b64fc3a136)) (q (w 0x34242a58bd12157 0x426c079870f0bc6 0x12e466e85771f86 0x2ab4029857e9f87) (w 0x3ca67e18f28a15f 0x5b458384ef17a1 0x337425f85771f87 0x43c79480f32136)))))))))) (q (q (q (q (q (q (q (w 0x2eb65d68e828aef 0x15dc44e85b51191 0x1c6c38b8cfe8b6b 0x3a0e0f785fe99ff) (w 0x306a5ffcbff1691 0x2e2c41f85811172 0xd842da48b981e6 0x220417b89a69e53)) (q (w 0x23a445888d9125a 0x15dc2bf812d1256 0x3cc2e881a30e26 0x337438f849f00da) (w 0x337477a849b0a52 0x3cc2a6854b0e3e 0x150c0b680f2934f 0x33744d3909b81e6))) (q (q (w 0x2cdc3ad818e934f 0x276417b87af113a 0x1c6c38b8a611536 0xd846e24a9b8aee) (w 0x23a454d892aa167 0x38bc46281d715e2 0x15fc09680d51b42 0x2f442988495091a)) (q (w 0x15dc0b684ed1716 0x1334576870f0e26 0x173c0d18cdd0b9a 0x2c3a4d3c0f3134e) (w 0x3ca54dc0f31dea 0xb1c5054b0f9dea 0x35dc0c788650ec2 0x249c45780091e82)))) (q (q (q (w 0x219a505c5770e36 0x22040048d770c6e 0x24a449188d9123a 0x17440d188c51416) (w 0x1274343806d009a 0x160c294812d0936 0x15dc5878d5b0afa 0x2e6c2f18d090a9a)) (q (w 0x33744d38a9b01e6 0x2ccc29487c08c6f 0x3cc2e68cdd0c6e 0x21b480e88ce8c6f) (w 0x28da505c57711a6 0x18dc4d384bf1852 0x18dc8558cdd01e6 0x1aa231bccdd01e6))) (q (q (w 0x41b45ee846d0552 0x269e33c89ff11ea 0x2ae231bc6370971 0x269c6844a9b8e36) (w 0x145c29849a78bc6 0x337477a85cc9573 0x1c2c27b857d01e6 0x3bd451b4b0f8c6e)) (q (w 0x13dc2be8b0f17fe 0x2c3e31b870b01e6 0x152c5cd8a3717fd 0x28de38580f309ee) (w 0x1f0441f8b071171 0x1f0638580f309ee 0x18de25c8b0f0c6e 0x27fc5ee84451a09))))) (q (q (q (q (w 0x1bcc1768ed2907f 0x22e638d8717068e 0x1e2c4ff844f1a09 0x3a5c60c4b0f8cfe) (w 0x306607985910b26 0x30a62bb836111b1 0x248a6d0c57711b1 0x328c1d6892920fe)) (q (w 0x76c4a6892d0e06 0x1274036801d0226 0x15cc2b885750d0e 0x2ccc2988d1709f2) (w 0x1c6c60c83f507fe 0x68c66e85950aee 0x164c2c88b050ba6 0x30a4582c0f30c6e))) (q (q (w 0x3a5c31b4c2986ae 0x100c68b4ed381e6 0x4c4474507f8d06 0xec41ea818f1132) (w 0x1ebc18a875b12b6 0x1ba431683eb03d2 0x253458284311182 0x44c0ed81250246)) (q (w 0x1a1c24e806d003a 0x13e42b985710aea 0xfd41ff85311a2e 0x306483f85e1181e) (w 0x164c2bb871b0e2e 0x30a423f85950b22 0x337476985d30346 0x23a2091c0f30c6e)))) (q (q (q (w 0x494717418f959e 0x36bc5dd80d71d1e 0xfd46958b070aee 0x1c2c27b85910b26) (w 0x18b607986370b2a 0x48c3168e211d75 0xd1c50186f2960b 0x200449d879f105a)) (q (w 0x1c5c7948607174e 0x2312400c5b50e36 0xd5c54d81f91e96 0x3c1c4008a651d1e) (w 0x16d431685d7160a 0x24bc2008d0d07ee 0x16442c983f5160e 0x1c2c27b80f30c6e))) (q (q (w 0x346c1fa45b58246 0x48c2da862d960e 0x3cc31b85910b26 0x16d64fe80f28247) (w 0x48e091863719ba 0x2f7231bc5710939 0x200668a89ff08d6 0x302a091c1230971)) (q (w 0x1c245978bbb1616 0x280e77c87408973 0x15fa532c1d71c51 0x219a54dc123183a) (w 0x74c0d1891d150e 0x22582c0f30246 0x14ac0cc857f0892 0x2c1c0918107021a)))))) (q (q (q (q (q (w 0xee43c0444981e6 0x214c45988c700f2 0x2f76464888511a2 0x24644478acb11c1) (w 0x3cc09181cf0346 0x3cc22485d09233 0x5846c744498b66 0xecc53088e91817)) (q (w 0x6f44254c198246 0x16cc74b80f29853 0x1b6475144498892 0x184437a8aa50d2a) (w 0x20644a98a7d0c26 0x35d425787b30f6a 0x248c43388f905a2 0x1c6c38b89291256))) (q (q (w 0x3cc09181d30346 0x1bd60cc85808c23 0x2c4422485cd01e5 0x1bd4091444981e6) (w 0x112622485b28deb 0x33760dc81c31099 0x419446280a31aad 0x298409a83930482)) (q (w 0x1c343c588e9107e 0x241c09185770e3e 0x42cc4624d0d9132 0x68c4ff8afd123a) (w 0x219c168857711b2 0x3456079812303a6 0x2f442d385df165d 0x343468a8b0b08d6)))) (q (q (q (w 0x219c4ab87af0f42 0x48c0d181d30b8e 0x23641b080f31a8e 0x412c48e4d0d8aee) (w 0x22044ff8afd0372 0x174c299854d15f6 0x351c49488991a1a 0x112409180f31002)) (q (w 0x3e344264d0d925a 0x345e0ce906c9a2b 0x2bf448e8dc91189 0x19e45f9846d13fe) (w 0x2c1c0d185330e36 0x1534440857711b2 0x17440e988670b9a 0x3ad25f9c0f30246))) (q (q (w 0x1ecc4a986f71a2e 0x219c5f9892912ae 0x150c29984490e2e 0x174469a81d30346) (w 0x34342e6854d0246 0x2fce496857701e6 0x12cc49d81fd0bd1 0x255c75a85d90f5e)) (q (w 0x248c4338929123a 0x2204684892b11b2 0x68c2f1847f1002 0x48c0e88d3503a6) (w 0x3682259c57701e6 0x127c462806d160a 0x112433c87f315fa 0x3cc09181d11a6a))))) (q (q (q (q (w 0x255c433493b8aee 0x24a456488350f72 0x150c4d3891d1276 0x34d425985cd0a66) (w 0x3cc0d181d103a6 0x2fcc22481230aee 0x23140dc89548967 0x34d444c8929123a)) (q (w 0x48c57e88810aee 0x269c4008afb1a8e 0x2f342e885330a9a 0x15dc07984b30ba6) (w 0x12ce4968bf30892 0x21a2400c1070245 0x1e2c54948359852 0x24ee091867f19ce))) (q (q (w 0x48a4aaca930245 0x25564aa8957821a 0x48c224867f19ce 0x2c442e644b38966) (w 0x2b2625980f3134f 0x126c5c785291535 0x14a40cd849c9537 0x66e091857d0b06)) (q (w 0x17440cd871f1535 0x11240798ef515f2 0x48a0cdcac90966 0x3cc0cd8549208e) (w 0x230c7a08d988893 0x1c82259c57711ae 0x3cc2a484011ce2 0x2a6e63b88f89187)))) (q (q (q (w 0x29f4564c9290c0e 0x1c6c38b83eb0f6a 0x249456788e495f3 0xb4457c892c959f) (w 0x48c0e88d350346 0x2b3c433857701e6 0x3f9c46c8899123a 0x74c0e7870b0e26)) (q (w 0x48c0e888810aee 0x3cc2a485cd1186 0x3862461c19b0892 0x2b244334af989f2) (w 0x1c5c1f587b514fa 0x230c3904ac98e36 0x2a1e03c8a869187 0x174a582c2d12039))) (q (q (w 0x66c07985491186 0x10c411a80309187 0x302c0914bcd8d56 0x177c3238af497e7) (w 0x25545dd840102be 0xfc409184f7125e 0x191e07985490e3e 0x19dc4628a871239)) (q (w 0x25562bb88d90cf6 0x10c4011822f0061 0x247430284010bfe 0xb442578ac91032) (w 0x178c47c89551252 0x34d4433871b0e2e 0x191c0e981a30aee 0x3cc09189cf0a92))))))) (w 0xc60cd84491186 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(11,515043509127709532471063355532),(13,109412682498185),(16,1071983720074961031),(20,62870046267194771252543623),(24,74962034829195487898181727),(26,72846562074686396581355654),(47,72845455256518530608226440),(66,23575750664013640577925126),(71,1040445877024596103),(85,927837191354318991),(86,132505044336841),(88,614087779472288341232139903070),(96,4543774787472882811956385713053832),(104,544757697290793403921059741836),(105,134702188167317),(109,619035913590084008211354206364),(112,1032477053826637493076628840473),(121,1835103),(145,1294431),(160,1824007880823758854),(161,7464516063426319077055730043969607),(162,25087350714439489479065606),(172,8043708236831950323793),(173,131957301944492),(179,7490215850328657715346),(181,557139818393957665187208216715),(182,123709286916303),(194,544755278406032920444406988938),(197,8301958174457740894356),(199,6862706761607594352665),(205,136353402126431),(207,619041052373507220360624717962),(210,8264843959342521901081),(211,10552519481752519049263),(214,1008885483583037465),(221,39881018436209064592208930336062242878),(223,1008893188419747873),(226,711652313672720417),(242,222104838832168),(249,31131758528153741401669642),(253,8855274904080005603375),(257,6126015639875800311292665824362536),(292,32340684347767820887670790),(293,17531121683048928624328710),(294,32038452888361113923944458),(326,16108069005),(340,100067437764751),(342,9150679566673579008175),(361,33851841631294956146851856),(370,594274089419844137426158207116),(371,131953275027600),(372,8523224525001234464906),(375,17833685210871661313736710),(378,136355885252797),(382,614091106047884545611942690984),(385,828762948898177171),(403,17780331215455261638304586302444879886),(405,103916131229862),(406,8966135553747634798738),(411,66498742218954119836795020),(447,136351858475160),(448,11806492698715896414225),(449,136351858401432),(455,1414163272303001642),(456,1414163272303001626),(457,1414163272302936090),(458,1414162721943142426),(479,2250764014361208225820),(483,12685099164),(484,1835137),(490,747786512751789650465547075598),(491,10551947470165694996494),(502,220457719136328),(521,83572548182049),(535,8707921672962852642986),(538,27506161805062804009533446),(541,1071983718934585510),(547,1058469622188712090),(548,136354073280607),(554,981899631557959818),(574,71334740861516989502693515),(578,12322906976431257542726),(600,34155733450810477590773809),(601,614087779140183879364280451104),(603,62871558931738411075223692),(604,614091710584599346372012646600),(611,1085496166949920910),(618,132505379938449),(621,9187564047073665196177),(624,1008923428546789520),(629,38689205305894382006951965),(641,38688541083473598684069905),(643,112443752355270242096021554),(654,136355885498585),(669,12987052816778052313120),(680,14564294809),(683,1085491220019675289),(684,136903761952921),(688,1121529363693281496),(699,1499231),(721,123160135155868),(722,8781582533070666449035),(725,1099011915513651410),(726,34155733486838173420224543),(727,316941969902744236751417761818),(728,981897980142149678),(729,14631419999),(730,995415928199569503),(737,9187577545776375971992),(774,36573880323514957748928556),(776,40214015230216785561906612491172380697),(778,33853797224871843798024232),(779,36271648864101102147436584),(782,1085496168560730313),(788,1085495617529675945),(790,8966131050149752463564),(793,74962256325246109491724454),(795,66801232157986431163744398),(810,109412029908202684592807978),(839,2596448044912654372142095236792352),(848,1499160),(851,75264524673638461141811372),(875,75566829861470822182109388),(877,1666466566462398514),(887,911162559004888571988586995760),(888,8781708649257690849419),(890,9224362949183414739039),(894,131957033476281),(910,233105055793214),(919,213856219643910),(920,8744666513181148037259),(921,216055242899462),(922,218254266155014),(923,213308745809960),(924,222652312666118),(925,224851335921670),(926,224853617901608),(927,833265998635532440),(928,9187577558973267247304),(929,3514655),(930,3547451),(931,4908912629093553817875230354702368),(932,123155906789409),(933,3514641),(937,3514649),(938,3547417),(939,85771571437601),(940,3416349),(941,3383583),(945,136905573728409),(946,3547423),(947,216057524879400),(948,16175161563),(949,220455571390504),(950,1035947774887903327),(951,237503102304318),(952,15973703867),(953,50180425800181033961131493015947657256),(956,3186987),(958,55012618834602977764950150),(959,316931390621086864594985861152),(960,32340979549718945017839630),(961,596749970715936040035852312712),(962,38689094494803009225408526),(964,2596428235151315378489095767769102),(965,130855844044935),(966,3186995),(967,34156139369260888915304480),(968,34456525915544701768908806),(969,7504788693721075031186426613301288),(970,72544330885527006025695386),(971,5050894460773731803735195015110694),(972,4722789855323237048370),(975,3547447),(976,3383611),(977,136349642858551),(980,13872496542762679066649),(981,4722789854223121244177),(982,136355079839911),(987,2892097),(988,3547457),(989,218258695880776),(990,3099395317538511470598),(991,74962256289190917616443486),(992,1094503916833038431),(993,3394610777814538125343),(994,1013428677374484683),(995,224306009833544),(998,3187019),(999,3383631),(1002,3481935),(1003,3514703),(1006,2842945),(1007,2842911),(1009,3514715),(1011,3431499767861029175324),(1013,12802522322347705884742),(1015,299615645461932319828600889361),(1016,34155991763780352463994912),(1017,614091106047884545614090428616),(1019,614091106047884545614090436808),(1021,5050914274467178966826300497592459),(1022,3449191),(1023,1914089222441615402),(1024,1204319),(1025,111610229284998),(1027,788217906391629969),(1028,3416427),(1029,3481963),(1030,986391685037899935),(1034,102266997989522),(1036,316946806048744553038756577312),(1037,1071960626908471438),(1038,1099011914909311159),(1040,3416435),(1041,3449203),(1045,96718788214908819870056477),(1047,1585320401054597151),(1048,127007486197902),(1050,702645114417455128),(1051,190773858123838),(1052,38689574245281106435366974),(1053,8892402621749313249456),(1054,316946805790553202895824076831),(1055,70730683825121340516065414),(1056,228707009282110),(1057,230906032537662),(1058,1053937981860438171),(1059,235304079048766),(1060,9224214308953087246490),(1064,131953073455153),(1086,5071065444290491484722469647155214),(1101,11678236735),(1114,9224362949183415115915),(1115,981897978128883728),(1116,62480003950575349193990899324324085815),(1117,8781587041621451587723),(1118,1396149973036613657),(1119,8486511180284925698087),(1120,1076455978117480497),(1121,1117023563431919711),(1146,127008761307302),(1164,4908912632722766440613072060473370),(1175,133605361385670),(1176,8264925050529462878257),(1177,8377169990560844665221493656510538),(1178,14832836817),(1179,1071970524325290126),(1180,91276186993368266130579473),(1181,129206576603231),(1182,1445712661903589414),(1183,2629919),(1184,11843233067773513162778),(1185,9150621011627119288416),(1186,9150621011629736509529),(1187,4462635249165255837419295248351370),(1188,58491062446391488167112047417361137696),(1189,1288079525166710815),(1190,6420237140058287759494),(1191,1058459725644292241),(1192,38689094467781960545853454),(1193,3449209),(1195,1106015),(1196,1094503917638443206),(1197,3383599),(1198,12215238719),(1199,2892063),(1200,53330340937759),(1201,227057741840446),(1202,3088695),(1203,38689205319407381657550910),(1204,38690090862203211029659704),(1205,38689205319407381120532512),(1206,38689205319405182097276960),(1207,8855148803293056737310),(1208,3099395317540793450536),(1209,3481959),(1210,316947410622438425180156444710),(1211,75566497644411818020651146),(1212,74962256325246109491986630),(1213,1121529912979316941),(1214,8781708638810920853643),(1215,119311240405195),(1216,8781627576767011668110),(1217,1071971074416164999),(1218,316949224232528776009104212016),(1219,116562259992721),(1220,954876934080757899),(1221,74961887142613322904117342),(1222,4021867640762111950892),(1223,4021867631414115401768),(1224,1058448728514674830),(1225,91277699689437103546294314),(1226,1441214006924009504),(1227,316940156034318402448647249937),(1228,232751467470038633439159377934),(1229,1080949679992578107),(1230,12483739711),(1231,1121529362753642697),(1232,11806492700365230940177),(1233,136355885326525),(1234,11142315338119512449038),(1235,1013430327178821832),(1236,123155906691105),(1237,12483674175),(1238,1094477525801844870),(1239,981898531575742554),(1240,1396182408629731366),(1241,176480206962750),(1242,9261351006325603614859),(1243,9224489063168194584754),(1244,1130536013192077488),(1245,8892402616801443791046),(1246,9187564047074940698790),(1247,10551974489564368805902),(1248,837771247731761298),(1249,1445688469694529562),(1250,9224385467731911377050),(1251,1044962122311065775),(1252,136904768422041),(1253,15973834971),(1254,38689094485796359055335438),(1255,1013424278857834649),(1256,16778911919),(1257,932341340871843994),(1258,716152614698401838),(1259,102816552321087),(1260,11806492700915725107232),(1261,123709018415264),(1262,3514721),(1263,2596388618048186500213985834827808),(1264,38689574240771459292577806),(1265,1085491219751575712),(1266,1906744597028558015456429025345550),(1267,3449143),(1268,86745150360733360006496288),(1269,9224362949183213396107),(1270,120407060603014),(1271,3383643),(1272,21269615559050744215698446167692501023),(1273,232760536037143348928926007322),(1274,3416379),(1275,707150362641645626),(1276,102814874558598),(1277,716158662817759366),(1278,1013431426891784399),(1279,127007553347786),(1280,123709823385753),(1281,75264561576132710787383496),(1282,28411823044005510519185422),(1283,932347939015483531),(1284,3481903),(1285,4868347803238117861981488945692704),(1286,11843088944889862602766),(1287,67705712620638843091812430),(1288,1396217593471623206),(1289,8302030247448095752349),(1290,3383607),(1291,3505129099475332366361),(1292,74959009054180370175803424),(1293,1292567181607190566),(1294,2547999),(1295,16040878255),(1296,38689426680315922522431502),(1297,3547439),(1298,16779108527),(1299,1121530459983323305),(1300,1117015865104793657),(1301,932333094467510411),(1302,8781582520977380950175),(1303,213310893555784),(1304,75264561576121164908560528),(1305,12215107647),(1306,788217906391629963),(1307,9187573052074433929311),(1308,9224214307852367683723),(1309,2892079),(1310,240188780772721977534689181728),(1311,842269349062525062),(1312,102815008776326),(1313,1062978718233223343),(1314,1085487920612253835),(1315,2892111),(1316,3416411),(1317,316941969755170284161741348890),(1318,136904835915888),(1319,123709085573232),(1320,2744607),(1321,198094285153421644000561152017),(1322,16644833409),(1323,136905573990457),(1324,121508719665298),(1325,589322330480304826479157575814),(1326,1044962120432017583),(1327,1040432130981970062),(1328,10469482555),(1329,4722789855323505426464),(1330,8302030248547204735129),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,8634085096041432768608),(1334,8265123215508995563547),(1335,8781492448984833335435),(1336,616568195199875894981040955592),(1337,28411527860064937077628942),(1338,5030631862442428786982154953801784),(1339,8486340030308973068315),(1340,4722789855321626238990),(1341,8892402621749917253808),(1342,3481969),(1343,131957301846188),(1344,1080987070167130256),(1345,3383659),(1346,75566645362495540570570894),(1348,6494024117452704669832),(1349,833263249520951440),(1350,113810124980367),(1351,614091710215434752724690944134),(1352,38690090808160015501213752),(1353,10671440006),(1354,1302666),(1355,1126002723596443802),(1356,15200693611577861406752),(1357,1657437920154157073),(1358,56220806424104008285421594),(1359,1008925625757204537),(1360,1117012568180719711),(1361,1918659564040838266886),(1362,113643749955256794804297784),(1363,13208332681418425950255),(1364,986376289995858059),(1365,38687840053155602192662542),(1366,71939720181062681064751242),(1367,127007821758663),(1368,9150639005139001606187),(1369,8523413689381267292294),(1370,9261287961978067312778),(1371,132505379938511),(1372,134704671662278),(1373,932332543839166598),(1374,9224444022773874122891),(1375,1058466322848465038),(1376,10671505546),(1377,9224444022773874024587),(1378,96718788480622847085379616),(1379,111225640025575111036100625),(1381,284754923200821343185275166746),(1382,1126020316923388051),(1383,599235521425994181610370736153),(1384,8264789916147932979215),(1385,8264852992934283698191),(1386,120960977428627),(1387,1071952929991499918),(1388,11585073225236054728730),(1389,1445688469694595098),(1390,38689574254271261716135983),(1391,93698170950976262201860146),(1392,1116992773615460380),(1393,11142342361366476963878),(1394,1121517267387154527),(1395,71333560143779537324466315),(1396,13873054995715153657912),(1397,986407079542784095),(1398,1085491220020134095),(1399,1126002723125551131),(1400,131951059410991),(1401,1076474122610204806),(1402,133605361270938),(1403,792337845949288187664567566368),(1404,75566497788542397917061258),(1405,121510599155912),(1406,936862535503962271),(1407,133605831172277),(1408,1080963428250878096),(1409,74962293218737005958660296),(1410,299615645461923304931154141201),(1411,15101272268),(1412,136904298930380),(1413,121510196502728),(1414,1121529363693240532),(1415,1058472920522293455),(1416,123709890977992),(1417,833265998702715032),(1418,3837386676579871416367),(1419,932356186829086879),(1420,1085491219147604166),(1421,132506252378321),(1422,87421711687819),(1423,981897980679020598),(1424,981897978665754648),(1425,123709555318944),(1426,8966176068551893532811),(1427,1094477526070542490),(1428,123709823721632),(1429,1013397337668722827),(1430,616567288062699246550733357151),(1431,1126033512673812693),(1432,8855450584058294812829),(1433,1058466322915647686),(1434,136905573990569),(1435,6715398548333900587023),(1436,8154384215269987958920),(1437,1116992772810154000),(1438,1126020317460406426),(1439,1094498968359362743),(1440,6490962861100899339467757061636128),(1441,38689205319407381657403424),(1442,38689094629935189986885658),(1443,1126033512673747122),(1444,75566497793053148128592076),(1445,316941969902793790644325449754),(1446,279798327893830694733579763729),(1447,130307833176236),(1448,7505387856700126030729720984199195),(1449,109413823348873),(1450,9187564047074940551344),(1451,1013429227197423769),(1452,62480206769723252257225476491618549785),(1453,104576031414278396255133725),(1454,8892402628897749573840),(1455,9150679559526753427591),(1456,87971600752655),(1457,10551960980964577107997),(1458,16309403835),(1459,932341341543014542),(1460,1071971074416271499),(1461,16779190503),(1462,986376289995956366),(1463,4722789855321626239002),(1464,98967926169768),(1465,1085494518957400233),(1466,6863017558368784269427),(1467,871548477747684348347361263641),(1468,1035925232752582790),(1469,16309403883),(1470,16309379279),(1471,16779141327),(1472,9187577559523492823249),(1473,8966176068551625236614),(1474,4722789854223926706202),(1475,4722789853673566847002),(1476,1013405584475758655),(1477,14497235079),(1478,3579091739248066805785),(1479,1071971074416656519),(1480,16779141351),(1481,1950092727203282982),(1482,1035946675645563080),(1483,1121523865061089449),(1484,9187577558973267321032),(1485,136904298954960),(1486,74962440756647601322213550),(1487,8486331036855090659496),(1488,104879037654952797627088928),(1489,2596388618048186549764578194448415),(1490,130307229155533),(1491,13208413754460270772294),(1492,9187550532427432263849),(1493,16309379303),(1494,73148793777319922036564137),(1495,9224493566767821938869),(1496,8781690634858376061063),(1497,1121530463808970968),(1498,75264524678133266622603473),(1499,1080992019110232231),(1500,12765561280205473407007),(1501,9224489063168194805970),(1502,16309428459),(1503,9187514500330804592840),(1504,16779190507),(1505,986403780672577675),(1506,74962293209729256948105416),(1507,8486515700934635012296),(1508,619041959436878880848242917580),(1509,316941063208429076372567580701),(1510,40047821160975727666214591715507044486),(1511,8670983144970466771151),(1512,127008090243279),(1513,1121528814205984976),(1514,38689094571372448556769297),(1515,86441110967250403264249873),(1516,96718788214906620309930009),(1517,9187577560622870315190),(1518,38884097513655848685667195898143571994),(1519,71939720325196013834436806),(1520,1126026915671113938),(1521,8892402628897749467340),(1522,13577380161132188794897),(1523,9187573055923462799573),(1524,12282224778),(1525,123708816728209),(1526,1053937981860438159),(1527,544987235649716256),(1528,16779108559),(1529,9224358428539813625951),(1530,562188013477768230825774745418548696555546),(1531,9187564044875917402320),(1532,133605428519114),(1533,12282118282),(1534,1499274),(1535,75566497793053148128616654),(1536,9187573055923462873301),(1537,16779190479),(1538,9187559539076595622088),(1539,4722789855323505492000),(1540,74962182403131582148640877),(1542,8966198612941531087050),(1543,8855495625552529318092),(1544,8781442908838840983698),(1545,96718788214907170065686545),(1546,1666466560019808338),(1547,9224457523126322446536),(1548,9224358413144569929789),(1549,10403004550),(1550,120407194820742),(1551,123709823819936),(1552,104580052813494214753599559),(1553,4169401060405654708286),(1554,12766097270135124099163),(1555,4132561606655254822952),(1557,1089990971088339142),(1558,1089998118048170185),(1559,8892402627248079315142),(1560,132506655146185),(1561,15973834939),(1562,1121527164602958025),(1563,1085498367919333575),(1564,1071983720075288711),(1565,9150679564477508780242),(1566,1121529913046163637),(1567,1094504467595583690),(1568,9224489063168194846930),(1569,12322848430735546228806),(1570,1085496717980950733),(1571,62871706699349633019265160),(1572,70729798237272470224715911),(1573,1630361895557636173),(1574,198465338834984),(1575,133606837903579),(1576,1040450275407184076),(1577,97021019827457707991564320),(1578,1094503916765421707),(1579,1071983720075436198),(1580,73450951463264434129682638),(1581,1089975025887764626),(1582,619043166554678859631886024850),(1583,75566792792319196128297106),(1584,747786514375139103323181146126),(1585,75566829685800745403760774),(1586,9224286370395415986315),(1587,9224218816400803995787),(1588,15200693611577592905760),(1589,10268786822),(1590,1253514),(1591,1085491220020101280),(1592,132506252443808),(1593,133055538405577),(1594,9187564047074537840816),(1595,1657386792259280913),(1596,1094477526137757862),(1597,121510733349021),(1598,15772475611),(1599,75264524642109965081100456),(1600,11585257898659300130863),(1601,16711885004),(1602,9187568552323835470040),(1603,1121529364297220297),(1604,8486497688185124520136),(1605,9187568538578664751284),(1606,1094495670428213395),(1607,8560329705973257543854),(1608,75264192600716640591069358),(1609,75566792796825545340256426),(1610,9224462037722743783594),(1611,136905439715529),(1612,17531343052985563827470346),(1613,38689906390261073732845630),(1614,108203104088588605979025455),(1615,1612416766616059942),(1616,1121529912375042229),(1617,134706416484541),(1618,1121523315305275561),(1619,136904298832075),(1620,75264561576132710451806408),(1621,1085496168560664777),(1622,9224453029423641903278),(1623,1126030213669077197),(1624,9224358440085692678298),(1625,9224466514930870706330),(1626,1121529911972421813),(1627,73450729886136926427529384),(1628,1121529913650503881),(1629,932332544577454225),(1630,1121517817747382456),(1631,127558852821199),(1632,932333094467485841),(1633,1058466323519676623),(1634,13651113095330943262770),(1635,13208386729564038815814),(1636,1121515068766748853),(1637,134704336044232),(1638,9187564044322335940742),(1639,1103511116020621519),(1640,1121530462131069129),(1641,9187564047075276095689),(1642,71938761044961835653152902),(1643,1071983719404404943),(1644,1126003273486254227),(1645,1121530463204868153),(1646,85771570913305),(1647,1089990971088298185),(1648,1071971074416402571),(1649,224857711607857),(1650,13208413748962376736809),(1651,8781708639361280761995),(1652,9224493566767822184658),(1653,1094495119531794579),(1654,8892402628897749467339),(1655,1121528813870244045),(1656,1058460275534569670),(1657,9187564044874642219212),(1658,8892402627796627038377),(1659,8781582533071002132619),(1660,936862535235256395),(1661,1094477525197996179),(1662,15772278971),(1663,34760122465543010581405728),(1664,8781690634858376126599),(1665,1089990971155439762),(1666,1040450275071049862),(1667,1121530462130856103),(1668,9150675063626660593871),(1669,1121523315305160857),(1671,130306356682952),(1672,75566829690313690879967366),(1673,123709018439840),(1674,792328778562815605496239882268),(1676,118761350357193),(1678,1121520014622720153),(1679,4722789854223926640666),(1680,72846562326917117336223944),(1681,9261387053816065310918),(1682,1121520016837714127),(1683,134706416525492),(1684,1121523863249158325),(1686,14161100934),(1687,14161338506),(1688,32038674276311596202786826),(1689,75564800543959785588080774),(1690,136351656902713),(1691,9150404803109803728950),(1692,9224430485583491883162),(1693,1094503917571096746),(1694,4827792907501651959242183459061898),(1695,9150404769024406110233),(1696,9224430485583491711115),(1697,1842004685268148230),(1698,1824007878944710662),(1699,123709890822301),(1700,1013428677374443677),(1701,133606837903547),(1702,11806492700365566509081),(1703,1121515067826962569),(1704,1126002723327918234),(1705,8892402596458196713614),(1706,8781582535272575656075),(1707,69520872399639044158505094),(1708,8781546491630270398599),(1709,1126020867820175507),(1710,8781695141208057569449),(1711,1013412731167154318),(1712,589330188904001239532652576906),(1713,71032730812578761746538634),(1714,1094478076094660755),(1715,9663946783),(1716,70427603630808318149271692),(1717,1049465169229701263),(1718,932325396946477190),(1719,1040428282691272873),(1720,86441553689108172293513230),(1721,1269903),(1722,11806425166162566520849),(1723,936862535503716487),(1724,1071971074416189575),(1725,1094498968963309715),(1726,1896072624640639014),(1727,71939166918371302432096395),(1728,113811198722191),(1729,1121523865061097589),(1730,1103514961828012178),(1731,13577871061738244931632),(1732,118760544723082),(1733,9224444022773874532522),(1734,9799065738),(1735,9224218816399797379226),(1736,316931390621136404740642701338),(1737,103915862720668),(1738,103915862761628),(1739,9224214310601817907354),(1741,12322934001327489499150),(1742,12013617286),(1743,927828394320977935),(1744,778294),(1745,75566829861463123251609746),(1746,71939720181062681064857742),(1747,1008894837888614544),(1748,1121523865061089447),(1749,9224362949183079407755),(1750,576504186167099423),(1751,133605831172274),(1752,12987016787981905813536),(1753,50179614501320403205255507223513284614),(1754,594283158208386356740013293710),(1755,75566792792319196463841419),(1756,1121530461661241528),(1757,62568737280116233275170955),(1758,12483526717),(1759,936862534161784971),(1760,4722614207239980056601),(1761,71939609680754869359984774),(1762,31133344988682524987613216),(1763,38689094494803559316799526),(1765,134156727894235),(1766,87421443195014),(1767,11437499272096421175334),(1768,986402131471908998),(1769,7600896314770914394139),(1770,11806425144171730042905),(1771,8855274911783164182555),(1772,8264843959344266731547),(1773,9224457533572756381866),(1774,56826413423925238221193362),(1775,1966209),(1776,9224218816400468467851),(1777,68010121106633110146613403),(1778,1058449279075877039),(1779,8892118868581959295122),(1780,1294399),(1781,1085464278964977830),(1782,8892402628897749205164),(1783,96217938935951),(1784,8966189605742276296870),(1785,75566239389998634444882090),(1786,136901614297260),(1787,1523775),(1788,75566645218362758362513550),(1789,990912328102273178),(1790,15772115119),(1791,1491007),(1792,1080977169931051089),(1793,119857237205085),(1794,1099011915781652655),(1795,9150287705671201398812),(1796,9150566928848098377817),(1797,8892402627797768110256),(1798,8265123232005697019962),(1799,15237433987234829778958),(1800,589328978760583911203012952223),(1801,12550660251),(1802,1121498024323219628),(1803,851283145991192733),(1804,75566497788544600430035082),(1805,1058473471284396167),(1806,4722789853673432547357),(1807,75566645434563579969233071),(1808,16175194339),(1809,8302016736649549185180),(1810,846779545961201811),(1811,6936818044912748806298),(1812,121510666248348),(1813,123159933321309),(1814,1013429776415981724),(1815,7969939295830436675730),(1816,8781690634856295686279),(1817,1130531065322496166),(1818,123709286916241),(1819,130853696299143),(1820,1085466478122492072),(1821,132503232192687),(1822,1085496714558021774),(1823,8781713157805858963626),(1824,75264561576132708304060583),(1825,9224489063168194543794),(1826,71939720181063231424790694),(1827,8781704123665549222057),(1828,13577348635934797389872),(1829,132503232192657),(1830,1121528814205984944),(1831,1049465722005815506),(1832,436899747295846425),(1833,1085491220020134100),(1834,16779190447),(1835,12765628834750780792858),(1836,9039918025895102906524),(1837,599232500292505204447992463560),(1838,13355929156955920621615),(1839,9187550532427431927977),(1840,1126033512673501331),(1841,1121524415823773900),(1842,8043694749126906568850),(1843,1058466322915647630),(1844,1013423729169260689),(1845,1085495067505451184),(1846,436900844592824345),(1847,1117024664621293736),(1849,134704335896755),(1850,1080981022584717456),(1851,72543851202621599353782416),(1852,128648968003659),(1853,1103483076057931942),(1854,12282052742),(1855,1049465171511754958),(1856,1071953480082833547),(1857,1044962122311188519),(1858,1085491218744606873),(1859,8892344068353730928655),(1860,75869024256231153060970662),(1861,1071984816164249742),(1862,9187564047075141615785),(1863,136903292166328),(1864,8781492448984833450123),(1865,9224218816400803971206),(1866,9224385467178196115610),(1867,123709890978009),(1868,4722789852024097996817),(1869,29319919527915765025341469),(1870,134706416558269),(1871,13208386729564038815782),(1872,75566645434559732013809806),(1874,128106460790951),(1875,113259362132049),(1876,7600761199081552486428),(1877,71939831077705953421156518),(1878,16309379247),(1879,8781442908837834277003),(1880,8302012228651271651488),(1881,136347026006119),(1882,136354877808745),(1883,720663362090942603),(1884,788217906391654539),(1885,16309403867),(1886,8855450582408893153424),(1887,16322417233370934451429382),(1888,9003105614086855344295),(1889,1121530463808970936),(1890,8265069165717538734161),(1891,932341339932188806),(1892,114363102257287),(1893,100615917387800),(1894,619042563973584676605262274730),(1895,9003105609138784846002),(1896,13355924648408021327914),(1898,71938687118358557056286864),(1899,8892389086209204658342),(1900,128103306305670),(1901,62871780364736984255660168),(1902,16175161531),(1903,1094478076094898346),(1904,9150679559526753444023),(1905,74962366987671961165291689),(1906,123709890961565),(1907,73450729886136926427553966),(1908,842273747646120104),(1909,134706416476340),(1910,75264561531089016925388980),(1911,18438258805648117498970122),(1912,4949432886693967323635782427803794),(1913,16779141295),(1914,1013430327245922507),(1915,9187532514729850921098),(1917,606664069463191116814537130130),(1918,13872496542763753201720),(1919,1049457472648306826),(1920,133605361385607),(1921,1058466323049701515),(1922,75564763632450092364177562),(1924,1094477526137757831),(1925,86744375574962615928217629),(1926,15772475579),(1927,8781713157805590405290),(1928,136903225057464),(1929,1103498469489172659),(1930,75566719235055623102406826),(1931,8855148803289835233310),(1932,1126020317459988555),(1933,1040432681274720431),(1934,1040418382992457758),(1935,9187582063672540201140),(1936,1121529363692978356),(1937,1396179110363332663),(1938,134706416222343),(1939,133605361016971),(1941,8486430115490425069607),(1942,981870484633411611),(1943,8486484121854260568154),(1944,8265123242997524987979),(1945,102266795712559),(1946,36573585135081780064796704),(1947,36573585135079581041541152),(1948,711654509138894875),(1949,6862891406993494630427),(1950,225322920576877649162462814222),(1951,32342123247850964247633937),(1952,9150620988537844391975),(1953,1085495069049110694),(1954,1085495067438088337),(1955,133606300934298),(1956,133605361328329),(1958,11142603570144931602470),(1959,96718788444594050401951776),(1960,11806492700915456532505),(1961,1099011913835569335),(1962,10268852362),(1963,1121498024188821643),(1964,8265069139324829949967),(1965,4722789852024097988625),(1966,10603716655),(1967,1121520014622711961),(1968,34155733486838174024327200),(1969,11806997104073990668336),(1970,1080965627274182828),(1971,16644964481),(1972,9224457533571481575594),(1973,1076485117055426698),(1974,8855504637145870639246),(1975,6936696433977169379421),(1976,1950125162796302374),(1977,438269463702684864452112089120),(1978,614090803816416128956676489358),(1979,932347937874485393),(1980,9224385450137577840797),(1981,1058442681200550027),(1982,1914089222441812010),(1983,8781582520977380950155),(1984,79170139185167),(1985,1080983771161690207),(1986,1751932692720738310),(1987,1121530462734844057),(1988,616566986126455307264943587499),(1989,8892402629996791070865),(1990,11806461172968749006865),(1991,932341341542989959),(1992,1013428677307007121),(1993,1013428674152865937),(1994,123705595469969),(1995,8892344072205310877849),(1996,1071953480082833423),(1997,17780290650635751476184418908645834769),(1998,227057741840443),(1999,1013430876934668495),(2000,1121528813467697312),(2001,123709823328401),(2002,891425031574052344718489354278),(2003,130306960687304),(2004,17833574498879822037737478),(2005,1396217593471623218),(2006,9187564039926302974112),(2007,1121520016233693344),(2008,1121520016233332893),(2009,1823983689688825871),(2010,1085491220019667089),(2011,8892402627797768069296),(2012,10588710347877613125646),(2013,619041959399944856455148552331),(2014,9224444022772263690413),(2015,1040432681274704047),(2016,614091105900292572028834799814),(2017,8966158075045850243276),(2018,1639371844329496620),(2019,9224214307853374275723),(2020,7261399777570449922909246547361830),(2021,8966189592546526183519),(2022,8929061902373466005673),(2023,1121520017038999712),(2024,130304208887976),(2025,75564763632450092364177547),(2026,1071953479478657070),(2027,11806492698165737947153),(2028,1747427995192492072),(2029,9187573052623585460403),(2030,1121528813870096557),(2031,1121528812259319953),(2032,5756032695184325312527),(2033,9187550532425552830630),(2034,1103503417291497651),(2036,4464621024276342235168),(2037,8781492448434943303822),(2038,86441664446150301964304415),(2039,4169387533112218869792),(2040,8855419025868774957083),(2041,1053939631262097546),(2042,38689094625415645897162783),(2043,510074822237886183625449783328),(2044,1121528813870317752),(2045,129660651740331165289259022),(2046,8781587041621317828747),(2047,981871590655615111),(2048,1126033512673845465),(2049,606655908033303576105819775112),(2050,8707655931444491026493),(2051,11142342361366476931086),(2052,279806791001833873330267201553),(2053,62870046285209169762017416),(2054,75263602219316446341030067),(2055,38689869402176441069002778),(2056,1121529912375025817),(2057,103916399558813),(2058,1117005969499996217),(2059,136901614207129),(2060,4178562654333595771394547383533599),(2061,9187573055923462537397),(2063,75264598469620858474897608),(2064,7600896314764337471503),(2065,9224466535821725835442),(2066,16107184225),(2067,6125867118507732276264404146053134),(2068,8855491099955487432747),(2069,10552375366560080199694),(2070,10603470873),(2071,8560118009301033877543),(2072,86871888822305),(2073,6862891436128740794384),(2074,1058466322579603590),(2075,86871619936289),(2076,711654513232846881),(2077,9150512885652569923662),(2078,316946805790553200696800821280),(2079,8892402600856377434251),(2080,6862837345655286128655),(2081,136349643186265),(2082,7140022261010161706786314215211040),(2084,708163967906741683296282083359),(2086,17780331217934466262879278285306675214),(2087,465519862336850895076083253388),(2088,133606166716623),(2089,4178636939805184104236678524436511),(2090,1076488419550101714),(2091,10552519497145815138318),(2092,119859249930267),(2093,79167991570447),(2094,1008927827197329617),(2095,5801308944721869864794707848331295),(2096,515043206896254624415253381260),(2097,8117553796212875042955),(2098,128655343083563),(2099,9039994594235728462031),(2100,1094498968963326135),(2101,5801308950768048777618013661954079),(2103,72846562335929811732889769),(2104,86446239585475346231984159),(2105,1085481323207377038),(2106,8781690634856765464745),(2107,75566497793053148128592011),(2108,594281947880267333963476230187),(2109,716158662213771398),(2110,846779545692618803),(2112,85768014356507),(2113,1837511533753065478),(2114,584378731421040985658298343599),(2115,842273747645841542),(2116,74962256293718160435437736),(2117,67705675646060060165398560),(2118,8781713157805590265931),(2119,15772377263),(2120,9224489063168194879698),(2121,981871590654828571),(2122,828762947891314822),(2123,1089994819513213129),(2124,11544100917),(2125,119311039062111),(2126,1076481271919100058),(2127,10201538617),(2128,837753100084658209),(2129,1071953479747092526),(2130,8855495627750747005067),(2131,10603995169),(2132,1058466873409659027),(2133,1013430326843285711),(2134,842258351797813276),(2135,323987697690282520023048404599917402964110),(2136,4422075381112023131038135575904287),(2137,36573806500493921094066208),(2138,932356186829086862),(2139,927828391167115297),(2140,1035914782559707169),(2141,842259452384067718),(2142,74054823978158554413744268),(2143,1499166),(2144,100615783153688),(2145,95659592130575),(2147,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564240,get4 s2564240 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564240 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a447c8eb518ed 0x21441f587b514fa 0xc433e86750d02 0x34d438d871710ce) (w 0x273c0e981a30aee 0x66c46180f30246 0x66c07989db125a 0x8be2b885cc8063)) (q (w 0x14c42e6819d0c6d 0x3cc2a484490246 0x174c0cd803107fe 0xc60cd80f30a92) (w 0x368a0cdcaaf125d 0xf2c2ef8f27101a 0xdf40f390350012 0x66437f8af50dbe))) (q (q (w 0x20045df8e7f1d1e 0x73c2bb84f71e02 0x66c385812303a2 0x3cc2e385930b22) (w 0xc407985b31736 0x1c0c4e086d08893 0x127a323c6dd09de 0x191c2d38ca71576)) (q (w 0x200409181cf0aee 0x11243c5883f0bbe 0x2df407985c70062 0x3712461c44916ca) (w 0x231446c891d06be 0x230c34186871182 0x11fc0e981a30aee 0x48c0e888810892)))) (q (q (q (w 0xc40798b9b01e6 0x16442c9862c9187 0x1cfc366495581e6 0x230a39fc703166a) (w 0x3cc5cd844912aa 0x2a6c43344498062 0x2b3c57b87b514fa 0x22640d1857711b2)) (q (w 0x3cc09181cf03a6 0x255665185c29187 0x3a4c46c835f1185 0x6642b987210d12) (w 0x321c3108e7f021a 0x158430288811622 0x171c2d9859112aa 0x15dc079812303a2))) (q (q (w 0x236c63b88e49187 0x31dc46949c190aa 0x27024e7c8c910a6 0x285c3a382ed0756) (w 0xfac3da8a7d139e 0x21442bb871b0e2e 0x27061af88d88e8f 0x1c840cc86810e8e)) (q (w 0x68c5888c870c42 0x1584302888103a6 0x7442e3859112aa 0x1c3c2bb80f30246) (w 0x112401885b31186 0x1d1e07980311736 0x3cc57e8dbf1ded 0x230e01881230aee))))) (q (q (q (q (w 0x17640fc893d0701 0x24ac491891d118a 0x74c0d1871710ce 0x48c2b08c850c0a) (w 0x3cc2e384490062 0x230c4e0857711b2 0x48c0e887471102 0x1d1c49d80f30aee)) (q (w 0x280c587883e8703 0x11244ab899f0702 0xc407985c70e8e 0x67431b85308703) (w 0x171c3a38b1107fe 0xe0607981230702 0x3d0c224c22b1d19 0x2e6a31bcc7f0c36))) (q (q (w 0xe0607980310702 0xe043a3c54b0ba5 0x48a018c0f30062 0x12945824381946a) (w 0x173c079483f8062 0x24ee0e885ce9187 0x24f609180f30a9a 0x152c5f384ef177d)) (q (w 0x1b841be870692ab 0x19dc5d98ba90c36 0x2f445858fca93b7 0x3cc2e284c50d06) (w 0x4b454e4a878062 0x1c3424a82ed0342 0x148459785310da2 0x48c0b68d470a2a)))) (q (q (q (w 0x3cc2e285c9098a 0x70c54385df0062 0x2a1e2bb81151a6a 0xc407984cd10cd) (w 0x14843684a87950e 0x2a1c2d94a9b8a2a 0x3cc52785b2950f 0x3ad440c4a4f8062)) (q (w 0x293c4338a9d85a2 0x1c6c38b8d3519ba 0x16cc26684a50aee 0x351c08a803101e6) (w 0x132c54385e31a12 0x16cc01880f3098a 0x2abe07e8880950f 0x3f0a543c123150e))) (q (q (w 0x2aee0798031097e 0x129438d87171539 0x15dc08a8d350062 0x217430388b8953b) (w 0x254c54e885310ca 0x2bdc3d787b3142a 0x68c0e78b651252 0x16cc26684cb0246)) (q (w 0x34d42ef803101e6 0x124c4618577022a 0x5b458384ef0a62 0x2a1c0798031097e) (w 0x206208ac5b31576 0xb4446188b98346 0x212c43d8d350c0e 0x2c1c07e887f10ee)))))) (q (q (q (q (q (w 0x48c2bb871b0e2e 0x133426584bf094a 0x45455d803101e6 0x2a7208aca870b66) (w 0x133443388c38386 0x132c08a85e31a12 0x293c01880f30b66 0x2a7684d8030822b)) (q (w 0x3cc09181d11101 0x16cc54e81150b9e 0x246208aca8701e6 0x23f444788e1026a) (w 0x24660798123039e 0x14542908bd11731 0xd5c7b94a878a96 0x17ec3818dbb0c0a))) (q (q (w 0x34142f190671566 0x1c5c34184031576 0x129409185770e36 0x2a1c2e781a312ae) (w 0xc426584c502da 0x454079854b0b66 0x2aee48e8a9d949e 0x7bc0fc87fb1189)) (q (w 0x1c5c00488811b82 0x255c26682d10246 0x173c0d1893d1002 0x14c42498a4f150e) (w 0x131454e87410a2e 0x3cc2a5816d0996 0x2aec01885b3022a 0xc42d984cd10ce)))) (q (q (q (w 0x9746ab411581e6 0x45608a8da08927 0x3d2427b8b1117fd 0x45401880f30e16) (w 0x135c5888c708ff7 0x63a527c03101e6 0x1bd444c88810e26 0x2c4427681cf03a2)) (q (w 0x135c58d8a4f1256 0x3cc46c89290ff6 0x45401881230aee 0x293e20e8530831f) (w 0x3cc2e28b110ae6 0x11a422b4a9d8062 0x4544e280f29577 0x286474188c29593))) (q (q (w 0x6f460c80fd1102 0x2264213841d10ce 0x16545888a9d1c6a 0x48c07985c90b22) (w 0x15dc46c81150062 0xbc41dd80e09187 0x198432f87c70e7a 0x29f430986eb0d2a)) (q (w 0x14e43d887b51032 0x18446ba854105a2 0x74c44c888110ce 0x1c5c0d181cf03a2) (w 0x129409180f30e36 0x24ac491868b0062 0x3862bb88d906c2 0x219c16881c3142d))))) (q (q (q (q (w 0x173c44085431c6a 0x230c01880f3127a 0x23a42bb88d905ee 0x24b407085e31256) (w 0x2b2229cc18f0ff6 0x38429c81610e26 0x63c08a81231186 0x38649687fb0bc6)) (q (w 0x2baa0c7c5b50061 0x14c4246857f0332 0x48c1fa8b0709da 0xc407984c5097e) (w 0x38408a818f831e 0x2c447a48c9681c3 0xfd229cc0f30062 0x15fc65384e313b6))) (q (q (w 0xc42bb8bbf0332 0x173c0e9893d031e 0x3cc091854b0a72 0x150658d8928831f) (w 0xc464b818f09da 0x45429c8a370bc6 0x20622dac0f301c2 0x219c44082d106be)) (q (w 0x2c3430285b511b2 0x1c5c64b818f09da 0xc425285770e36 0x68c51b85e3127a) (w 0x45429c85cf03a6 0x3cc09180e10a96 0x14842d58b9481c3 0x38471685a70a2a)))) (q (q (q (w 0x11c407985c50b92 0x20fc3b641158062 0x22dc4ac818f8386 0x351c26c8427083a) (w 0x38401880f3022a 0x16ae7a48b10822b 0x15022dac0f30062 0x150601880f30b22)) (q (w 0x7bc6e0829b1165 0x96c0f682e7047e 0x904004833d0702 0x43464a831901da) (w 0x14c42ba857109f2 0x48c2bb871b0e2e 0x38438785c50b92 0x10a420e84271636))) (q (q (w 0x164471a8cdd1622 0x220407985950062 0xb444ad8a7d1b0e 0x2bdc43387af0f6a) (w 0x1c5c71a854119ba 0x34d44408031094a 0x16541e3857706fe 0x16d407985910dc6)) (q (w 0x14e42d940ed8b66 0x30fc0c740ed81da 0x25fc71a8473116e 0xc40798543160e) (w 0x255458d418f81c2 0x96e3e080e0847f 0x38218cc5b301da 0xee467f438198fa))))))) (q (q (q (q (q (q (w 0x236444c88e91256 0x48c07981a3039e 0x10a62bb8d350632 0x22644748acb1255) (w 0x150c71a8cdd11b2 0x27142e7812d029a 0xc409180f30852 0x3b42d980e10e1e)) (q (w 0x22042bb8d350632 0xe042768b2c8853 0x152c2e78c970dea 0x3cc070870f0062) (w 0x3b42d984290632 0x2d9433a8f8281db 0x173a08ac0e1022a 0x63c30382c51172))) (q (q (w 0x19d43408f830b62 0x1c5c5d58b650eda 0xc425280f30e36 0x15dc58f836301c2) (w 0xc660ae8b2a831f 0x2c845508115031d 0x13dc5ca411581da 0x2eac0c7c0311e92)) (q (w 0x38401880f30b8a 0x2208ac11504b6 0x316c1d8825b84c6 0xe0607087110aee) (w 0x2fcc0d0801d020e 0x58401880f30b92 0x10a607087110246 0x192c08683811019)))) (q (q (q (w 0x1c4409181610e42 0x160c2c084f901c2 0x48c0b080e10e22 0x3b408a85b30852) (w 0xe063618bda822b 0x5842238b09031d 0x4543888b910b66 0x38409180ed01e6)) (q (w 0x1d045388bbe831f 0xc42a58c971782 0x63c07080f31722 0x3840768711022a) (w 0x4565be80e081db 0x7dc0f882ef11c1 0x337450b8dc103f2 0x454076418f8e2e))) (q (q (w 0x63c50584b2822b 0x2bc41368d3519ba 0x429471f88c514fe 0x6840b780530072) (w 0x2f442988495091a 0x5b46a388010a2a 0x38433f84a50246 0x15dc26284cd0996)) (q (w 0x3cc2e285c901da 0x20c20c7c8810062 0x3424682864d0132 0x3cc26580e10246) (w 0x24620f8c9570062 0x21442598a0b2166 0x38425290a5118a 0xc407684cd0996))))) (q (q (q (q (w 0x3cc69a81a3022a 0x7c440080090aee 0xc407685cb12ae 0x173a0f8c11501e6) (w 0x12fc0c781f1160e 0x63e01880f301da 0x63c0768b7f01c1 0x23640fc8918831f)) (q (w 0x1ebc4ad85770536 0x1c6c38b81a307d6 0x1641468e3e83e3 0xa361af888084db) (w 0x9b412081f11b42 0x429446288510332 0x2404c844f1062 0x20040b68a8715ca))) (q (q (w 0x19fc091818f12ae 0x131426684cb01c2 0x45401880f301da 0x27c2038abe831f) (w 0x2c444f58d5b0012 0x1c3c2258c0f0bc2 0x3840918115031e 0x3b426284cb097e)) (q (w 0x3b2018c03101e6 0xc601880e119fa 0xc601880fd0245 0x24a2070cbef1259) (w 0x6642e940ed932a 0x456083816e81e7 0x48e08a81471581 0x23620a3cdbd07c5)))) (q (q (q (w 0x51c3d78a150686 0x7b40f7833d05da 0x1c6f38ad70576 0x5241e3804d00a6) (w 0x3845ee416f933a 0x13740a4812d02de 0xb0c433416f8062 0x63e15e82b7118a)) (q (w 0x5bc0f8ccdd1069 0x14c0a484dd031e 0x5be69a837f009a 0x91c136cbef11a1) (w 0x17e415d88c51562 0xe441c982ed1536 0x1ebc3d088e914c2 0x2674384871f07d6))) (q (q (w 0xd0e0188f670e1a 0x23141e3c2c51251 0xf92214c2bd056e 0x221a223ca6115b6) (w 0xf92246c86f0372 0xd0c2468a611366 0x34d40b78f670852 0x43c5ca8531133a)) (q (w 0x396407e85150a46 0x14c0268e291c46 0x1c2438f81230292 0x3cc2e4812d0e1a) (w 0xc44b141238062 0x23e403c878082df 0xc9a1a1c92310ce 0x23e4483906500f2)))))) (q (q (q (q (q (w 0xc9e018892310ce 0x236c47187eb1cad 0x1c8c494442991ba 0x23e472b89068967) (w 0x1af429845239246 0x14e6213841d0dfe 0x14c42f7810f0c8d 0x255480f86ff000e)) (q (w 0xfd472c81150a2a 0x11c409185391a8e 0x3ce38680f30b92 0xaf40a382411385) (w 0x11e423586a900b2 0x29842e481a3174a 0xaf456d8146822b 0x1eb454d8e8105da))) (q (q (w 0x169c28a85310bde 0x1c347458631022a 0x1c7c5ae81a31c52 0x45653085c90e12) (w 0x1aa402b873104cd 0x23141a182bd031e 0x1c2438f8a61022a 0x267447485c90e1a)) (q (w 0x420448341158e1a 0x51e23584528247 0x34d408a812311d1 0x20dc72b41158e1a) (w 0x3d9c5308c06831f 0x34d408a88e90062 0x1c34087819d133a 0x4560e881a31656)))) (q (q (q (w 0x256c4d2826d1259 0xc453083e30f5e 0x231c5f788e684db 0xe4a136c03104da) (w 0xf8c3d787a10246 0xaf412088e914c2 0x1c0c354805906ae 0x169c35e8ba508f2)) (q (w 0x1c7c5fb8955172a 0x68c7148709028e 0x3cc54a81150b92 0xbaa08ac70d133a) (w 0xadc56b8285850a 0x1f8c291434380b2 0x48c1f1c3930f4e 0xd0e53083430482))) (q (q (w 0x164448805b02e9 0x29841f18241048e 0x3d8c3d887590246 0x29841a188c510a2) (w 0x236414688e91656 0x1c3438f8587022a 0x7440d18709028e 0x43c0ce80f3152a)) (q (w 0x33740de886880b7 0x34d479982c304da 0x1b4462895510ce 0x28d4271810f01fa) (w 0x174c59181a11c46 0x1c343848e2900b6 0x16e0798a951656 0x23147998af1064d))))) (q (q (q (q (w 0x28d4252810f1636 0x16c0e7859b0ba6 0x1c240798a951656 0x20c47c405b8e1a) (w 0x4560ed888081e7 0x23e448384390f85 0x1c242c388b11246 0x16c38688e90346)) (q (w 0x6cc0d4884c82eb 0x48c3f5852284db 0x161c49188f9120e 0xfdc2e984a50e12) (w 0x5d471185150a62 0x221c0998428864f 0xfdc193889f11ba 0x388c25285150a62))) (q (q (w 0x1c242c381750ba6 0x21620bac05b0e1a 0xc47fa8a7900ee 0x228441c88a8864f) (w 0xc9c85843439146 0x4fc2b543278062 0x2d3443343e38062 0x219a214c1a303b2)) (q (w 0x38d4243845380ee 0x1f5421485d3094a 0x10e409f856d0fc2 0x248c47c89071252) (w 0x139c41c44299162 0x252c3ef83e28a73 0x22c4483853109ce 0x2d740d18d470842)))) (q (q (q (w 0x166c2c38b1b0ba6 0x161c1e6842907c7 0x166c02d87090e3e 0x20e202dc03102ea) (w 0x16c47441759bd2 0x3084242405b8e1a 0xc421c87cf13de 0x68c1e485be8853)) (q (w 0x7242df45418062 0x15de01889130792 0x219c75384290fda 0x23e449189130b0e) (w 0x2c7454a4429920e 0x168c38484290b63 0x6b4452442980b6 0x28820d6c1c510ea))) (q (q (w 0x22a446889150106 0x42dc47641c58062 0x16d60db890a8b67 0x241c21c81b70f85) (w 0x244c458892311f2 0x16c38485870852 0x219c2d888b080b7 0x1c3402d88e88853)) (q (w 0x121c5b08e5680b7 0xc421c87cf13de 0x43c07088d88b93 0x17142a58a7b057a) (w 0x244c018805b0e3e 0xee439389d881c3 0x1f943dc8899125a 0x248c15e8f391cae)))))))) (q (q (q (q (q (q (q (w 0x152453d8d47120e 0x244c2c385c50a96 0x16c47c871f01c2 0x4b472b40e18e12) (w 0xf9c3ee8e568b8b 0x1cac530836d0246 0x24a449688811a8e 0x15342a583cd0b0e)) (q (w 0x16c49189070a92 0x38447c89130e12 0x351c0dc889881c3 0x244c2a4854d1102) (w 0x27ca070c05b01c2 0x17e601884391e72 0x21e2308c1af10d1 0x154c4404613838e))) (q (q (w 0x309c1b58369125a 0xfac291838b0c7e 0xed43dc89ef1506 0x28f43fa87ed076e) (w 0x248c1e685330b7a 0x71c557464b8062 0x241c21c864b0c9b 0x29ec15e88f91246)) (q (w 0x1c2438f85870d16 0x16dc2cf847108b6 0x384396805b0a36 0x23641688bd88d7b) (w 0x734087888110ce 0x1ee42e481a30396 0x12ac2dd87f50fda 0x23e449189071252)))) (q (q (q (w 0x14cc38485870d7a 0x16c2db85a3079a 0x16ee01880e10e5a 0x22c421c81b70c95) (w 0xaf447c8923120e 0x1c7c2c3868b14f6 0x167c238845b0e12 0x1cb402d851b0b6e)) (q (w 0x27c222dc5bb01c2 0x24a445884390956 0x116c47c8923120e 0x1c242c3872d0b76) (w 0xc4070805b0a66 0x38603c89e480b7 0x23a222dc0fd2141 0x2f2a02dc70d00b6))) (q (q (w 0x278a2ddcb9509ce 0x169a2e4cd47039e 0x31642ee8477165e 0x1af633d88c48c97) (w 0x29844f946eb8e42 0x241c09190650872 0x231447c85871246 0xc41c2805b1caa)) (q (w 0x1bd602d8bc10b92 0x298437582470bf1 0x23e448385871246 0x16c5e086f500b6) (w 0x219c1618f3c8bf3 0x367c48388b120ca 0x174c46281a303b2 0xe141f18b1b0cf6))))) (q (q (q (q (w 0x25047a843e38b36 0x2f041f147178062 0xf8e2fc805b0dea 0x2fa2fcc05b0e41) (w 0x11e44608b1d1b1a 0x3884597859f08e2 0xaf408385a300b6 0xfbc1f8859e8deb)) (q (w 0x1cc636f8bb28e37 0x104c43a81c310b5 0x1d6633a85f88827 0x1db647c85391729) (w 0xf342c3892316d6 0xf8c1e489070e36 0xf8e02d8bc100b6 0x244c753857710cd))) (q (q (w 0x1e0602d8e548aef 0x1e123d6c7df1cad 0x1b5a3c2c03103f2 0x1b5e62c85dd08ee) (w 0xc425689e917ad 0x1f06238883a8f63 0xc4476818f1215 0x11c423b8bc4831f)) (q (w 0x11ac7de87c08f87 0x148e41b85228fbb 0x30323f0c627172d 0x1fae0188c3b184a) (w 0x73c3fdc4d90ba5 0x167473186fe9003 0x33447d848198b36 0x205241acb99039e)))) (q (q (q (w 0xc47ce481581ae 0x1bfc2f786ca906f 0x145429085311077 0x192c0918522907f) (w 0x1cac1e6805b0b0e 0x148e01883e31252 0x20e452487eb1245 0x30d23f5c0311082)) (q (w 0x21363838c8f0d0a 0x1fac40c86210d7e 0x351c628840109ce 0x161c291859b0b3a) (w 0x1cac48388f9079a 0x2ee2291c3e31252 0x22ce01881b71742 0x36c245bc0311265))) (q (q (w 0x22c445b87ed0c9a 0x12ac49184391166 0x161c29189130dae 0x1cac48388f900b6) (w 0x2262291c3e31252 0xf342c38e290b76 0xf8c494872b120e 0x1fea2ddc0310a46)) (q (w 0x205c63b886703b2 0x23e41e68eb512c6 0x1fee01889290e56 0xb4444087b91825) (w 0x219c07e83570ede 0x73c2e98e351e22 0x166c494872b079a 0x148c2dd8d470ff6)))))) (q (q (q (q (q (w 0x219a3fdc03107c6 0xf340d181d9132e 0x6cc4cb48b78e56 0x22dc2e98e3510ce) (w 0x16ec2cd87fb1162 0x1cac48388f9079a 0x25aa2ddc3e31252 0x193601885870c9a)) (q (w 0x139c3268ba31161 0x1c6c4898b950956 0x241c1e685870b76 0xf8c494872b11f2) (w 0x22c21f1c0310a46 0x25aa291c913107a 0x6a430845bb8062 0x193602d8b6a8c23))) (q (q (w 0x1fee47584ab1201 0x308c43d81b11155 0x2ba241ec0311686 0x1ebc3d98bf512a6) (w 0x1c9c1b681b907ce 0x241c1e6858714c2 0x220401881231132 0x152c2a68ee5125a)) (q (w 0x48e1f1853300b6 0x248c2ef85391775 0x2dac61189288a73 0x14e448988f9079a) (w 0xf2448388f9079a 0x308c5e289288f67 0x16c2c387b30dae 0x24d447c8533079a)))) (q (q (q (w 0x167c23b871b1226 0x1ece09183e30a36 0x1ecc2a98b8d1101 0x244c29983cd0b0e) (w 0x48e01883e30246 0x13641f1c1db0ba5 0x24845bb88788f67 0x211c41c89dd1216)) (q (w 0x22de2c3887b8062 0x23ec4398e091719 0x184c48548b98062 0x161c45c88b71072) (w 0x8c6e1461394aa 0x19f42ee840118ae 0x23247288870916f 0x230e69a83ea9173))) (q (q (w 0x234248cc03114c5 0x20e4490885f1f1a 0x24ce4ae88c51682 0x24cc0e990190685) (w 0x23140d1876f0f72 0x24b2499c03112ba 0x26ac41c47278e4e 0x2c0c273867b127b)) (q (w 0x236c4718b6b172a 0x11dc23887270b0e 0x20741868b9c9283 0x139c33d893312a7) (w 0x2dac5ca85df1606 0x11dc23887270b0e 0x168c2d38e231282 0x24ce02d81231c52))))) (q (q (q (q (w 0x3cac0fc88391229 0x161c69a88d9068a 0x15ac09683ab05da 0x21043b78a490f3e) (w 0xc41d9858712ba 0x139c33d88c512a6 0x2dac5ca85df1606 0x48c02d89411266)) (q (w 0x11dc23887271c52 0x4cc7cd49338b4e 0x221c44f8de910aa 0x225a4a0c8db11c6) (w 0x1ee43b28d711a2a 0xd0c4a9876f11b2 0x19ec4628b891b3e 0x2e542ef8b0309ce))) (q (q (w 0x7440ed894116d6 0x11c423b81a31266 0x16c2c385a71c46 0x168c3938e290246) (w 0x145460b49338062 0x24ce714805b1266 0x24cc5b585df2001 0x24b2499c5a300b6)) (q (w 0xc449488d91fd2 0x41224abc1a31283 0x226449188b11e16 0x25fe44d895991f2) (w 0x28944628941021e 0x265e499805b0b0e 0x6f400483191095 0x2cac66e43198372)))) (q (q (q (w 0xc644348009215a 0xc66083810d031a 0xc6443581b91105 0x23a42d189970c22) (w 0xb4443346118246 0x1dbc3dc83eb132f 0x34d446c8929079e 0x1a2415680310e4e)) (q (w 0x22424d2c1d30e42 0x15ac09988891072 0x28cc1a188411492 0xab44a949b38062) (w 0x400471142ad96ca 0x270c0d189a49387 0x2eec27382ad1366 0x1c9c2d186110bbe))) (q (q (w 0x16c091893311d2 0x40c4a046118b0e 0x26ca4d2ca25118a 0x177c5ca82ad09ce) (w 0x15343938e29134a 0x48c474861101fa 0x161c2d1893300b6 0x22640d488b09267)) (q (w 0x184407e8933134b 0x2e542fa85f88c23 0x145459785430a62 0x168c714805b0c22) (w 0x1f0c5838c888bf3 0x24ce09188e88c23 0x230a4d9c515178d 0xc44ae876f0f72))))))) (q (q (q (q (q (q (w 0x7440e98af1021e 0x4b45a249c38346 0x2d944a98649164e 0x161c4e1889b12ae) (w 0x11ac52188c50e4e 0x139c2d185a708ee 0x18442e38b950062 0x16c32589b31266)) (q (w 0x171e71485a30bf2 0x16c32589b31c46 0x255e2fc8e290b46 0xc345ce852b0d9d) (w 0x231430889571282 0x11dc23589331486 0x16c32589b30b4e 0x184671485a30bf2))) (q (q (w 0xc66711854d0631 0x255a4e1c1a91131 0x184418c90310a9a 0x192c4d989330b8e) (w 0x168c714805b0bf2 0x171e1e88f4e8633 0x424218cc319120d 0x22c22fac5310bea)) (q (w 0x23e444c892316b6 0x18463b689228bf3 0x1db672a895d0a96 0x241a4abc35f10e5) (w 0x3b64356476d8eda 0x5a40268e4b1672 0x2124088819903ba 0x11dc3b6830d0206)))) (q (q (q (w 0x13ec4748c3d0b4e 0x2c6c5fb85df177e 0x48c2a589551c46 0x168c02d83190b0e) (w 0x664424476d9c52 0x74439f86c30333 0x68c4ac8c3d0a96 0x43c4ac49c58e32)) (q (w 0x1db438c8907138a 0x161c4748e55118a 0x388c0d1812300b6 0x2c6c5fb8bbf0bbe) (w 0x168c714854b12aa 0x383c3d7476d8632 0x10e46ea84af00f2 0x24a446c888110ce))) (q (q (w 0xc40d188f91246 0x25fc0e881d3021e 0x1db42c38a25118a 0x241c02d85a30346) (w 0x6660cc88e892b3 0xac43178da90ef9 0xea41e5828303ce 0x3ffc0b4804d00a6)) (q (w 0x152c0cc88e91092 0x1d0436186df195a 0x25645df84fb0a96 0xc64714812300b6) (w 0x407a0ccc76d0b46 0x388a41fc54b107e 0x16c3b6883f0332 0x168c18c854b1c52))))) (q (q (q (q (w 0x1db602d8bc10333 0x20fe42e81f910a5 0x7e46ea80791419 0x24a446c888110ce) (w 0x43c4ae88f9123a 0x68c0e881d315e2 0x21224acc5a3118a 0x2564474826302d2)) (q (w 0x1964340812300b6 0x1b7c36186bf0ca2 0x388c23b876d0e82 0x26cc27d8b0b0b4e) (w 0x152c0cc864b177e 0x16c71485a30632 0x66604b805882d3 0x41ba18cc0d71c5d))) (q (q (w 0x3442325c67703ce 0x40ec45c476d98ce 0x1cc0a248b991da 0x121c2b48e570076) (w 0x16fc3f687cf13de 0x213c0188439095a 0xf247fb40739152 0x1eb442f41458062)) (q (w 0x1eb601887b10326 0x25da3d8c0312099 0x14c85d4959935a 0x227a4bfcedf1966) (w 0x116e46f81b708b6 0x16d20bac1751215 0x24f447145b59072 0x257453c493d91b6)))) (q (q (q (w 0x367c0d180310e4e 0x17244f1834303b2 0x25744628d471dca 0x1e0449e8169055a) (w 0x16c5978bbb09ce 0x48c32687270bbe 0x21ec45c42ad8b0e 0x177c4a9895d01fa)) (q (w 0x14e447c49b38e4e 0x26cc44d8727138b 0x26ce2ef8bbb09ce 0x161c07e86131171) (w 0x16d41a1461389ce 0x26cc30985b30687 0x24f4156895312ba 0x1c9c5dd84e70f02))) (q (q (w 0x177c59781230b0e 0xeaa156c05b0c9a 0x75c6598d651df6 0x278c6f186ff02f6) (w 0x351c58d85c90c4a 0x1bd22dac59d0a96 0x21c473688c1039a 0x172601888ed1192)) (q (w 0x248a309c8391215 0x216a37ac3c91072 0x2d0c0188a9f1d32 0x14cc37c86ad1c96) (w 0x1bd42738b950d96 0xc41e485df187a 0x161c4ae88c50b92 0x11dc238871b0f02)))))) (q (q (q (q (q (w 0x177c59785b50b3e 0x1c840b480fd0c9a 0x172602d82ad1266 0xec46ce8b1d0825) (w 0x363c1e1810d17da 0x43c2e481a30342 0x16d43c0814b01fa 0x177c59782ad1266)) (q (w 0x172602d81690c9a 0x279c54f82ed15bd 0x139c4218b950da6 0x177c48488cd0c26) (w 0x14cc30846138062 0x23e430980311686 0x413a365c89b0792 0x161c36546f583c2))) (q (q (w 0xab449985b50e36 0x19342ef8b2f02d2 0x1b2e3c085c900b6 0x154c5ca84e70685) (w 0x16cc44d8613206e 0x1c6c3c085870d96 0xab449985b50792 0x19342ef8b2f02d2)) (q (w 0x25fa1a1c5c900b6 0x14ac3f081111c2e 0x24cc61e8343167e 0x19342ef8169055a) (w 0x174a156c90700b6 0x3b9462843438a9a 0x23e22d9c59b0b3a 0x1c9c2c385b58fd6)))) (q (q (q (w 0x2574273859d0b36 0x256c3d783e48b93 0x2a245788d9f053a 0x3b8c1ab8f650472) (w 0x23141d881ed0482 0xecc1e083c302f6 0x2ff44bf889b02a6 0x1b242e48111021e)) (q (w 0x16ce51287270b66 0x1c9c2c3895d0b69 0x2eec2738a250b3a 0x25fa2dac59b0b66) (w 0x1726088881d1346 0x244a2d9c5b30b6a 0x51651989a9028a 0x5140f3827b002d))) (q (q (w 0x52c0bb8f6b18da 0x161c1d583a902a6 0x6841728144802f 0xf0c0bd83b117da) (w 0x11c423c801702f2 0x17d428a86c90b3e 0x1c6c51285870e42 0x5a415688e90b66)) (q (w 0x2d0a00bc05b0246 0x158c07e8913214e 0x257400b85330a36 0x1c6c51287270b0e) (w 0x5a415688e90b66 0x5e018805b0246 0x26a413dcd9f1555 0x90454488c515e2))))) (q (q (q (q (w 0x7b40878f650472 0x5ec5fe8c79164e 0xecc0bc83c10786 0x4445b2897f0bee) (w 0x16cc5128727002e 0x48c0b482ad11d2 0x41ec209401780b6 0x3f408688b910f6)) (q (w 0x12ac48f45b58e4e 0x429c4b588390beb 0x257439388f91226 0x17244ae85b50062) (w 0x2cbc5dd84e709f6 0x23a42d98a25002e 0x5a4091805b0b0e 0x10044264017855a))) (q (q (w 0x314435f8d470c42 0x166c2ce854b1032 0xdec016812a8803 0x6660a581988b67) (w 0x3f8a2dac7ad00e5 0x180a2e4c685040e 0x17de34284090426 0x184e63390bb0ed9)) (q (w 0x2892326c6851cbd 0x16c5f046cb80b6 0x71c6298dd48edb 0x23b447988c910e2) (w 0x375443c47818062 0x2a0c76888d1123e 0x16f43fa87ed0f72 0x413c12081a31226)))) (q (q (q (w 0xf240048153075a 0x1eb601885330bae 0x53e3d6814f1ac9 0x122c24484390be9) (w 0x53c3c045f58062 0xf242c3897f118a 0x154c2998cb50802 0x244a0a7cc8308f2)) (q (w 0x2ec4d48d9f0b6a 0x5cc2c3812d02ee 0x3fb445845b58792 0x244c2de87f50eca) (w 0x1e042da904f0346 0x25740868019118a 0x53c0028111003a 0x154c641893508f2))) (q (q (w 0xf2465a876d0a66 0x5c20086cb11d2 0x48c156805b02d2 0xeaa0a7c0310b0e) (w 0x1cc45245b593f2 0x26a46cf87650326 0x5dc2b580bb0fca 0xc40b98587025a)) (q (w 0x6447c83ab0edb 0x23141e4810d003a 0x11e42da811112ba 0x1454364859f08e2) (w 0x1b2c474814f09ce 0x16c0b480170802 0x1ee41f2414f8246 0xfdc1ab85f50fb2))))))))) (q (q (q (q (q (q (q (q (w 0x1b2436085310e0a 0x2fb458e83b115e2 0x41c0d0800900da 0x16d646289130792) (w 0x38bc18c800712ed 0xb94578827a8f5b 0xec42388241009e 0x145436480090b3e)) (q (w 0xf2402d87ad09f6 0x40dc462812311d2 0x367c43e427b9226 0x1b040168af11352) (w 0x9ec1bd87050256 0x16c4ae88c50b6a 0x23a447c86230792 0x82c1aa402d8246))) (q (q (w 0xb413dc30d1bea 0x259a016c12311d2 0x41c0048b1d1c02 0x3b4449145b58062) (w 0x1fb454183b10482 0x44a360c0310b7a 0x16d481b86c10622 0x154c3c089130bae)) (q (w 0xecc1e4802d0a66 0x5ec0be817f02f2 0x7b413d895d118a 0x23a40a783c30782) (w 0xab402d81690802 0x1b2c00b85870246 0x367c4e68072805b 0xb940d08af11352)))) (q (q (q (w 0x1b245c5801d126a 0xc47c89771226 0xf0c0bd88c5005a 0x53c1d9817902fe) (w 0x5cc091858711d2 0x5c20083c9055a 0xc4365805b02d2 0x1ce088897e805b)) (q (w 0x216c21c8ec501c1 0x386018890b121a 0xfac14d8357205d 0x15043fa87b91446) (w 0x7b431180e11c02 0xcc4d6824104ae 0xeb40d182e715e2 0x3f46c781cd0756))) (q (q (w 0xce46283c90296 0x38bc070c6c30e7d 0x95c0f68d0b029f 0x35941d583ad135a) (w 0x30f40198c3d13f2 0x161c20088e911f2 0x3841d5417f92ba 0x139c08080190eda)) (q (w 0x5fc0868b8b003a 0x11c41e4895d118a 0x100447488f908f2 0x277a039c8e900e6) (w 0x244c70084130062 0xec44d68b1d15e2 0xf2407e81a117da 0xb9443340e1918a))))) (q (q (q (q (w 0x5fe120804f0a06 0x1640a785b30155 0x5fa055c0070762 0x2ac02782e51352) (w 0x30f41e4895903da 0xecc4ae80e1118a 0x32940f640ab8786 0x2ae1e18c3d0156)) (q (w 0x7b46c486230bfd 0x5ec05580030812 0x1cc0bc817d0786 0x30f423c847111f2) (w 0x1ce2c3840111d2 0x2542055c9f912b1 0x2a7c45282c50106 0x22aa070c031121a))) (q (q (w 0x3820a7c0311fda 0x1c82781a3107a 0x1e0461e80ab13f2 0x25fc299895d118a) (w 0x23143c080330aa6 0x30f41e4897f12ba 0x382019c5530a66 0x2ae4528875035e)) (q (w 0x1e0408680e1907a 0xcc088895d118a 0x11e420083c90b0e 0x15da019c5530a66) (w 0x7bc14f878713ba 0x7b457886230bfe 0x2564036852d163a 0x5f64628c3d0342)))) (q (q (q (w 0x1ee43b285c7029d 0x2ac81b85bd0fea 0xf244ae88c502fa 0xc447c85530a66) (w 0x53e2958b3e8157 0x7b4311820d0bfd 0x5ec0a780ab0812 0xcc1d981790786)) (q (w 0x167c4748c3d00e6 0x1c6c365802d165e 0x16c2c380170802 0xab40a381690246) (w 0x28cc29c4017920e 0x184c5af88f91ef2 0x2cbc4748f670b0e 0xab400b85df00b6))) (q (q (w 0x2712016c12302d2 0x268c40e803393ae 0x2cbc7b3858702f6 0xb1448f40738bbe) (w 0x231447c8839038a 0x161c016889b12a6 0x23a40398f791ece 0x177c5978bbb09ce)) (q (w 0x5a409182ad002e 0x234014402d80b6 0xa607e814503aa 0x28cc0ba903710f5) (w 0x2d7c01488b9021a 0x2a3c01940298bbe 0xa4309817902f6 0x23a427d8f670b0e)))))) (q (q (q (q (q (w 0x5a41568bbb09ce 0x167c23c84710246 0x5c2ef8b2f005a 0x5c02d8cad00b6) (w 0x318a014c907055a 0x357c51a809d055e 0x3eaa016c1cf0296 0x279c3698e8f05da)) (q (w 0x236441c884309ce 0x1c840168a331246 0xc46a385df0b0e 0x48c47488f9195a) (w 0x5a415680170052 0x28fc593402980b6 0x2d944bf868902f2 0xb62ef81111cc2))) (q (q (w 0x23a40168ddf0051 0x5a415680170246 0x9740cc402980b6 0x244a019c10d1526) (w 0x28cc29989291846 0x51c0198a330c22 0x23e46ef84790e36 0xa42ef8b2f0b3e)) (q (w 0x5c02d812311d2 0xa62c38169055a 0x28cc6ef85231251 0xa465640338062) (w 0xb4156805b002e 0x48c0b482ad11d2 0x5e483805b002e 0x146c5ca40299d5a)))) (q (q (q (w 0x11ac521402d8a2a 0x6dc6d8407388ee 0x2ae3ac8016811b 0x19f42ee88b70971) (w 0xd840fc8348828b 0x273a0a3c91711a6 0x230c4678f950c0e 0x258c40b87af1fd2)) (q (w 0x229a0bac031058a 0x38d44c2885d0366 0x5d40d185d3094a 0x210c4f38147058a) (w 0x401a0a3c0311ece 0x22bc4938f410106 0x1c74504814711ee 0xf920a3c0311ece))) (q (q (w 0x200469a83b315e2 0x166c0a380fd1ef2 0x258c3d78d471dca 0x257446280311ece) (w 0x2ac0a2893300b6 0x5160b480170052 0x42408889f9151d 0x5c0b481451756)) (q (w 0x1f0c2cf41459266 0x51436b871b005a 0x1e620a3c05b002e 0x34fc5c641758062) (w 0x34d40ba88cd10da 0x1924721417d8062 0x5fe1d583b10782 0x1b2432c810d1705))))) (q (q (q (q (w 0x1c842b18b9502fe 0x2eea0ccc14b01fa 0x15ac1d484e70c92 0x161c0bf812d02f2) (w 0x98c63641c58062 0x8365ca86c90cb2 0x242448b90b90d1d 0x23141a28adf1e82)) (q (w 0x9ee018853312ba 0x40541b08c23124d 0x834299827b153e 0xbb40be884313ce) (w 0x5f6018858712ba 0x234c466808d1139 0x5f40e2408d9192 0x2344208a490e42))) (q (q (w 0x257452a884713ba 0xc42c3802d0332 0xb42cf847708d6 0x1b5c38d893302d2) (w 0x5140a3805b002e 0x98c5fe408d8052 0x5e476f41478cae 0x11ac0a3817f0c92)) (q (w 0xb42cf895308ee 0x5c36b871b02d2 0x3d4a0a3c30d00b6 0x2320bec5150a42) (w 0x24cc0148145028e 0x7643348a8a811b 0x278c6698c750e0e 0x51633a8b1b0c4a)))) (q (q (q (w 0x14c413186c30761 0x200400e841d0152 0x52c6af88351f62 0x152c6a38401039e) (w 0x19241c08e2e8153 0x75c1d68d650756 0x1c842a5817b02ee 0xa74577856a828f)) (q (w 0x1dbc4208a231492 0x14c427386c30062 0x10745788d9f0dfe 0x51c7d88e35084e) (w 0x152c6a3859b0b0e 0x2a46ef895d118a 0x166c2a58d47028a 0x5c04689330052))) (q (q (w 0x22014c05b02d2 0x24cc4bf8179164a 0x16c01481090222 0x3d32014c01702d2) (w 0x19d43e08657057a 0x36c2054c46b08ee 0x7e405488e508b6 0x236c2c38ef3118a)) (q (w 0x288c3f688e111be 0x231c4ce876f12c6 0x1b5c016859f0246 0xf2438d805b002e) (w 0x371a054c0310052 0xc44798f2b058a 0x98c004810d0066 0x13ec35f86590482))))))) (q (q (q (q (q (q (w 0xce1e48b950e82 0x2c74428841314c5 0x33ec1d9810d0012 0x516018814b075a) (w 0x684004817b1c49 0x234a0a3c14b021a 0xb140a5c91703f2 0x51c03682a1053a)) (q (w 0x514120826304b2 0xc43b78a23118a 0x154c3c080e112ba 0xf242c380330a66) (w 0x1d02019c95d118a 0xca070cb950d7e 0x11dc04681690eb2 0x167c054807308d6))) (q (q (w 0x1c6c02d86d7005a 0x244a019c0170052 0x14843a040a9a04a 0x51638d859f1906) (w 0x36c20a3c6750fb9 0x9040db829d1476 0x43c32c889f2042 0xb1446d858701c2)) (q (w 0x5de4728ead118a 0x26ac0bb85331845 0x236c47285871d5a 0x2ac0a2847708d6) (w 0x1c6c046812311be 0xcc02d80170dae 0x37d477340ab8052 0x1cc33a87c1028e)))) (q (q (q (w 0x44412d865880e7 0x2c9a070c0e10212 0x53c3248edf02f2 0x1c6c0b48c3301c2) (w 0x167c039846b08ee 0xa436b803302fa 0x2ac02d8017011a 0xa61308bfc802f)) (q (w 0x210a019c017120d 0xc45f7405b8062 0x220c0de884e80e7 0x216c80488a4811b) (w 0x23ec446890b121a 0x32cc0298ede8157 0x48e49f85c681c3 0x396a046c26d0119))) (q (q (w 0x5160198b95005a 0xaf403681ef0569 0x1e7c1f581950692 0x51e01887b90eca) (w 0x6520a7c0310321 0xc42e041698062 0x5e601885bc82ef 0x65a0bec0310325)) (q (w 0xc42b6417f8062 0x64e018856a8323 0x16fa0cac0310ad1 0xc42b741978062) (w 0x71601884868333 0x122a106c0310911 0xc44e6425b8062 0x9ee0188a7884db))))) (q (q (q (q (w 0x2542156c03114e5 0xc45a142af8062 0xb960188a3c856b 0x25a2173c03116c5) (w 0xc43b743818062 0x102601888408803 0x1c7222dc031108d 0xc45c344798062)) (q (w 0x12260188b6e890f 0x25b2245c0311885 0xc44ba44b98062 0x148e0188c9a8a07) (w 0x39b229cc0310fdd 0xc470e45418062 0x15a60188e9a8ac7 0x27ca2b5c0311709))) (q (q (w 0xc479b456d8062 0x15de0188f348adf 0x371a2cfc03115b9 0xc451045b38062) (w 0x16f60188d1e8b6b 0x3d6a2dfc0310f55 0xc45ea45c18062 0x184e01889488c23)) (q (w 0x2812324c0311fd1 0xc47f746c18062 0x1b5e018900e8d97 0x266238dc03114e9) (w 0xc4838471d8062 0x1d66018905e8e7f 0x2a423b6c0312089 0xc4829476f8062)))) (q (q (q (w 0x1e1e018906a8f03 0x2c20ddc0310375 0xc474c40b18062 0x1eae01887be8f33) (w 0x1a3a3d6c0312079 0xc44c2468f8062 0x1f0e0188ff48f7f 0x262a3eec0311fd9)) (q (w 0x186c78f40318062 0x3fec22d47eb9d86 0x20060fc82ac8fdf 0x6443f28765029d) (w 0x5120c8c7190866 0x1e485147e59622 0x14ac368481980da 0x20d67c088f8903b))) (q (q (w 0x1aa241ccb1b1735 0x255241ec6691f7a 0x20e41f8855515da 0x1b747d345559256) (w 0x1ab2352c6ff0d4a 0x339c00448399626 0x300c00b4841820e 0x210e4958555120e)) (q (w 0x40ac16181d310cd 0x28243a1806d053a 0x10cc3d287a7093e 0x298409a856d0726) (w 0x1c2438688e920ca 0x161c38c81731086 0x155449580170cf2 0x152c2e981a3120e)))))) (q (q (q (q (q (w 0x18941ff8bcc8adb 0x152c6a381d903ae 0x2c2c29847a58cf2 0x177c32347a79632) (w 0x3954420810f0e1a 0x191e33c878b020e 0x191c45881330321 0x68c2c38ca70b4e)) (q (w 0x231471486a50c36 0x1e2c3d288990ada 0x5c2a585d30cf2 0x6462aa89071256) (w 0x39a404d8c6b03b9 0x23140c8849f15fa 0x1e2c3d288990ada 0x5c2a585d30cf2))) (q (q (w 0x5e2aa89071256 0x5c26b84cb047d 0xa1c0f640179256 0x135c63a8cd30466) (w 0x8cc5a786ac8323 0x41a41be423f83ce 0x1bfc36f8707024a 0x64433a8e21047e)) (q (w 0x278c37f87070dbe 0x2c442ad84d70c4a 0x5e2aa892b002e 0x86a0c8c54b0e05) (w 0x29c15c401f803e 0x15fa11fc21b1d02 0x1c54390455589da 0x37ac6b582b68adb)))) (q (q (q (w 0x53c4a58f3a8c8f 0x51433c87c08d4b 0x5a20a2ce530b4e 0x1d40b446ad80ee) (w 0x22c6418d048f4b 0x1f0641889ff0986 0x3baa420c01d1a09 0x210e5d98ff9066a)) (q (w 0x9b2423c05d0305 0x1f1a426c07705a2 0xdf229bc5370a7a 0x1124719486d866a) (w 0x112630d86770e22 0x8cc2f186431c99 0x190e390837d13b6 0xaf443dcfbf1189))) (q (q (w 0xfa42e383e706ae 0xdc473d870290fb 0x22de22688309137 0x4c44d0893f02f9) (w 0x230604584a09173 0x174a499ca251189 0x332a49ecc7114f6 0x252638387030c4a)) (q (w 0x11f24a8c0830419 0x162c0cb447d8cd6 0x14b43834953894e 0x5946cb82b092ab) (w 0x2944106495984ba 0x259e098817c92c7 0x3f324b4c67b1aa5 0x3ee40b4496b8466))))) (q (q (q (q (w 0xdc473d8ec292db 0x1d6c3f6817692eb 0x141406687bc930b 0x1416111829a819b) (w 0x31e28780c70f79 0x2d52287c76502d1 0x291c0cb498b8cee 0x2f4c143898a9333)) (q (w 0x26863348e4c850f 0x185a331c2470cc5 0x14143b949a38452 0x26ae3b284008a0b) (w 0x1c446a049b382fe 0x11cc64a49c582ba 0x275e045900a939b 0x2b5a4efc0071d5d))) (q (q (w 0x1b2a4f2c68104be 0x10b401b46cb87a2 0x27a61238486885b 0xb962c682c505c9) (w 0x6347ae82c71271 0x5860b08dfa9273 0x3b1a4f5c0891fd5 0x3541d849ef9f1e)) (q (w 0x358485a49f18616 0x28163888d3893e7 0x1392505c6850c05 0x19a43ca4a0d816e) (w 0x79c3be442f885e 0x2542334cd931b2a 0x1764490477d87ee 0x1f7e3ef8198942b)))) (q (q (q (w 0x1c9a50bc973198d 0x5f250cc3c90a96 0x7b2510c7d90eca 0x2ed42e64a339c7a) (w 0x19dc5ca87e51ca6 0x28fc38a4a378cf2 0xae472a88190046 0x28dc0368835118a)) (q (w 0x219c00b86af190e 0x13b426588f909ba 0x145c37f86a309e2 0x286439383c91636) (w 0x7cc1254a3b9bbe 0x9cc065832107f6 0x179c2f48b510082 0x3b4431d86b30d72))) (q (q (w 0x202441087fd0332 0x17643e887d31492 0x28ec0e246b38872 0x129431a84390d66) (w 0x241c273891d11f2 0x145c37f860509da 0x5c3578c87177e 0xf246ef8b1b0996)) (q (w 0x3bfa359ca190e4e 0x22c413082b9021e 0x20d403b8819118a 0x23e426e886700da) (w 0x2efc28b86ff0d46 0x321c51b84cb1636 0x1c9c50c80170d5e 0x1acc49183c91bbe)))))))) (q (q (q (q (q (w 0x98477f82b88fa3 0x42323e9ce111bde 0x1f5415081c50482 0x7e46e7879b1412) (w 0x43c46c87d3118a 0x247447c84a50e32 0x1a8c4a4835709e2 0x2f2438888e90dfe)) (q (w 0x2efc28b8b8109da 0x132c2f084d11636 0x5c3578c87146e 0xf246ef87271432) (w 0x13c63e886b31246 0x9041ca82fb0869 0xfec0cc84331c7e 0x294c4fa8a4907f2))) (q (q (w 0x22c41eb813f0eba 0x1c4447487d109e2 0x2e0435989231792 0x139c2768517120e) (w 0x1c6448e85e1177e 0x5c3578c87146e 0x134425287271432 0x132c47c84dd10ce)) (q (w 0xf246ef8b1b0a02 0x258c35642fb8346 0x190a1fcc71900ee 0xfdc1fc88b1021e) (w 0x3fe43708531024a 0x68c17d8bb31086 0x5c3578c87146e 0x2c6c25287271432)))) (q (q (q (w 0x132c47c84dd10ce 0xb217dc3c91bbe 0x2c6c17d8c71190a 0x5c3578c870996) (w 0x377c3938a190792 0xbee6df88c4805b 0x41c46c8b150012 0x1584302891d021e)) (q (w 0x1e9c1fb8a370f16 0x1abc6438c850fca 0x1c0c1ab8ddf002e 0xf2401685cd0a42) (w 0x221fcca190e4e 0x32143f284358f16 0x1abc6438a370b9a 0x28641e48ddf002e))) (q (q (w 0x1e0c278c02d0e4e 0x1584313810906e2 0x32143f287a716a6 0x174c09283f903ba) (w 0x35242e685210e06 0x5c3578c87005a 0xf246ef87271432 0x1ac16e8eda8a03)) (q (w 0x2c540f58f57118a 0x77428088d906fa 0x4941ab8b5307f2 0x174c1f985210e06) (w 0x189c302891d1a92 0x1f943d383f70ac2 0x5c3578c87190a 0xb42e68ddf0e4e))))) (q (q (q (w 0x7721fcca190792 0x7ac1bc8a8b0146 0xb5c0524379816a 0xde41be81ed1f2e) (w 0x3dc0ee4379816a 0x1b940f582e30146 0x772280c0b50e06 0x14041bc8377021e)) (q (w 0x329c24f80b509e2 0x2c441fc814507ea 0x1f943c585d31a92 0x15843138a37190a) (w 0x1abc643802d0b9a 0x1c9c50c83c9002e 0x49464543799bbe 0x26c0ee82e303d6))) (q (w 0x127c05a83790132 0xfe41fa8145194e 0x2c442b087e50c4e 0x174c2e68d49190a) (w 0x28646438a37005a 0x377c39380170d5e 0x26c02c40178792 0xb62268b6919c2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(11,129),(13,109412682498185),(15,1035927981128999055),(16,1071983720074961031),(20,129204898619563),(22,71939166877837254370361483),(24,9150620989088540393569),(25,133605495619790),(26,72846562074686396581355654),(45,28186771518),(47,72845455256518530608226440),(57,66524144861216),(66,23575750664013640577925126),(70,86871888756769),(71,1040445877024596103),(84,16107962497),(85,39881586512057760564886543915408810046),(86,132505044336841),(88,74961887142613322904313953),(96,4543774787472882811956385713053832),(99,28110329535413350150782982),(102,28110587807869520008265734),(104,544757697290793403921059741836),(105,134702188167317),(109,619035913590084008211354206364),(112,9224466514930870706315),(118,1441283825912373280),(121,113252852031503),(138,123705863839768),(145,10589007621188019937312),(160,1824007880823758854),(161,7464516063426319077055730043969607),(163,71949292918674638538341911374657224735),(165,8855473083357954695207),(167,1288063580436160538),(172,8043708236831950323793),(173,131957301944492),(176,990912328102273183),(179,7490215850328657715346),(180,1288063580436160526),(181,557139818393957665187208216715),(182,123709286916303),(183,27717009470),(186,576494840922431538),(187,12987084341976047943712),(188,12987084341976316444704),(190,10551816850933027127310),(191,1288063580369010702),(194,544755278406032920444406988938),(197,8301958174457740894356),(199,4746638506656493238599231621021722),(200,136905574064312),(201,1558296054712647706),(202,1558296054712647754),(203,12987084341976316379168),(204,1558295504352788506),(205,8966158071747785162956),(207,619041052373507220360624717962),(210,8264843959342521901081),(211,10552519481752519049263),(214,1008893188151312417),(221,4868288383326301830103629057163326),(223,1008893188419747873),(226,1504246261309063182),(242,222104838832168),(248,85772108693537),(249,31131758528153741401669642),(253,8855274904080005603375),(257,6126015639875800311292665824362536),(262,1504246261309030414),(279,8302021240249109840075),(287,39549198338896395907497043047157465222),(292,32340684347767820887670790),(293,17531121683048928624328710),(294,32038452888361113923944458),(301,1504245711217672206),(310,4722636725237714247694),(317,576494839311622158),(322,1080961228623446157),(323,1121528813870252205),(326,10201014327),(340,100067437764751),(342,1771099121151472033806),(343,4722618710839204765710),(346,4722803382616941117472),(361,33851841631294956146851856),(370,2292152473086569424125321831251997),(371,1288061931168718877),(372,8523224525001234464906),(375,17833685210871661313736710),(378,136355885252797),(381,936862534161489966),(382,614091106047884545611942690984),(385,828762948898177171),(396,7969939295831846011032),(403,4422075381112613579962085317804063),(405,103916131229862),(406,8966135553747634798738),(411,66498742218954119836795020),(417,123709018079385),(447,136351858475160),(448,4722911482202137542712),(449,136351858401432),(455,1414163272303001642),(456,1414163272303001626),(457,1414163272302936090),(458,1414162721943142426),(479,2250764014361208225820),(483,16106528815),(490,747786512751789650465547075598),(491,10551947470165694996494),(497,1013428677374058641),(502,220457719136328),(512,28992077886),(516,27918336062),(521,123155504037921),(532,10536337424),(534,977373488317800582),(535,4827795385799951014028830745903258),(538,1071971074416197770),(541,1071983718934585510),(547,386275980170928322209798029338),(548,9261387053816064991401),(553,79170139054095),(554,981899631557959818),(557,28723642430),(572,28455206974),(574,72845898136035275971076235),(578,12322906976431257542726),(579,576493191252230170),(580,576494839311622170),(581,1504253408134668358),(582,837755302798901281),(585,569514986882342018429739950214),(600,34155733450810477590773809),(601,16107184249),(603,62871558931738411075223692),(604,4722803380417380991008),(611,1085496166949920910),(618,132505379938449),(621,9187564047073665196177),(624,1008923428546789520),(629,38689205305894382006951965),(641,38689869460746876463071270),(642,50180425800181940729301195231133532202),(643,112443752355270242096021554),(647,1950092725659623438),(654,136355885498585),(657,4722888963654916128830),(667,1837521980254421017),(668,36574175471427282584936465),(669,12987052816778052313120),(672,53330005327897),(680,14564294809),(682,990912328840593562),(683,1085491220019675289),(684,136903761952921),(688,1121529363693281496),(689,576493191117930525),(692,3579082725449796026397),(693,576493741612089370),(694,1090001967412625594),(695,4464548963385447268384),(699,4464548965584470523936),(719,4722848401019082522671),(721,123160135155868),(722,8781582533070666449035),(725,1094498419342008529),(726,34155733486838173420224543),(727,316941969902744236751417761818),(728,10671595665),(729,4722645732437975711782),(730,4722830383871055749134),(733,4722803382616404246560),(734,576493741612023834),(735,576493740806627345),(736,576491541783371793),(737,9187577545776375971992),(738,12765845015779298992207),(739,11806492730052850343968),(740,1121523314097250473),(762,827016490425324027076103684110),(763,127008761045127),(764,104580717400720314808893531),(774,36573880323514957748928556),(776,4722722301327215681553),(777,7140022271288023457899419850735648),(778,33853797224871843798024232),(779,36271648864101102147436584),(782,1085496168560730313),(788,1085495617529675945),(790,8966131050149752463564),(793,74962256325246109491724454),(795,616566986126455306714852278446),(803,596759038619039029267589882026),(804,544997681010171936),(805,1085496168560328873),(806,1121523315976298665),(810,109412029908202684592807978),(817,110016271317445334008168491),(820,467996347579388811331085910150),(839,316949224232501751111597096992),(848,1499160),(850,86445058993852979754565663),(851,75264524673638461141811372),(854,10551893428619433992209),(862,16175194158),(864,2066283061724913590286),(869,62126433886240),(875,4722884429816101527578),(877,1666466566462398514),(885,16779190318),(887,911162559004888571988586995760),(888,8781708649257690849419),(890,37222197420689303460929253647274082444),(894,131957033476281),(907,316931390621118381545301950489),(909,614090803520804295285504720952),(910,18740084387141758124023822),(919,213856219643910),(920,9187573055923462799541),(921,216055242899462),(922,218254266155014),(923,213308745809960),(924,222652312666118),(925,224851335921670),(926,224853617901608),(927,10552519480646496944159),(928,9187577558973267247304),(929,3514655),(930,3547451),(931,136904298856608),(932,123155906789409),(933,3514641),(937,3514649),(938,3547417),(939,85771571437601),(940,708167595791243862386629935135),(941,3383583),(945,136905573728409),(946,3547423),(947,216057524879400),(948,16175161563),(949,220455571390504),(950,871584748658467005222938746912),(951,4722911475605067776056),(952,15973703867),(953,50180425800181033961131493015947657256),(956,3186987),(958,12323321301549594304543),(959,316931390621086864594985861152),(960,510087517066062512721049681951),(962,38689426536200734379425806),(963,708167596529302829295919693855),(964,2596428235151315378489095767769102),(965,130855844044935),(966,3186995),(967,34156139369260888915304480),(968,34456525915544701768908806),(969,7504788693721075031186426613301288),(970,72544330885527006025695386),(971,5050894460773731803735195015110694),(972,576491541783379985),(975,3547447),(976,3383611),(977,136349642858551),(978,10551816859179431485457),(980,13872496542762679066649),(981,9150666050926625685601),(982,38689795628726339617931296),(984,2170445636063934506370168323784718),(985,1013428676904296593),(987,2892097),(988,3547457),(989,218258695880776),(990,3099395317538511470598),(991,38690090848697359413002288),(992,9187518994034289942662),(993,4722776344524556075039),(994,1013428677374484683),(995,224306009833544),(998,3187019),(999,3383631),(1002,3481935),(1003,3514703),(1006,10551893428620440633375),(1007,1292583126337929242),(1008,1121528812863414441),(1009,3514715),(1010,8486515705333084176584),(1011,3431499767861029175324),(1013,9187568552323835166900),(1015,38688983814330319892619278),(1016,34155991763780352463994912),(1017,614091106047884545614090428616),(1019,614091106047884545614090436808),(1021,8855419053355559501905),(1022,3449191),(1023,1914089222441615402),(1024,31131869213123432084135950),(1025,111610229284998),(1027,788217906391629969),(1028,3416427),(1029,3481963),(1030,986391685037899935),(1034,12483764403),(1037,1071960626908471438),(1038,1099011914909556914),(1040,3416435),(1041,3449203),(1045,96718788214908819870056477),(1047,1585320401054597151),(1048,127007486197902),(1051,27717009467),(1052,596758434119136656263451410584),(1053,619045284278066757803490033863),(1054,75566756128543769313755309),(1055,8486322008206566809616),(1056,1040450275071090826),(1057,9187568552323835429075),(1058,1053937981860438171),(1059,66496823744058005491163275),(1060,9224214308953087246490),(1062,38689795547646150008102929),(1064,131953073455153),(1078,1103483625746530456),(1085,1040432681274703918),(1086,792351447360810974626846310432),(1101,1121515066753458342),(1113,316941969902793786245742288927),(1114,9224362949183415115915),(1115,1040451924338524299),(1116,2596301951665712072298424552267790),(1117,8781587041621451587723),(1118,1396149973036613657),(1119,8486511180284925698087),(1120,8781587041620981850251),(1121,792356585258758943290813710368),(1146,127008761307302),(1164,576494841190809632),(1175,133605361385670),(1176,8264925050529462878257),(1177,16779108398),(1178,14832836817),(1179,1071970524325290126),(1180,11142342353119804121105),(1181,1013430876934234265),(1182,8892402623948336267424),(1183,2629919),(1184,1117024661197414432),(1185,9150621011627119288416),(1186,9150621011629736509529),(1187,4462635249165255837419295248351370),(1188,9187564034978970435768),(1189,1288079525166710815),(1190,6420237140058287759494),(1191,1058459725644292241),(1192,12322785372643577421855),(1193,106390194929469433955590176),(1194,136904768544952),(1195,981868287690743863),(1196,619036215231220577464826839179),(1197,3383599),(1198,12215238719),(1199,2892063),(1200,53330340937759),(1202,3088695),(1203,86440483764441098257408014),(1204,1085463729074946190),(1205,8929061901823307538601),(1206,18740121303150102703235086),(1207,8855148803293056737310),(1208,3099395317540793450536),(1209,3481959),(1210,9187564043223428407462),(1211,75566497644411818020651146),(1212,74962256325246109491986630),(1213,1121529912979316941),(1214,8781708638810920853643),(1215,75566829690313692826280070),(1216,8781627576767011668110),(1217,1071971074416164999),(1218,10589007612393806233632),(1219,116562259992721),(1220,954876934080757899),(1221,1121528813870252208),(1222,4021867640762111950892),(1223,4021867631414115401768),(1224,1058448728514674830),(1225,91277699689437103546294314),(1226,1441214006924009504),(1227,9664602161),(1228,12359895043470191624224),(1229,1080949679992578107),(1230,12483739711),(1231,1121529362753642697),(1232,9187564045425672847533),(1233,36271648864101102483046444),(1234,10604478497),(1235,1013430327178821832),(1236,123155906691105),(1237,19261292606),(1238,1094477525801844870),(1239,981898531575742554),(1240,1396182408629731366),(1241,576494839244472334),(1242,9261351006325603614859),(1243,9224489063168194584754),(1244,1130536013192077488),(1245,8892402616801443791046),(1246,9187564047074940698790),(1247,10551974489564368805902),(1248,12214280217),(1249,10469253151),(1250,1058448728715944075),(1251,1044962122311065775),(1252,136904768422041),(1253,15973834971),(1254,75566793008506823998259370),(1255,111230030769542853118722102),(1256,16778911919),(1257,932341340871843994),(1258,716152614698401838),(1259,62871780292669494613074056),(1260,11806492700915725107232),(1261,616566985868164852638689968280),(1262,3514721),(1263,1071953480082743435),(1264,38689574240771459292577806),(1265,1085491219751575712),(1266,1058448728514699406),(1267,3449143),(1268,4722848400468722704410),(1269,8781492448434943303819),(1270,120407060603014),(1271,7637740269920173834383),(1272,1126002723462135955),(1273,589330188904001236782330003594),(1274,3416379),(1275,707150362641645626),(1276,102814874558598),(1277,716158662817759366),(1278,1013431426891784399),(1279,127007553347786),(1280,123709823385753),(1281,75264561576132710787383496),(1282,1058448728716075162),(1283,932347939015483531),(1284,3481903),(1285,1040455772025512102),(1286,72543814259587258091184289),(1287,67705712620638843091812430),(1288,1396217593471623206),(1289,8302030247448095752349),(1290,9150638968851158327395),(1291,15680250435441118732358),(1293,1292567181607190566),(1294,2547999),(1295,16040878255),(1296,12359597770156563185678),(1297,3547439),(1298,16779108527),(1299,1121530459983323305),(1300,1117015865104793657),(1301,932333094467510411),(1302,8781582520977380950175),(1303,213310893555784),(1304,75264561576121164908560528),(1305,8892389088408227872910),(1306,788217906391629963),(1308,9224214307852367683723),(1311,842269349062525062),(1312,102815008776326),(1314,1085487920612253835),(1316,3416411),(1317,316941969755170284161741348890),(1318,136904835915888),(1319,118761350373577),(1320,2744607),(1323,136905573990457),(1324,121508719665298),(1325,589322330480304826479157575814),(1326,1044962120432017583),(1327,1040432130981970062),(1330,8302030248547204735129),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,8634085096041432768608),(1334,8265123215508995563547),(1335,8781492448984833335435),(1339,8486340030308973068315),(1341,8892402621749917253808),(1342,3481969),(1343,131957301846188),(1344,1080987070167130256),(1346,75566645362495540570570894),(1350,113810124980367),(1353,10671440006),(1354,1302666),(1355,1126002723596443802),(1356,15200693611577861406752),(1357,1094498969097773234),(1359,1008925625757204537),(1361,1918659564040838266886),(1362,113643749955256794804297784),(1363,13208332681418425950255),(1364,986376289995858059),(1365,38687840053155602192662542),(1366,71939720181062681064751242),(1367,1302552),(1368,9150639005139001606187),(1369,8523413689381267292294),(1370,9261287961978067312778),(1371,132505379938511),(1372,134704671662278),(1373,1053957225595887754),(1374,9224444022773874122891),(1375,1058466322848465038),(1376,10671505546),(1377,9224444022773874024587),(1378,96718788480622847085379616),(1379,111225640025575111036100625),(1382,1126020316923388051),(1384,8264789916147932979215),(1385,8264852992934283698191),(1386,120960977428627),(1387,1071952929991499918),(1388,11585073225236054728730),(1392,1116992773615460380),(1393,11142342361366476963878),(1395,71333560143779537324466315),(1398,1085491220020134095),(1400,131951059410991),(1401,1076474122610204806),(1402,133605361270938),(1404,75566497788542397917061258),(1405,121510599155912),(1407,133605831172277),(1408,1080963428250878096),(1409,74962293218737005958660296),(1411,15101272268),(1412,136904298930380),(1413,121510196502728),(1414,1121529363693240532),(1416,123709890977992),(1419,932356186829086879),(1421,132506252378321),(1422,87421711687819),(1425,123709555318944),(1426,8966176068551893532811),(1427,1094477526070542490),(1428,123709823721632),(1429,1013397337668722827),(1431,1126033512673812693),(1432,8855450584058294812829),(1433,1058466322915647686),(1434,136905573990569),(1435,6715398548333900587023),(1436,8154384215269987958920),(1437,1116992772810154000),(1438,1126020317460406426),(1439,1094498968359362743),(1443,1126033512673747122),(1444,75566497793053148128592076),(1445,316941969902793790644325449754),(1447,130307833176236),(1451,1013429227197423769),(1452,62480206769723252257225476491618549785),(1454,8892402628897749573840),(1458,16309403835),(1459,932341341543014542),(1460,1071971074416271499),(1461,16779190503),(1462,986376289995956366),(1464,98967926169768),(1465,1085494518957400233),(1466,6863017558368784269427),(1468,1035925232752582790),(1469,16309403883),(1470,16309379279),(1471,16779141327),(1472,9187577559523492823249),(1477,14497235079),(1479,1071971074416656519),(1480,16779141351),(1481,1950092727203282982),(1482,1035946675645563080),(1483,1121523865061089449),(1484,9187577558973267321032),(1485,136904298954960),(1487,8486331036855090659496),(1490,130307229155533),(1491,13208413754460270772294),(1493,16309379303),(1494,73148793777319922036564137),(1495,9224493566767821938869),(1496,8781690634858376061063),(1497,1121530463808970968),(1499,1080992019110232231),(1501,9224489063168194805970),(1502,16309428459),(1503,9187514500330804592840),(1504,16779190507),(1505,986403780672577675),(1511,8670983144970466771151),(1512,127008090243279),(1515,86441110967250403264249873),(1519,71939720325196013834436806),(1521,8892402628897749467340),(1522,13577380161132188794897),(1523,9187573055923462799573),(1524,12282224778),(1525,123708816728209),(1526,1053937981860438159),(1528,16779108559),(1532,133605428519114),(1533,12282118282),(1534,1499274),(1536,9187573055923462873301),(1537,16779190479),(1538,9187559539076595622088),(1540,74962182403131582148640877),(1544,8781442908838840983698),(1546,1666466560019808338),(1549,10403004550),(1550,120407194820742),(1551,123709823819936),(1555,4132561606655254822952),(1557,1089990971088339142),(1558,1089998118048170185),(1559,8892402627248079315142),(1560,132506655146185),(1561,15973834939),(1563,1085498367919333575),(1564,1071983720075288711),(1566,1121529913046163637),(1568,9224489063168194846930),(1570,1085496717980950733),(1571,62871706699349633019265160),(1572,70729798237272470224715911),(1573,1630361895557636173),(1574,198465338834984),(1575,133606837903579),(1578,1094503916765421707),(1582,619043166554678859631886024850),(1583,75566792792319196128297106),(1584,747786514375139103323181146126),(1586,9224286370395415986315),(1587,9224218816400803995787),(1588,15200693611577592905760),(1590,1253514),(1591,1085491220020101280),(1592,132506252443808),(1593,133055538405577),(1594,9187564047074537840816),(1595,1657386792259280913),(1596,1094477526137757862),(1597,121510733349021),(1598,15772475611),(1600,11585257898659300130863),(1601,16711885004),(1602,9187568552323835470040),(1603,1121529364297220297),(1606,1094495670428213395),(1608,75264192600716640591069358),(1609,75566792796825545340256426),(1610,9224462037722743783594),(1611,136905439715529),(1612,17531343052985563827470346),(1614,108203104088588605979025455),(1615,1612416766616059942),(1616,1121529912375042229),(1618,1121523315305275561),(1620,75264561576132710451806408),(1621,1085496168560664777),(1623,1126030213669077197),(1624,9224358440085692678298),(1625,9224466514930870706330),(1627,73450729886136926427529384),(1628,1121529913650503881),(1629,932332544577454225),(1630,1121517817747382456),(1631,127558852821199),(1632,932333094467485841),(1633,1058466323519676623),(1634,13651113095330943262770),(1636,1121515068766748853),(1638,9187564044322335940742),(1639,1103511116020621519),(1640,1121530462131069129),(1642,71938761044961835653152902),(1643,1071983719404404943),(1644,1126003273486254227),(1645,1121530463204868153),(1646,85771570913305),(1647,1089990971088298185),(1648,1071971074416402571),(1649,224857711607857),(1650,13208413748962376736809),(1652,9224493566767822184658),(1653,1094495119531794579),(1654,8892402628897749467339),(1655,1121528813870244045),(1656,1058460275534569670),(1657,9187564044874642219212),(1658,8892402627796627038377),(1659,8781582533071002132619),(1660,936862535235256395),(1662,15772278971),(1664,8781690634858376126599),(1665,1089990971155439762),(1666,1040450275071049862),(1667,1121530462130856103),(1668,9150675063626660593871),(1671,130306356682952),(1673,123709018439840),(1676,118761350357193),(1678,1121520014622720153),(1680,72846562326917117336223944),(1681,9261387053816065310918),(1682,1121520016837714127),(1683,134706416525492),(1684,1121523863249158325),(1686,14161100934),(1687,14161338506),(1688,32038674276311596202786826),(1689,75564800543959785588080774),(1690,136351656902713),(1691,9150404803109803728950),(1693,1094503917571096746),(1694,4827792907501651959242183459061898),(1697,1842004685268148230),(1698,1824007878944710662),(1699,123709890822301),(1700,1013428677374443677),(1701,133606837903547),(1702,11806492700365566509081),(1703,1121515067826962569),(1704,1126002723327918234),(1706,8781582535272575656075),(1707,69520872399639044158505094),(1708,8781546491630270398599),(1710,8781695141208057569449),(1711,1013412731167154318),(1712,589330188904001239532652576906),(1713,71032730812578761746538634),(1715,9663946783),(1716,70427603630808318149271692),(1718,932325396946477190),(1719,1040428282691272873),(1720,86441553689108172293513230),(1721,1269903),(1723,936862535503716487),(1724,1071971074416189575),(1725,1094498968963309715),(1726,1896072624640639014),(1727,71939166918371302432096395),(1728,113811198722191),(1729,1121523865061097589),(1730,1103514961828012178),(1732,118760544723082),(1733,9224444022773874532522),(1734,9799065738),(1735,9224218816399797379226),(1736,316931390621136404740642701338),(1738,103915862761628),(1741,12322934001327489499150),(1742,12013617286),(1743,927828394320977935),(1746,71939720181062681064857742),(1747,1008894837888614544),(1749,9224362949183079407755),(1750,576504186167099423),(1751,133605831172274),(1752,12987016787981905813536),(1753,50179614501320403205255507223513284614),(1754,594283158208386356740013293710),(1755,75566792792319196463841419),(1756,1121530461661241528),(1757,62568737280116233275170955),(1758,12483526717),(1760,4722614207239980056601),(1761,71939609680754869359984774),(1765,134156727894235),(1766,87421443195014),(1767,11437499272096421175334),(1768,986402131471908998),(1769,7600896314770914394139),(1770,11806425144171730042905),(1771,8855274911783164182555),(1772,8264843959344266731547),(1773,9224457533572756381866),(1774,56826413423925238221193362),(1776,9224218816400468467851),(1778,1058449279075877039),(1780,1294399),(1781,1085464278964977830),(1782,8892402628897749205164),(1784,8966189605742276296870),(1785,75566239389998634444882090),(1787,1523775),(1788,75566645218362758362513550),(1790,15772115119),(1791,1491007),(1792,1080977169931051089),(1793,119857237205085),(1794,1099011915781652655),(1795,9150287705671201398812),(1796,9150566928848098377817),(1797,8892402627797768110256),(1798,8265123232005697019962),(1801,12550660251),(1802,1121498024323219628),(1804,75566497788544600430035082),(1805,1058473471284396167),(1807,75566645434563579969233071),(1808,16175194339),(1811,6936818044912748806298),(1813,123159933321309),(1814,1013429776415981724),(1816,8781690634856295686279),(1817,1130531065322496166),(1818,123709286916241),(1819,130853696299143),(1820,1085466478122492072),(1821,132503232192687),(1824,75264561576132708304060583),(1826,71939720181063231424790694),(1827,8781704123665549222057),(1828,13577348635934797389872),(1830,1121528814205984944),(1831,1049465722005815506),(1833,1085491220020134100),(1834,16779190447),(1837,599232500292505204447992463560),(1838,13355929156955920621615),(1842,8043694749126906568850),(1843,1058466322915647630),(1844,1013423729169260689),(1845,1085495067505451184),(1847,1117024664621293736),(1849,134704335896755),(1850,1080981022584717456),(1851,72543851202621599353782416),(1852,128648968003659),(1854,12282052742),(1855,1049465171511754958),(1856,1071953480082833547),(1858,1085491218744606873),(1859,8892344068353730928655),(1860,75869024256231153060970662),(1861,1071984816164249742),(1862,9187564047075141615785),(1863,136903292166328),(1864,8781492448984833450123),(1865,9224218816400803971206),(1866,9224385467178196115610),(1867,123709890978009),(1870,134706416558269),(1871,13208386729564038815782),(1872,75566645434559732013809806),(1874,128106460790951),(1875,113259362132049),(1876,7600761199081552486428),(1877,71939831077705953421156518),(1878,16309379247),(1880,8302012228651271651488),(1881,136347026006119),(1882,136354877808745),(1883,720663362090942603),(1884,788217906391654539),(1885,16309403867),(1886,8855450582408893153424),(1887,16322417233370934451429382),(1888,9003105614086855344295),(1889,1121530463808970936),(1890,8265069165717538734161),(1891,932341339932188806),(1892,114363102257287),(1893,100615917387800),(1894,619042563973584676605262274730),(1895,9003105609138784846002),(1896,13355924648408021327914),(1898,71938687118358557056286864),(1899,8892389086209204658342),(1900,128103306305670),(1902,16175161531),(1904,9150679559526753444023),(1905,74962366987671961165291689),(1906,123709890961565),(1908,842273747646120104),(1909,134706416476340),(1910,75264561531089016925388980),(1911,18438258805648117498970122),(1912,4949432886693967323635782427803794),(1913,16779141295),(1914,1013430327245922507),(1918,13872496542763753201720),(1920,133605361385607),(1921,1058466323049701515),(1922,75564763632450092364177562),(1924,1094477526137757831),(1926,15772475579),(1927,8781713157805590405290),(1928,136903225057464),(1929,1103498469489172659),(1930,75566719235055623102406826),(1931,8855148803289835233310),(1932,1126020317459988555),(1933,1040432681274720431),(1934,1040418382992457758),(1936,1121529363692978356),(1937,1396179110363332663),(1938,134706416222343),(1939,133605361016971),(1941,8486430115490425069607),(1942,981870484633411611),(1943,8486484121854260568154),(1944,8265123242997524987979),(1948,711654509138894875),(1951,32342123247850964247633937),(1952,9150620988537844391975),(1954,1085495067438088337),(1955,133606300934298),(1960,11806492700915456532505),(1962,10268852362),(1963,1121498024188821643),(1964,8265069139324829949967),(1966,10603716655),(1967,1121520014622711961),(1968,34155733486838174024327200),(1970,1080965627274182828),(1972,9224457533571481575594),(1973,1076485117055426698),(1974,8855504637145870639246),(1975,6936696433977169379421),(1976,1950125162796302374),(1978,614090803816416128956676489358),(1979,932347937874485393),(1981,1058442681200550027),(1982,1914089222441812010),(1983,8781582520977380950155),(1986,1751932692720738310),(1987,1121530462734844057),(1988,616566986126455307264943587499),(1989,8892402629996791070865),(1990,11806461172968749006865),(1992,1013428677307007121),(1993,1013428674152865937),(1994,123705595469969),(1996,1071953480082833423),(1999,1013430876934668495),(2000,1121528813467697312),(2001,123709823328401),(2002,891425031574052344718489354278),(2004,17833574498879822037737478),(2006,9187564039926302974112),(2007,1121520016233693344),(2008,1121520016233332893),(2009,1823983689688825871),(2010,1085491220019667089),(2011,8892402627797768069296),(2013,619041959399944856455148552331),(2015,1040432681274704047),(2016,614091105900292572028834799814),(2018,1639371844329496620),(2019,9224214307853374275723),(2020,7261399777570449922909246547361830),(2022,8929061902373466005673),(2023,1121520017038999712),(2024,130304208887976),(2025,75564763632450092364177547),(2026,1071953479478657070),(2027,11806492698165737947153),(2028,1747427995192492072),(2029,9187573052623585460403),(2030,1121528813870096557),(2031,1121528812259319953),(2032,5756032695184325312527),(2034,1103503417291497651),(2037,8781492448434943303822),(2040,8855419025868774957083),(2041,1053939631262097546),(2044,1121528813870317752),(2046,8781587041621317828747),(2049,606655908033303576105819775112),(2050,8707655931444491026493),(2054,75263602219316446341030067),(2056,1121529912375025817),(2057,103916399558813),(2058,1117005969499996217),(2059,136901614207129),(2061,9187573055923462537397),(2063,75264598469620858474897608),(2064,7600896314764337471503),(2065,9224466535821725835442),(2067,6125867118507732276264404146053134),(2068,8855491099955487432747),(2070,10603470873),(2072,86871888822305),(2073,6862891436128740794384),(2075,86871619936289),(2076,711654513232846881),(2077,9150512885652569923662),(2079,8892402600856377434251),(2080,6862837345655286128655),(2081,136349643186265),(2088,133606166716623),(2090,1076488419550101714),(2091,10552519497145815138318),(2092,119859249930267),(2093,79167991570447),(2094,1008927827197329617),(2096,515043206896254624415253381260),(2097,8117553796212875042955),(2098,128655343083563),(2105,1085481323207377038),(2106,8781690634856765464745),(2107,75566497793053148128592011),(2108,594281947880267333963476230187),(2110,846779545692618803),(2113,1837511533753065478),(2114,584378731421040985658298343599),(2115,842273747645841542),(2116,74962256293718160435437736),(2117,67705675646060060165398560),(2119,15772377263),(2121,981871590654828571),(2122,828762947891314822),(2123,1089994819513213129),(2124,11544100917),(2126,1076481271919100058),(2127,10201538617),(2129,1071953479747092526),(2130,8855495627750747005067),(2132,1058466873409659027),(2133,1013430326843285711),(2135,323987697690282520023048404599917402964110),(2138,932356186829086862),(2142,74054823978158554413744268),(2143,1499166),(2144,100615783153688),(2145,95659592130575),(2147,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564240 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d60e98e350ba1 0x2f5a0a2ce7f0dfd 0x712171c1c514a2 0x1f7c1eb43799442) (w 0x5bc63443c9827e 0xfe603a817c87af 0x318447085b5118d 0x7e42ec88d489e3)) (q (w 0xf5a280c5eb0bce 0x20ac4464643802e 0x2a62359c01711be 0x1c6600b86e582de) (w 0x1a9639f86a511b9 0x233443a8a6d0e2d 0x5c1f34717802e 0x1bee37d8b9e8e4f))) (q (q (w 0x11e239fc587032d 0x29f4377478394fa 0x1aa2377c47907ae 0x32ca3cdc4cf0cf2) (w 0x112c2c247a78e1a 0x1f4e3ff84788fa3 0x155a3ffce75066d 0x34a22abce851a8e)) (q (w 0x21b438348198662 0x202c23c48358dfe 0xadc00f82b290db 0x235606f8314803f) (w 0x1eca4b1c4bb032d 0x12ac0bb47b38aba 0xd6e1ad87909433 0x155a30ac2270c29)))) (q (q (q (w 0xd047d2455783ae 0xaa615484a08683 0x1f4a510c0930941 0x21141d447d38872) (w 0x388481188458756 0xc240f5870d0cea 0x28de58885ce8613 0xa7c150907903f5)) (q (w 0x1de03b82e283f7 0x86a171c0570945 0x246251dc2bb15ae 0x107c57d4a3d802e) (w 0x160220fc49f0942 0x2e6a0b3c57d02ce 0x152c3f24a43894a 0x1a047874a479736))) (q (q (w 0x29562308c2694a7 0x3a0415d808905d5 0x177c59f4a6184ba 0x97c63c82111a5e) (w 0x37a42044a6384ba 0x1ad44108a71802e 0x329429685c894e7 0x21b6436864094eb)) (q (w 0x190a53cc36111cd 0x15347c84a839bd2 0x240409f88e4950f 0x27141318c5c9513) (w 0xa2e1458b4e9517 0x121a547cb930801 0x1094272448785ee 0x2a462738198884b))))) (q (q (q (q (w 0x9ea45cc3cd1171 0x3e147ec4a99802e 0x5c177848902ea 0xd7403e808105df) (w 0xfa41f58a99076e 0x2a7600b816f0f5e 0x3eea550c3db1161 0x11a46234ac98896)) (q (w 0x2b3e06a8cd89597 0x2ca256dcb3109bd 0x17846b14add839e 0xb6404a80891ade) (w 0x378256fc9e504be 0x20c12d4ae584c6 0x2bae03a82ac95d3 0x2bbe4898d9b11f1))) (q (q (w 0x16a53dc93514f5 0x6cc4264af79afa 0x14ac501484d8e56 0x224426886695fb) (w 0x744ea8d9d1162 0x24a406b83b30522 0xacc158868711f2 0xf141868f21046e)) (q (w 0x21360f68205218e 0x34ca3c7c78f1149 0x134740871f109a 0x79c00e835304ba) (w 0x3bb2426c301069e 0xc3404d834f0602 0x349c513884c960b 0xd3c180830d160a)))) (q (q (q (w 0x3804762484d94ea 0x5a43b08a7d0d2e 0x3a4c71986051162 0x298415e82831252) (w 0x1b43428fbf0fd6 0x5c04d804d003a 0x22404b89a91bd2 0xfc4215900c944f)) (q (w 0xc041868f210c5e 0x37aa53ac34f14c3 0x289c53a8b059c72 0xd3c180830d109a) (w 0x2c12426c25d06a6 0x3c4a513c301218e 0x152c3818fe51cee 0xd4c12e834f144e))) (q (q (w 0x2136044809b109a 0x229253ac6811c3d 0x2c1681b8875035e 0x3f3a535ca6b1211) (w 0x2c3e6a38beb03b2 0x9fe05e827f04d1 0x421a4e6c4691399 0x9745134b138222)) (q (w 0x26f633b89bc962b 0x9ea58cc7111bb5 0x5c0ef8d691b3e 0x40c3a48de9118a) (w 0x19c2a588b10786 0x1a6433c862703da 0x2c5464187210d36 0xc347908b1306a6)))))) (q (q (q (q (q (w 0xa3a58fc301069e 0x1c8434d8b1f0cd6 0x7b412b8c8300ce 0xd3c1868f210c4e) (w 0xd258fcb130602 0x1754095869909ba 0xd60d190310e92 0x217234ccaed177d)) (q (w 0x2e442f8863198a 0x1d409683ad0512 0x9ec244882100da 0x77c6f4801714e2) (w 0xd434c8103006e 0x2c6446286270c4a 0xa2638186d50bc2 0x3f4c144869b0e41))) (q (q (w 0x3bac7f28f130a4a 0xc1768b1f0e06 0x189c0f682571162 0xc3418087eb1e42) (w 0xd4c589834f162a 0x10043b281a68513 0x69e6f4801705be 0xb7e4818cc511fd)) (q (w 0x4cc44a8cc51121 0x4cc47e42df85be 0x122441082df111e 0xb7e6f4801714e2) (w 0x3f9406981a7006a 0xc17687030daa 0x7b412b8b191162 0x23142f08f210c4e)))) (q (q (q (w 0x2c5418683010fd6 0x1c4c1a98b13069e 0x11146cf40358512 0xa3c351847d04f6) (w 0x19ac3a485a309b6 0x320c2a583f300ce 0x95c00b88b1006a 0x2314790862703da)) (q (w 0x1c7c5898b151bd2 0xc341448e890e26 0xd61808353069e 0x19e7f290bd1e25) (w 0xfcc08184db0de9 0x19c381854b1906 0xe8c744803500c6 0x189c0f682890e3e))) (q (q (w 0xc04185830d1e42 0x43c1a98b13069e 0x5c1e8845a806b 0x69e4268b1281a7) (w 0x1c046418e9d1b55 0xa0c0f682370e0e 0x59469981a712b2 0xc180830d0e26)) (q (w 0x2aa0d3c34f1626 0xecc48c40ab8f5a 0x43c6f48289802e 0x2c4c12e82b1057a) (w 0xb7c45043a386a6 0x1c0429986d50156 0x5c11b82d90e0e 0xe8c6338a611bd2))))) (q (q (q (q (w 0x297c15d82b10e3e 0xd3c087835305da 0x69c589825d1252 0x16ea055c035061a) (w 0x213405542df8b1a 0x43c6fe8b051626 0xe8e28b84fe8157 0xe8c73f884d14bd)) (q (w 0x2ac2a587030e0e 0xd3c186825d034e 0x40c462830b1626 0xac411b8a608157) (w 0xc34790884d14be 0xd41a9834f0602 0x40c20d3cb1304ba 0x28c42ea447d8206))) (q (q (w 0x61c032805d1906 0x400a34cc1531a8e 0x1a648188f870abe 0x1bd60d1862b047a) (w 0x2984310869908f9 0xc041868f210dea 0x68c01a810f1626 0x40c5824699869e)) (q (w 0x240234cc10f0d32 0x1bd6455891f0f62 0x229448587b111f5 0x22923d8c6f50fe2) (w 0x1ec404188ab0fe2 0x14ac5e147b19eba 0x1c0c29982b48fe3 0x21360548f5d2116)))) (q (q (q (w 0x23b2147c257051d 0x1c0c299884d056a 0x3d742c38fe5109b 0xd3c34c80ab021e) (w 0x3ba431c0350152 0x61c38181270a3e 0xc0418580670312 0xfd455c87028a3f)) (q (w 0x54c28f80651906 0x18ac311840b10c6 0xc347908b130006 0x14c244ac34f0602) (w 0x38ac4268eeb1a4e 0x1c840548f5d0e26 0x18ac344840b112a 0x43c58980030c46))) (q (q (w 0xd434c80ab0522 0xc34180834f1e42 0x3fc42d68a6c8817 0x1ec416286f48b5b) (w 0x23e47ae80830b5a 0x17c43b88e2b1162 0x3db457845ad8c0a 0x1ec415e828f03be)) (q (w 0x5940238e2b11f2 0x1c7c1d6812d009a 0x181408185ad0c06 0x77e2f18f2104ae) (w 0x77c0a980630a3d 0x218c20581ed14c2 0x2c4c1a98301061a 0x2ac1a7810f006a))))))) (q (q (q (q (q (q (w 0x1e3c45540638d32 0x32a447c85330912 0x79c315867307e6 0x325432e8f0d14c2) (w 0x98c1d6812d00aa 0x2a430280630e22 0x2c4c180830d1e42 0x2ac0878f5d069e)) (q (w 0x23e2031c699006a 0x290c34b40a98fba 0x2a43b08a7d1252 0x12943be40a99eba) (w 0x1d843ea8b9b0a62 0x23ca0efcf5d0fba 0x181405481df058a 0x152c3818eeb1e42))) (q (q (w 0xd405580a99162 0x152c3818fe50d32 0xc34180810f00c6 0xeb2031c017069e) (w 0x1fc42d141df8092 0x1c8434486231fa6 0x152c2358477192a 0x3a7438187011906)) (q (w 0x320c7758702851f 0x1c0a205cdab0b02 0x1a2223bcd030746 0x1c84383847720aa) (w 0xe6c1cb828f0816 0x2ac14880630732 0xc2c1808b13006a 0x39fa28fc34f061a)))) (q (q (q (w 0x102c23b851f1e1a 0xe641cd8397051e 0xd4055829100c6 0xc3418583011626) (w 0x22aa28fc34f0e0e 0x13ac48045ad8d96 0x1f722f8c90d1126 0x23aa091c0170246)) (q (w 0x48c44488ed09d6 0x228a091c0170be2 0x22ac452888305ca 0x147c29987490246) (w 0xa3c20583b31eba 0x18c1cc839b072e 0xd408780ab0522 0xc34180834f1626))) (q (q (w 0xb966d688f28247 0xb92205c0171b59 0xb9600b88b10d96 0x30c34489cd09bd) (w 0x68c4d4805d0e42 0x188c11e823705ca 0x48c7828f210c56 0xe641cd83b30602)) (q (w 0x2ac1488063072e 0xd3c5898035021e 0x68c2e740c3861a 0x18c1cb839b051e) (w 0x152c01a80ab0522 0xd3c1868b130186 0x48c00b80a88247 0xe5c14780c30602))))) (q (q (q (q (w 0xd408780ab0522 0xe6c186834f1626 0x2944574406380c6 0x54c42340a98fba) (w 0x2ae0d187491352 0x17411e82370171 0x1d244d481531e0a 0x3b1448640b98346)) (q (w 0x1a5c49240c39c02 0x17ac2f382970bb2 0x205c3fe8923123a 0xfdc0b7805b04f6) (w 0x5940a98e2a8247 0x22c5788918851f 0x3f942e742e59bd2 0x6461a781910a96))) (q (q (w 0x19c0c081210e05 0x1d244d4815300ba 0x43c5898191160a 0x2e2033c1a3069e) (w 0x3c840c889a90116 0x2c4c1a78301061a 0xe5c0d18063021e 0x178a033c0670736)) (q (w 0x2e647a8831089e 0x29ca090c4891149 0x60645688a714d2 0x1b40c8c27b1161) (w 0x43c6f4801700ce 0x2f0c57e85828733 0xc38981651ba2 0x2ce46418a0289bf)))) (q (q (q (w 0x320c26180c089d7 0x173406044c38a96 0x147c25281228a3f 0x1c0c29886d50302) (w 0x3c8430281030986 0x13ac23b8de9002e 0x64482d88b08247 0x18ac11e84df0246)) (q (w 0xc2c1768a61046e 0x3c8400b80671626 0x37a44628301069e 0x18c67e830d021e) (w 0x2e41cc8035034e 0x18c58983530732 0x2af43ca4035861a 0x19e16283d680c7))) (q (q (w 0x24a2091c25f14a5 0x259c45841818956 0x2baa0d3c8e91132 0x63442d8931035a) (w 0x5c1628696847b 0x130e1b8901a8733 0xc1436f881d1941 0x63455089b2860b)) (q (w 0x13ae06a89d289bf 0x37fa28fc15d17d1 0x37a22f8c8b1021e 0x39122f8c5f1031a) (w 0x1282301c1ed040a 0x23e2234c4a308d2 0x2b3a339cb650cf2 0x23aa34cc9f104fa)))))) (q (q (q (q (q (w 0x22840a78f271a8a 0x5f445846f58be2 0x5c1f387af0eb6 0x1c3456780088efb) (w 0x1a647b58b3e8f1f 0x1c38689f101b2 0x22c42d78ad08d33 0x12944c3816d051e)) (q (w 0x134297877d093a 0x40c4088800900aa 0x2d1c770835706ee 0x23142ef8b9f167e) (w 0x23e4343867f0d06 0xecc34c80170be2 0xf0c424812d03ce 0x43c38681eb061a))) (q (q (w 0x38147608218851f 0xcae0f483390656 0xcac14781530795 0x1a64004830d16ca) (w 0x1eac569479596ca 0x1dfc0f78c7906ea 0x5b457881ad1556 0x5c297849d130e)) (q (w 0x2cfc5a381ed0206 0x9742ef88c50d12 0x240278057164a 0x17c43ca8b270482) (w 0x19cc14783b30d32 0xc345b2832b021e 0x1ddc10147958e1a 0x4b459382410dea)))) (q (q (q (w 0x256c136814f00fe 0x21c43d781af0eb6 0x31e41ab837307ca 0x24162821f0416) (w 0x231447981ed1142 0x1e542f286850d06 0x5c19f85f10656 0xa3c1d98699061a)) (q (w 0x444087867316ca 0x384088878e8407 0x2f2101c70d0406 0x18ac37d402b8056) (w 0xa3e3148e0a84db 0x28420284412169 0x18a633d86aa8657 0x18a2315c03506a9))) (q (q (w 0xdd431546298c4e 0x19e44dd42098412 0x1a664608a5a8ce7 0x1bc237ac67b207d) (w 0x1c3407046f18d02 0x1bee3438a2c81c3 0xc223cac70f0fa1 0x1c4457243098cf6)) (q (w 0x1f463888a748f63 0x35523eec3dd0fb9 0x1cac2e347f18d0e 0x207633c8fb68b8f) (w 0x258a426c3d91325 0xf344b348638e52 0x1e3e070878e912b 0x3572451c7291431))))) (q (q (q (q (w 0x1c9405848ad8d0a 0x1c9645a90768163 0x20f245ac70d12fd 0x1a1c016483d8cea) (w 0x24060ed8a86805b 0x2b8a415c3cd1055 0x17c4813490387a2 0x1c761ee871c924b)) (q (w 0x1e1a3acc3dd0eb1 0xfc480f4787831a 0x1f0e1e687c292b3 0x191a459c72d1165) (w 0xf744b646478cf6 0x258e34389f287bb 0x2b2245cc1a91171 0x188413649678cfe))) (q (q (w 0x1a66001869884db 0x1dfa391c7230f7d 0x1cac43e477f87a2 0xf6e1ed81688e57) (w 0x2a2a3dfc3f115b5 0x1cb4347487d800e 0x111e1e684468d1f 0x10ba331c2730cc5)) (q (w 0x12cc38d442f8d02 0x51e1e781468967 0xb92287c3d30a1d 0x14b47c842e5802e) (w 0x1334049849d03a6 0xfa600b83e88e37 0xf4c0b4875b0f5e 0x17fc2968b9687a7)))) (q (q (q (w 0xada2ffc6230416 0x2c2311c25f0d02 0x1c3c0cf40b18dd2 0x1cb61ec8784833f) (w 0x1eb23c2c1eb0fd5 0x19dc31b47298e52 0x1eb61f987be8c6f 0x10ba3dfc71110f9)) (q (w 0x1ba4259442f84be 0xb9604c82e48967 0x23123f5c5331e01 0xfac4ca82bd0df6) (w 0x25b60b28fc690fb 0x3e624bfc3611139 0x261c6bc4993857a 0x24dc687849e9367))) (q (q (w 0x273635f85309377 0x6640ca812d1edd 0x114e22988b093e7 0x2bda50cc70b1449) (w 0x243e484890f14d6 0x28b602680511961 0x3dfa40ac8150d9d 0x1b7441d4a318d0e)) (q (w 0x40e40d288749077 0x282e1088a0a834b 0x24b444087a911b1 0x17e44834a439226) (w 0x21bc1b688e68bf3 0x85c115864a94a7 0x22b411b8d6e94c3 0x22b62f98706846f)))))))) (q (q (q (q (q (q (q (w 0x1b4a12ac255003d 0x29a188c4fb0622 0x5f227dc005000e 0x39e448349ab9356) (w 0x23e44948aef14d3 0x29d618e879094e7 0x2462543c34b0692 0x25fc4574a8b9bd2)) (q (w 0x29e653c88c692ff 0x2a864698361124d 0x22ac42783630a71 0x229c44e88af10d6) (w 0xb444274539914a 0x26140be4aab9156 0x2ae61688918930b 0x2742564cf591149))) (q (q (w 0x27bc15d4acf8e1a 0x1a5c25588f893df 0x367413089ee95a3 0x27be78d821101ea) (w 0x19463288fd10cb5 0x133438d8eb11f21 0x75400d465b9c5a 0x348200dc0bf017a)) (q (w 0x216a28dc51b126a 0x6f63ab888d037a 0x1c1a3abc06d04b5 0x12ac4724ad39612) (w 0x18a616d862895b7 0x2e2c2288c1b0b01 0x2462228cbf909ee 0x9bc126485190a2)))) (q (q (q (w 0xe441c78041049b 0x21ac1b688ae95c7 0x2ba60878eca95cb 0xffc55b8ffd0159) (w 0xb640f64aef8cf2 0x55c74a42d585aa 0x3ec426c8b0e95ef 0x3e8c3d98afa95fb)) (q (w 0x1eb2589ce691f22 0x2c1c2668e3509ba 0x7723d6cbeb1a26 0x152c4d34b158206) (w 0x2c6638f8b5c934f 0x246258fca4914e1 0x146c6424b219556 0x258a28dc61b0cee))) (q (q (w 0x2b144904b258006 0x10e40e24ac591a2 0x2cb60d483ea9653 0x23740998f39110d) (w 0xee44444b399e5a 0x2cfe2af8ff89113 0x2c825a0c2470b79 0x224a590cde9002e)) (q (w 0x2f925a1c8ab0352 0x1446824b45895e 0x2d363c589ff0942 0x4d609a83b90b79) (w 0x12e4754858d02b1 0xdb44344159856a 0x2d4e3578c8696a3 0x117622e84650c75))))) (q (q (q (q (w 0x2d5611482230bd1 0x2d6e33f870f1d41 0x2d7672684731315 0x2d7e0d18c6f1351) (w 0x21a643481c110e9 0x21a40e381b91119 0x238c2ec88e090d3 0x355c0138b2496c3)) (q (w 0x2132013c0a30576 0x105c0634b25848e 0x2dbe33e8df096c7 0x2c425bbc9ad1409) (w 0x132c5784b838f66 0x2db44d44b85899a 0x212a5b6c1a3037a 0x2e1e0d781b30aae))) (q (q (w 0x100c5c4c44f0fe1 0x1e0c34b4b8d9a0a 0x2e4e3418d008f07 0x9fa5cbc0750a1d) (w 0x1d4455427f9fe6 0x2e5c2004b9d90c2 0xf9c15e9004972f 0x2adc7e043e787d6)) (q (w 0x2e8e0018c489743 0x19fc2278ce10cad 0xc04d84929753 0x145c22286728927) (w 0x1625dac5311292 0x2da4222806119c2 0x1ecc51b4bb98116 0x28de0f48b008f67)))) (q (q (q (w 0xb141e886ef0add 0x2c066208b8a8ddf 0x8ee2fe823b0c65 0x173a329cecd0ca5) (w 0x30a5abc5d116ae 0x30c2061c4a51736 0x2f8c1fa841d139a 0x2ecc1fa8cb90cee)) (q (w 0x186c5ae8c8317ce 0x23d435182a8883b 0xaa633b8403197e 0x273647a80231565) (w 0x1c0a5e2c46907e9 0x1c247b44bc7902a 0x13bc36e8bc69793 0x1aa48428264978f))) (q (q (w 0x2f242218667107a 0x99626086790e12 0x20f63138cf50e0d 0x2c6c26b84ef1729) (w 0x293c5ca44d78a96 0x2f260868c1c949f 0x2f2e38584f7167a 0x2f125e6cb1d1525)) (q (w 0x2f442778bc58806 0x205640a870497a7 0x13dc3858bcb02cd 0xfd441d85309797) (w 0x14b441a483b9906 0x100c155896297ab 0x1c47c24bd991ea 0xf361e68169029e)))))) (q (q (q (q (q (w 0xf5a3d6c1d90f59 0x2f6e00b81b305a2 0x37925eecd4d1f51 0x97c34086531e2a) (w 0x3eb458846538e22 0x67a5f0cfa10b26 0xc5a0cfc70f12ce 0x86406b832f0c56)) (q (w 0xc5e7fc8b9f0e06 0x12e42c484a90f8d 0x27744a98537056a 0xda41eb44a988b6) (w 0x5c3cc43d78582 0x254e09c84888f33 0x10cc2c389990389 0x15f24ccc5850b02))) (q (q (w 0x1d6c21987ed0e7e 0x2664096817d06f2 0x15f6232898e86f3 0x1e7c2448389068d) (w 0xa8c6f6473f8802 0x8c00e8990931f 0x266600b84889323 0x324a327c64f1de5)) (q (w 0x107c2e94b9f8e22 0x116e00b845a883f 0x5c2de4be38e86 0x149e37085268b7b) (w 0x258a0e0c1c105bd 0xac216fd0b500ae 0x186c7c44be58482 0x185620a861497cf)))) (q (q (q (w 0x2fae10782110161 0x2fbe15c8ea50941 0x112c20280a10945 0x2fbc3554bf38d02) (w 0x2fd625f8cf097df 0x1f545fbc01708f1 0xa0c6f94485890a 0x278e4f18d4697ff)) (q (w 0x1224372838902e9 0x19ec5f746e5802e 0x301e2a685cc97df 0xea2605c5950b9d) (w 0x8441598f1b17fe 0x13a435c4bff8d0a 0x204439787bb05e6 0x1a343328c27101e))) (q (q (w 0xfc0098277044e 0x3a7c15085b30822 0x11e44b984011446 0x21b423084091042) (w 0x2dec495403f8bb2 0x394c2778a4e84ef 0x2bba179caed0b9a 0x3b3c54d446187e2)) (q (w 0x3a0223cc5210a2a 0x5c0b744e98422 0x14862d5803282df 0x24aa2d5c68319ad) (w 0x32c35c466596de 0x16242c58a2e8197 0x320c5e383f48b13 0xfd41ff8a208d1b))))) (q (q (q (q (w 0x36bc49547bb930e 0x20465de892a901f 0x122413d81312081 0x3ec213dc27b1fc2) (w 0x24aa244c59b1636 0xb1c400459b8e1a 0x1c3603a8929123a 0x1282400cd4b1255)) (q (w 0x2a6e0368d9f0cf2 0x127a2b6c6af0ad9 0x24aa577c6790996 0x10845d046d38da6) (w 0x2732318c63107e2 0x2eac49549cd8522 0x1b36366892a96df 0x24125bdc15f1469))) (q (q (w 0x278600b892113c2 0x1a044f28df903d9 0x2e8612f87111aa2 0x1f4c25284af1811) (w 0x5c490890513c2 0x25fc5558a829243 0x4a428e833c93c3 0x266c5a189188253)) (q (w 0x3e8a28ec01711ca 0x15347c887b30066 0xa1c39881ec8f67 0x2340d187b2850f) (w 0x26aa398c7492062 0x1e0a3d9c0170106 0x6bc4254783802e 0x6cc4354919909e)))) (q (q (q (w 0x2b8a0e1c9190386 0x246611282f706b2 0x418a4d5c2d71dad 0x2a3a541c44d18f6) (w 0xf6424382f70532 0x1e479543d9802e 0x13dc4954a8f907e 0x1c2e385892a89ef)) (q (w 0x24aa36fc6df1255 0x1b4449546cf8d9e 0x1c26384892a8da3 0x1b8a2eec5dd1255) (w 0x26b449546e38d5e 0x178e35785e2935b 0x24aa364c6c91255 0x1b1c49546c58d8a))) (q (q (w 0x1aee35d892a8d8f 0xfaa35fc6bf1255 0x5c1f243eb802e 0xc56357831487cb) (w 0x5da27fc6af09fd 0x5c0bc4177802e 0x1bde00b86f682f3 0x24aa379c0170de5)) (q (w 0x13cc49544ef89de 0x13d627a892a89e7 0x24aa27ec4fd1255 0x5c34a46c38d86) (w 0x1a4600b86908d2b 0x65a349c0170d25 0x1abc38a4197802e 0xc36186892a8e2b))))))) (q (q (q (q (q (q (w 0x24aa36ec6dd1255 0x5c34b430f861e 0x276600b89d88d2f 0x24aa157c017055d) (w 0x1abc2f04ae395ea 0x2a9600b8aa48bc3 0xad257ac6af1619 0x2eec49542b5802e)) (q (w 0x2d965b2892a961b 0x292a0bac01702e9 0x5c5a54a4b802e 0x25ee4bd892a9697) (w 0x24aa5d5c6af1855 0x5c1c04bbb9802 0x100600b84008703 0x102202dc01700b5))) (q (q (w 0x2cbc4954409802e 0x2d1e5a3892a965f 0x30b25dec6af1909 0x24bc4954c018d5e) (w 0x30263578c96925f 0x24aa606c6af18e5 0x33ac4954c0f996e 0x305e3578cde9827)) (q (w 0x267a41bc017106d 0x2df4495499f8d5e 0x306600b8d4c96fb 0x24aa60dcc8d1255) (w 0x2bfc495432d865a 0x12e600b84b895ff 0x32a260ec0171b81 0x30f44954c218d5e)))) (q (q (q (w 0x30963578db69847 0x140a2b0c6af0ac1 0x1abc7204503802e 0x148e00b85229853) (w 0x24aa4dbc9b71255 0x3b844954c2b9c0a 0x158e00b8562985b 0x24aa61acebb1255)) (q (w 0x372c4954c3b9e02 0x16ee00b85ba987b 0x24aa2d7c0170b5d 0x31e44954c3f9e12) (w 0x310e771892a9883 0x24aa623c6af1e49 0x5c2b54c499e4e 0x314600b8f508ad7))) (q (q (w 0x167a629cf471255 0x2ebc495459f802e 0x315e69d892a975f 0x16d22d9c0170b65) (w 0x5c7eb45b5802e 0x16fe00b85be98b3 0x18422e0c0170b81 0x5c3094611802e)) (q (w 0x1b5e00b86d68c27 0x24aa62dc6af1a11 0x5c3b64c5d9d5a 0x1dbe00b876e8edb) (w 0x6ea3c0c0170f01 0x3b0449541bb802e 0x318e3578fcc98c3 0x24aa633c6af212d))))) (q (q (q (q (w 0x5c3d5495992b2 0x31a66bd892a8f57 0x24aa3bfc0170efd 0x5c3e1462d8c5a) (w 0xc600b80308f87 0x24aa5d6c6af1759 0x5c39640338066 0x230e00b88c28e5b)) (q (w 0x24aa223c017088d 0x3844954bf997f2 0x22d645a892a81c3 0x24aa0a3c017028d) (w 0x5c193419b8336 0x280e3578a02864f 0x1e22635cfdb1255 0x1abc4214789802e))) (q (q (w 0x1e1635787849087 0x25aa593cb271255 0x1abc280496b8d5e 0x31ce3578c928a03) (w 0x396a278c01709e1 0x1abc6c24c798d5e 0x2b7e3578ade98ff 0x24aa45cc0171171)) (q (w 0x5c2434a6394c6 0x20ae00b882a890f 0x21b23f7c0170fdd 0x1e9c495486d802e) (w 0x1f4e00b87d28f4f 0x1efa184c3091255 0x5c26f47bf8d5e 0x48600b812089bf)))) (q (q (q (w 0x24aa101c2031255 0x286449544c38986 0x32163578f209433 0x21f223bc6af08ed) (w 0x1e3c495487d802e 0x64600b81908f1f 0x243a62fc6af18bd 0x2e2487c0170d5e)) (q (w 0x1abc1d140b98d5e 0xc16182892a8747 0x2612643cce91255 0x2b3c4954985802e) (w 0x56600b8158959f 0x2cb2228c4511255 0x5c4284b2d802e 0x4d600b813490a3))) (q (q (w 0x2d1255cc0171571 0x5c4f44b45802e 0x2a2e00b8a8a93d3 0x24aa3f5c7eb1255) (w 0xc444954c5598aa 0x2b4600b8ad08623 0x24aa562c0171589 0x5c1eb4bcb9796)) (q (w 0x2e5e00b8b9687af 0x2d0228dc6af0a35 0x313c4954b41802e 0x63e00b818e989f) (w 0x24aa033c01700cd 0x1abc5cf483b9076 0x1bbe00b86ee973f 0x24aa254c0170951)))))) (q (q (q (q (q (w 0x205449544d789ae 0x2f4e5e9892a902b 0x24aa5e3cbc71255 0x1abc18b4b7796ee) (w 0x2f7600b8bdc862f 0x23521f3c01707cd 0x107449548d58d5e 0x2c06580892a883b)) (q (w 0x1cfa132c2651255 0x5c1bc473f802e 0x254e00b895286f3 0x702644c0171b21) (w 0x414449541c1802e 0xfe00b803e9917 0x24aa179c2f31255 0x1484495447988f2))) (q (q (w 0x1a36346892a8a43 0x4a200bc01704f5 0xa1c49541298d5e 0xa1e398892a84f7) (w 0x3e8a357d0111255 0x266c47247319706 0x266e0d186429257 0xd2c5c1c9e700b5)) (q (w 0x323e75e84fe991b 0x244a649d0431225 0x13dc70c4c958b76 0x1be637c8baa992f) (w 0x220264dc35f0e31 0xaf451e4ca19392 0x234a651cdff0346 0x279c1a588531572)))) (q (q (q (w 0x328c15881ef00b6 0x37fc3348b1d1caa 0xbb451a81a3012e 0x9741d683b30762) (w 0x4347098a95021e 0x28d40d18a3c8563 0xaf4709810f1bfe 0x2a54158871f1d22)) (q (w 0x323408788d88cd3 0x19a41d983a705da 0x1c7c15d8dff03de 0x97404b810f0562) (w 0x28ea158ce13152a 0x1a04001809704c2 0x38d42908c1e8cd3 0xdc22380bb05ee))) (q (q (w 0x196c0968ad7057a 0x11c02989df1c5a 0x22340488aa9100e 0x33741af81c70012) (w 0xac424688810372 0x43407e81070346 0x111c75c8a94888f 0x1bea223c1a30d0a)) (q (w 0x28c418800900ae 0xf3c5c18348891b 0x28d237dc1ef0cb7 0xaec15e80531336) (w 0x25c34286fb1d02 0x1a147ba46fb879e 0x266e69a8642911b 0x273c2b18bcd1109))))) (q (q (q (q (w 0x43c00182b1118e 0x205c1468a350346 0x43c4ce816f0c86 0x3f451a81a30562) (w 0xbdc64645638c0a 0x7bc1e780fd10de 0x1a1437d85fd06be 0x14c2b149cf8562)) (q (w 0x3a0415d88f5057a 0x186c5c1834b03de 0x21bc04b89cf05ee 0x1a141af8d350012) (w 0x267407e81070bee 0x2204bc2b1021e 0x41c2fb80970df6 0x2fdc2ec8f7c812f))) (q (q (w 0x17c447788f10ac7 0x1f4c797863c8df7 0x25724e7cbf71016 0x25766f482b1021e) (w 0x90432e85f1139d 0x28ee2ec891c939f 0x37dc5fb880b0c7a 0x90432e89cf0e26)) (q (w 0x197412086450df6 0x273e63c8b948df7 0x1bee32286fb1245 0x3f4434f889b2111) (w 0x282c5d682b90a5a 0x178c38f8211138e 0x19141408267009e 0x2b5e32289229573)))) (q (q (q (w 0x2f9a5c1c0e70311 0x2f3638f89bd0546 0x263e38f898f0bf9 0x24b417b8f710801) (w 0x7bc4ce88e911b2 0x2f344c7869f1d02 0x178c38f866f1572 0x191414082670df6)) (q (w 0x3aac34f85fc84cf 0xd846e7499d8e3e 0x2f9e6af8f309573 0x6c0d1876d1b3e) (w 0x307e0c3818901d2 0x116c2fcc7e30bf1 0x41840f14c799c56 0x323663c81a101fa))) (q (q (w 0x3234603837f1de1 0x24844324c078dc6 0x1734299876f11ee 0x68c69a876d1e62) (w 0x624074801b183e 0x1c4c38f8c07030e 0x202c31f845b13ba 0x25747e888c517ee)) (q (w 0x17f4302861f0d3e 0x1c7c31b8a611b86 0x1bec2f182410cba 0x14c003800315ae) (w 0xe841ce804f0092 0x11cc1f98b4f04ba 0x1914133866f0ce2 0x7bc2d9401b8502))))))))) (q (q (q (q (q (q (q (q (w 0x2f415e869f1c66 0x43c4ae81dd118a 0x97402780490482 0x11cc2e6842d18de) (w 0x178c00d8b73169e 0xfcc001866f0df6 0x191414082670ce2 0x2cfc0938128885b)) (q (w 0x1734637842d06de 0xfcc5a783a1073a 0x2dcc7e8867108e6 0x19bc37d85e30036) (w 0x49e140864504ce 0x1c4c087895d18f1 0xdc42968316885b 0x10b2490cb731a46))) (q (q (w 0x1914133801b024e 0x10b62f8845a824f 0x17cc3b68be71535 0x37b405e82a10c7e) (w 0x2fdc15e8a231016 0x10b44ee85b30802 0x23141e881ef0e3e 0xccc01b83550e26)) (q (w 0x61c0c480e90346 0x2dcc7e88921024e 0x19bc1f784730036 0xe8412e8b4f0ce2) (w 0x1240278267073a 0x90432e800300a6 0x1bec32285e30502 0x33c19e401b95ae)))) (q (q (q (w 0x3a61ce83a106fe 0x49e2e6812918dd 0x39409382b118f1 0x1b8c239871301d2) (w 0xe845fe8bcd07e6 0x1a7c71880091706 0x263c30f8fd10e3e 0x19bc37d85e304d2)) (q (w 0xe745a7867108f6 0x191400d826b074a 0x6c135895d0502 0x23e200dc2810c8a) (w 0x90432e89230fa6 0x6c2cd86451bee 0x6e00d870b120e 0x39626185df0609))) (q (q (w 0x2fda074c16f0f5d 0x17c447f89af142e 0x35c4453412787ee 0x1fbc4484129911e) (w 0x4a42f385d914ce 0x10045fb876512e6 0x4a406781888253 0x2d3c2f8812716be)) (q (w 0xfcc33983f708f6 0x2e3c004809500da 0xe742cd8713074a 0x37b430280a304d6) (w 0x9a4236849f054a 0x6c33884c119c2 0x2f64140871f0c8a 0x9a4389859b0bc6))))) (q (q (q (q (w 0x19c42608ce104d6 0x6c14086450e3e 0x2244281888e8037 0x238c28188e0824f) (w 0xa0400d866e8253 0x299c72e401b8c8a 0x1a52133c8a71152 0x286c0bf428194fa)) (q (w 0x11b63038e9e8543 0x238c4708c9d118d 0x12c625a84b088f7 0x27a225ac8250a0d) (w 0x11d419b44c385ee 0x2b742e8854307ea 0x5360e7814d0b2a 0x1aba1e2c2830789))) (q (q (w 0xbb436745e78abe 0x19160ec8f928c3f 0x5b2337c06d1531 0x284c2e7467189de) (w 0x1bee2ca80328d3f 0x1f4e41e86251069 0x2d5c34f855d1a8d 0x30344e7455d83ae)) (q (w 0x23fe61b8c2e9123 0x5d2490c0750b69 0x263e17b895d879e 0x141a4d7c2531461) (w 0x1cf441288050682 0xd061ac835d0ed6 0x79c33d8251003d 0xf3c1b08718900b)))) (q (q (q (w 0x20961ec84de879f 0x6ae44581ab11f5 0xcb619680d7101d 0x2d7230fc6d50c3d) (w 0xedc3c9488b85ba 0x2ecc19a81ec93d3 0xcd616d82d71ff2 0x1c9a509c0671219)) (q (w 0x1a145d84a1786c2 0x1b8e1f986e29437 0xf9620087b907c9 0x22f646c88bd1101) (w 0x2c2085c10b0011 0x12c42dd4a9b9746 0x12ec16886948963 0x2486163892095af))) (q (q (w 0x2a3256ec1d91815 0x35b44d44b3f81b2 0x2d5e1ab8476969f 0x2d7e3a08d070171) (w 0x262623089890ce5 0x2dce04589870939 0x1d045c7c7ab1225 0x13344c384c90a2e)) (q (w 0x35b4839849d1062 0x2ec6295811101b2 0x2a625d9c09b17f9 0x5b42e94bd98be2) (w 0x14ac5ec81a31352 0x2f9e03688b11762 0x301e0368bd91161 0x302e0d181830119)))))) (q (q (q (q (q (w 0x2ec40268045180e 0x2f9e5f385150a32 0x4445f38bb30149 0x17c45cb4bb39762) (w 0x39ca60fc1c317cf 0x1c1c5db83550c56 0xdb443287031e22 0x20c41ab8c1f1096)) (q (w 0x22c42f881c30c86 0x231457881030a56 0x2ecc839849d216a 0x4fc3ef4bb19762) (w 0x216442a8759027f 0xa2614483ac9767 0x1540e18b971766 0x2bc4004844d00ae))) (q (q (w 0x1c7c3438679118a 0x307e21984e70be2 0x92414a836507d5 0x254c436807f0f5e) (w 0x176454c816f07ae 0x21645d9885f0406 0x2442e844d089e 0x10cc23f85f11096)) (q (w 0x2f4a1b2c4e717ce 0x2baa05cc0b90876 0xdb438c4aeb8586 0xe9c1d9847710ca) (w 0xd444258bb30406 0x2e40f7835315d6 0x3414226805700aa 0x139c23f85f106ca)))) (q (q (q (w 0x307c25081c30866 0x14ac08881031762 0x28f21b2c0d91162 0x4fc4a54a3d8be2) (w 0xecc1d38855027f 0x5b24a5c859147a 0x27cc0c481e10a32 0x6640ca8b390b0e)) (q (w 0x2f720cccb1f09ce 0x5a40a7836900e2 0x10043dc876507d6 0x66443988dd076e) (w 0x70c2f883b3074e 0x1c40e18a8a80e3 0xd4c4a584a10096 0x15415b82bd0576))) (q (q (w 0x307c004844d00ae 0xd9446280d90222 0x2ec421981030386 0x36440184e71162) (w 0x34b2038cbb10222 0x41640a741998222 0x19b41f387af0eb6 0x226c1ba81ed0be2)) (q (w 0x1c7c1d8867906ae 0xdc60b89b6856f 0xe0c7b280bd0472 0x68c2e98b0486cb) (w 0x177c1b282b706d3 0x1a1c3418679091e 0x111404581110e3e 0x154025844f089a))))) (q (q (q (q (w 0xd9603388e4856f 0x145c3a080311425 0x132405c88c5160a 0xaec2668987099e) (w 0x22c42f882b70942 0xd5c081852b0222 0x1c4045834f06a2 0x66402b8bb10332)) (q (w 0x18141cc41999762 0x1eac01a87051512 0x205c41186b914d6 0xbb40b7805b1332) (w 0xaec05c8355118a 0x129429584e70be2 0x243a15bc51709de 0x244448689090c0e))) (q (q (w 0x7bc5db87050062 0xd545af8c5a86ab 0x14ac08885f1056e 0x2c1427785e30a2e) (w 0x13344c384cf0992 0x66408188b10942 0x113c22680710116 0x244a15bcbb100ae)) (q (w 0x11dc28a80310b9a 0x19a1aac1111756 0x2444486887506da 0x1b0c13640318062) (w 0x2662136c7030e0e 0xc432283839672 0x80c27783f504da 0x17c4462811106aa)))) (q (q (q (w 0x19e4247836908fe 0x113415b86870d06 0x14ac45880d9088a 0x6640388bb10206) (w 0xc606c81110012 0x1c602680451815 0x66602580550305 0x9b647d813f11bd)) (q (w 0x128a15bc1d70331 0x4b403685830e3e 0xd562f889991532 0xc21b4c1d5108d) (w 0x2cec32140318a5e 0x17c42668b8500ea 0x217464e885e8733 0x7ac18a43e790a6))) (q (q (w 0x123e62f897704d2 0x132645487a510bd 0x219a336d05b02d1 0x22386c8d90e1a) (w 0x3644c389b31182 0x1e96277867f0a5e 0xab43b082810295 0x16d442e428182d2)) (q (w 0x17c414088d9036a 0x181c3c4428180da 0x229c45588af03f2 0x1b42f88281113a) (w 0x2314252865d15e2 0x26c027849b0cae 0x19fc004844f1312 0x370a140c70909de))))))) (q (q (q (q (q (q (w 0xab633f8b8d0bba 0x1e223b0c0d91d8d 0x24344a188bf1262 0x296c4c484a50502) (w 0x17c43b088c5014a 0x1e94277867f01b2 0x14ac2978101055a 0x22c2140c06d0062)) (q (w 0x26a457882ad855e 0x11cc1fa8db906ae 0x2b0c4c486570d7e 0x29452d894d089e) (w 0x1c24277867f118a 0x3641408d8100da 0xa0608087a50a5e 0xabe251844f0011))) (q (q (w 0x14bc06c81010502 0x22fc11e42818cfe 0x1c34458423d921a 0x19943d288c5035a) (w 0x13bc2978ab70046 0xc414081130f16 0x2662239c67f01b2 0x17c44588665a0b2)) (q (w 0x26443d281ad0e1b 0xc4140811308e6 0x2ce42d7428181b2 0x61471588b104da) (w 0x139c4c8817103c2 0x10cc0898003035a 0xf24474417181b2 0x38245ab8f22830b)))) (q (q (q (w 0x5dc0c288cb11ba 0x1d6c03a89e70fda 0x1d641368bb30ebe 0x128c219878b094a) (w 0x6b4458852f003a 0x139c06c80310226 0x2a040b888c51dba 0x743c584a3094a)) (q (w 0x19fc01885f10226 0x145428c83f301b2 0x14ac29782811756 0x113c337907282e3) (w 0x12820c2c5f10012 0x17c40c28a810cde 0x26a44588bab0cfe 0xa0406c81710202))) (q (q (w 0x3d520b8c52b0a5e 0x17c4332418581b2 0xa064588cfd04db 0x25f414081851609) (w 0x5c633f852f02e2 0x10ec10b81e714fd 0x13c51685e10cae 0x112c33f89671712)) (q (w 0x245998abf0e1e 0x2afc225801d0ce6 0x3640b884f709da 0x36320b8c52f0062) (w 0x161c2dd418581b2 0x17c4462823d06aa 0xa063028796847b 0x229c3c185d903f2))))) (q (q (q (q (w 0x227429c88ab1e2e 0x4040d684c9047a 0x12944c388c50012 0x1d0c0c2849d216a) (w 0x17c469788f508b6 0x14ac01880d909ce 0x19cc0b884f70bc6 0x22ba11ec52f09da)) (q (w 0x1e0c2ec81f90502 0x25bc78b88a7158e 0x22a442788a51156 0x360c4324281913a) (w 0x176423686050a46 0x1ff4490885f07ce 0x5a21aac1f900b6 0x21844868b9d036a))) (q (q (w 0x7e450883548793 0x2e5a1aac4010f3e 0x6d642e8909036a 0x2362239cb371531) (w 0xa041e481b506aa 0x5bc22d88170e86 0x2dcc3f888c51566 0x17c4339823d0006)) (q (w 0x14bc295803109ce 0x5c427b85e309da 0xd540d68472847b 0x240da83c90202) (w 0x14ac06c84e7118a 0x17c44e8845b0e86 0x113469788f50af2 0xc40b885e3047a)))) (q (q (q (w 0x2adc21a428189ee 0x13b406c82810cf2 0x3d02140c23d089a 0x1b5443b870306c6) (w 0xd2c35b835703f2 0x181423d82f71e46 0x2400c81010862 0x1284343848f118a)) (q (w 0x1e7c3fe8823030a 0x261c200805b11b2 0x36427385f10502 0x15ec2bc852f0a56) (w 0x23d4276844107ea 0x178c11e844d1a5e 0xa0627b803102e2 0xbdc1208c5f113d))) (q (q (w 0x208c40486b90c82 0x229c02d840914ce 0x23d4140889d1152 0x15e42bd844d1a5e) (w 0x13dc2f1823d0866 0xc406c84e70be2 0xb7c15d423d82e2 0x210421d8bc48503)) (q (w 0x14bc2958b4d1a5e 0x4fc46343558d06 0xb7c51843639196 0x178c55982a90136) (w 0x24141b086e48553 0x51c20043c9827e 0x51e1b183c914f2 0x87404d82df1aad)))))) (q (q (q (q (q (w 0x872154cd890552 0x3d5c3b143639566 0x81c4f58c5b03da 0x8c1b18af30926) (w 0xd8c3a4838286c7 0x22c251805506d2 0x2bcc5ef82a91502 0x17c46c480230226)) (q (w 0x3641d188b10062 0x14641f981710bc6 0x14ac2978bab0a2a 0x26c14042a9847a) (w 0xda435242818d0e 0x41cc54043638eb2 0xda40cc8045093a 0xf6470641838306))) (q (q (w 0x2ce40d5817f0326 0xd8c0d188d90306 0x1d0475941938be2 0xf64470847b11ca) (w 0x1540bf907311b2 0x1ff40c9812d009a 0x116c02d87430fc6 0xc0898281118a)) (q (w 0x305c45884e70be2 0x145428c80d90746 0x8f4295852f1756 0x5c42f182a911ea) (w 0x404582417f8062 0x3640bf81938012 0x5fe11e88b104da 0x1c7c4cc812d091d)))) (q (q (q (w 0x2400e89630946 0xc445880d90be2 0x2eac1f9845902fe 0x5c411e852b0a5e) (w 0x241a0c9c0d90326 0x116c3f18e2b032a 0x65a0cac5f10866 0x65424e84a51c56)) (q (w 0x26640b787ed14da 0x6562f88a9900da 0xd2430287051675 0x2cdc41f83e7024a) (w 0x1d40ca83690306 0x2ac4cc8a99025a 0x100402d879f0ffa 0xc2498113118a))) (q (q (w 0xaa447a817f0326 0xe8c2f185190a2a 0x36427385f11756 0x8f4297852b0062) (w 0x2a1a055c8b102e2 0x2cdc03a807f107e 0xe42f88493118a 0x81c861417f870a)) (q (w 0xf041e181ed10ce 0x20c405c804b0312 0x1b40bf8683169a 0x10044cc8a990f3e) (w 0x7b20c1c1530be2 0x37e405c822b146e 0x2d340a9809b140e 0xda40c141938d06))))) (q (q (q (q (w 0x14bc458852b02a6 0x36401880030226 0x1e7c0bf41838156 0x17c420089991532) (w 0x2f46ca8c6482ff 0x12c1fa80db005e 0x22c5b9844500ae 0xec2017c59b130e)) (q (w 0x109c65f80db8d92 0x166c2518bd300ae 0x2aca0cac683169a 0xc04d804f01b6) (w 0x169206dc1950b36 0x5fc34180db009a 0x8f42958183005e 0x14bc05584ef1162))) (q (q (w 0x36401880030226 0x85c737860081b7 0x1a0c5a68a250d5e 0x3c401781e902fe) (w 0x166c27789890006 0x61c02483ae805f 0x2fb417140f182a6 0x1b2407883c30762)) (q (w 0xc34181931566 0x13bc4c4859b02a6 0x60e1d9885081e3 0x124c0c181df030d) (w 0x13bc4c485f101e2 0x275a078c1530b36 0x47c01780f1130e 0x14bc29580db023a)))) (q (q (q (w 0x13bc458823d02e2 0xc400181130156 0x12dc585402f81b2 0x22c5b9805d03aa) (w 0x60c1d6405d930e 0x16ac24e849300ae 0x262482e81530be2 0x174337859b09de)) (q (w 0x5fa02ec4ef0be2 0x11142388b730b56 0x14ac017805d0b42 0x2ac27788b1047a) (w 0xc400181130a5e 0x419449c402f81b2 0x2f8c3ac405d9252 0xbc13640db918a))) (q (q (w 0x26a2017c8b1047a 0xbc05584ef130e 0x12c25b83f481e3 0x26a40458b73088a) (w 0x14bc05584ef01e2 0x68c06c80030226 0x6b2017c031005e 0x36a078c0090202)) (q (w 0x242f8801d12c6 0x3c411e81710a5e 0x36e06c88b1005e 0xd2208ec9631189) (w 0x7e4425834b06b6 0x1e7c01d8b3700ea 0x6d420089991532 0x740808963118a)))))))) (q (q (q (q (q (q (q (w 0x36c1c280090016 0xc406c85f101e2 0x22c40b8823d0a5e 0x2ac277802f06aa) (w 0xd241c68a7481b7 0x23640fc884d0696 0x2a64511879f0076 0x3c600584011332)) (q (w 0x53a08fc2bd0511 0x238408f812d0fbe 0xaf407888fd027e 0x1164462846f017a) (w 0x3b2413f871f0866 0x6400e89b31aee 0x8f401884e70be2 0xbc1aa88b102e2))) (q (q (w 0x2ac27780db130e 0x3c601780d90012 0x116456580190011 0x8f429780d9093a) (w 0x36c4c38171005e 0x3c40d180ab09de 0x6400e8b4e8033 0x360200cc0f101b2)) (q (w 0x42ac250402f81b2 0x14bc343802f12c6 0x8bc24e402f8032 0x1162055c4ed02da) (w 0x19b206dc49d0f8a 0x3c6462845b0e86 0x22ac78b8723115d 0x173c0d180f1114e)))) (q (q (q (w 0x145422c88310e82 0x5b426584bf0a2e 0x36c25284c5099a 0x36e2f888c50156) (w 0x44c05284cd07c5 0x36401780db003a 0x64297852b0062 0x193c33f82ba803b)) (q (w 0x2e42017c67f0946 0x230a06dc8f5156a 0x13342f88b850386 0x36c5cc816f0f5e) (w 0x34b4080802f118a 0x13140b684cb0a2e 0x2afc25084a308d2 0x34bc00e867f030a))) (q (q (w 0x6429780310be2 0x27841cc8a98803b 0x132c26685f1118a 0x22ac4bf8066805f) (w 0x173c0d1802e81b7 0x5a017c16d0a2a 0x17c427f89e102fe 0xb9462f8dbc802f)) (q (w 0x13dc0558575009e 0x76c0eb8515002e 0x173438f86790346 0xbc2d586990ba6) (w 0xc08988c50a5e 0x6406c8031003a 0x1b40c840178a56 0x14bc00c85f10156))))) (q (q (q (q (w 0xf2c422402f8a56 0x18bc4cc81e71672 0x29942f386c31162 0x1d8c383802f09fe) (w 0x68c0eb81250a2a 0x173438f867f0cf2 0x14bc2d586990ba6 0x7400181130be2)) (q (w 0x14ac00c80d90062 0x4942e7402f802e 0x13b4277851508ee 0x14ac00b802f02da) (w 0x7400181130032 0x128a00bc0d90062 0xbe038808d056e 0x316c4f08493028d))) (q (q (w 0xbc2e781250ec6 0x13bc28c85170bc6 0x13340b684cb1616 0x12842198057098a) (w 0x2e2404d87f10156 0xc08980170d0e 0x14ac2978019003a 0x36427385f10062)) (q (w 0x245c4856c802f 0x434158852f09da 0x5c343816d01b2 0x266a00cc16d09de) (w 0x178c2f88ab30e82 0x14bc157401d821a 0x67406c867f021a 0x68c0e8801d002e)))) (q (q (q (w 0x2e1428b84cb098a 0x231400b816d0a26 0x33da00cc6710032 0x642e7401d8a5e) (w 0x660b685150a26 0x1274055846b0b4d 0x17340e7819d0a2a 0x5c295852f0ba6)) (q (w 0x6600b810f0032 0x21f2017c10f002d 0x2312018c5f101d2 0x1bfc35187991b76) (w 0x1c6267885b1292 0xe1c36c82cd1ddd 0x148c4cd871902ea 0xd7c535879910da))) (q (q (w 0x2444466890b10ea 0x3a404b8dc281d3 0x133c2f1885b00e2 0x2624250851709de) (w 0x15c018890d0cf2 0x283c01c844f088a 0x434295852f152a 0x17c4466887506be)) (q (w 0x5c06c84e708fe 0xc6219802f0032 0x38242c681891c0d 0x1c9c0bb81970766) (w 0x12c0b787af0fda 0x1454276845900aa 0x129455b84c10a32 0x43406c8cd50be2)))))) (q (q (q (q (q (w 0x1c633c80170a5e 0xcc40c48e2b0b75 0x11641be80550096 0x14542768949166a) (w 0x2adc26085190a2e 0x14ac2978cd5094a 0x5c06c85f1021a 0x1c433c802f0032)) (q (w 0x2ed400440318062 0x434295852f0e06 0x36401883571a6a 0x2a52018c02f002e) (w 0xc600b8031089e 0x5c038c10d1a59 0x52c6ea887681d3 0x279c46c88bd03f2))) (q (q (w 0x3c60b787af00b6 0x3c4080cd571189 0x264086802f0be2 0x28d2078c01701d2) (w 0x2acc213848d141a 0x36e4461411f997e 0x2bc40b7822d0f5e 0x1eec4e888c5042e)) (q (w 0x1b1435f84ef17a6 0x16ac05c811f0bc6 0x3642f880f10d06 0x14ac086802f0032) (w 0x15c00b80e90132 0x3a42278055088a 0x7e460e40318062 0x2e646c891d1102)))) (q (q (q (w 0xc600b80fd0061 0x237c48682c71649 0x2334485885b1212 0x3c620085bb1446) (w 0x22fc2f6803f0c79 0x20244858a6b1212 0x102412085bb0ffa 0x127462f84a500b6)) (q (w 0x6406c852f09ee 0x23145ad85830b0e 0x2a1434185f10d0e 0x3c208fc02f0062) (w 0x14bc24e8b73094a 0x161c01880190be2 0x3a408f802f0a2a 0x1a1c3418679118a))) (q (q (w 0xc42c18b5b150a 0x128a078c017167e 0x364297811f951a 0x3c438f8031002e) (w 0x3c40af8d2c81e3 0x3c600b810d002e 0x14bc06c8683023d 0x2e208fc0170062)) (q (w 0x32ec75b81cb15e2 0x17c42dd8e2b0292 0x129446289130132 0x47c04c9073093a) (w 0x3c4018852f162e 0x1c400b8019005e 0x68c00e402f802e 0x7600b80e9005e))))) (q (q (q (q (w 0x12640d080551529 0x7401781a3002e 0x14bc59f849c8063 0x21a2018c0170062) (w 0xbc00c805581fa 0x68408689fb002e 0x68c00e8031092e 0x5e06c8017005e)) (q (w 0x6629685471301 0x14c200ec0171a31 0x177c368402f802e 0xa4c49c40318e12) (w 0x351c63740718296 0x23d205cc3f307de 0x166c51240d98bc6 0x4645b1811a81d3))) (q (q (w 0x8c31540f188c6 0xc4367411f86e2 0x4fe1d986ca8063 0x14cc0a3c01717a1) (w 0x5fe641814682e3 0x9c4698418399de 0x6462a58146830b 0x16ba0c9cbf5160d)) (q (w 0x30b20cac587094a 0xcc5cd41999be6 0x51c49a89fe833b 0xfac4c981688357) (w 0x26020d6c7b90eca 0x1a0c20181470a86 0x47c10481ec836b 0x7562d48b48823f)))) (q (q (q (w 0x76e03e813d02f9 0x77e2cd87110bc5 0x1aa2104ce351735 0x24fc393421789aa) (w 0x54c5fe422b829e 0x8e011800882a7 0x320c383422f84c6 0x9fe3d681c2847b)) (q (w 0x952140cb052062 0xf84258425583ce 0xb2c16783bf0b1a 0x51c2158cbe8513) (w 0xafc18f873c8527 0x12a40ba871907ae 0x5d60e3835f0a82 0x1c62154c1b91055))) (q (q (w 0x5bc3d785c71542 0x405403342af87a2 0x1cc46c42b791e6 0xb8e324892c858f) (w 0xf4425483d70e79 0xc7e2ef832c85cb 0x26621aac2b11189 0x138457a435b8be2)) (q (w 0xdb435943639316 0x103c24243698be2 0xe0e2f885b90b12 0x2dd21c6c2db1cd5) (w 0x28740a743038606 0x10921ccc5f1068e 0x126c298808b160e 0x1a0c6b043af8946))))))) (q (q (q (q (q (w 0x154c62d43c99062 0x9645cf43d1828e 0x2b7c27d42598786 0x1c4403143d993ca) (w 0xa5444a406384c6 0x116c28e85bd0e86 0x24ac44988e51156 0x2312131c5f11686)) (q (w 0x15c454243e1a11e 0x17c464d43e38ae6 0x10962ec891e87cf 0xad20b7c5f102dd) (w 0x73440342b58be2 0xb9660c82e4839b 0xa7214fc5f1053d 0x17c414d429d8be2))) (q (q (w 0xfae2f883ea8537 0x53a1f4c5f107d1 0x17c40b4414f8be2 0x5f62f8817c82d3) (w 0xd221a3c5f1068d 0x17c439343498be2 0xd162f88344884f 0x2d621a5c5f10695)) (q (w 0x17c4525442b8be2 0xe062f883808863 0x16a200c5f10801 0x17c4204405b8be2) (w 0x10d62f88bf68813 0x12e221dc5f117ad 0x17c428144418be2 0x116e2f885ba88b3)))) (q (q (q (w 0x36ca235c5f10b5d 0x17c42b7446f8be2 0x12362f8857688e7 0x1842247c5f10b65) (w 0x17c425944978be2 0x126e2f887728933 0x6ea258c5f10edd 0x17c439441bb8be2)) (q (w 0x12de2f8868e8967 0x230a25cc5f10e45 0x17c419344bf8be2 0x13162f886a4864f) (w 0x1ab2264c5f10a09 0x17c439544e18be2 0x140e2f8864289ff 0x7ea282c5f10e2d))) (q (q (w 0x17c417741fb8be2 0x14662f88a9c85df 0x21b228ec5f10fdd 0x17c403b45238be2) (w 0x4862f8812080ef 0x2a20d3c5f1034d 0x17c43be40a98be2 0x15be2f889848a73)) (q (w 0x2cb20acc5f102b1 0x17c442845718be2 0x15d62f887188ae7 0xf5a2bbc5f11589) (w 0x17c40c743d78be2 0x19e2f88066831f 0x12a21fcc5f107f1 0x17c43c144a98be2))))) (q (q (q (q (w 0x15ee2f8873e8af3 0x254a1bcc5f106f1 0x17c40e045898be2 0x16362f88c888383) (w 0x1eca01fc5f1007d 0x17c437245a18be2 0x12162f884848b4b 0x36a093c5f1024d)) (q (w 0x17c450b40db8be2 0xa862f882a08b4f 0x4a22b1c5f10ac5 0x17c41f241298be2) (w 0x16ae2f88c9487cb 0x6521b2c5f106c9 0x17c40d641958be2 0x76e2f881da835b))) (q (q (w 0x2f6a115c5f10455 0x17c414445af8be2 0x5d62f881748513 0x196a15bc5f1056d) (w 0x52e46988c50296 0x109a0a9c153164d 0x1f741d9875b0f5e 0x23122d9c1110f1e)) (q (w 0x187c4ae45b9959e 0x1c3c4b345bb8702 0x6960c681a48bcf 0xc422f6c18d1671) (w 0x63423e43118b36 0x18063898af68be3 0x23fa244c4891f41 0x1a0412a46118cee)))) (q (q (q (w 0x9660f5825884ab 0x872228c70908a1 0x694282421d94c2 0x141633f89ee834b) (w 0x1e0226bc4cb09ad 0xe14193461f831a 0x190e3418bc4864f 0x57c327c0170b09)) (q (w 0xe2c14e465b889a 0x288c0be838b87d2 0x34c20087430f72 0x19b65a888968ccb) (w 0x18b2337c44d15c5 0xfc42d483f107de 0x1c0aa816707de 0x11fc101866f09ee))) (q (q (w 0x24a2316c70b0cb6 0xe443d087af0b8e 0x231436982ed11d2 0x2da401685df0cf2) (w 0x4b465784711752 0x1c0b38287008e 0x13dc6de870b0cb6 0x19bc0aa847f0406)) (q (w 0x2cbc5bf85de805b 0x59c316802d07ea 0x19bc27b800702aa 0x1c2c32d847f0406) (w 0x1134337804d1062 0x26242898d7e805b 0x11e33c8403028e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(11,1728719),(12,1071976022218580110),(13,16846266539),(14,14497210569),(15,71939572589096243238879400),(16,1071983720074961031),(17,11208376458),(19,4827792911128761459470603675582623),(20,129204898619563),(21,62871559003791606865297543),(22,986402130129674354),(23,14497210566),(24,1099004767009914994),(25,121510666289266),(26,136901748514995),(31,284759156212289103443089768486),(35,1085494518487834763),(42,123155973898273),(45,420),(46,91282754872004453815541777),(47,72845455256518530608226440),(49,8855509141299683352715),(51,62126165450784),(56,6125881981041610913950252172304401),(57,66524144861216),(59,24181431311140196295327761),(66,23575750664013640577925126),(70,86871888756769),(71,1040445877024596103),(75,8523413671787537260599),(84,2914918868504595922975),(85,68010158000120707742744718),(86,132505044336841),(88,1035928528602734689),(90,1013430876665798801),(92,1085491219013042333),(96,4543774787472882811956385713053832),(97,9187559533578030284881),(99,28110329535413350150782982),(101,13651108582383788711955),(102,28110587807869520008265734),(104,544757697290793403921059741836),(105,3506223),(108,1053969320290599027),(109,74962256073004386170961950),(112,846779546564911218),(114,9187564044872695849074),(116,127006143799410),(118,1441283825912373280),(120,46524866334467124885236265115845738502),(121,113252852031503),(128,69520872399636293500321838),(133,100615985447050),(138,123705863839768),(142,70730204160225928132247598),(143,1121499123834781831),(144,1008893184392298522),(145,1062978719843836079),(147,70730646652354481600380956),(148,70730646787462470421659686),(154,50031738830877),(159,103911432511520),(160,1824007880823758854),(161,7464516063426319077055730043969607),(162,9187577553474769535182),(163,15503917263),(165,8855473083362115977272),(166,8302021240795375575192),(167,157232310509594),(169,842273747042017394),(172,65894057930196371574030368),(173,131957301944492),(176,990912328102273183),(180,157232310509582),(181,557139818393957665187208216715),(182,123709286916303),(183,413),(184,15503843417),(186,3579078221300144398361),(187,1585320401054597152),(188,1585320401323098144),(190,1288047087694594062),(191,136904701501644),(192,131947905556559),(193,136905372786895),(194,32038784983802034270830602),(197,8301958174457740894356),(199,70730425516595134570651674),(200,136904701649103),(201,1058469622054510790),(202,8154402186230203932698),(203,1585320401323032608),(204,5071216475696511341149299859079282),(205,8523382169133691535474),(206,9187491978484242825330),(207,8670987648569691291822),(210,554663030772336848386302378015),(211,10552375366564442275854),(213,127008425763018),(214,130875001411683891921813535),(218,127008694198414),(221,72543149938081230081458264),(222,123155772473377),(223,1008893188419747873),(224,53332421509149),(225,86871620321313),(226,1504246261309063182),(230,788217356501598353),(234,5071181824559229691157567728353436),(237,10551947481160811274251),(239,16846184635),(242,222104838832168),(248,85772108693537),(249,31131758528153741401669642),(253,747788327911460538984306098190),(257,102816619053134),(260,1121520017039065233),(262,1504246261309030414),(267,8892402629995918655633),(270,8892384585908045013126),(277,270246766115545114),(279,1058448728246247570),(283,1040455770481967273),(285,74962256325246109491863718),(286,136904768585912),(287,39549198338896395907497043047157465222),(292,32340684347767820887670790),(293,17531121683048928624328710),(294,32038452901873012317683722),(298,8671005642625155195053),(300,8670811987840976789619),(301,1504245711217672206),(305,72542412077327680983654426),(306,596758131813890283707076526194),(307,7342811701979354568379362254905374),(310,119859249938463),(315,15973834866),(317,75264524642104469267742834),(319,1013396788114292769),(320,10604445729),(322,1080961228623446157),(323,86871888511009),(324,279803768687307354207523602481),(325,130307833176253),(326,10201014327),(327,72846562295386971605172393),(329,127008761307337),(333,1360113478899417126),(334,1360113478899417102),(335,1360113478899384334),(336,2029367048982220718094),(340,1441184320109912089),(342,711599530671603726),(343,9150666024530091565088),(344,12550791327),(346,53332488683552),(347,74962256181103973447884832),(355,100063678693408),(361,33851841631294956146851856),(362,98967926202513),(367,70730204160225930347110542),(369,1116954833686224928),(370,6490611261042133146971130166509593),(371,1288061931168718877),(372,8523224525001234464906),(375,146093548989188213655050731526),(377,8892366595152122937458),(378,136355885252797),(381,936862534161489966),(382,614091106047884545611942690984),(385,6863017558367844589683),(386,1121520564311597170),(388,1085498914386649202),(390,102816619585650),(391,100617327632498),(392,124257364500594),(394,819754100241612915),(395,5050916743696984974118868093026419),(396,7969939295831846011032),(399,8634112174819372351602),(403,8043708236829399711775),(405,986402131606364295),(406,1017933924792713330),(410,9187564043225642967215),(411,66498742218954119836795020),(416,61484056204830836598152633370943086636),(417,123709018079385),(418,1396146674501828646),(419,170428060852274),(420,170428060852262),(421,170427993702438),(426,12550660142),(429,2147737626),(433,41377110003993988556316594229719728243),(434,8855274856800871374880),(436,792349331851433218657942241305),(444,5071144682122309160996953009676302),(447,136351858475160),(448,66528238829624),(449,117269752542751101043810383),(453,792372901218956279758641651726),(454,8892375593004656091305),(455,1414163272303001642),(457,1414163272302936090),(458,1414162721943142426),(460,2066283061724913590298),(465,1103501769634365555),(471,594283157691814470632095662219),(479,2250764014361208225820),(482,103916332548273),(483,16106528815),(484,70730683825116392042119306),(486,14352854951277199876113),(487,66524480462880),(488,8855477611153214087283),(489,270242368069033998),(490,747786512751789650465547075598),(491,25841274978329),(492,4766906060981850556087284066836595),(493,1288059732145463310),(494,1771099123350495289358),(496,15772377134),(497,71939240714355346280497294),(498,4026990640),(499,32989040082969),(500,175925887369248),(501,175925618933792),(502,220457719136328),(508,10551749296938616569873),(512,432),(516,416),(517,43433863675935),(521,123155504037921),(526,1121528813869990002),(527,71939388297313485944258702),(530,8855491060922825105507),(531,175925887434784),(532,10536337424),(533,7626978365444732941555844298047513),(534,428),(535,71032730817071915208122522),(536,3579064711049474465818),(538,424),(541,10551893412126692425745),(544,53332220182560),(547,1040427731860774945),(548,9261387053816064991401),(552,1058466873409732722),(553,86871082917903),(554,981899631557959818),(556,517972787932479526),(557,53332488618016),(558,1630361895557537869),(560,132505044328587),(564,1071970524526592142),(565,3579082725447983947802),(566,108203325485551235583762470),(567,6125438744705404038538038238920710),(569,544988887132012576),(571,9187460449436949430387),(572,1035949424625729650),(573,7261682063565781206096727329161263),(574,100615918420001),(578,481935193277063238),(579,517946396431958042),(580,1121528813467205789),(581,1504253408134668358),(582,544988887400448032),(583,26391433527334),(585,8486434621845811880075),(587,43432857034769),(588,1080990362527006776),(589,6125540256393235927987932551790632),(596,15052980063343929983001),(600,66527433523256),(601,508960090113040416),(602,120906233092572646318964786),(603,4464621025927824343072),(604,544997684231667760),(607,11807033199947459985440),(609,4243233054552609906714),(610,10552519497145680920607),(611,1085496166949920910),(612,6125540257300004097690147737665578),(618,132505379938449),(619,9187564042676491395186),(621,9187564047073665196177),(623,30238650351630),(624,1288072926284996625),(628,8781690611216795689099),(629,932341340871843987),(631,14295916658),(632,747786514375157185341655736334),(633,120410819158130),(634,117112149532786),(635,14698569842),(637,927828394523099279),(638,120410684416114),(639,11806956639300933353504),(640,886420078496357821750065020975),(641,3758489632),(642,581901641567992283501677453446),(643,112443752355270242096021554),(647,238046415151118),(652,2914851306263915266079),(653,9187564043225978699891),(654,409845160357371918),(655,102816619421851),(656,1013431426220671090),(657,58830449360938),(659,75263749811297729922900116),(667,1837521980254421017),(668,5829441374058333814798),(669,12987052816778052313120),(672,53330005327897),(680,14564294809),(682,990912328840593562),(683,132506251927705),(684,136903761952921),(686,123708950945945),(688,1121523865396904051),(689,517973337956999210),(692,3579082725449796026397),(693,32989308665882),(694,1071985368805884019),(695,29319698112917294823981070),(696,1441182670305615901),(697,1080959577744703520),(698,4026990624),(699,96723216208173269390852128),(700,62129386946608),(701,2250768520160596983839),(702,4021867634162894471208),(708,50029926801427),(710,2213875027614258954266),(717,16845856882),(719,481918149437308975),(720,355810211233259546),(721,123160135155868),(722,265743168031686687),(723,1441218405239021600),(725,123151476981792),(726,8855148757110212526110),(727,62126165319697),(728,10671595665),(729,463044887255193056062835261471),(730,463901001410535438),(732,113812003766318),(733,75565611903423514411466807),(734,32989308600346),(735,32988503203857),(736,30789479948305),(737,9187577545776375971992),(738,12765845015779298992207),(740,1121523314097250473),(750,129208120270962),(752,15436898419),(753,15705333875),(755,1058470171944542347),(758,981886983817388059),(760,100615783194655),(762,827016490425324027076103684110),(763,127008761045127),(764,129665928211793454126301276),(767,1121523315976364201),(768,1013430325232271517),(769,589330187723301519778324537516),(774,36573880323514957748928556),(776,1085497268072366281),(777,871584749913088801011032358944),(778,33853797224876791600390188),(779,36271648864101102147436584),(782,1085496168560730313),(783,7600896313664087523359),(785,1058448728581857422),(788,1121528812326477993),(789,1121499123901980838),(792,614091105900306089425457766568),(793,74962256325246109491724454),(795,75264524655623515695136942),(801,1040448076048302222),(802,123709554925713),(803,72846377850447738093035690),(804,544997681010171936),(805,1085496168560328873),(806,1121523315976298665),(807,1126020317259055258),(808,75566645434563579969175720),(809,1080993118353318063),(810,109412029908202684592807978),(817,13429720619805338624043),(818,2176931999320511864846),(820,8671005642625087955083),(822,1116978479695863836),(838,9224493545325600391282),(840,1657386792527921232),(841,1657386792527921200),(842,1657386792527724592),(843,1657386792259289136),(844,71938761044959085263569035),(847,1013428677307007133),(848,1499160),(851,75264524673638461141811372),(861,138005152817266),(862,16175194158),(863,134705409843314),(864,2066283061724913590286),(865,134704335839346),(867,138003944464498),(869,62126433886240),(870,1126034062429274226),(873,1126024165750882418),(875,517946946456313882),(877,1666466566462398514),(878,136905641074802),(879,136905640812658),(881,136355885195379),(885,16779190318),(887,4464621025927287398432),(888,1058470171944280203),(889,1693419988130267192),(890,1085468127255666827),(891,1693419987324829752),(892,75264672225065357979205747),(893,1013431426018943090),(894,131957033476281),(900,16846250098),(901,16846119026),(902,119859250970656),(906,1130532163961700467),(909,1013423729169129617),(910,1734183115005916078094),(914,9224426000128558121099),(918,463901001343385614),(919,213856219643910),(920,123709756219537),(921,216055242899462),(922,218254266155014),(923,213308745809960),(924,222652312666118),(925,224851335921670),(926,224853617901608),(928,9187577558973267247304),(929,3514655),(930,3547451),(931,136904298856608),(932,123155906789409),(933,3514641),(937,3514649),(938,3547417),(939,1504280895925338182),(941,3383583),(945,136905573728409),(946,3547423),(947,216057524879400),(948,16175161563),(949,220455571390504),(950,106394622638973023098249248),(952,15973703867),(956,3186987),(959,2213825487468602114080),(962,9187564043223495450739),(963,86446239810705904330080287),(966,3186995),(967,846779546564870258),(968,34456525915544701768908806),(969,7504788693721075031186426613301288),(970,1058466323049865370),(972,30789479956497),(973,1085497266461343889),(975,3547447),(977,136349642858551),(979,846779546565034098),(980,13872496542762679066649),(981,1117024664419754081),(982,15100780689),(984,1058449279075737739),(987,2892097),(988,3547457),(990,3099395317538511470598),(991,71031291804385585078034547),(992,9187518994034289942662),(993,50031738748959),(995,224306009833544),(998,3187019),(999,3383631),(1000,1058470170803527855),(1001,616566986126374229275498168472),(1002,3481935),(1003,3514703),(1006,1288072927291637791),(1008,1121528812863414441),(1009,3514715),(1010,8486515705333084176584),(1011,3431499767861029175324),(1013,120405583872089),(1016,932356186829086859),(1017,614091106047884545614090428616),(1019,614091106047884545614090436808),(1021,8855419053355559501905),(1022,3449191),(1023,39881302521181481559271841915175305356),(1024,132506654826610),(1026,72846266976328511858794669),(1028,3416427),(1029,3481963),(1030,986391685037899935),(1031,124259512238194),(1032,16175161458),(1034,619045284278017209960848900210),(1036,136904768463029),(1037,1071960626908471438),(1038,1085495068646301872),(1040,3416435),(1041,3449203),(1042,4243016879570935865370),(1047,1585320401054597151),(1048,127007486197902),(1050,9187523502580377649304),(1051,3383355),(1052,596758434119136656263451410584),(1053,75567051244910007111188594),(1054,9187564047073933918377),(1055,8486322008206566809616),(1057,9187564043225643245683),(1060,9224214308953087246490),(1062,11142297321521979711530),(1073,12987016787981905428497),(1085,1040432681274703918),(1092,927827290380279867),(1093,9187564043224904753297),(1094,74962256293718159898493070),(1096,69521278381151396682121331),(1105,12987016787981637378080),(1110,9187518998981891260583),(1113,29319845736435871566487583),(1114,6936818045460960821362),(1115,1040451924338524299),(1116,2176931990524217401358),(1117,8781587041621451587723),(1119,8486511180284925698087),(1130,950359589014364275),(1146,127008761307302),(1152,123708950913169),(1153,1360149213027319846),(1164,6368961373794408245402899765927982),(1170,747786513489713412628992614414),(1175,120411020378226),(1177,16779108398),(1179,1071970524325290126),(1181,1013430876934234265),(1182,8892402623948336267424),(1184,1117024661197414432),(1185,9150621011627119288416),(1186,9150621011629736509529),(1187,4462635249165255837419295248351370),(1188,9187564034978970435768),(1191,1058459725644292241),(1192,12322785372643577421855),(1194,136904768544952),(1195,981868287690743863),(1196,9187559539076864057458),(1197,3383599),(1198,3758546994),(1199,2892063),(1200,53330340937759),(1201,70730204160225930346872970),(1202,3088695),(1204,1085463729074946190),(1205,6863013051470286495859),(1206,9224358427989453955211),(1208,3099395317540793450536),(1209,3481959),(1210,9187564043223428407462),(1211,75566497644411818020651146),(1212,74962256325246109491986630),(1213,1121520016971898994),(1215,1116992773749678110),(1217,1071971074416164999),(1219,116562259992721),(1222,4021867640762111950892),(1223,63225878478903),(1226,1441214006924009504),(1227,9664602161),(1230,5091481569252993758552307342368934),(1231,1121516167875862643),(1232,9187564045425672847533),(1233,36271648864101102483046444),(1234,10604478497),(1235,1121520016971923656),(1236,123155906691105),(1237,1085496714558021798),(1238,842271545871089778),(1239,932341891634405515),(1240,1396182408629731366),(1242,9261351006325603614859),(1244,1130536013192077488),(1245,8781717648759559110798),(1246,1121528813870399654),(1247,10551974489564368805902),(1248,12214280217),(1249,10469253151),(1250,1058448728715944075),(1251,1044962122311065775),(1252,136904768422041),(1253,15973834971),(1254,1040455772629549103),(1255,69521278381151396480745587),(1256,16778911919),(1257,932341340871843994),(1258,716152614698401838),(1260,1441184870067208224),(1261,616566985868164852638689968280),(1262,3514721),(1263,1071953480082743435),(1265,8892344074954693935261),(1267,3449143),(1268,61479228978963046655519744161149763624),(1270,120407060603014),(1272,1126002723462135955),(1274,3416379),(1275,707150362641645626),(1276,102814874558598),(1278,1013431426891784399),(1280,123709823385753),(1281,75264487744115471537471603),(1282,1058448728716075162),(1283,932347939015483531),(1284,3481903),(1285,1040455772025577647),(1290,9150638968851158327395),(1292,127008291283058),(1293,1040455772629491847),(1295,16040878255),(1296,8781587041620981964945),(1297,3547439),(1299,72844680538322124993282214),(1300,1117015865104793657),(1301,932333094467510411),(1303,213310893555784),(1304,932341891634380939),(1305,8892389088408227872910),(1307,131953543487632),(1308,9224214307852367683723),(1309,126451555590243),(1310,4026925088),(1311,842269349062525062),(1312,102815008776326),(1313,13873068559294688067700),(1314,1085487920612253835),(1315,9187514500330670375112),(1316,3416411),(1318,136904835915888),(1319,1035946675645587662),(1320,2744607),(1321,1116994972370288697),(1322,4132561606105499009064),(1323,136905573990457),(1324,121508719665298),(1326,1044962120432017583),(1327,1040432130981970062),(1329,6899911046515867869298),(1331,8633787858466026315806),(1332,128657490829387),(1333,8634112177563386011744),(1334,8265123215508995563547),(1335,8781492448984833335435),(1336,3408030),(1337,100954161428942389411168270),(1338,34456525938062699905761286),(1339,8486340030308973068315),(1340,1116994974383554617),(1341,1085498366912831664),(1342,3481969),(1343,131957301846188),(1344,1080987070167130256),(1345,8080619774019407945867),(1346,75566645362495540570570894),(1348,8855419042361449373723),(1351,69520835506133846053937167),(1352,1558361475654434842),(1353,10671440006),(1354,1302666),(1355,1126002723596443802),(1357,579425459257975626493840007265),(1359,1008925625757204537),(1360,1117024661197946937),(1361,1918659564040838266886),(1362,13872496542212319518776),(1363,13208332681418425950255),(1364,986376289995858059),(1365,1080950781651591198),(1366,71939720181062681064751242),(1367,1302552),(1368,9150639005139001606187),(1369,8523413689381267292294),(1371,132505379938511),(1372,11437526324480712302630),(1373,1053957225595887754),(1374,9224444022773874122891),(1376,10671505546),(1380,8265069173412978876431),(1382,1126020316923388051),(1384,13577731441902855397424),(1385,1121523865665241272),(1386,120960977428627),(1387,1657386792527863825),(1388,11585073225236054728730),(1389,8855274878243026100282),(1390,1013430327178403985),(1392,1116992773615460380),(1393,120410080493682),(1394,1116979579207491614),(1395,71333560143779537324466315),(1396,12281167896),(1398,1085491220020134095),(1399,1085491219147604110),(1400,131951059410991),(1402,1121523865061326963),(1404,75566497788542397917061258),(1405,121510599155912),(1406,1121520013012082833),(1407,124259512262770),(1408,9224489053821271597170),(1409,74962293218737005958660296),(1411,15101272268),(1412,136904298930380),(1414,9224489053821406429298),(1415,1121520015696437393),(1416,123709890977992),(1417,8301967174510170022033),(1418,824247253099315344),(1420,9261351021170822717648),(1421,132506252378321),(1422,87421711687819),(1424,8855148803290573307934),(1425,123709555318944),(1426,91277847448039477437923375),(1427,842273747041992818),(1428,12322906976431257542670),(1429,1013397337668722827),(1431,1126024166489366642),(1432,8855450584058294812829),(1434,136905573990569),(1437,1116992772810154000),(1438,1126020317460406426),(1440,481918149437284378),(1442,1657386792527716369),(1443,1126024165952209010),(1445,29319845736440270149648410),(1447,67707483562114764608946209),(1449,1121528812863561843),(1450,1612345298024603689),(1453,1058466322848104590),(1454,1121528813870227632),(1456,8634112156672665083962),(1458,15973441650),(1459,932341341543014542),(1461,16779190503),(1462,1008926722719072289),(1463,15772475506),(1464,98967926169768),(1465,7822351843439678726283),(1466,6863017558368784269427),(1467,71031291772857637833588850),(1468,1035925232752582790),(1469,986384536400289931),(1470,15772278898),(1472,9187577559523492823249),(1473,66497856869814173953056908),(1475,8892344039765488967711),(1477,14497235079),(1479,1117024664420090039),(1481,1040455772629557383),(1482,1035946675645563080),(1484,9187577558973267321032),(1485,136904298954960),(1488,1058448728514576526),(1489,8634008573885799587975),(1490,130307229155533),(1491,13208413754460270772294),(1492,9224435015573411848331),(1493,981903480251269235),(1494,71939609680748272357286003),(1495,9224493557419087405170),(1500,8781587041621451612299),(1501,9187564043226247241842),(1502,9187564043225978830963),(1503,9187514500330804592840),(1504,16779190507),(1505,986403780672577675),(1507,9224493551923542573170),(1508,14698143899),(1509,66499000676049078054961266),(1510,621521164245916521515055440043),(1511,8670983144970466771151),(1514,9187523493234528813208),(1516,2147737614),(1520,1121528813467689120),(1522,792729752825872427),(1523,25840670990353),(1524,12282224778),(1525,824254950284402785),(1527,72845455409661261185933454),(1528,16779108559),(1529,1058466322848276615),(1532,120960977551474),(1533,12282118282),(1534,1499274),(1535,619039843484436965496116863146),(1536,1040451375187173491),(1537,16779190479),(1538,9187559539076595622088),(1539,10604372000),(1540,136903225057395),(1542,119860794826867),(1543,69520134538887693346340978),(1544,8781442908838840983698),(1545,986399381619105906),(1546,1666466560019808338),(1548,1441184319908610073),(1549,990912325082046578),(1552,75264487744112722489966707),(1553,1121520564580032626),(1554,75564763627949240576204915),(1555,4132561606655254822952),(1556,75264487744095128156168307),(1557,1099009712664731762),(1558,9150602976892477169778),(1560,132506655146185),(1561,15973834939),(1562,15973703794),(1564,1071983720075288711),(1565,120411019862130),(1566,134155586986098),(1567,842274297670066290),(1568,842274297670320242),(1569,74962034734607802572284018),(1570,1085496717980950733),(1571,134702255104115),(1572,120407999996018),(1573,1630361895557636173),(1574,198465338834984),(1575,132506655088754),(1576,1441184869798633497),(1577,128107802738802),(1578,1058466319492538482),(1579,1058472919582457970),(1580,1441182120080048145),(1581,9150666051479267827827),(1582,15772016754),(1583,75564763627946491797192819),(1584,9003087595286742491250),(1585,6863017558368448749683),(1587,1013429776818970739),(1588,1017933924591100018),(1589,9187537010630480781426),(1590,1253514),(1592,132506252443808),(1593,75564800543959236167942259),(1594,9187564047074537840816),(1595,1657386792259280913),(1597,121510733349021),(1598,15772475611),(1599,1103481976277581939),(1600,11585257898659300130863),(1601,16711885004),(1602,1121523862913581171),(1603,9224493557421100908658),(1605,127008291545202),(1607,594279228978066643760893263987),(1608,75264192600716640591069358),(1609,136354475475033),(1611,75566497788542397916987506),(1612,17531343052985563827470346),(1614,108203104088588605979025455),(1615,1612416766616059942),(1616,136904768421912),(1621,1085496168560664777),(1623,1126030213669077197),(1624,9224358440085692678298),(1630,1121517817747382456),(1631,127558852821199),(1632,932333094467485841),(1633,1058466323519676623),(1636,1121515068766748853),(1638,9187564044322335940742),(1639,1103511116020621519),(1640,1121530462131069129),(1645,1121530463204868153),(1646,85771570913305),(1648,1071971074416402571),(1649,224857711607857),(1650,13208413748962376736809),(1654,8892402628897749467339),(1656,1058460275534569670),(1657,9187564044874642219212),(1660,936862535235256395),(1662,15772278971),(1673,123709018439840),(1678,1121520014622720153),(1682,1121520016837714127),(1690,136351656902713),(1691,9150404803109803728950),(1694,4827792907501651959242183459061898),(1697,1842004685268148230),(1699,123709890822301),(1700,1013428677374443677),(1703,1121515067826962569),(1704,1126002723327918234),(1707,69520872399639044158505094),(1708,8781546491630270398599),(1711,1013412731167154318),(1712,589330188904001239532652576906),(1713,71032730812578761746538634),(1715,9663946783),(1719,1040428282691272873),(1721,1269903),(1728,113811198722191),(1732,118760544723082),(1733,9224444022773874532522),(1735,9224218816399797379226),(1741,12322934001327489499150),(1743,927828394320977935),(1746,71939720181062681064857742),(1747,1008894837888614544),(1752,12987016787981905813536),(1754,594283158208386356740013293710),(1758,12483526717),(1761,71939609680754869359984774),(1766,87421443195014),(1767,11437499272096421175334),(1769,7600896314770914394139),(1770,11806425144171730042905),(1771,8855274911783164182555),(1772,8264843959344266731547),(1774,56826413423925238221193362),(1781,1085464278964977830),(1782,8892402628897749205164),(1793,119857237205085),(1797,8892402627797768110256),(1802,1121498024323219628),(1804,75566497788544600430035082),(1805,1058473471284396167),(1811,6936818044912748806298),(1813,123159933321309),(1817,1130531065322496166),(1818,123709286916241),(1819,130853696299143),(1821,132503232192687),(1827,8781704123665549222057),(1828,13577348635934797389872),(1831,1049465722005815506),(1834,16779190447),(1838,13355929156955920621615),(1842,8043694749126906568850),(1843,1058466322915647630),(1844,1013423729169260689),(1850,1080981022584717456),(1854,12282052742),(1855,1049465171511754958),(1856,1071953480082833547),(1859,8892344068353730928655),(1861,1071984816164249742),(1862,9187564047075141615785),(1863,136903292166328),(1867,123709890978009),(1871,13208386729564038815782),(1874,128106460790951),(1875,113259362132049),(1882,136354877808745),(1883,720663362090942603),(1884,788217906391654539),(1887,16322417233370934451429382),(1889,1121530463808970936),(1896,13355924648408021327914),(1898,71938687118358557056286864),(1900,128103306305670),(1902,16175161531),(1906,123709890961565),(1908,842273747646120104),(1911,18438258805648117498970122),(1913,16779141295),(1914,1013430327245922507),(1918,13872496542763753201720),(1921,1058466323049701515),(1926,15772475579),(1928,136903225057464),(1931,8855148803289835233310),(1932,1126020317459988555),(1933,1040432681274720431),(1934,1040418382992457758),(1937,1396179110363332663),(1941,8486430115490425069607),(1944,8265123242997524987979),(1951,32342123247850964247633937),(1952,9150620988537844391975),(1954,1085495067438088337),(1967,1121520014622711961),(1968,34155733486838174024327200),(1979,932347937874485393),(1981,1058442681200550027),(1986,1751932692720738310),(1989,8892402629996791070865),(1990,11806461172968749006865),(1994,123705595469969),(1999,1013430876934668495),(2000,1121528813467697312),(2001,123709823328401),(2007,1121520016233693344),(2008,1121520016233332893),(2009,1823983689688825871),(2010,1085491220019667089),(2015,1040432681274704047),(2016,614091105900292572028834799814),(2018,1639371844329496620),(2020,7261399777570449922909246547361830),(2026,1071953479478657070),(2030,1121528813870096557),(2031,1121528812259319953),(2037,8781492448434943303822),(2044,1121528813870317752),(2057,103916399558813),(2058,1117005969499996217),(2059,136901614207129),(2064,7600896314764337471503),(2068,8855491099955487432747),(2070,10603470873),(2072,86871888822305),(2073,6862891436128740794384),(2077,9150512885652569923662),(2081,136349643186265),(2091,10552519497145815138318),(2092,119859249930267),(2098,128655343083563),(2105,1085481323207377038),(2106,8781690634856765464745),(2110,846779545692618803),(2113,1837511533753065478),(2114,584378731421040985658298343599),(2115,842273747645841542),(2116,74962256293718160435437736),(2121,981871590654828571),(2122,828762947891314822),(2124,11544100917),(2126,1076481271919100058),(2127,10201538617),(2129,1071953479747092526),(2130,8855495627750747005067),(2132,1058466873409659027),(2133,1013430326843285711),(2135,323987697690282520023048404599917402964110),(2138,932356186829086862),(2143,1499166),(2144,100615783153688),(2147,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564240 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231442782c307a9 0x26a45c3808c82cf 0x1d0c511816702d2 0x26404d842d0802) (w 0x21d20b3ca4500da 0x151c0bb891106d2 0x237a1b4c5331906 0xe4645281211bb2)) (q (w 0xaf41ab89df062d 0x15fc51e84270fc2 0x2c422d8587125a 0xc5e20087b90006) (w 0xda418b810f0721 0x10b420089dd0f72 0x2a0c0de8dbd09da 0x129455b84c109da))) (q (q (w 0x29140168aef093e 0x113402380ad0cf2 0x2b633c877102ce 0x2b42f380470bc1) (w 0xaf451e4047805a 0x98a056c68713be 0x57c09680470d96 0x2b66de80ad118a)) (q (w 0x1d2404689012061 0x22c2056c15f015a 0x59e2f881a30342 0x59c04580990119) (w 0xc5e6de85ac82cf 0x239444988b910c1 0x231457883170d96 0x1b404580990136)))) (q (q (q (w 0x36f40568167008e 0x94c1758e80862f 0x297c108888d0bfe 0xf564b582ea86d3) (w 0x16f2238c37112a9 0x4a459085138262 0xf5474081ef024e 0x49e1fb824104a6)) (q (w 0x1645b382851461 0x1fc41b4810f024e 0x2d6c2f1844d0d0e 0x59c0238573005a) (w 0xb605683171b7a 0x193a02cc317116d 0xa1622681278e3e 0x15fc60287ab0721))) (q (q (w 0x127c266898709da 0x1640878285126e 0xc5c0b38047089a 0xeba016c02d015a) (w 0x113454183ef07fe 0x1660aa8285002e 0x2b6036808b03f5 0xb602380590059)) (q (w 0xb422680171785 0x11e0f3821a805b 0x1d240468b132061 0x14c6ab40598346) (w 0x26c22688310006 0x161c2d54167805a 0x2adc5b684ed0afe 0x59c24f84a5148a))))) (q (q (q (q (w 0x7ee04d844d0d0e 0x68402c8dbd1479 0x24dc63d8db5016e 0xaf4343844d093e) (w 0x16601684930136 0x7ec02c80170afd 0x26c22681671062 0x2c442aa816c80b3)) (q (w 0x26c343849f126e 0xb4459d40b7889a 0x1ee40fdca3d084e 0x2ae449642858802) (w 0x10043cf812911b2 0x8b40f48ded1852 0x3a040f7821b1d4a 0x355c12980b700b2))) (q (q (w 0xc0b38ae316b6 0x124c34387f107ee 0xb404d844d1062 0x11342c8855480b3) (w 0x5b4093849e816f 0x36d205bc44d016e 0x5c2c2857f0e3e 0x682093c0b7089a)) (q (w 0x24dc63d80b71b4e 0x4a622681270cf2 0x31ec094845b0721 0x24dc05b8b6d0b0e) (w 0x127c5428713094a 0x155422681270cf2 0x49c33c849f156e 0x129422d40b7889a)))) (q (q (q (w 0x1c7c2c3849f1226 0x5c0d185850afe 0x2dc2268aa90e36 0x244c3a4845a824f) (w 0x161c588849f094a 0x16142bf8a830e3e 0x1d22094c127089a 0x261a093c12718f6)) (q (w 0x160c38f849f09da 0x2dc226812702cf 0x11340b341278252 0xaba0b3c129016e) (w 0x2dcc2948a031b7a 0xf8c28a8c7b0d06 0xb4226812702ce 0x16405b8a45118a))) (q (q (w 0x427424f41278252 0x2dc22684cd1622 0x3d04303850082cf 0x24a44918903123a) (w 0x288c0038c5f0482 0xfdc02d87fd0802 0x20c424e85291406 0x49c38985831962)) (q (w 0xb4226812902ce 0x2d6c05b8a45118a 0xffc5b9412780b2 0x2dc226812707e2) (w 0x2d3a05bc44d15c6 0x2dc04c80070006 0x4a62ca808c824f 0x4a42bf90ab0ba1)))))) (q (q (q (q (q (w 0x22c22681a3024e 0x2452093c0b70132 0x1c441f41298c7e 0x26404580ad1e2e) (w 0x1974133889e80e3 0x14c424a86a902d2 0x13c415e807114f6 0x10243a18a231012)) (q (w 0x1c7c0d5842d0802 0x2f0c3ca85850afe 0xb42268ae3002e 0x2640368059118a) (w 0xa82038c127016e 0x65442d88bf00ea 0x22c24688a48117 0x29145c081bf125a))) (q (q (w 0xbb418981eb14fe 0x333c5e784790b0e 0x23645fc84f71986 0x399c2f089bb094a) (w 0x1c3c33f85e70cae 0x2314016844d000e 0x554029812d00b2 0x1c40af8165009a)) (q (w 0x20fc22c885c8117 0x22c41fc80ad90be 0xfdc196842d0e86 0x29148398aef037e) (w 0x554096802d089a 0x1c40af8165009a 0x164462808b0bbe 0x594045831e816f)))) (q (q (q (w 0x1162093c02d00e2 0x7e439d86092106 0x130c47288e108f6 0x59e096835a82ab) (w 0x22a444f84c30659 0xd2a0cac5df113a 0x7e40aa81bf85f2 0x137c47088e300fe)) (q (w 0x1ff4200879f104a 0x65446c812700b6 0xe423f808b016e 0x4b402c88c5005a) (w 0x20c4038815f02ca 0xb62268071009a 0x16601690a90011 0x1c638584f70b01))) (q (q (w 0xd1c55282f90f79 0x2de188832c8117 0x22c4093c1b71225 0x57e2a68b2282ab) (w 0x65653987d70859 0x68c816815f1101 0x244a0afc8b1024e 0x22c44e181b70c8a)) (q (w 0x57c81688810aa2 0x92a0afc8b11ace 0x10e4768863b04e6 0xb0c03c829c8437) (w 0x92e1088974845b 0x99e74f89730869 0x13043338ba904c9 0x7b457e8c4284cb))))) (q (q (q (q (w 0x22d411783c30782 0x54c6208c3f01ea 0x9f408888b481eb 0x3d41b7837303da) (w 0x2204489815310ce 0x6bc0db82870366 0x2ff207ac18d0346 0xc342cd8bff04ba)) (q (w 0x16cc10141af8bbe 0x43c45881af118a 0x6be4748c2d06ae 0xd5c0338edd1251) (w 0x14e20d9c8e9035e 0xecc096881b00da 0x97c1d48a050332 0x6340d988c50d02))) (q (q (w 0xd5c474830d0b36 0x27145f44199835e 0xc340d781991162 0xd5c115419991d2) (w 0x2dac1e341af981e 0x53c3ad87af07d2 0xf0c424812d035e 0xc342cd81eb03ce)) (q (w 0x2d920d7c3b3118a 0x82c0f6833918c2 0x38520d9c30d1882 0x23e20dbc1990662) (w 0x1c741e380831e8a 0x219c0a982410efe 0x7a411885bf0796 0x6cc0f7821916f2)))) (q (q (q (w 0x6bc0db8c41187e 0x54e1c288c50766 0x2ff20d7cc3f0f1d 0x1b4a070c15301c2) (w 0x188c2ef8a691522 0x29243d783e9057a 0x1343ae875b120e 0x4b4004814f12da)) (q (w 0x298c1d98b2713e2 0x166c61f81af1e36 0x8aa0a9c0e1061a 0xea459383b3025a) (w 0xdc41ba81ed04a2 0xe140a983570332 0x80c070830d0b36 0x28e400440e1a17e))) (q (q (w 0xc342cd8105187e 0x38407a88b10346 0x357c0e3891282a7 0x13c07d88491102) (w 0x166c1d88a9717d2 0x38407a88b1061a 0x3d4458851f02a6 0x107c2e840e181c2)) (q (w 0x231404e89d481eb 0x5dc3db83ea813b 0x3ee0578ea70392 0x54e30d833506c5) (w 0x98a0cccc5d1189 0x162c06341af9bae 0x5e40bb8417001a 0x1d4c4ee811b0232))))))) (q (q (q (q (q (q (w 0xd1c1cc803b0f3a 0x3c2063c1b10d82 0x5e40bb800d027a 0x277408d814f137e) (w 0x360d887530e86 0x4f42c586b11695 0x1e3439783ed05fe 0x1444071874d0e9e)) (q (w 0x46420d800f0192 0x3e19081b10236 0x162c20a808b0f21 0x5e40bb813d0022) (w 0x1d6c3fa814f137e 0xc8400787510eaa 0x1e743d486f70692 0x6c4063800d1066))) (q (q (w 0x13ac004400d8a7e 0x4aa007ca2b01f2 0xde2045c37b0ab2 0xfc2b140c78956) (w 0x9ac0238aac807f 0x3264e4886a808f 0x228c19184191345 0x1ebc3f683e907d6)) (q (w 0x186c3c286a681c7 0x71422f845a81e3 0x46621687d7094e 0x96a08dc5e31861) (w 0x832095c08107f6 0xb4a0bbc5f50ff6 0x26c41da83b70442 0x6ea0d8c5a700e6)))) (q (q (q (w 0x7e41a441b39c56 0x13e40a88794836f 0x71e2a28bc68377 0x7262a18ee5066d) (w 0x1bea0f3c8bf0691 0xd2a105cd47181a 0x640a3422b83de 0x8be55688c48033)) (q (w 0x2dc2118c10d02bd 0x8ce15c82bb0466 0x5542ca81a31401 0x232131c15504fe) (w 0x55413190310e62 0x16540a685ce84c7 0x164471a8cdc829b 0x22040d185cf0ba6))) (q (q (w 0x3a5c05a81f084d7 0x3f40a6826b0a86 0x8c400440b58346 0x9ae131814d820e) (w 0x3f40d18aa90825 0x2d613180b504d6 0xda02ac5b100a9 0x2ee05d80bf046a)) (q (w 0x15602a80fd0825 0x2fe34f820b0b9d 0x3f40f8420b960e 0x98e0d1820b046b) (w 0x722135c1a31a25 0x242a6814900ca 0x68c2ce81070baa 0x19611a826b0462))))) (q (q (q (q (w 0x72607e8c710ffd 0x1140e4859d04c5 0x5340a48a2b1d6e 0x2d411a80650346) (w 0x1f942e7404580aa 0x2c1c26c88d9088e 0x1960d1810f09a6 0xd7c44982c507c9)) (q (w 0x220426e88d90372 0x23140878b1d1b7a 0x154022814d00ca 0x18405d406581fa) (w 0xd0c2e98549160e 0x1860d180870462 0x53403084cd00c9 0x2542022c055008a))) (q (q (w 0x424c36b406194a2 0x221c0d4889e80cb 0x36f423e88d900ca 0x11405a87ad050e) (w 0x21e59184e280cb 0x2fa05dc7b90801 0x2342a680b50346 0x55402280650386)) (q (w 0x1b740184065808a 0x231205ac4ef0063 0x11414040bf812a 0x1940d183428293) (w 0x11602281550292 0x41f2032c2dd1189 0x23641f2895d0766 0xd7c0af8045021e)))) (q (q (q (w 0x22040af810f11b2 0x684578804f01fa 0x23140d1815d1656 0x526022815f0562) (w 0x5361188a9302bd 0x82c68941498292 0x3f40f880b90c02 0x5240a6815d1656)) (q (w 0x1540d1804502be 0x1ebc172404582be 0xd7c1a4405582de 0x1c1c11c88348173) (w 0x101c69e41499db2 0x350a047c003011e 0x1254298414d8102 0x20ec1f8819a82ab))) (q (q (w 0x4c22c415d9906 0x10c29140138022 0x88c14d40418082 0xb5c462415f844a) (w 0x6e612888c48353 0x13220e4c5c91189 0xedc4ec41f1876e 0x8c63db84fe8417)) (q (w 0x5e211acba11189 0x1040be423992be 0x9462798c868083 0x2312131c9691189) (w 0x1f44462426b8c52 0x80439c877684e7 0x9f61ef89188403 0xfa213fcbad2111)))))) (q (q (q (q (q (w 0x25946e7428193d2 0x2012143c6050dee 0x12cc48b429b85ae 0x18946a342a191de) (w 0xaa61b682a88563 0x9b20d8c2f70361 0x76449e42b9808a 0xb7c52f42d789ba)) (q (w 0x4245d180090136 0x7bc14342e58806 0x51c47a8cbf0a66 0xa60148a5e850f) (w 0xbdc17fc36112b9 0xc5e3d68d9e8627 0x2ff2190c06d0add 0x12da19bc831089e))) (q (q (w 0x100c0c9434382e2 0x38c34b4193828e 0x91c26440e38956 0xf24003811286c7) (w 0x1a0c04a808f0032 0x23e1b085a48033 0x38a1b4c0f317b1 0x3e141ad436f902e)) (q (w 0x1fc1db873706e7 0x2f64365836706d6 0x12ac377437b80ce 0x19f44e582b88723) (w 0x1ebc105836e8733 0xc8625283208417 0x231447c8083034d 0x1d0c15e83571f7e)))) (q (q (q (w 0x6342168a3d0aea 0x2b6446c436f9b7a 0x15d43a28ae10262 0xea64748dbd0802) (w 0xe6408d43af86de 0x24a46d889128237 0x46c0b787ed11f2 0x161c15c83af18f6)) (q (w 0x15c556411b824e 0xfcc10b412794be 0x144053845705ba 0x16042bf899d024e) (w 0x282c5f5812d0a5e 0x19dc61c818d06b6 0x1d5c09343af8bc6 0x14bc476857f0866))) (q (q (w 0x8441d7812d07ee 0xda4462835b1416 0x46c2f18677125a 0xe6421687d70572) (w 0xebe2d388d88237 0x125c20581b111b1 0x16c4f3816f0f5e 0x1a2c47c892d11d2)) (q (w 0x1a1413f411b8236 0x82c4ad829c8363 0x249c5588083058a 0x231447b88e71222) (w 0x237c1c888e484ff 0xdec479439191b6 0x2b245ec437b8816 0x9fc1bd83908793))))) (q (q (q (q (w 0x178c2f281b1118a 0x169213fc11b0732 0x122a1bdc8d31542 0x1f9a0a1c4670286) (w 0x1a140a183a902e6 0x12ac28486ef118a 0x159429d8db10966 0x205c3f685e30572)) (q (w 0xdec21687d702de 0x3c8c46441438732 0x16c4f38143202a 0x23345148f228287) (w 0x279c49688e90286 0x11408d827f00b6 0x50e34288c48237 0xb42f18b931cf9))) (q (q (w 0xdee1cc827f8572 0xe4646b822b11e9 0xe421d4c245071d 0x235c02d82f713ce) (w 0xe642f188e706f6 0xe460168e7c86f7 0x9fe1cc827f0235 0x12c413a86d90c29)) (q (w 0x110403985a70702 0x237c0b888c714f2 0xd8414341718bca 0x1ee413f817111b2) (w 0x178c345837b0802 0x178c62d811b0732 0x2208dc11b0732 0x46a0b8c2110606)))) (q (q (q (w 0xb45fe411b808a 0xa1e098835a84ff 0x22181c70b1ca9 0x1c2c60d837b8e4a) (w 0x14cc11c87dc8703 0x161c2cb85990336 0x8e627b81110702 0x15d4098836d2181)) (q (w 0x23a44968dbd06b6 0x161c81d817887c7 0x5bc03887ed0206 0xc0c462823913da) (w 0xae4088839907c6 0xde20bcc9130236 0x163211cc0830302 0x23cc1238303858a))) (q (q (w 0x8e44788dd31112 0x1f7447c43e3831a 0x40c30987f50eca 0x4441f183810b0e) (w 0xe6450c88c509ee 0x23a408d82b90e16 0xb141ee438182f2 0xf760c68ac9048e)) (q (w 0xf741f1ca191189 0x5e41c0890b121a 0x46c1cc82b911d2 0x23c46c4179808a) (w 0x5e4047c92d11d2 0xae413f8179808a 0x14cc1b085ba8703 0x1c2c0a388d909ee)))))))) (q (q (q (q (q (q (q (w 0x46c496838102f2 0x5341ad411b8572 0x16541b7414d97b2 0x23120bcc2b90236) (w 0x5a4743800909d2 0x19dc0c685cd0212 0x14cc2e5842a86df 0xaf433b8c7106de)) (q (w 0x40c440836d0a06 0x20b43d785e31872 0x19dc216874302de 0xe6408d892d02f2) (w 0x6348108bd882f3 0x5a418b861e86df 0xc5e2168743031a 0x5a430f8add1b3d))) (q (q (w 0xe062168743031a 0x3cc0be83c70715 0x5e40d888c506de 0x10043d787431446) (w 0xe642f1816f085a 0x164c74b819a81e7 0x1c945fe41798b22 0xe6438584f702f2)) (q (w 0x11415c80f30236 0x23e04782b904fe 0x23a079c3611259 0x63c47d408f808a) (w 0x5e608880b08237 0xf220d8c3b90a25 0x162404242b9831a 0x11fc14889630072)))) (q (q (q (w 0xd8c48a438b80da 0xbdc1b0834686c7 0xd1e02d89e7119e 0x1a5c32082bd17c9) (w 0xae42408483118a 0x1b40b7881711da 0xf260bc892c8573 0x23621eec7c3120d)) (q (w 0x24b40bc83138626 0x23120bcc08f11d2 0x40c64943e59536 0xdb407f888087db) (w 0x24b405883ed0dee 0x24b449483131d6a 0x244a189c16f105a 0x3f14291417982f2))) (q (q (w 0x20a428383870c7a 0xed41db873d1026 0x99a1f6c05b1046 0x140c1f682270442) (w 0xd6a110c5d90aea 0x1cf441485070712 0x16c41183b5076e 0x1cdc1e682d28713)) (q (w 0x219c2998644879b 0x183c16684b107f3 0x2f9c16b8866859b 0x140c15e82cd079a) (w 0xedc2ab888106da 0x23a43458dbd076a 0x932166c42d0e86 0x69c0d88295007a))))) (q (q (q (q (w 0xdac44085571132 0x15d451e836706da 0x6342168743059a 0x18d433a891d11d2) (w 0x69e0bc892d011e 0xf5c72e8a550c81 0x19ec44088c520ca 0xed41db82cd0aae)) (q (w 0x248c474868b1b7a 0x9360c68a711012 0x22042ab82871131 0x1764126857506da) (w 0x69c474891d1246 0x69e4968179011e 0x392434b82790af9 0x181c1b3836b07be))) (q (q (w 0xb363d6885c849b 0x93424c85af07f1 0x24740b788171b7a 0x2262126c6351252) (w 0xa1c44088671f2a 0x15d451e836d05a2 0x23c4968179049a 0x9360d3892911d2)) (q (w 0x7fc2d0805d0979 0x1dd47c2865f081a 0x1cdc72486970fb6 0xdac1ef873d0ece) (w 0x288c0b7881706c2 0x5449189290802 0x17647483b7076a 0x7fe22e865f0d21)))) (q (q (q (w 0x338c285840f0f8d 0x17428184991dfa 0x23a40b7882d076a 0x248c2ec8ba708da) (w 0x24a402d87fd123a 0xdac1658ebe80bb 0x28f42d386cb06ce 0x540ff805d0aea)) (q (w 0x248c2ec846d174e 0x24744948eb5049a 0x1ebc40b87fd1012 0x6340b7805b14e2) (w 0x24b40bc85b7011e 0x2adc2504015834e 0x3dc62a800880bb 0x2c3464987eb0bbe))) (q (q (w 0x1c42c38597056a 0x4b42db870b09ee 0x244c2ca807082f3 0x23a4098889902f2) (w 0x23c00a9059025a 0xb3c16582ee802b 0xd6a0bcc51900fa 0xb45fd4015802a)) (q (w 0xdea0d3c5df18d2 0x2e8c46241ff8e16 0x14cc2c38450849b 0x2bba16bc8a31b62) (w 0x132c26386790fe6 0xdee16e879a86cf 0x23121e6d059029d 0x118c34843f993a2)))))) (q (q (q (q (q (w 0x11400a44078cbe 0x101e20387c6802b 0x9ee33b883d04f5 0x4663f481190b1d) (w 0x236a20ac2cf07d5 0x2ec27f441795b6 0x10561ae84148177 0x1aa220cc08102d1)) (q (w 0x153c5de441b8036 0x85470d441f8a36 0x11c41a88c84842b 0x186c2f185fb137a) (w 0x5413687690cee 0x36c46de82308857 0x207a118c58718f6 0x20c16286970a1e))) (q (q (w 0x29342558933088f 0x113638780150c0a 0xa4297806d06f1 0x28ba014c70f14ba) (w 0x117c21f85090f9a 0x7144178197081e 0x1f643fa803912a2 0x31c27c850f0012)) (q (w 0x24a401488c50106 0x159422682150302 0x9b438786350856 0x83428787d88053) (w 0x49c85741818956 0x8c40c0806d14be 0x282c1fb852f149a 0x18842f186850422)))) (q (q (q (w 0x293400a4181802a 0x65c2558446832f 0x9b43028181118a 0x14cc64841818052) (w 0x1fd44a888a307ee 0x24a4255850f0fb2 0x178c4e388c50106 0x10ac00a80290302)) (q (w 0x8c4494402991f2 0xfc42a7819a8303 0x844093419787de 0x1b404188c50d0a) (w 0x6045fc8929018e 0x2dbc27b870b189e 0x9b40148015032e 0x102c462402991f2))) (q (q (w 0x13b42a28b948303 0x8562a78b52841b 0x219c26a82dd0181 0x1b400486f5006e) (w 0x444081849717b2 0x8541068109031a 0x60400a826d0052 0x334065873a806f)) (q (w 0x14dc0b4835b0102 0x14f44718b611896 0x2443780390de2 0x178408481110206) (w 0x1d0c20b844108b6 0x202402d8823085a 0x6341b78a71118a 0x2061ba8c628073))))) (q (q (q (q (w 0x24546718617080d 0x21dc3788c190a7a 0x231408881030012 0x36c428482cf0596) (w 0x245c150820b0816 0x1ebc08485e10dd2 0x3060b788170fda 0x1fb4065cdb11251)) (q (w 0x53429b40cd82de 0x248c2ec8c4b1102 0x33449484b30206 0x3343788008819b) (w 0x202408485e10222 0xe4060818d14e2 0x541368029006e 0x7fa01bc8f90302))) (q (q (w 0xb5c29985871876 0x24a427b84b31b62 0xdc3858e550212 0xe60b787ed04da) (w 0x320c05483f7125d 0x1c2c2c28b3d0866 0x41941ca40a989ee 0x20442ef86d305da)) (q (w 0x27d411c84f70e16 0x2a4096817d0eba 0x23a4041870b09ee 0xa400a8039118a) (w 0x244c47c826d006e 0x3c41ab898e8053 0x125c33b886705ba 0x18da01bc8d911f2)))) (q (q (q (w 0x5401b87690bc6 0x9bc51e403791d2 0x10f40fa8eef1932 0xc6c2b1863b04ce) (w 0x1aac0f6865d0c0a 0xb74314821709b6 0x60426a82910cf6 0x311442a88e316c2)) (q (w 0x236c46383f5092e 0xe610685e111c2 0x176411082450681 0x208c3fe891d0ac6) (w 0x85c32e892300b6 0x311446c886705ba 0x178434586e907ea 0x1cb448e40a98cf6))) (q (q (w 0x20c46c8923048e 0xe424b80a9118a 0x85410683f5188a 0x29c440488f90bc2) (w 0x9b400a818d006e 0x350c0be40378052 0x10b43a1841902f2 0x1fc1db82ee8073)) (q (w 0x130c5ec86cb0276 0x2a60b787af082a 0x2e543a084e71829 0xe428481188183) (w 0x1fb42598db102f2 0x1d0c20c828702de 0xa446c4039885a 0x23a401c8928819b))))))) (q (q (q (q (q (q (w 0xdc06680398aca 0x236201bc8f904da 0x2f2a01cc8f90072 0x27dc06a846b0b0e) (w 0x1b740cd8b3d025a 0x30ec49785ef102a 0xcb427b870b0aca 0x2cf40968430819b)) (q (w 0x105c06685331906 0x31a066c4f70e16 0x1d0c20c892902f2 0x23e427b870b085a) (w 0x9b446c8c4f019a 0xde00a80370052 0x572063c2230401 0x33638584f712f6))) (q (q (w 0x187c6cf855b161d 0xd2a08cc18d0702 0xbdc7918137018e 0x51c2a28642818f) (w 0x5762f18c5a829b 0x1a1c85a8d591aad 0x133c04a8bee82f3 0x60620883fc812b)) (q (w 0x1fc17c82f10491 0x16c4f38bd90696 0x7fe53a83488337 0xd2a100cef31189) (w 0xec0fc807f03fe 0x5f40218d9a8077 0x1544017404380fa 0x5a2017c3f507fe)))) (q (q (q (w 0x1d943cf814f0076 0x1f626b819c8077 0x232444281310b41 0x374c2709032833b) (w 0x10b43a1818d06b6 0x85e279858083ff 0x28c27580231b49 0x14c011c68713a6)) (q (w 0x14e34389d3004e 0x10b44ee8e030195 0x8c64cf814c8197 0x1ae42738f190a45) (w 0x278a11cc05b1046 0x2312122cc711dca 0x1a044624205840a 0x98613088c484cf))) (q (q (w 0x231212fc25f1189 0x284462420f841e 0x84e10988c48143 0x2312052c2910149) (w 0xb6c46242a18566 0x9a614882688567 0x231215dc2bb1189 0x844462425d84ba)) (q (w 0x24604888c48423 0x2312155c2ab1189 0x28c462409b8136 0xa9615288c48147) (w 0x2312044c0891189 0xb644624207840e 0xb5e1488688859f 0x231216cc6871189))))) (q (q (q (q (w 0xa8c46242a7854e 0x94e12988c48547 0x86216dca071189 0x287c46242198522) (w 0xbbe40d88c485bb 0x23121bccb671189 0x30944624381929e 0x101e1488dc2872b)) (q (w 0x2312207c2911565 0x38ec46244179ade 0x10c660888c48857 0x231221ecdeb1189) (w 0x391c462443f9ac6 0x113661588c4888f 0x2312227ce691189 0xa4466644519b02))) (q (q (w 0x117671b88c488af 0x231222fca5f1189 0x271c46244679d16 0x11c67f588c488d7) (w 0x231223cd0891189 0xa440cf447ba10a 0x11f686388c4833f 0x2312240d0a51189)) (q (w 0x3dec462448b8dea 0x12661488636891b 0x25da24ec64d1189 0x17dc46244a78522) (w 0x131e51988c4897b 0x2312264c6471189 0x2814462423f847e 0x10be21788c489a7)))) (q (q (q (w 0x2312091c1231189 0x25b4462401f803e 0x3a607488c489af 0x231226cc6031189) (w 0x289c46244db9e36 0x138e148869889bf 0x2312195c32b1189 0x141446244e994de)) (q (w 0x876148821c89d7 0x231211bc2371189 0x2ddc4624027804e 0x124e24988c489e3) (w 0x2312279ceb91189 0xb7c46244f98ca6 0x14064d588c485bf 0x2312282cbf31189))) (q (q (w 0x2234462450b947e 0xcd619a88c48a1f 0x2312288ca1b1189 0xb544624097812e) (w 0xa6e14d88c485ab 0x2312289c88b1189 0x2f344624515935e 0x147e33488c48a33)) (q (w 0x23120d6c1ad1189 0xe34462425584aa 0xf661ec88c4871b 0x23120e6c1cd1189) (w 0xa440a543d587aa 0x54e0a988c48297 0x2312125c24b1189 0x11c46242338466)))))) (q (q (q (q (q (w 0x3e00788c4808f 0x231204ac0951189 0xe2c46240818102 0x49e09388c48523) (w 0x23121c5ced51189 0x5c446240198032 0x8e01188c482e3 0x23120bcc1791189)) (q (w 0xb94462405380a6 0x14a65bd88c485cb 0x8a1bdc37b1189 0x31c2011c053005a) (w 0x5445840538066 0x14ee15e8fd48a73 0x1e7c6e7850303de 0x72c00745438802))) (q (q (w 0xedc304898c801f 0x9f451e85790d2a 0x150c083809c8397 0x147c54a409d86c2) (w 0x1baa28fc33f0a72 0x16c443345458e12 0x1e642ba85479b7a 0x1141b085390a3e)) (q (w 0x28c07a451f925a 0x1b6c73f40f58996 0x6122a4c7070e06 0x23842da884d007a) (w 0x15362a98548830b 0x1b2c20a83590309 0x1ebc4728365058a 0x6162008a2302de)))) (q (q (q (w 0xd5c2a4c54b0a91 0x10043cf834a8a9f 0x1cdc0fe83728aa3 0x9f451e83b70aa2) (w 0x24a420a85a506b2 0x1ebc3a288b1123a 0xbdc31a816f0802 0x3c6de41fd91d2)) (q (w 0x9f41af8881147a 0x18d41b9c0a30a86 0x10043a281fd04ce 0x244433455591d2) (w 0x72c281854305a2 0x12ac2598db10a12 0x244c48e892911f2 0x1fb440b87450aaa))) (q (q (w 0x99c31a816f0802 0x1542048c1fd11d2 0xbdc48e81cb83f2 0x2442a8c1850a87) (w 0x2bf2048c0450c6a 0x302450141d983b2 0x15562a587470b9e 0x36f42acc3e71101)) (q (w 0x15960e781d10ab7 0x24428f856f8aaa 0x3d7c440409183fa 0x1544022809083fb) (w 0x34947d840918c6a 0x2422a8c1cf0d3e 0x14140044091808a 0xa1c44c802d0376))))) (q (q (q (q (w 0x6620ddc70d1162 0x4645ec40918122 0x46620087650f0e 0x240c36583870695) (w 0x288c48e892903f2 0x2440c284010f3e 0x6b2048c0450c6a 0xf74458418586be)) (q (w 0x23a40dd819f035b 0x1d141b941bb8bc2 0x6ec47485430802 0xdce04886750c6a) (w 0x1a3455b802f0fa5 0x1c2413281c71906 0x24433a833f06e6 0x11ec35441c78a3e))) (q (q (w 0x19d433384c10886 0x9560d4825486e7 0x71a04ac0650129 0xac441a41c7808a) (w 0x150c47442b183ba 0x2d4c10683f487bb 0x1da4048420d9906 0x141680b854c88f7)) (q (w 0x373c1db81f50e79 0x12a41af83e71832 0x10043cf816f0f5e 0x7d4282888083eb) (w 0x208c489891d120e 0x23a417b805b11f2 0x9540e3851f08f6 0x1514022833f0122)))) (q (q (q (w 0x1504440447b8122 0xd7c2bd8c508953 0x5bc3d788b11102 0x20441ee847a8a83) (w 0x73c6de43dd8122 0x1384213889f08f7 0x13744a4885506ae 0x291c5df8fa109a2)) (q (w 0x236c2a582150fca 0xf9e6de83e68a87 0xf740e385430121 0x10043b2816f0f5e) (w 0x11ec7d045438a3e 0xd5c3f28541084e 0x152c2a482150a0a 0x16c411816f0f5e))) (q (q (w 0x71c28f854305ee 0xcfc048825507ba 0x11ee3cc886684ab 0x1524523835709ba) (w 0xbdc02d8823042a 0x24428f82550a86 0x19d413b83dd038e 0x140a048c0450122)) (q (w 0x13cc54941c785a2 0x15d212ac1cf021a 0x9f414043dd81e6 0x263c1b0835d06b2) (w 0x16c3d787451046 0x23a417b88370802 0x11404885e50c6a 0x141602280668503))))))))) (q (q (q (q (q (q (q (q (w 0x169c7c684291b79 0x23a441b87af0502 0xa0649680910732 0xa021ccc4cf1441) (w 0x2dbc0484281808a 0xb1434942818502 0x147e63e80908853 0x1b542738e4f0e09)) (q (w 0x3c8c35a86b906ae 0x10043cf85d705ee 0x244641805b1046 0x1c3404880970502) (w 0x25e022851f11d2 0x8c22a1c51f0e19 0x147c14085430146 0x3c0de45458122))) (q (q (w 0xe042a289a90826 0x82c4944097812e 0x263c3a2827d1226 0x17940b7840111f2) (w 0x1ba4048863511d2 0x25e04b80450502 0x1b2c20a835913d1 0x208c17b892900ce)) (q (w 0x18d40b7805b0f5e 0x24447486e90bca 0x25e04b80450502 0x24404b81830501) (w 0x54c2468a94837b 0x3ec4334153866a 0x2d74289835f057a 0x14cc2a98c831102)))) (q (q (q (w 0x6f42a1891302a6 0x1140488281012e 0x12a415f8054812f 0x9b445880fd1102) (w 0x23a448988f9120e 0x1140de80970a3e 0xd5c1af81fc80ab 0x1542a188e9131e)) (q (w 0x2445b780450502 0x227c4bf898e80ab 0x14c2048c33f002a 0x101419580171906) (w 0x2407b8540812f 0xb4048809711d2 0xcfc01c89128123 0x22c413680911162))) (q (q (w 0xd1c48d4039808a 0xb4115822e8123 0x3ee02a82d90146 0x228c2998a57131d) (w 0x1ad436a816f0fda 0xbdc02d88230bb2 0x24a4491891d11f2 0x10043cf80fb0626)) (q (w 0x23a402a82f70072 0x28dc07741539226 0x3f545408db50312 0x41c17d80570092) (w 0x941a5804703de 0xecc6de800f039a 0xb7c243838f025a 0xb6405180270482))))) (q (q (q (q (w 0x10043a2879f067e 0x23a417b803900aa 0x7d4557400f82a6 0xe448e88f9120e) (w 0x244c4748153001e 0x109448b400f808a 0x21dc2ae888e804f 0x263c453835f050e)) (q (w 0x7ec1ab87628073 0x15743988dbd0aea 0x15040b787af067e 0x208c2ec86b50daa) (w 0xe449482f700b6 0x23a402a8923001e 0xbdc200879f01f6 0x153c048404791d2))) (q (q (w 0xbdc19f85d9131e 0x512048c05b1046 0x1ae427385410abe 0x248c04886b50daa) (w 0x14e417b805b1046 0x11c474800f00aa 0x3be079898e808f 0x74407c85291b99)) (q (w 0x22041af898e81f3 0x23a4023800f01f2 0x1b544cf8b98808f 0xe42ec85390d6a) (w 0xbdc491805b1046 0x23a402a800f008e 0xe42b280228073 0x8e0078055067e)))) (q (q (q (w 0x1b5429c854b0289 0x24435c86b509ce 0xbdc007805b1046 0x23a402a80231246) (w 0x8c2b780ee8047 0x3e02288e9001e 0x9243b582f90969 0x2c941ef8dce8047)) (q (w 0xe617b859f03f2 0x2472023c0551245 0x23a402380398072 0x1004511879f001e) (w 0x4ec00880c6801f 0x1e8c07e897e8023 0x11e4c7833f011e 0xd6a047c0371225))) (q (q (w 0xbdc1a58bd90022 0x23a445884010f3e 0x2aba008c00f0bca 0x444c7809186be) (w 0x248a008c04511d2 0x23a445889290152 0x15da054c0550022 0xada063c91f058a)) (q (w 0x28a407181ef11ea 0xb144ca86491206 0x5bc40b87af0bca 0xabc1db84011446) (w 0x2bc2077c247067e 0x224c49380730b62 0xabc1dc80c701de 0x5bc3d785e3067e)))))) (q (q (q (q (q (w 0x12a41e888f8818f 0x244c06386e901c6 0x205c00785e50bc6 0xedc0b789290152) (w 0x248c17b83c70b3e 0x3e008805511d2 0x22042ca855f1275 0x504483800f01e6)) (q (w 0x375448181e503ee 0xedc4948415132a 0x130c2cf8c81076a 0x23a417b8923048e) (w 0x288c0b787af0152 0x15400884010e8a 0x11a40bf400f808a 0x460a180a30806))) (q (q (w 0x1e425786390389 0x1832054c22d168a 0x12da063c4630a1a 0x16c442d884b0a7e) (w 0x154c0a340e381fa 0x36f407188b081df 0x24b4281857505a2 0x38e00a892901e6)) (q (w 0x38a07cc2e31251 0xcb41e640e3808a 0x1d942ef800f067e 0x9b207dc0550802) (w 0x25c209dc33f065a 0x162c1658c190a7a 0x110425488810a12 0x241c25280fd08b6)))) (q (q (q (w 0xcfc54a832d05f6 0x10542ef88e9001e 0x1540b787af1252 0x12a20a0c0fb1162) (w 0x32c07e85b1132e 0x177c007833f065a 0x3ec458892900aa 0x1502065c14111f2)) (q (w 0x23a40c6803701de 0x38a01bc0cb01c6 0xdc45880cb0022 0x2abc2d883e68023) (w 0x23e410582d110ce 0x5bc01b88b10022 0x38c37488e91252 0x4648980cb0bca))) (q (q (w 0xb144918b251239 0x23a42008a231252 0x23e201bc0550022 0x5bc254820b01de) (w 0x179407186e911d2 0x24a400882c5006e 0x36f2008c0451226 0x22c4008857504aa)) (q (w 0x6d201bc01501e6 0x14842e740cb8146 0x157c2ae81d71f62 0x23a400782871132) (w 0x22c42a080370022 0x71c433400f91d2 0x24a44408afd06be 0x3f42b2888107ce))))) (q (q (q (q (w 0x3e00780370022 0x23e44338a6900ed 0x22c482c80379162 0xcfc00a80da80ef) (w 0x15742a040db801e 0x22c408c82871132 0x4406d800f11d2 0x38e07c800e81b7)) (q (w 0x3ec42af8f11010d 0x22041ab8f950aa2 0x37540338dbd0aca 0x1ebc00880db0d96) (w 0x24a400780e302de 0x460548866801f 0x11400740879246 0x2a600d86ea801f))) (q (q (w 0xe6206dc33f063d 0x313430c40e38cf2 0xfb41d4834081f3 0x1ff420087450bb2) (w 0x208c17b84091012 0x107207dc35d00b6 0x24b208cc503057a 0x3c35e88e9013a)) (q (w 0x23a204ec0151162 0x288c491809d0072 0xe602a84010f3e 0x10043b2806f0081) (w 0x263c07d891c8083 0x3c34588e91246 0x11401c86e900aa 0x1be0e784888073)))) (q (q (q (w 0x9ac35e841b003d 0xfdc64f8cec803f 0x19e455b805d093e 0x1542ef813a80bb) (w 0x36a04ec8b10072 0xad206dc0550072 0x290c2588473018e 0xedc1da80fd2086)) (q (w 0x247449683610b4e 0x20b43d7833f1226 0x31e04e88e902de 0x16c439e8c5910cd) (w 0x116c220858b0a6e 0x3f400f8881094a 0xedc6de83b5057a 0x1ebc19f84270a06))) (q (q (w 0x244c37588e902de 0xe40638c35120e 0x24400786bd013a 0x9146de401f813a) (w 0x5bc3d7892d0b4e 0x3c00f809d0aca 0x1bc07e855a8073 0x27400f800f0072)) (q (w 0xe63858250803f 0x1be7c685470b4d 0x241c09a85b11131 0x2c94161886701b6) (w 0x288c4919065123a 0x7c47480550802 0x24f200fc045013a 0x24635e84dd00ca))))))) (q (q (q (q (q (q (w 0x410c23986150961 0xb1c1db83b501fa 0x244c49683610b4e 0x7c2f2868b067e) (w 0x14e4007816f0f5e 0x3d4029409d91d2 0x2741f186770aca 0x14e44748047001e)) (q (w 0x1ebc0374047803e 0x14e4023892d02de 0x155c0464047808a 0xd5c1af8ca080a7) (w 0x3c30d88e9131e 0x3a037c047003e 0x236023801f0232 0x10ac5ae409d80de))) (q (q (w 0x32ac36e86df07ea 0x2741ab8ff91d86 0x7c007804700aa 0x2daa037c04500de) (w 0x2341ab8ec30d76 0x3c03784990bc6 0x154023833f003e 0x4944ed400f808a)) (q (w 0x19dc0788e0b0a96 0x3e842a583350c36 0x7e30e85e30a36 0x43c023c00f11b1) (w 0x1be00a88b100ab 0x227445783e51149 0x11a046c015001e 0x3fc275409d971e)))) (q (q (q (w 0x22941a1835715ca 0x3c44e88ab115e 0x57402a809d002a 0x9fc44e40c7813a) (w 0x66444e82e5001e 0x3c00a809d018e 0x12045fe409d80aa 0x9fc02340c7808e)) (q (w 0x31c16c856d01b7 0x3d60368bd881e3 0x3ee0168c690011 0x3fe16c851509b1) (w 0x46671585691131 0x6240f080eb005d 0x11144598587030e 0xbe2198e650096))) (q (q (w 0x11d408181e101a1 0x127c6da8a8109ca 0x12ec08c802f126e 0x24a4458890710ce) (w 0xf1416a88e91226 0x42400480ff057a 0x44407d830505b2 0x27407880c70bbe)) (q (w 0x424228402f808e 0x3ae04d8e7c8097 0x1540238111005e 0x2dc41b88170805f) (w 0x20422f8fd504c2 0x11c088804b0422 0x36404e802f05b2 0x27601780470422))))) (q (q (q (q (w 0x3660bf83ef0299 0x3ee5b78c8b05c9 0x1140178047013a 0x2761c88714805f) (w 0x5b41fa8ce102d5 0x256400e80091f3e 0x31c126854b0212 0xbc29c804701e2)) (q (w 0x93473e40f185b2 0x11c06380f10136 0x52063c047021e 0xbc063889d0322) (w 0x31c01780cb001e 0x31c0c9802e8197 0xbc0c8853881e3 0x1b1c26d4119818e))) (q (q (w 0xbac5f89075088e 0x49c129844f07aa 0x28c15d822f1faa 0x32c10880f10232) (w 0xbe063802f05b2 0x8546418cc907e9 0xdcc26383710147 0x3ac023802f0102)) (q (w 0x31e02385390222 0x934017809d0dd5 0x27602a8047018e 0x2df4046804b06cd) (w 0x12e023802f013a 0x122c0f681a901fd 0x13d4018408d805e 0x3940468e7c8063)))) (q (q (q (w 0x27402581110332 0x11c0878047005e 0x178c0d489a08097 0x92c04089bd03da) (w 0x12c108802f00de 0x11c02580fb008e 0x15e42328662805f 0x176c35a86ed0852)) (q (w 0x1cf41c387f91026 0x205c51188230936 0x16c1da83b706d6 0x1b2c033816f0802) (w 0xed40f8404b858a 0x100436580671446 0xf5c43f408d858a 0x17840cf826c813b))) (q (q (w 0x90418140c7805e 0x36f42d48caf0cae 0xc43ca812d02a2 0x24a4004830f09fa) (w 0xbc016844b00b2 0x19fc384806f0222 0x6ec4748047035a 0x112c0d580588063)) (q (w 0x16601880470222 0xf4c1d981871b79 0x11d405281e1009a 0x110c67887c10356) (w 0x8c4201806d02fe 0x44401782c501de 0x164018806f008e 0x5fa026c8b11252)))))) (q (q (q (q (q (w 0x17fc5d786510886 0xc402687090bba 0xc633f806f008e 0x13633f81bb04ed) (w 0xc4026819100dd 0x209c2834031808a 0x1fc03d8fb30002 0x41940f9848e8003)) (q (w 0xedc1b180c500f6 0xc8c47480090cca 0x100436580671446 0x22c401782c5001e) (w 0x11c08889290062 0x1624000404d805a 0x1b2c5ec88210646 0x2d841b288dd14e2))) (q (q (w 0x1ba400788e5113e 0x6017803100de 0x17ac2bc840d07f9 0x1ff40f981e50c16) (w 0x3ecc39987c900b6 0xd6a02cc07b00fe 0x1641b140a5826e 0x19c3328323076e)) (q (w 0x11fc00782c50d96 0x1662008a23005e 0x8840af83890725 0x40a448f80271512) (w 0x288c0528059122e 0x29c420089f51012 0xbc018806f0dd2 0x6458804d0002)))) (q (q (q (w 0xc402381a704d9 0x9e45880018002 0xc82018c06d01b1 0x51c06c84e30a66) (w 0x244c82c86830806 0xbc03781110012 0x424023802704fe 0xe22013c8b1008e)) (q (w 0x288c12385d902be 0x644000404d8802 0x114458802700de 0x8840268b408003) (w 0x1ba40179059123a 0x2024474892300de 0x36c000868b14e2 0x40378183018e))) (q (q (w 0x4242308008804f 0x402381110d1a 0x1c24000826500de 0xd3c05a404d804e) (w 0x33cc64186dd0e06 0x3cfc5dc886680b3 0x130448380091246 0x69c474810900b2)) (q (w 0x1bc0238111009a 0x9c0008679005e 0xbe676849e804f 0x1bc0008183004d) (w 0x2d4c4d340019162 0x2013c4cb0a96 0x6023810f008a 0x1282017c679005d))))) (q (q (q (q (w 0xa4458404d87ee 0xa202cc001008e 0x162014c0470002 0x447c405980aa) (w 0xaa43d6888280df 0x205c63b884f15d2 0x22ac41b86070f5e 0x229c457889f1142)) (q (w 0x11c00a800100b2 0xb9c44c40a580aa 0x10043b287ad1162 0x22a4270885e816b) (w 0x30460485cc818f 0x30602d88230a96 0x3042ca81ff1161 0x1bc05a80c70bb2))) (q (q (w 0xf84200876511d2 0x2d605280590002 0xd6c24b82cd14ed 0x16400088ef114e) (w 0x131445840b5816a 0x323c73f8af48183 0x152c06087ad1662 0x1d94084800100b2)) (q (w 0x2d405280470802 0xd3c56940a580aa 0x13dc4bd880f1cfe 0x1c2c39082dd0a96) (w 0x2940238539016b 0x822060c0590002 0x2202063c9590066 0x1eb47d188830552)))) (q (q (q (w 0x1ee444f80010066 0x29f463b884f0802 0x228445584350c0e 0x402c8015115e) (w 0x1da065c0c1014a 0x401980c70186 0x30405280590332 0x52052c0cb00ef)) (q (w 0x15405288a700ee 0x414279810a80ef 0xdbc44f40a5839e 0x199445840c18002) (w 0x7645788d9f0182 0x429c807700b2 0xee420588828197 0x6bc06086cb1112))) (q (q (w 0x1de03b80010196 0x152c27b8a4f1735 0x19c1dc866c8197 0x43c03b40db8d96) (w 0x36f43654077808e 0xcec38040e583b2 0x18140c5847501a2 0x3c442bc83f51a8e)) (q (w 0x3ec468e84a51cea 0x36f405d40d1839e 0x14e40238077014a 0x36f2052c92900b2) (w 0x2dd205dc05903b2 0xaf451b850306ae 0x8440a180010716 0x415a075c077008e)))))))) (q (q (q (q (q (q (w 0x3ac1f188f908a6 0x1d0c3d784ff0176 0x11c000842d02de 0x3aa05dc077014a) (w 0x2a246eb83e303b2 0x29402c807706b6 0x11c08780bb1156 0x91c0258f1c814b)) (q (w 0x22bc44f85e5011a 0x1e4a00ac015001e 0x19c191804b013a 0x91c1db805b1046) (w 0x12e365808d070e 0x1b462b80871249 0xba475b8051163a 0x90408281cf0096))) (q (q (w 0x3f4529808d01b6 0x1f5c1ab8a7d1412 0x3c0698067086a 0x400a85e500b2) (w 0x294162804700ee 0x3946cf40159252 0x28240008223053e 0x12e03382c5086a)) (q (w 0x12c3c983691e39 0xed41db8247070e 0x3c06086cb011a 0x1ba403b85e500b2) (w 0x29400a805b1046 0x3446de404b8002 0x19c1d9835701ca 0x16402582c50d96)))) (q (q (q (w 0x24a400080a5002a 0x10ec1694015808a 0x1d941378225063a 0x6c42ba8a3d0ad6) (w 0x12e09883b90802 0x2212028c03305e5 0x3c46388c90096 0x40c00a868b0002)) (q (w 0x12e01480150aae 0x4007819d118d 0xa408180150aae 0x18942b0400f8096) (w 0x45cd8a470df6 0x2152025c54b002a 0x293c27084ed064e 0x40ec804b1636))) (q (q (w 0x10043b2854b002a 0x1945d28f8a8097 0x45f081dd041a 0x14e42a580150d7a) (w 0x1642f6835a80b3 0xa4007806f0096 0x2d4028400f8a72 0x540008047001e)) (q (w 0xc5c01485390a96 0x3e45880290002 0x7b2014c9b915a5 0x84404085e30a02) (w 0x23a025c46b0496 0x11a028c00f0002 0x11e00a861b0096 0x17040b4806110ad))))) (q (q (q (q (w 0x3a1c1ab853107ee 0x3fe442184a509ba 0x420f854b1736 0x14e40078051008e) (w 0x152c13d4001802a 0x1440008bbb1636 0x22c400a800f0a72 0xf244894001808a)) (q (w 0x602a8000801f 0x200ac35708f5 0x2840044047870a 0x112c0bc8c130097) (w 0x80c000825f0926 0x11fc22582730bc2 0x120c1ed40518002 0x128c566804a80ab))) (q (q (w 0x148c5d3843307ee 0x10d44b987130bb2 0x416c825d0482 0x248c494892d123a) (w 0x236402a88b08097 0x176447c8523174e 0x10d44b984010eca 0x24b4494891d00ab)) (q (w 0x90402580451246 0x438983f88097 0x10540218c9880b3 0x2364458891300aa) (w 0x226447c83bd123a 0xeb463981570636 0x1ebc38983af0766 0x1f54200876502de)))) (q (q (q (w 0x11c491804b086a 0x24a449680450002 0x160a025c3e100b2 0x161c291843302ce) (w 0x23e448e8db10bb2 0x40b787ed0e26 0xe5446a8e1880ab 0x43898d510762)) (q (w 0x1be180800080c3 0x203bc3070001 0x1c4400040818782 0x23e12f8000811b) (w 0x204ec9ad0001 0x58c00040a582ca 0x2ee1cf8000816b 0x2060c3a50001))) (q (q (w 0xeac00040d1875a 0x36e1d8800081a7 0x93a072c3a70001 0x1c4c00040eb808e) (w 0x3ee2cd800081e3 0x207fc39d0001 0x6e40004105861a 0x46612e80008217)) (q (w 0x2093c3a10001 0xe5c00041318616 0x4de1cd8000826b 0x209dc2570001) (w 0x290400041418786 0x53616d8000828b 0x20a8cb650001 0x200400041539866)))))) (q (q (q (q (q (w 0x57e67e800082af 0x20b1cc230001 0x20340004165872a 0x5b66c7800082d7) (w 0x20b8ce270001 0x10fc00041799bba 0x61e719800082ff 0x20c4cee90001)) (q (w 0x11c777418b9e06 0x64e02383be831b 0x20cec4710001 0x3b74000419fa026) (w 0x6ae7868000834f 0x20d6c9f90001 0x129c00041af9092 0x6d659380008363))) (q (q (w 0x20dccc730001 0x134c00041bb938a 0x7163b88000837b 0x20e3c42f0001) (w 0x58400041cd8892 0x48e091800082c3 0x20e7c7a70001 0x1efc00041d18612)) (q (w 0x7863d8800083b3 0x20f8cad50001 0x135c00041f38406 0x3a6074800083eb) (w 0x20fbc62b0001 0x137c0004035806a 0x7f662f800083f7 0x20ffc4e90001)))) (q (q (q (w 0x13c400042038622 0x82e24980008413 0x2110c4f90001 0x354400042238b72) (w 0x8ae2858000844b 0x2116c29b0001 0xd54000422f9eee 0x91684380008463)) (q (w 0x208fc11f0001 0x2b3400041df83be 0x8d611a8000848f 0x2125c0470511) (w 0xf64000424d84b2 0x18e0318000849f 0x86a000c0e10001 0x11c00640e1808e))) (q (q (w 0xee023803a801b 0x24a2023c3e11245 0x11c48988b100aa 0x11e02280590482) (w 0x40202ac37903d9 0x12c023809701ea 0x59c030404b9162 0xf84023804b1162)) (q (w 0xb6461a8047808a 0x203c05d8c968097 0x177c08c804b01e2 0x2204bc04707c2) (w 0x3c427b80b71602 0x1b9c59787248177 0x30f427b80f10176 0x108c04540bb95fe))))) (q (q (q (q (w 0x5040bd892f03da 0x29640ea8c8307ea 0x1c459e80030226 0x13dc07880d1192e) (w 0x48425988f88117 0x29404e8c3b0a66 0x2ec01c808b025a 0x24a405b880f15fe)) (q (w 0x25c02383e10bbe 0x2ff201cc0450096 0x12e01c80478232 0x91400480b501b5) (w 0x22e078802d0222 0x2e9c0f782b917b1 0x242c4a18a6b08da 0x1eac45289111212))) (q (q (w 0x24a421a89731016 0x25c082880e812f 0xe42ef804b0116 0x8140fb404b87c2) (w 0x424115408b86ea 0x276085811f012f 0x2fea052c0390096 0x3c406d81f5016a)) (q (w 0x12c01a8039014a 0x1baa01cc0450072 0x246a01cc03901e2 0x12441c6404b942a) (w 0x7b402a85850992 0x89406d80df0856 0x8b407881fd00c2 0x11b44d888ce80ab)))) (q (w 0x2d6236891c814b 0x247205bc2bd058d 0x92c48340df8caa 0x5ee202811c8243) (w 0x75609a82f50899 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1499250),(6,299610809315747334515996196889),(7,136354878718135),(8,911224825362459704858342187055),(9,517972787932028935),(10,101714489630752),(11,1728719),(12,4746655841446735737747258354049070),(13,16846266539),(14,14497210569),(15,616566985978867840024805531694),(16,1071983720074961031),(17,4125801216374110231535199050606415046567591942),(19,9187564039927309656179),(20,75869282744861756715630768),(21,62871559003791606865297543),(22,14698537099),(23,8892384613398117736590),(24,136904701501455),(25,121510666289266),(26,16711606451),(27,579421832443497172222477598746),(28,1035951074295660590),(29,130870426294833415283015711),(31,34760565381062160053256230),(32,3948044602131592912907),(33,827030388608137522873677111307),(34,33),(35,12282322990),(37,9150639029324633497699),(38,1071971074416164935),(40,1058472370967797806),(41,8892344040315849670689),(42,4888640139939753251634003684778030),(44,14698537006),(45,420),(46,886437914542995161661605470246),(47,72845455256518530608226440),(48,579422134675060176569446064174),(49,1080994768225058955),(50,132503030603822),(51,62126165450784),(55,12282405043),(56,120960977158258),(57,66524144861216),(59,12148170899),(62,75264524637605818114097266),(64,12685058205),(66,23575750664013640577925126),(67,911224825362865045867638415407),(68,79724190720046),(69,136901479964718),(70,2056427),(71,15771983918),(72,1085491215993020462),(74,1085481321864765486),(75,100616790655022),(77,113809051181102),(78,136901479981102),(80,113809051148334),(81,9187564028380088541299),(82,59489240927859545990974223600937484326),(84,132507057348654),(85,68010158000120707742744718),(86,579425458335449234233570484240),(88,1035928528602734689),(90,108207346902782001944551462),(91,100067437387808),(92,170427993604121),(93,9150639027132254568562),(95,113809185431598),(96,16845725851),(97,9187559533578030284881),(99,616566683599811958333391380594),(100,9187523484986579861528),(101,75264118786715449655148658),(102,1121523315909550194),(104,137451571331226),(105,137451571396762),(108,136904701501582),(109,137450900242586),(111,109416272695370633831899178),(112,7342497225312352008637223834566662),(113,1085481322938622097),(114,103366039781530),(116,15503081518),(117,1342130966025822218),(118,1441283825912373280),(119,136904701501593),(120,2056411),(121,16643465271),(122,9596829727),(124,36271907132028932963270696),(125,2056306),(127,16845873323),(128,69520872399636293500321838),(130,12282388594),(133,11611234350),(138,123705863839768),(140,11476754478),(141,70730425570698803507068954),(142,70730204160225928132247598),(143,136901479989383),(144,65890626570053295817523249),(145,129758144512046),(147,16845791403),(148,109416420787237731149889578),(149,12322888955435275247623),(152,12282388627),(154,12685041835),(155,16845873331),(157,11611234443),(159,103911432511520),(160,12684992669),(161,16040910894),(162,10671579270),(163,15503917263),(164,9187451426292628529286),(165,8855473083357954768943),(166,113811265773614),(167,157232310509594),(168,1949810),(169,1949931),(170,972892982260392079),(171,16175128690),(172,65894057930196371574030368),(173,131957301944492),(174,9150666053128870813811),(175,1925327),(176,120960977551519),(177,136904365744242),(178,9224191776658681651246),(179,10402136095),(180,157232310509582),(181,120409141100703),(182,1126003271674355866),(183,413),(184,846776797584769178),(186,3579078221300144398361),(187,6774919089568719059797132448415758),(188,6936795525814429106322),(189,70730204160195141538209838),(190,1288047087694594062),(191,8670987648019867975726),(192,1468231208118312966),(193,136905372786895),(194,1072128011231973144240528285721),(195,138004280434854),(196,100617327837352),(197,129207314825355),(198,2250736989464842010634),(199,70730425516595134570651674),(200,136904701649103),(201,274748167525040156),(202,8855491120853323202574),(203,1121523315506749554),(204,15771516974),(205,2332742040212813377453618920423455),(206,1071951828801929262),(207,12684951709),(210,554663030772336848386302378015),(211,1974507),(212,132503030833198),(213,1925351),(214,10537361542),(215,1125998874835779738),(216,9224425977034451271727),(217,594278926746589194618074308696),(218,100616723710066),(219,1396172513092231215),(220,9224218813652360577139),(221,129204562944139),(222,129204562903086),(223,1396179110094749715),(224,53332421509149),(225,86871620321313),(226,1949915),(227,8670987648567409328174),(228,1121523314097201198),(229,56628540227631),(230,1130540411842781353),(231,103366375194738),(232,132507191648370),(234,74962219314641278325375022),(236,8670789457197181001843),(237,10551947481160811274251),(239,2056419),(240,129205234032779),(242,222104838832168),(243,767592345856524664549379858479),(248,14765744275),(249,12281856078),(251,136901547188390),(253,8892154900677513232430),(254,9224191785455781560435),(255,1071953478069346350),(256,16779141166),(257,15167807602),(258,100616656707630),(259,127004935774254),(260,8670663344861400154158),(261,1035941725963640878),(262,75264524637602518773891187),(263,100616522227758),(264,127005875298350),(265,127004801294382),(266,136905372541043),(267,9224362949183616008306),(268,1035920284480225327),(270,8892384585907574980655),(272,131957167767598),(273,13892468782),(274,137451101569178),(277,94018043166766),(278,1085493966248714286),(279,113810125070481),(280,1302574),(281,8781483443983997845550),(282,129202952192046),(283,1040455770146414638),(284,619036214013429185887015944234),(285,74962256325246109491863718),(286,136904768585912),(287,39549198338896395907465512351268126766),(290,100617327558790),(291,137453651968147),(292,32340684347767820887670790),(294,1058445979601313907),(295,581897712522117480069255290926),(301,1504245711217672206),(305,1085462629361762350),(307,16040943662),(308,1053936882281431087),(309,1121528812326428718),(322,9150404794864540024864),(325,130307833176253),(326,10201014327),(327,72846562295386971605172393),(328,318540521099832580475467690464295337975814),(329,127008761307337),(334,1360113478899417102),(335,1360113478899384334),(336,1071953479747289134),(337,97318256042030),(338,97318255845422),(339,131403519189038),(341,94019452526638),(342,711599530671603726),(344,338961285010717125807891950385433435898000),(345,132503030800430),(346,53332488683552),(349,1071950180943773742),(359,97318121644078),(363,8855513644349823500335),(364,16040714286),(366,16040878126),(367,70730204160225930078437422),(375,1071960626773999662),(378,136355885252797),(382,614091106047884545611942690984),(383,8120623154),(394,819754100241612915),(396,7969939295831846011032),(410,9187564043225642967086),(411,1058472919918108814),(416,61484056204830836598152633370943086636),(418,1396146674501828646),(420,170428060852262),(421,170427993702438),(429,2147737626),(435,74962293200719308578742414),(436,113252852039711),(445,1085497266461089838),(447,136351858475160),(449,117269752542751101043810383),(465,1103501769634365555),(471,1441251944437350432),(487,66524480462880),(488,8855477611153214087283),(494,136343468826656),(500,175925887369248),(501,175925618933792),(508,16778911790),(512,432),(515,71939609680754869359657007),(516,416),(519,8523413689381266964527),(522,1441214006856851488),(523,1040428282355720238),(524,1288072926284996615),(531,175925887434784),(533,132503232192558),(534,428),(536,8781442906089055207470),(538,424),(542,1085464278629400622),(544,53332220182560),(553,86871082917903),(554,981899631557959818),(555,9187564044321865908271),(556,517972787932479526),(557,53332488618016),(558,130853695971374),(559,1040432130646196270),(563,1071984815761375278),(566,108203325485551235583762470),(567,6125438744705404038538038238920710),(571,9187460449436949430387),(572,74962256293718160435380270),(573,79168595681312),(574,1085468126920122414),(578,481935193277063238),(583,26391433527334),(587,43432857034769),(588,75264524655623515695136815),(590,1121523315976249390),(600,66527433523256),(601,508960090113040416),(603,4464621025927824343072),(604,544997684231667760),(606,127008760717358),(607,11807033199947459985440),(612,72846377850447738092994606),(618,132505379938449),(621,1040432681274720302),(631,14295916658),(635,14698569842),(637,927828394523099279),(641,3758489632),(642,7583760431),(647,74962256293718159294316590),(648,1040455772629164078),(652,621521164245916521515055407150),(654,409845160357371918),(656,1013431426220671090),(657,58830449360938),(659,75263749811297729922900116),(669,1071947980309143598),(682,9187559539076863623283),(683,132506251927705),(684,83566910693408),(686,123708950945945),(688,1121523865396904051),(689,517973337956999210),(696,1441182670305615901),(698,4026990624),(708,50029926801427),(721,123160135155868),(723,1441218405239021600),(727,62126165319697),(728,10671595665),(730,463901001410535438),(737,9187577545776375971992),(738,12765845015779298992207),(752,15436898419),(753,15705333875),(764,129665928211793454126301276),(776,1085497268072366281),(792,614091105900306089425457766568),(793,74962256325246109491724454),(805,1085496168560328873),(810,109412029908202684592807978),(842,1657386792527724592),(843,1657386792259289136),(848,1499160),(862,16175194158),(863,134705409843314),(865,134704335839346),(869,62126433886240),(870,1126034062429274226),(878,136905641074802),(881,136355885195379),(885,16779190318),(889,1693419988130267192),(892,75264672225065357979205747),(894,131957033476281),(918,463901001343385614),(919,213856219643910),(922,218254266155014),(923,213308745809960),(924,222652312666118),(925,224851335921670),(929,3514655),(931,136904298856608),(933,3514641),(945,136905573728409),(946,3547423),(950,106394622638973023098249248),(956,3186987),(972,30789479956497),(975,3547447),(981,1117024664419754081),(982,15100780689),(988,3547457),(999,3383631),(1003,3514703),(1009,3514715),(1010,8486515705333084176584),(1019,614091106047884545614090436808),(1022,3449191),(1028,3416427),(1029,3481963),(1031,124259512238194),(1032,16175161458),(1036,136904768463029),(1038,1085495068646301872),(1041,3449203),(1050,9187523502580377649304),(1052,596758434119136656263451410584),(1054,9187564047073933918377),(1062,11142297321521979711530),(1073,12987016787981905428497),(1085,1040432681274703918),(1096,69521278381151396682121331),(1110,9187518998981891260583),(1117,8781587041621451587723),(1119,8486511180284925698087),(1146,127008761307302),(1152,123708950913169),(1153,1360149213027319846),(1177,16779108398),(1184,1117024661197414432),(1186,9150621011629736509529),(1187,4462635249165255837419295248351370),(1188,9187564034978970435768),(1194,136904768544952),(1195,981868287690743863),(1197,3383599),(1200,53330340937759),(1209,3481959),(1212,74962256325246109491986630),(1213,1121520016971898994),(1217,1071971074416164999),(1226,1441214006924009504),(1231,1121516167875862643),(1234,10604478497),(1236,123155906691105),(1242,9261351006325603614859),(1246,1121528813870399654),(1248,12214280217),(1254,1040455772629549103),(1255,69521278381151396480745587),(1262,3514721),(1267,3449143),(1278,1013431426891784399),(1281,75264487744115471537471603),(1284,3481903),(1297,3547439),(1300,1117015865104793657),(1307,131953543487632),(1309,126451555590243),(1310,4026925088),(1315,9187514500330670375112),(1319,1035946675645587662),(1331,8633787858466026315806),(1333,8634112177563386011744),(1334,8265123215508995563547),(1342,3481969),(1346,75566645362495540570570894),(1351,69520835506133846053937167),(1353,10671440006),(1354,1302666),(1359,1008925625757204537),(1361,1918659564040838266886),(1363,13208332681418425950255),(1365,1080950781651591198),(1373,1053957225595887754),(1374,9224444022773874122891),(1376,10671505546),(1384,13577731441902855397424),(1387,1657386792527863825),(1393,120410080493682),(1395,71333560143779537324466315),(1398,1085491220020134095),(1404,75566497788542397917061258),(1405,121510599155912),(1408,9224489053821271597170),(1409,74962293218737005958660296),(1412,136904298930380),(1414,9224489053821406429298),(1416,123709890977992),(1418,824247253099315344),(1420,9261351021170822717648),(1421,132506252378321),(1422,87421711687819),(1424,8855148803290573307934),(1428,12322906976431257542670),(1429,1013397337668722827),(1434,136905573990569),(1438,1126020317460406426),(1443,1126024165952209010),(1449,1121528812863561843),(1450,1612345298024603689),(1473,66497856869814173953056908),(1477,14497235079),(1482,1035946675645563080),(1484,9187577558973267321032),(1485,136904298954960),(1490,130307229155533),(1491,13208413754460270772294),(1493,981903480251269235),(1500,8781587041621451612299),(1503,9187514500330804592840),(1504,16779190507),(1508,14698143899),(1514,9187523493234528813208),(1516,2147737614),(1523,25840670990353),(1536,1040451375187173491),(1537,16779190479),(1539,10604372000),(1542,119860794826867),(1552,75264487744112722489966707),(1555,4132561606655254822952),(1571,134702255104115),(1572,120407999996018),(1577,128107802738802),(1580,1441182120080048145),(1581,9150666051479267827827),(1587,1013429776818970739),(1589,9187537010630480781426),(1590,1253514),(1594,9187564047074537840816),(1599,1103481976277581939),(1601,16711885004),(1609,136354475475033),(1611,75566497788542397916987506),(1614,108203104088588605979025455),(1630,1121517817747382456),(1631,127558852821199),(1632,932333094467485841),(1640,1121530462131069129),(1645,1121530463204868153),(1648,1071971074416402571),(1650,13208413748962376736809),(1660,936862535235256395),(1690,136351656902713),(1691,9150404803109803728950),(1699,123709890822301),(1700,1013428677374443677),(1703,1121515067826962569),(1712,589330188904001239532652576906),(1721,1269903),(1732,118760544723082),(1733,9224444022773874532522),(1752,12987016787981905813536),(1770,11806425144171730042905),(1782,8892402628897749205164),(1793,119857237205085),(1813,123159933321309),(1818,123709286916241),(1854,12282052742),(1862,9187564047075141615785),(1863,136903292166328),(1867,123709890978009),(1889,1121530463808970936),(1914,1013430327245922507),(1941,8486430115490425069607),(1944,8265123242997524987979),(1968,34155733486838174024327200),(1989,8892402629996791070865),(2000,1121528813467697312),(2007,1121520016233693344),(2010,1085491220019667089),(2016,614091105900292572028834799814),(2020,7261399777570449922909246547361830),(2026,1071953479478657070),(2030,1121528813870096557),(2031,1121528812259319953),(2059,136901614207129),(2072,86871888822305),(2106,8781690634856765464745),(2122,828762947891314822),(2124,11544100917),(2127,10201538617),(2129,1071953479747092526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564240 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbb446c82ff1259 0x13bc39081d501a6 0x3ec101822b1602 0x7d61e788d883ab) (w 0x86e1d98203925a 0x233c46586551191 0x99c55e817e8497 0x9c41f44251811a)) (q (w 0x4b41ad88b084a7 0x9440b2817e84ab 0x2142b3886282ff 0x248c2ec80130a46) (w 0x404120816f0fda 0x2f64036811d080a 0x1784110820b08fe 0x2474483813d0272))) (q (q (w 0x10043b2814f1252 0x21611180391162 0x106408ec58901c1 0x248c47c85d90086) (w 0x8844948907123a 0x1f5c20087650bc2 0x22c421a880b085a 0x10e01c80850332)) (q (w 0x36c42c4872f0705 0x23e425981db0832 0x1fb420087651246 0x10c494890702de) (w 0x11401c80851162 0x99c0a940439226 0x10c04686ea810b 0x2342f0817e8273)))) (q (q (q (w 0x53e1648a3c827b 0x1b4192851d0325 0x1814233821f0de6 0x9d435e8ded05fa) (w 0xd8403985a7057a 0x5bc41684010f72 0x54e496822d120e 0x8b435e84c91bd9)) (q (w 0x10c0a988b082ff 0x54e46c80390272 0xaf46138e8d2131 0x1a2c4b0850304f2) (w 0xd0413c814e8333 0x158c29184370332 0x10d44b986e90d16 0x248c2ec805b1046))) (q (q (w 0x53e20087b918b2 0x28f428183590319 0x53c120817f057a 0x219c2ec8c590082) (w 0x8b435e891d1246 0x22c404a84010f72 0x4e40a98039120e 0x1baa020c8d90086)) (q (w 0x10c020814f81f6 0x10c04a89a91226 0x248c2ec811c8083 0x76c21a880b123a) (w 0x106408ec4010eca 0x53c200876511f2 0x10c01c88b1120e 0x10602281390082))))) (q (q (q (q (w 0x1bac110400f801e 0x17844918043811a 0xfdc00982908273 0x7dc0f7845917b2) (w 0x2fc0ce81ed06e2 0x2be16c808b015e 0x19845aa83230325 0x2b5c2d78a3d0382)) (q (w 0x205c43382d10976 0x176421a897302de 0x10c4948907015e 0x22c448e81390bc2) (w 0xdec00d90a2815f 0x4e616c8065017e 0xdc405184c11175 0xb64045826303da))) (q (q (w 0x7da04dc22b0136 0x42c15581ed06e2 0x26c00441538116 0x11405781090222) (w 0x244c01c8041001e 0x42c08f822a801f 0x12141fd811c8137 0x248c48388f90956)) (q (w 0xe449488b1123a 0x2be2f08043001e 0x216403281ff1cf9 0x44435e88eb092e) (w 0x176409580e0823f 0x4ae48e80e18872 0x23e40ed89230b12 0x1f5c2008765023e)))) (q (q (q (w 0x10c21a880b085a 0xe405788b10bc2 0x382057c00f0082 0x1d0c3eb880b03b6) (w 0x23b42168589086a 0x229448488fb1216 0x10c0078045015e 0x10400080390bc2)) (q (w 0x74588400f8462 0x3c12381f11dea 0xa1200ec22b01e2 0x40449483b3017e) (w 0x7402a82250372 0x160200ec05101e2 0x101425080ab13fa 0x2840788a851dea))) (q (q (w 0x7600782d9003a 0x3c40478af90455 0x56c167828e8073 0x7c40f680a70b22) (w 0x8d46c58123038e 0x1840fe822504ce 0x3c07881650072 0x8e200ec01d0bc2)) (q (w 0xecc06982ed1476 0x3c4491892d075e 0x904047816f0f5e 0x3c400e800503fa) (w 0x3c42c88216803b 0x177c0c582088083 0x1c474b8b8b161a 0x3c02080f109ee)))))) (q (q (q (q (q (w 0x160c55d85cc8087 0x74021405181e2 0x10ac264881c803b 0x23c09e82250442) (w 0x2d2021c5e1011a 0x1ca02ac43512e6 0xb6402a81ef0a76 0x15649188d9125a)) (q (w 0x1d0c02a806d02d1 0x10c4588929085a 0x1aa202ac01d001e 0x132c1b382a50152) (w 0x7402182d900aa 0x37c4914055801e 0x202c12088f9120e 0x3c0218055086a))) (q (q (w 0x31b425f4055803a 0x5bc3d78119057a 0x7bc05b82a0814f 0x1c7c1768929014a) (w 0xebc1d980d101ca 0x1ebc3cf89731246 0x10c0b78401086a 0x154496800f003a)) (q (w 0x29405b817e814b 0x3c0218055125a 0xbd4366401d803a 0x752021c0fb026a) (w 0x15600e808f0bbe 0x3ec06883b303e9 0x7600e8055125a 0x15616c80a11305)))) (q (q (q (w 0xe8a00ec2550039 0x92c46840a181ba 0x82c0bd8100814b 0x2ae2ef80ba8153) (w 0x68c04880530385 0x76022801c80a7 0x24627b8e8f177d 0x1c8401c82a70055)) (q (w 0x1b42298e3501e2 0x1644588874302d2 0x42c2ca806b11f2 0x152c028859300c2) (w 0x8840788165085a 0x3c00e80590bc2 0x95407886eb1162 0x13344a381dc8057))) (q (q (w 0xfcc5cd822b01ee 0x280c3708525188e 0x267c2aa8b991842 0x82c08580ff0a96) (w 0x3c00e802b07f2 0x14460380a880a3 0x2e62028c02b010a 0x303452788910a2e)) (q (w 0x10845d540618a96 0x291c5cd83f10ac2 0x144030c54b00c2 0x146015801d001e) (w 0x2845cd81550151 0xfe45cc8a030182 0x144030854b133e 0xac00e800f010a))))) (q (q (q (q (w 0x1ae07b822a80a3 0x57c03580f50151 0x1d1c45880550562 0x254015854b1736) (w 0x7400784cb04d6 0x117411f405580a2 0x145c37f8b350d46 0x291c5df89cf09ba)) (q (w 0x15435e854b16a6 0x74007802b00a2 0x3ebc09283188057 0x13dc40780910a42) (w 0xfe4065854b12f6 0xac0a882dd01f6 0x1562028c00f003a 0x34c0d783b303ae))) (q (q (w 0x1ae6688b9880ab 0x1ac361805511b1 0xcc2e78b9b149e 0x3ec1fc814f01f6) (w 0x1440a882dd02c6 0x954007801d0056 0x114007801d0a96 0x25c06d401d8462)) (q (w 0x444078802d048a 0x81484a402b803a 0xd5c15e81ed029a 0x2040a08575147a) (w 0x72028c1110766 0x427c1f54055808e 0x394122814d057a 0x1442ae8055125a)))) (q (q (q (w 0x10043dc8111001e 0x4cc1ad4051803a 0x226401589071162 0xdb4350405180a2) (w 0x25e1d98575012b 0x125411940a181ca 0x1c1c370853106a2 0x18bc61083a31736)) (q (w 0x4244cf8b991406 0x22c23f81f30a96 0x144015800f05b2 0x2bb2015c045003a) (w 0x62406d8b190a5a 0x11f431886ab0352 0x7402c8fc100aa 0x14600784cb05b2))) (q (q (w 0x267c3a38d491629 0x1bac09c84cb0a96 0x11fc0f9800f004e 0x2140158051003a) (w 0x4640888038804f 0x25c068402b803a 0x74022802b125a 0x472015c02701e2)) (q (w 0x22c448380450016 0x4ac491400b810a 0x76c005822b018a 0x10d43a187d71016) (w 0x241c45888f9085a 0x1140158085004e 0x73c5a380428017 0x7400580fb020a))))))) (q (q (q (q (q (q (w 0xa82005c0850bbe 0xaf4068871f06a6 0x2542ba85030766 0x2c49680450142) (w 0x27400e400b803a 0x3c401a80da8057 0x2c01581b500c2 0xae013801d001e)) (q (w 0x1aa419e86e11635 0xdc40fb82a3019e 0x7b400d812701fe 0x1af4007810b0136) (w 0xe600e86eb0116 0x3e8426e819f03b9 0x85408187e5148e 0x22c0a880270a96))) (q (q (w 0x39400e800f0d7a 0x9e015800b0072 0x2c241fa8cbd0b99 0x24573866b0d3a) (w 0xd3463a90a30052 0x10ac0c48137041e 0x9c037813103f6 0x2c04586eb0072)) (q (w 0x74007802b0d7a 0x8c402288b102ce 0x3e2f18c5b0017 0x7600580e9037a) (w 0x2c013c4bd0455 0x2a014c1bd0bc6 0xe607f802b9266 0x143c036817711f1)))) (q (q (q (w 0x482021c0f10016 0x10c10381ed0636 0x14d4600897907ee 0x2c0a184b70a66) (w 0x3c421687d70bc6 0x24b4494807306c2 0x34c48988d90406 0x6f400e810b0072)) (q (w 0x7940ed87388073 0x23e41dd8419120e 0x9d443387ad1132 0x1d0c1b080730b5e) (w 0x10043dc8415085a 0x22c446c83dd125a 0x24a410d80d301e2 0xa4062801d0072))) (q (q (w 0x7600580e9008a 0x23641ee819f1349 0x3940ef83b3046e 0x76005801d01b6) (w 0xa600e81270055 0xa404680d703f9 0x3e0078039803a 0x1e7c176834b11b1)) (q (w 0x50c31981ef0802 0xe400e85e30016 0xaec16784fa8073 0x7a41038417062a) (w 0x2c0a1800f0072 0x2c0748029003a 0x91c57d81f0801f 0x144411581470526))))) (q (q (q (q (w 0x76005808f0bc6 0x100c47a82ab05bd 0x23c2f18029811e 0xa200ec00b003a) (w 0x23c2f1801d01e2 0xacc325401d8016 0xcf437180688053 0x155c6a3837f1706)) (q (w 0x220201cc0e70f5a 0x241c489800d01ee 0x178c00584bd0456 0x5cc4588361011e) (w 0x3fc00d86110072 0x42c01481ed0232 0xac07884bd0456 0x23c005800f0bc6))) (q (q (w 0x10b2006c8d9125a 0x3c40068e2b0bf2 0xe6047801d0056 0x129401b8133120d) (w 0x1aa47c588b11132 0x3400d8143014e 0x2c007802b01e2 0x3601c808f003a)) (q (w 0xa40f68077004d 0x42c007800b001a 0x36022808f0bc6 0x6e006821b01c9) (w 0xaf41a281ef0879 0xd8420080730f3e 0x6c17688d9125a 0x3a4022800f001a)))) (q (q (q (w 0x304015400d8016 0x61446c400f801a 0x3cc2b8401b8802 0xaf40d688d91132) (w 0x5f403684bd2146 0x34096800b0286 0x10b43a185e3001e 0x22c404284010f72)) (q (w 0x14c4d4400d808a 0x2c00680e8801f 0x8ec83a887a801b 0x76108814308f2) (w 0x3400e81df1265 0x11c006401d8016 0x3c1ab82ac804f 0x1b415e806509b6))) (q (q (w 0x9c22f82a103f6 0x3400e82110286 0x1be42fd400d8016 0x1b840a1872101e2) (w 0x23c2f1849d03da 0x3e006810b0016 0xcf400785f312a9 0x1c8407f8077019e)) (q (w 0x178c24e81ed0286 0x23c006810b0016 0x17ec37e8d88801f 0x742f98bd4803b) (w 0x50c08c800f202e 0x2c04785e3093a 0x3f52007c00d0216 0x8ac0a1800f180e)))))) (q (q (q (q (q (w 0xa9406c400f8016 0x76005800d001e 0x244c40b8ad11251 0x452013c2bd02de) (w 0x12943a38a370036 0x5bc45888170d2e 0x740138929057a 0x3c15185fd0c0a)) (q (w 0x178c24e81ed0286 0x42c005800d011e 0x178c25e800a801f 0x114007401b811e) (w 0x35c06d400f8036 0x6e00780f103fa 0x7f40ef83d10225 0x5c200ec00f0016))) (q (q (w 0x724013c1ed0282 0x3c005800d0806 0x14cc15a89128053 0x340c881471c56) (w 0xa600d80290016 0x6459082b50349 0x64420180ef1c56 0x1c0c299800b001a)) (q (w 0xecc04083310672 0x89403b808d01ca 0x3c006801d0052 0x93c0f640198036) (w 0x76046824d03fa 0x742f18237004d 0x6400d800f0016 0xbbc0368194803b)))) (q (q (q (w 0x9e005814303da 0x5c2014ca6d0235 0x2c2f18237004e 0x6c00c8085001e) (w 0x1b45ec8aaa804f 0x241778a3d0112 0xecc00581430796 0x36241ab88ac8057)) (q (w 0x7b414182a1084e 0x50c1d9802b000e 0x1ee400585e3046e 0x5c4006854b0802) (w 0x21400e800f004e 0x343b18112800f 0x39403b832f0652 0x7600780070102))) (q (q (w 0x1d8c2a581b3153d 0xce438184270a66 0x10043dc83b30662 0x22c415a8028804f) (w 0x1c0c299854b1c56 0x9c072832f0652 0x1c00e8225011a 0x3c006801b0032)) (q (w 0x6606a8430800f 0x178a003c255000d 0xaec01081df0402 0x1a00dc1430426) (w 0x2c007801b008a 0x5c2003c00b01d2 0x7b47ee81a90032 0x178c28c81cd0286))))) (q (q (q (q (w 0x2c0d586eb029e 0xcbc1948ec2801f 0x38ac0ac818e8033 0x60c00f89071352) (w 0x64072812d035a 0x37b419a80650a66 0x84c00781eb1032 0x178c07881870a32)) (q (w 0x53c30d81ab0dd6 0x2c0068143000e 0xd40cf80e4800f 0xdc411981530116) (w 0x50c006821103ee 0xab2007c0070016 0xddc1ab800f2062 0x54c15082bd00da))) (q (q (w 0x340fb83710466 0x1c00581430422 0x7dc1b882331ae6 0x50c0038211001a) (w 0x2504003c2310016 0x5e4062846e8017 0x2472006c2410532 0x10d450482c5109a)) (q (w 0x2f6403f800d001f 0x19c20a83b306b2 0x5bc3d782c50d96 0x3646c84351412) (w 0x22c200cc77901d5 0xd641a2400d801a 0x34494401b85e2 0x1282006c045000e)))) (q (q (q (w 0x3200ec679099e 0x66c01f401f834e 0x248c2ec845919ca 0x860fc843512e6) (w 0x23da013c4cf0099 0xfdc0368083003a 0x2f9c5538bd910ca 0x10d44b980210096)) (q (w 0x764588007123a 0x86006801f11b2 0x17a2014c1cb000d 0xae0fc8aa70302) (w 0x8f201ac4cf10cd 0x10d44b985eb0c0a 0xac2ec885f004e 0xbe41ab873b0f96))) (q (q (w 0x1741f980290692 0x279c21a89730cf2 0x1fc03681f900b6 0x1c03a807b0106) (w 0x1c5ec808311f2 0x90c07c4027923a 0xa62da872d044e 0x8400f80271161)) (q (w 0x3602288d9001a 0x24a200fc08d0449 0x3400f8241001e 0x6439b400f800e) (w 0x3e00788d88033 0x25cc64e860b0335 0x6200fc1f9086a 0x2f64138801f00f6)))))))) (q (q (q (q (q (q (q (w 0x1b2c4ca835d1206 0x10d4504816f0f5e 0x247418d892903f2 0x4c0df82488033) (w 0x182c16289030b6a 0x22ac45481f9193a 0x282418d8019114e 0x16c4f3843512e6)) (q (w 0x129467c85228033 0x2e9c25c829907ee 0x1b421a897308da 0x3c00c88d8803f) (w 0x123a007c00d000e 0x69c007401983f2 0x176412980ea8043 0x1cec3bd87cb0056))) (q (q (w 0x6fc03f80830e6a 0x322013c03d03f2 0x1814281835706be 0x16d401388a9193a) (w 0x25cc0b787af0032 0x247402d89e7086a 0x3c010801d000e 0xb0415f8aa28033)) (q (w 0x6fc5ec807f00f6 0x7e402d89e70636 0xb0415f8fc8804f 0x1ba400c802714ce) (w 0x1a2c006831b003a 0x8421a8973001e 0x2364003891d03f2 0x364588167008a)))) (q (q (q (w 0x8a007c03f08b1 0xa5403985030452 0x1ff464e88230026 0x6c007824300b6) (w 0x3e200879f03f2 0xb1401483610691 0x288c00d800f053e 0x327420884010f3e)) (q (w 0x7e422c805b0ffa 0x4e14b8348801f 0x1a00cc1ab0019 0x76458801b86d2) (w 0x1c00c85e31399 0x39f2006c00d003a 0x2f040d585e100c6 0x74088808d0cfe))) (q (q (w 0x4bc1ad4019801a 0x87c138846f0326 0x7dc0f782191206 0x1b2c16283570646) (w 0x862008a2300ce 0x8e00e803117b1 0x2f6403f80211251 0x4a2010c0070222)) (q (w 0xa5435485eb0cba 0xd5c28182bd052e 0x115c1fb843303ee 0xbc250849f0c0a) (w 0x2f640368075006a 0x202401180210cf2 0x1c02d84090ffa 0x64006801d0222))))) (q (q (q (q (w 0x86267805e8033 0x345ec806d066d 0x6400e815d003a 0x2f64162801e8047) (w 0x2434485891114d6 0x240443b40279212 0xa648d885d06da 0x24b449185d9003d)) (q (w 0x2f6403382c50052 0x1c3d5802717ce 0x64011892902be 0x12c200fc00d003a) (w 0x24b40a38533012a 0x6ac2f18cbf0c0a 0x8e00e8019001a 0x712013c15f0039))) (q (q (w 0x2c448940298cf2 0x14b45d2402b925a 0x319c3fb8fc11606 0xa4088802b0996) (w 0x64011801f0cf2 0x22c4013800d003a 0x7ac134400d808a 0x660d881fd062a)) (q (w 0x7600681d91525 0x3b200fc2d70e41 0x3f446c8023851a 0x10043dc800d000e) (w 0x1c7c6b084a2804f 0x32014c08d01e2 0x114013802b821e 0x103c033814a804f)))) (q (q (q (w 0x76407e85e31a6a 0xb8434d8834805f 0x16641064031817a 0xd607887210cee) (w 0xd40f184d50061 0x14ac27680fd0292 0x16140b081a10e42 0x2402b8049009e)) (q (w 0x9c00680f103fa 0xd624c80068063 0xde47e817510ed 0xe679580b910e1) (w 0x255c1af865510f1 0xe401b81f90692 0x2024200879f014a 0xca407240378812))) (q (q (w 0xe8c23b85c306fa 0x14cc2528b95107a 0x85438f82b508b6 0x45c439403983fa) (w 0x1e6405984411652 0x219c16184ad00f2 0x23e47018923163a 0xe421687d70e96)) (q (w 0xde0ec80370482 0x233443a88bf0171 0x3f4200879f006e 0x240ec85e3006a) (w 0xc4013800d000e 0x101a018c00d020e 0x6dc4a240358cee 0x10043cf82b51a6e)))))) (q (q (q (q (q (w 0xdc0f388cc806f 0x100469a879f006a 0x178c297858701fa 0x15c0ec858502c2) (w 0x1c07881fd0012 0x2201ac027001a 0xad201bc00d03b2 0x1db42d88e2b1926)) (q (w 0x3407e842d13ba 0x96a01cc031006a 0x242c0398f310026 0x23b44888a29119a) (w 0x19dc20383f70072 0x10b43eb8027000e 0xc401a84010f3e 0x242a018c0370bc6))) (q (q (w 0x23344848a6b001e 0xdc00380310072 0x9a007c00d020e 0x32018c08d1782) (w 0xac0078035821a 0x28c1998526801f 0x3f7c6a7802103da 0x2ee42d183f50fee)) (q (w 0x14bc0838009005a 0x133c07183ff0a5a 0x34117809301fa 0x1c2f1840f0cf2) (w 0x7b426080a28043 0x189c072813b19c2 0xecc381870718fe 0xb0c3cc8a3d06ae)))) (q (q (q (w 0xfdc2968009015a 0x1c2f1840f0cf2 0x2a52016c00d020e 0xb42988c83136a) (w 0x9c01086790e42 0x3c00b800d0062 0xe669a847a806f 0x3401080fd006e)) (q (w 0x3c0188027000e 0x6401280288043 0x840018005013e 0x3c00680070062) (w 0x43400681450056 0x72001c045001a 0x3302002c00d021e 0x2cac004400f83a6))) (q (q (w 0x8a00cc003001a 0x7620088d90f72 0x544a44021800e 0x2d4c5238b9509a2) (w 0x152c010821d137a 0x1c00285e30006 0x1c00c80390032 0x24a200ac00d020e)) (q (w 0x5200cc8f9010e 0x7200ac00d021e 0x3c2a58531005a 0x14003800d0006) (w 0xba007c015002e 0x2404c800f06ce 0x142f18007139a 0xe0068003002a))))) (q (q (q (q (w 0xac00181070019 0x11400680fd006a 0x34086800d028a 0x1601d84008007) (w 0x2645880450035 0x2b02000c0030001 0x3627b81070316 0x11454a813f03c1)) (q (w 0x3e0048929000e 0x2bec36e8cdb1ec1 0x314c59e83f50b0e 0x13dc571819700e2) (w 0xc07d80071792 0x16c40084015808a 0x380c4ad87cf14fa 0x3d843d787b51246))) (q (q (w 0x2202008c045132a 0x1c00a80111382 0x2400789131252 0x1c07d801f11f2) (w 0x1a007c003001e 0x24a40078d350a0a 0xd7c0db891c801f 0x2204200879f000e)) (q (w 0x3c001815711b2 0x5ac6248c96801f 0x32008c0fb1792 0xa72006c0090006) (w 0x19641208903151e 0x1a540dd865d08aa 0x256c53e8c6b0d7e 0x1ebc3da806b149e)))) (q (q (q (w 0x37541628b9b0186 0x152c49480c70066 0x20440d580fb1102 0xc0048007001e) (w 0x3646c8045001a 0xc07d8bc10015 0xb5a005c045001a 0x1c84003800b019a)) (q (w 0x36007800301f6 0x44629828b1071 0x55c5e480cb0122 0x2c6c07d872103a2) (w 0x2f240058041001a 0x3600780030012 0x114008c0671251 0x560068d35000e))) (q (q (w 0x3400a81570155 0x62006c00b0006 0x1ed44ad87cf14fa 0x173c6ea81d30f5e) (w 0x22042a580331252 0x240078003000e 0x5b200ac00d0016 0xecc47c89230b8a)) (q (w 0x5200bc00301f6 0x1f200ac8d9008a 0xc00a81570006 0x1a00ac00d001e) (w 0x11400a8d350022 0x3ed42c380168023 0x1f8c483847b03a6 0x1c005842d0aea))))))) (q (q (w 0x3c0088d35001a 0x402280150012 0x3ec60180228013 0x240b787af0006) (w 0x11fc0f988d9000e 0x2602280090006 0x24740018005000d 0x2407783688007)) (q (w 0x22c446c8003000e 0x1cc0098bd88007 0x16c4f3892d06c2 0x22c446c8003000e) (w 0x22000c0450002 0x101fa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h62 h75 h95 h96 h97 h107 h111 h123 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2564240 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z940 u17 17),(R u107 Z1780 107),(R Z2645 u123 123)⟩,⟨⟨Z318,(R (R Z3939 u62 62) u126 126),Z318,Z318⟩,(R u82 Z1109 82),Z1965,(R u127 Z2847 127)⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4129,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,Z1262,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨Z718,(R Z1445 u96 96),(R Z2325 u111 111),Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),(R u98 Z1828 98),Z2681⟩,⟨⟨Z345,Z3969,Z345,Z345⟩,(R Z1155 u55 55),(R Z2009 u111 111),Z2901⟩,⟨⟨(R u75 Z595 75),Z4160,(R u75 Z595 75),(R u75 Z595 75)⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R (R Z774 u95 95) u111 111),Z1491,Z2377,Z3589⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3882,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1880,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z404,Z4031,Z404,Z404⟩,(R u32 Z1187 32),Z2040,Z2947⟩,⟨Z637,Z1343,Z2243,Z3335⟩,⟨(R u32 Z793 32),Z1532,Z2460,Z3635⟩⟩,⟨⟨⟨Z277,Z3914,Z277,Z277⟩,Z1065,(R u34 Z1911 34),Z2757⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1227,Z2059,Z3007⟩,⟨Z660,(R u32 Z1401 32),Z2269,Z3464⟩,⟨(R Z828 u96 96),(R u32 Z1620 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3803,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z951,(R u107 Z1792 107),Z2653⟩,⟨⟨Z329,Z3949,Z329,Z329⟩,(R u82 Z1119 82),(R Z1983 u55 55),Z2855⟩,⟨⟨(R u107 (R u75 Z554 75) 107),Z4135,(R u107 (R u75 Z554 75) 107),(R u107 (R u75 Z554 75) 107)⟩,Z1268,(R u34 Z2128 34),(R u127 Z3161 127)⟩,⟨Z722,Z1453,Z2330,Z3543⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,(R u18 Z985 18),(R u98 Z1838 98),Z2692⟩,⟨⟨Z349,Z3976,Z349,Z349⟩,Z1161,Z2016,(R Z2909 u128 128)⟩,⟨⟨Z610,(R (R Z4164 u62 62) u126 126),Z610,Z610⟩,(R u82 Z1316 82),(R u107 Z2198 107),(R u63 Z3272 63)⟩,⟨(R u32 Z780 32),(R Z1495 u95 95),(R Z2381 u126 126),Z3596⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1039,Z1887,Z2739⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1196 32),Z2044,Z2958⟩,⟨Z646,(R (R Z1366 u11 11) u59 59),(R u107 Z2254 107),Z3385⟩,⟨(R u32 Z797 32),(R (R Z1550 u96 96) u126 126),Z2476,Z3644⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3918,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1072 u81 81),(R u98 Z1932 98),Z2783⟩,⟨⟨Z497,(R (R Z4064 u62 62) u126 126),Z497,Z497⟩,(R Z1233 u96 96),Z2074,Z3071⟩,⟨Z666,(R u32 Z1411 32),(R Z2297 u61 61),Z3489⟩,⟨(R u82 Z907 82),(R u32 Z1630 32),(R (R Z2616 u55 55) u59 59),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R u34 Z1802 34),Z2664⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,Z1129,Z1988,(R Z2880 u55 55)⟩,⟨⟨(R u107 (R u75 Z558 75) 107),Z4139,(R u107 (R u75 Z558 75) 107),(R u107 (R u75 Z558 75) 107)⟩,Z1280,(R u34 Z2137 34),(R u127 Z3165 127)⟩,⟨(R Z747 u11 11),(R Z1470 u61 61),Z2356,Z3560⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3861,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1000 82),Z1850,(R Z2697 u114 114)⟩,⟨⟨Z363,(R (R Z3980 u62 62) u126 126),Z363,Z363⟩,(R Z1176 u95 95),Z2025,Z2922⟩,⟨Z621,(R u82 Z1325 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3318⟩,⟨Z784,(R Z1499 u95 95),(R u63 Z2396 63),Z3615⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3900,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z1898,Z2747⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1202 32),Z2051,(R Z2962 u123 123)⟩,⟨Z651,(R u75 Z1375 75),(R u107 Z2258 107),Z3432⟩,⟨Z810,(R u63 (R u32 Z1562 32) 63),(R (R Z2485 u111 111) u128 128),Z3682⟩⟩,⟨⟨⟨Z305,Z3928,Z305,Z305⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z510 u66 66),Z4109,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,(R u107 Z2094 107),(R Z3092 u59 59)⟩,⟨Z670,Z1424,Z2307,Z3496⟩,⟨Z922,(R u98 Z1736 98),Z2626,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3829,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z966 u81 81),(R u34 Z1813 34),(R Z2673 u50 50)⟩,⟨⟨Z341,(R (R Z3960 u62 62) u126 126),Z341,Z341⟩,Z1141,Z2000,Z2891⟩,⟨⟨(R Z588 u11 11),Z4155,(R Z588 u11 11),(R Z588 u11 11)⟩,(R Z1287 u81 81),(R u98 Z2152 98),(R u63 Z3236 63)⟩,⟨(R u75 Z751 75),Z1479,Z2364,Z3575⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,(R u82 Z1010 82),Z1866,Z2710⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R Z1180 u95 95),Z2030,(R (R Z2938 u59 59) u61 61)⟩,⟨Z631,(R u82 Z1332 82),Z2239,Z3325⟩,⟨(R u32 Z789 32),(R u32 Z1503 32),Z2446,Z3619⟩⟩,⟨⟨⟨Z244,Z3908,Z244,Z244⟩,Z1058,(R Z1903 u97 97),Z2751⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z4049 u62 62) u126 126),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1214,Z2055,Z2969⟩,⟨Z656,(R u32 Z1395 32),Z2265,Z3452⟩,⟨Z818,(R u63 Z1571 63),Z2499,Z3688⟩⟩,⟨⟨⟨Z310,Z3935,Z310,Z310⟩,(R u18 Z1094 18),(R u98 Z1949 98),(R u127 Z2840 127)⟩,⟨⟨(R u75 Z543 75),(R (R Z4113 u62 62) u126 126),(R u75 Z543 75),(R u75 Z543 75)⟩,Z1251,(R u107 Z2103 107),Z3111⟩,⟨Z707,Z1436,Z2319,Z3517⟩,⟨Z935,Z1752,Z2636,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u17 17),(R u107 Z1789 107),(R Z2646 u123 123)⟩,⟨⟨Z320,Z3940,Z320,Z320⟩,(R u82 Z1113 82),Z1971,(R u127 Z2849 127)⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4130,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,Z1264,(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z719,(R Z1446 u96 96),(R Z2326 u111 111),Z3539⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3837,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z972 18),(R u98 Z1829 98),Z2682⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,Z1156,(R Z2010 u111 111),Z2904⟩,⟨⟨(R u75 Z596 75),(R (R Z4161 u62 62) u126 126),(R u75 Z596 75),(R u75 Z596 75)⟩,(R u18 Z1299 18),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨Z777,Z1492,(R Z2378 u126 126),Z3591⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3883,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1027,Z1881,Z2731⟩,⟨⟨Z405,Z4032,Z405,Z405⟩,(R u32 Z1190 32),Z2041,Z2948⟩,⟨Z638,(R Z1362 u11 11),(R u107 Z2250 107),Z3337⟩,⟨(R u32 Z794 32),Z1534,Z2461,Z3637⟩⟩,⟨⟨⟨Z281,Z3915,Z281,Z281⟩,Z1069,(R u34 Z1916 34),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R Z484 u2 2),Z4060,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1229 u96 96),Z2060,(R (R Z3012 u114 114) u126 126)⟩,⟨Z663,Z1404,Z2275,Z3465⟩,⟨(R Z829 u96 96),(R u32 Z1627 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩⟩⟩,⟨⟨⟨⟨Z88,Z3806,Z88,Z88⟩,Z952,(R Z1795 u97 97),Z2654⟩,⟨⟨Z330,Z3951,Z330,Z330⟩,(R u82 Z1120 82),(R Z1984 u55 55),Z2859⟩,⟨⟨(R u75 Z555 75),Z4136,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1273,(R u34 Z2131 34),(R u127 Z3162 127)⟩,⟨Z723,Z1455,Z2331,Z3546⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2693⟩,⟨⟨Z350,Z3977,Z350,Z350⟩,Z1167,Z2019,(R Z2910 u128 128)⟩,⟨⟨Z617,(R (R Z4166 u62 62) u126 126),Z617,Z617⟩,(R u82 Z1319 82),(R u107 (R u75 Z2200 75) 107),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z781,(R Z1496 u95 95),(R u63 Z2385 63),Z3602⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3895,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1044 u17 17),Z1892,Z2742⟩,⟨⟨(R u1 Z423 1),Z4040,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1197 32),Z2045,(R Z2959 u123 123)⟩,⟨Z647,(R (R Z1367 u11 11) u59 59),(R u107 Z2255 107),Z3397⟩,⟨Z804,(R (R Z1552 u96 96) u126 126),Z2479,Z3651⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3919,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1936 98),Z2795⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,(R Z1234 u96 96),Z2083,Z3085⟩,⟨Z667,(R u32 Z1412 32),(R Z2299 u61 61),Z3491⟩,⟨(R u82 Z910 82),(R u32 Z1631 32),(R (R Z2619 u55 55) u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R u34 Z1810 34),Z2665⟩,⟨⟨Z335,Z3957,Z335,Z335⟩,Z1130,Z1990,(R Z2881 u55 55)⟩,⟨⟨(R u75 Z559 75),(R (R Z4140 u62 62) u126 126),(R u75 Z559 75),(R u75 Z559 75)⟩,(R Z1282 u81 81),(R u98 Z2145 98),(R u127 Z3166 127)⟩,⟨Z748,(R Z1471 u61 61),Z2357,Z3564⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3863,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1007 82),Z1852,(R Z2699 u114 114)⟩,⟨⟨Z378,Z4017,Z378,Z378⟩,(R Z1177 u95 95),Z2027,(R (R Z2933 u59 59) u61 61)⟩,⟨Z622,(R u82 Z1328 82),Z2223,Z3319⟩,⟨(R u32 Z785 32),Z1500,(R u63 Z2398 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3901,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R Z1899 u97 97),Z2748⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1205,Z2052,(R Z2964 u123 123)⟩,⟨Z652,(R u75 Z1381 75),(R u107 Z2259 107),Z3437⟩,⟨Z812,(R u63 (R u32 Z1563 32) 63),(R (R Z2486 u111 111) u128 128),Z3683⟩⟩,⟨⟨⟨Z307,Z3930,Z307,Z307⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u75 Z539 75),Z4110,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1245,Z2096,(R Z3093 u59 59)⟩,⟨Z671,Z1428,Z2308,Z3498⟩,⟨Z924,(R u98 Z1739 98),Z2630,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z967 u81 81),(R u34 Z1815 34),Z2678⟩,⟨⟨Z342,Z3963,Z342,Z342⟩,(R Z1151 u55 55),(R Z2005 u111 111),Z2892⟩,⟨⟨(R Z590 u11 11),Z4156,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1288,(R u98 Z2154 98),(R u63 Z3246 63)⟩,⟨Z752,Z1480,Z2368,Z3577⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),Z1867,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R Z1181 u95 95),Z2031,Z2943⟩,⟨Z632,(R u82 Z1334 82),Z2240,Z3327⟩,⟨Z790,(R u32 Z1512 32),Z2456,Z3620⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,Z1059,Z1905,Z2752⟩,⟨⟨(R u65 Z449 65),Z4053,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,Z2056,(R (R Z2991 u50 50) u62 62)⟩,⟨Z657,Z1397,Z2266,Z3460⟩,⟨Z821,(R u63 Z1572 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3696⟩⟩,⟨⟨⟨Z314,Z3936,Z314,Z314⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u127 Z2841 127)⟩,⟨⟨(R u75 Z544 75),Z4124,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1254,(R u107 Z2106 107),Z3112⟩,⟨Z713,Z1440,Z2320,Z3521⟩,⟨Z936,Z1765,(R Z2641 u123 123),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u107 Z1790 107),Z2647⟩,⟨⟨Z323,Z3944,Z323,Z323⟩,(R u82 Z1114 82),(R Z1979 u55 55),(R u127 Z2850 127)⟩,⟨⟨(R u75 Z550 75),Z4131,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1265,(R u34 Z2122 34),(R Z3121 u123 123)⟩,⟨Z720,Z1447,(R Z2328 u111 111),Z3540⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3847,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u18 Z981 18),(R u98 Z1836 98),Z2690⟩,⟨⟨Z347,Z3972,Z347,Z347⟩,Z1158,Z2011,(R Z2906 u128 128)⟩,⟨⟨(R u75 Z597 75),Z4162,(R u75 Z597 75),(R u75 Z597 75)⟩,(R u18 Z1306 18),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨Z778,Z1493,(R Z2379 u126 126),Z3594⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z1882,Z2735⟩,⟨⟨Z406,(R (R Z4033 u62 62) u126 126),Z406,Z406⟩,(R u32 Z1191 32),Z2042,Z2955⟩,⟨Z639,(R Z1363 u59 59),(R u107 Z2252 107),Z3339⟩,⟨Z795,(R (R Z1548 u96 96) u126 126),Z2472,Z3639⟩⟩,⟨⟨⟨Z282,Z3916,Z282,Z282⟩,(R Z1070 u81 81),(R u34 Z1917 34),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,(R Z1230 u96 96),Z2063,(R (R Z3016 u114 114) u126 126)⟩,⟨Z664,(R u32 Z1406 32),Z2276,Z3467⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u32 Z1628 32),Z2594,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3809,(R u1 Z89 1),(R u1 Z89 1)⟩,Z953,(R u34 Z1800 34),Z2655⟩,⟨⟨Z332,Z3952,Z332,Z332⟩,(R u82 Z1121 82),Z1985,Z2872⟩,⟨⟨(R u107 (R u75 Z556 75) 107),Z4137,(R u107 (R u75 Z556 75) 107),(R u107 (R u75 Z556 75) 107)⟩,Z1274,(R u34 Z2134 34),(R u127 Z3163 127)⟩,⟨Z724,Z1464,Z2333,Z3553⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R u82 Z998 82),(R u98 Z1840 98),(R Z2695 u114 114)⟩,⟨⟨Z351,Z3978,Z351,Z351⟩,Z1168,Z2020,(R Z2911 u128 128)⟩,⟨⟨Z618,(R (R Z4167 u62 62) u126 126),Z618,Z618⟩,(R u82 Z1322 82),(R u107 (R u75 Z2205 75) 107),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z782,(R Z1497 u95 95),(R u63 Z2390 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3896,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1046 u17 17),Z1893,Z2743⟩,⟨⟨(R u1 Z424 1),Z4041,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1199 32),Z2046,(R Z2960 u123 123)⟩,⟨Z648,Z1369,(R u107 Z2256 107),Z3412⟩,⟨Z805,(R u63 (R u32 Z1557 32) 63),(R (R Z2482 u111 111) u128 128),Z3661⟩⟩,⟨⟨⟨Z300,Z3923,Z300,Z300⟩,Z1076,(R u98 Z1937 98),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z507 u66 66),Z4105,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1235,(R u107 Z2091 107),Z3086⟩,⟨Z668,(R u32 Z1413 32),(R Z2300 u61 61),Z3493⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,Z963,(R u34 Z1811 34),(R Z2670 u50 50)⟩,⟨⟨Z336,Z3958,Z336,Z336⟩,Z1132,Z1991,(R Z2883 u55 55)⟩,⟨⟨Z565,Z4153,Z565,Z565⟩,(R Z1285 u81 81),(R u98 Z2148 98),(R Z3175 u126 126)⟩,⟨(R Z749 u11 11),(R Z1473 u61 61),Z2359,Z3572⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3864,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),Z1854,Z2700⟩,⟨⟨Z387,Z4018,Z387,Z387⟩,Z1178,Z2028,(R (R Z2934 u59 59) u61 61)⟩,⟨Z628,(R u82 Z1329 82),Z2235,Z3321⟩,⟨Z786,(R u32 Z1501 32),(R u63 Z2402 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3902,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1053,(R Z1900 u97 97),Z2749⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4047,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1211,Z2053,Z2965⟩,⟨Z653,(R (R Z1389 u95 95) u123 123),Z2261,Z3439⟩,⟨Z814,(R u63 Z1568 63),(R Z2487 u128 128),Z3684⟩⟩,⟨⟨⟨Z308,Z3931,Z308,Z308⟩,(R u18 Z1087 18),(R u98 Z1944 98),(R u127 Z2834 127)⟩,⟨⟨(R u75 Z541 75),Z4111,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1247,Z2100,(R Z3094 u59 59)⟩,⟨Z695,Z1429,Z2309,Z3500⟩,⟨Z926,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2632,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3831,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R Z969 u81 81),(R u98 Z1826 98),Z2679⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,(R Z1153 u55 55),(R Z2006 u111 111),Z2897⟩,⟨⟨(R u75 Z592 75),(R (R Z4157 u62 62) u126 126),(R u75 Z592 75),(R u75 Z592 75)⟩,(R u18 Z1290 18),(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u75 Z755 75),Z1482,Z2370,Z3578⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),Z1868,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1182,Z2033,Z2944⟩,⟨Z633,Z1337,Z2241,Z3328⟩,⟨(R u32 Z791 32),(R u32 Z1514 32),Z2458,Z3632⟩⟩,⟨⟨⟨Z275,Z3912,Z275,Z275⟩,Z1063,(R u34 Z1906 34),Z2753⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2057,Z2994⟩,⟨Z658,(R u32 Z1399 32),Z2267,Z3462⟩,⟨(R Z824 u96 96),(R u63 Z1573 63),Z2525,Z3733⟩⟩,⟨⟨⟨Z315,Z3937,Z315,Z315⟩,(R u82 Z1107 82),Z1955,(R u127 Z2843 127)⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4127,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,(R Z1256 u17 17),Z2109,Z3117⟩,⟨Z716,(R Z1441 u96 96),(R Z2323 u111 111),Z3524⟩,⟨Z937,(R (R Z1768 u33 33) u43 43),(R Z2642 u123 123),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,Z1791,Z2652⟩,⟨⟨Z328,Z3945,Z328,Z328⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R u127 Z2852 127)⟩,⟨⟨(R u107 (R u75 Z551 75) 107),(R (R Z4132 u62 62) u126 126),(R u107 (R u75 Z551 75) 107),(R u107 (R u75 Z551 75) 107)⟩,Z1267,(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z721,Z1452,Z2329,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z983 18),(R u98 Z1837 98),Z2691⟩,⟨⟨Z348,Z3975,Z348,Z348⟩,Z1159,Z2013,(R Z2907 u128 128)⟩,⟨⟨Z604,Z4163,Z604,Z604⟩,Z1311,Z2166,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z779,(R Z1494 u95 95),(R Z2380 u126 126),Z3595⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1038,Z1886,Z2738⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2043,Z2956⟩,⟨Z645,(R (R Z1364 u11 11) u59 59),(R u107 Z2253 107),Z3341⟩,⟨(R u32 Z796 32),(R (R Z1549 u96 96) u126 126),Z2474,Z3641⟩⟩,⟨⟨⟨Z283,(R (R Z3917 u62 62) u126 126),Z283,Z283⟩,(R Z1071 u81 81),(R u34 Z1922 34),Z2782⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R Z1232 u96 96),Z2064,(R (R Z3017 u114 114) u126 126)⟩,⟨Z665,(R u32 Z1407 32),Z2285,Z3488⟩,⟨(R u82 Z906 82),(R u32 Z1629 32),(R (R Z2615 u55 55) u59 59),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,Z960,(R u34 Z1801 34),Z2656⟩,⟨⟨Z333,Z3955,Z333,Z333⟩,Z1126,Z1987,Z2878⟩,⟨⟨(R u107 (R u75 Z557 75) 107),Z4138,(R u107 (R u75 Z557 75) 107),(R u107 (R u75 Z557 75) 107)⟩,Z1277,(R u34 Z2135 34),(R u127 Z3164 127)⟩,⟨(R Z745 u11 11),(R Z1469 u61 61),(R Z2354 u62 62),Z3559⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,(R u82 Z999 82),(R u98 Z1841 98),(R Z2696 u114 114)⟩,⟨⟨Z353,Z3979,Z353,Z353⟩,Z1171,Z2021,Z2912⟩,⟨Z619,(R u82 Z1323 82),(R u107 (R u75 Z2211 75) 107),Z3317⟩,⟨(R u32 Z783 32),Z1498,(R u63 Z2392 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3897,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1048 u17 17),Z1894,Z2746⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4044,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u32 Z1200 32),Z2047,(R Z2961 u123 123)⟩,⟨Z650,(R u75 Z1370 75),(R u107 Z2257 107),Z3417⟩,⟨Z807,(R u63 (R u32 Z1560 32) 63),(R (R Z2484 u111 111) u128 128),Z3680⟩⟩,⟨⟨⟨Z302,Z3924,Z302,Z302⟩,(R u18 Z1077 18),(R u98 Z1938 98),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z509 u66 66),Z4108,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1236,(R u107 Z2093 107),Z3091⟩,⟨Z669,Z1423,(R Z2302 u61 61),Z3495⟩,⟨Z917,(R u98 Z1735 98),Z2623,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z964 u81 81),(R u34 Z1812 34),(R Z2671 u50 50)⟩,⟨⟨Z340,Z3959,Z340,Z340⟩,Z1135,Z1994,(R Z2884 u55 55)⟩,⟨⟨Z585,Z4154,Z585,Z585⟩,(R Z1286 u81 81),(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨(R Z750 u11 11),Z1478,Z2362,Z3574⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3866,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),Z1860,Z2707⟩,⟨⟨Z399,Z4022,Z399,Z399⟩,(R Z1179 u95 95),Z2029,(R (R Z2935 u59 59) u61 61)⟩,⟨Z630,(R u82 Z1331 82),Z2236,Z3323⟩,⟨(R u32 Z787 32),(R u32 Z1502 32),Z2435,Z3618⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3906,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,(R Z1901 u97 97),Z2750⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4048,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1212,Z2054,Z2968⟩,⟨Z654,Z1394,Z2262,Z3445⟩,⟨Z816,(R u63 Z1569 63),Z2488,Z3686⟩⟩,⟨⟨⟨Z309,Z3934,Z309,Z309⟩,(R u18 Z1089 18),(R u98 Z1948 98),(R u127 Z2837 127)⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4112,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,Z1248,(R u107 Z2102 107),(R Z3096 u59 59)⟩,⟨Z701,Z1430,Z2310,Z3505⟩,⟨Z934,Z1746,Z2633,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R u98 Z1827 98),Z2680⟩,⟨⟨Z344,Z3965,Z344,Z344⟩,(R Z1154 u55 55),(R Z2008 u111 111),Z2898⟩,⟨⟨(R u75 Z593 75),Z4158,(R u75 Z593 75),(R u75 Z593 75)⟩,(R u18 Z1293 18),(R u98 Z2158 98),(R u127 Z3254 127)⟩,⟨(R u75 Z761 75),Z1490,(R Z2376 u126 126),Z3579⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,(R Z1877 u33 33),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,(R u32 Z1184 32),Z2039,Z2946⟩,⟨Z634,Z1341,Z2242,Z3333⟩,⟨Z792,(R Z1525 u62 62),Z2459,Z3633⟩⟩,⟨⟨⟨Z276,Z3913,Z276,Z276⟩,Z1064,(R u34 Z1910 34),Z2756⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2058,Z2995⟩,⟨Z659,(R u32 Z1400 32),Z2268,Z3463⟩,⟨(R Z826 u96 96),(R u32 Z1617 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3735⟩⟩,⟨⟨⟨Z317,Z3938,Z317,Z317⟩,(R u82 Z1108 82),Z1958,(R u127 Z2846 127)⟩,⟨⟨(R u75 Z546 75),Z4128,(R u75 Z546 75),(R u75 Z546 75)⟩,(R Z1260 u17 17),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z717,(R Z1443 u96 96),(R Z2324 u111 111),Z3536⟩,⟨(R Z938 u17 17),(R u107 Z1777 107),(R Z2644 u123 123),Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
