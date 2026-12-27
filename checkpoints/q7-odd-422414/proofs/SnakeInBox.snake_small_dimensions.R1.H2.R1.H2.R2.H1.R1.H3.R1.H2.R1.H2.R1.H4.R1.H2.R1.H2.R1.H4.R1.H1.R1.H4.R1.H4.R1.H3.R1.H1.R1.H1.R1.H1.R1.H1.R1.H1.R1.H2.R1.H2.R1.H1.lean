import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14966939791) (lf 141838208024582) (lf 141838208024582)) (node (lf 3691175943) (lf 16242262243) (lf 3691175943) (lf 3691175943)) (node (lf 1400875) (lf 8121147495) (lf 1400875) (lf 1400875)) (lf 12282388647)) (node (node (lf 110511187435657) (lf 123709085556881) (lf 110511187435657) (lf 110511187435657)) (node (lf 8117414157133615939732) (lf 136905372803273) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 974959) (lf 15906250925) (lf 15906250925)) (lf 138001260109995)) (node (node (lf 3154255887) (lf 1777753) (lf 3154255887) (lf 3154255887)) (node (lf 6509830173) (lf 132507057873069) (lf 6509830173) (lf 6509830173)) (node (lf 3288719401) (lf 83572547584016) (lf 3288719401) (lf 3288719401)) (lf 4026925088)) (node (node (lf 7674638256168252850312) (lf 123709890928797) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127005875314855) (lf 132506990739632) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816485367955) (lf 1523770) (lf 102816485367955) (lf 102816485367955)) (lf 8560262142083443769480))) (node (node (node (lf 2617434119) (lf 122059750981774) (lf 2617434119) (lf 2617434119)) (node (lf 7969714099905612644488) (lf 128108608413863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 129205167038635) (lf 7986798647) (lf 129205167038635) (lf 129205167038635)) (lf 16711606453)) (node (node (lf 10403045515) (lf 132505178546321) (lf 10403045515) (lf 10403045515)) (node (lf 2147696662) (lf 1117024664621220008) (lf 2147696662) (lf 2147696662)) (node (lf 8707709976289488486540) (lf 3162371) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1126003273486450842)) (node (node (lf 9731956875) (lf 136903762026649) (lf 9731956875) (lf 9731956875)) (node (lf 123156108116120) (lf 131957301805228) (lf 123156108116120) (lf 123156108116120)) (node (lf 97318524526737) (lf 123154966773776) (lf 97318524526737) (lf 97318524526737)) (lf 1745101)) (node (node (lf 12013723795) (lf 53332488683600) (lf 12013723795) (lf 12013723795)) (node (lf 127005875298439) (lf 531488535422451762) (lf 127005875298439) (lf 127005875298439)) (node (lf 133603213598867) (lf 1966192) (lf 133603213598867) (lf 133603213598867)) (lf 14832738507))) (node (node (node (lf 11208351879) (lf 16174948557) (lf 11208351879) (lf 11208351879)) (node (lf 3959644171) (lf 1044962122311188646) (lf 3959644171) (lf 3959644171)) (node (lf 129205167022219) (lf 16712114409) (lf 129205167022219) (lf 129205167022219)) (lf 16711590041)) (node (node (lf 13624500363) (lf 14228807826) (lf 13624500363) (lf 13624500363)) (node (lf 270365) (lf 130307900334283) (lf 270365) (lf 270365)) (node (lf 97318524510351) (lf 3178789) (lf 97318524510351) (lf 97318524510351)) (lf 499771)) (node (node (lf 11745222795) (lf 136903761928345) (lf 11745222795) (lf 11745222795)) (node (lf 1482921) (lf 7449960551) (lf 1482921) (lf 1482921)) (node (lf 132503030849681) (lf 123155503644696) (lf 132503030849681) (lf 132503030849681)) (lf 126457260597382)) (node (node (lf 14161436819) (lf 1013431976714764448) (lf 14161436819) (lf 14161436819)) (node (lf 1384489) (lf 1126034063570387122) (lf 1384489) (lf 1384489)) (node (lf 1482931) (lf 131956831289446) (lf 1482931) (lf 1482931)) (lf 14027432077))) (node (node (node (lf 13356032135) (lf 16175079633) (lf 13356032135) (lf 13356032135)) (node (lf 85772310036618) (lf 136905372803303) (lf 85772310036618) (lf 85772310036618)) (node (lf 12684992683) (lf 16846315707) (lf 12684992683) (lf 12684992683)) (lf 1531963)) (node (node (lf 95118293082253) (lf 14295916693) (lf 95118293082253) (lf 95118293082253)) (node (lf 6509830169) (lf 1126029664986939562) (lf 6509830169) (lf 6509830169)) (node (lf 96768768655502) (lf 3342675) (lf 96768768655502) (lf 96768768655502)) (lf 103916399665309)) (node (node (lf 6493974569610265067656) (lf 794717) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 56628540203047) (lf 132507057856721) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080961228892078224) (lf 126455514972206) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15638077641)) (node (node (lf 117108525703317) (lf 194620672491619) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450153) (lf 136905641320661) (lf 1450153) (lf 1450153)) (lf 2007221) (lf 14966989003)))) (node (node (node (node (lf 1138823) (lf 14966907023) (lf 1138823) (lf 1138823)) (node (lf 100615582834835) (lf 1892455) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816082665643) (lf 8121147447) (lf 102816082665643) (lf 102816082665643)) (lf 12282388631)) (node (node (lf 900812294652502150) (lf 132505178579089) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8117414157133615939724) (lf 136905372803241) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992653) (lf 966766) (lf 12684992653) (lf 12684992653)) (lf 138001260044443)) (node (node (lf 3154239499) (lf 66526963769369) (lf 3154239499) (lf 3154239499)) (node (lf 88521223381137) (lf 132507057627309) (lf 88521223381137) (lf 88521223381137)) (node (lf 3288719377) (lf 85771570872336) (lf 3288719377) (lf 3288719377)) (lf 393248)) (node (node (lf 7674638256168252833928) (lf 123709890863261) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617059360903) (lf 132506990543024) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213615283) (lf 1835104) (lf 133603213615283) (lf 133603213615283)) (lf 15772246155))) (node (node (node (lf 11208302727) (lf 122059750949006) (lf 11208302727) (lf 11208302727)) (node (lf 1269787) (lf 127008828350631) (lf 1269787) (lf 1269787)) (node (lf 102816082649227) (lf 66528373276776) (lf 102816082649227) (lf 102816082649227)) (lf 12282306713)) (node (node (lf 11476787339) (lf 132506252353681) (lf 11476787339) (lf 11476787339)) (node (lf 2147696654) (lf 61030076604459) (lf 2147696654) (lf 2147696654)) (node (lf 1433647) (lf 3187075) (lf 1433647) (lf 1433647)) (lf 1126003273486385306)) (node (node (lf 96216999387271) (lf 136904298930377) (lf 96216999387271) (lf 96216999387271)) (node (lf 123156108083344) (lf 7584211051) (lf 123156108083344) (lf 123156108083344)) (node (lf 132503030849709) (lf 131951059927056) (lf 132503030849709) (lf 132503030849709)) (lf 14228750536)) (node (node (lf 14161207443) (lf 53332488683552) (lf 14161207443) (lf 14161207443)) (node (lf 819750800968704134) (lf 134706483716275) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 837769598330101906) (lf 1982578) (lf 837769598330101906) (lf 837769598330101906)) (lf 15906480331))) (node (node (node (lf 13355835527) (lf 14027432081) (lf 13355835527) (lf 13355835527)) (node (lf 483355) (lf 127558852591782) (lf 483355) (lf 483355)) (node (lf 1053937981860438154) (lf 16712114393) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 100067639099544)) (node (node (lf 7453250302387237781643) (lf 14564368595) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6509830173) (lf 138004616011947) (lf 6509830173) (lf 6509830173)) (node (lf 96218744414351) (lf 3309861) (lf 96218744414351) (lf 96218744414351)) (lf 499765)) (node (node (lf 11745222791) (lf 6174621722) (lf 11745222791) (lf 11745222791)) (node (lf 1482925) (lf 7449960495) (lf 1482925) (lf 1482925)) (node (lf 132503030833297) (lf 1277980) (lf 132503030833297) (lf 132503030833297)) (lf 14027399367)) (node (node (lf 86321931657363) (lf 1013431976714698912) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879653543) (lf 1126033512673722546) (lf 11879653543) (lf 11879653543)) (node (lf 12685058227) (lf 131957099724906) (lf 12685058227) (lf 12685058227)) (lf 15906611405))) (node (node (node (lf 7305658333200028598407) (lf 15101206673) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 86322065875085) (lf 132506789404873) (lf 86322065875085) (lf 86322065875085)) (node (lf 11611234445) (lf 16846250171) (lf 11611234445) (lf 11611234445)) (lf 32989308665882)) (node (node (lf 112710479126669) (lf 14832836821) (lf 112710479126669) (lf 112710479126669)) (node (lf 270353) (lf 1126029114627145898) (lf 270353) (lf 270353)) (node (lf 96218677297294) (lf 3318163) (lf 96218677297294) (lf 96218677297294)) (lf 103916399599773)) (node (node (lf 7674566190327676371080) (lf 761941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617059377319) (lf 132507057856689) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225878470707) (lf 128654538260526) (lf 63225878470707) (lf 63225878470707)) (lf 14027399305)) (node (node (lf 1237015) (lf 133606435250403) (lf 1237015) (lf 1237015)) (node (lf 15637815465) (lf 136905641320629) (lf 15637815465) (lf 15637815465)) (lf 16443220149) (lf 14966988999)))) (node (node (node (node (lf 1204359) (lf 122059750981830) (lf 1204359) (lf 1204359)) (node (lf 100615582834823) (lf 4353927054535982596134) (lf 100615582834823) (lf 100615582834823)) (node (lf 129204361732267) (lf 7986896999) (lf 129204361732267) (lf 129204361732267)) (lf 100617260679318)) (node (node (lf 1138699) (lf 132506252353737) (lf 1138699) (lf 1138699)) (node (lf 8117414155484147122316) (lf 1080992019110232232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 2056415) (lf 15906349229) (lf 15906349229)) (lf 846779546229620890)) (node (node (lf 3154239495) (lf 136904298930389) (lf 3154239495) (lf 3154239495)) (node (lf 123705863938201) (lf 131957302050988) (lf 123705863938201) (lf 123705863938201)) (node (lf 7583703087) (lf 95667175669776) (lf 7583703087) (lf 7583703087)) (lf 1679561)) (node (node (lf 3422773267) (lf 123160135106764) (lf 3422773267) (lf 3422773267)) (node (lf 127005875364007) (lf 132506722107568) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619585683) (lf 1884262) (lf 102816619585683) (lf 102816619585683)) (lf 128656552321162))) (node (node (node (lf 13355786375) (lf 122059348295822) (lf 13355786375) (lf 13355786375)) (node (lf 237595) (lf 127558852821190) (lf 237595) (lf 237595)) (node (lf 129205167055019) (lf 66528373276760) (lf 129205167055019) (lf 129205167055019)) (lf 16711606441)) (node (node (lf 11476885643) (lf 8855446076609772716176) (lf 11476885643) (lf 11476885643)) (node (lf 2147663886) (lf 495455339820105770) (lf 2147663886) (lf 2147663886)) (node (lf 61026184060943) (lf 3293443) (lf 61026184060943) (lf 61026184060943)) (lf 1126002723126591642)) (node (node (lf 9731956871) (lf 123709622395033) (lf 9731956871) (lf 9731956871)) (node (lf 160532187676712) (lf 7584211047) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524493969) (lf 85772107743256) (lf 97318524493969) (lf 97318524493969)) (lf 13490512007)) (node (node (lf 12013756563) (lf 53332488618016) (lf 12013756563) (lf 12013756563)) (node (lf 1035923583082487942) (lf 1126034063570518226) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089971177462849682) (lf 2031736) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14832771277))) (node (node (node (lf 11208417415) (lf 16174948553) (lf 11208417415) (lf 11208417415)) (node (lf 102814874558611) (lf 127008761233574) (lf 102814874558611) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 136905574121688) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 136351657132200)) (node (node (lf 86321394720907) (lf 14832804051) (lf 86321394720907) (lf 86321394720907)) (node (lf 2214797329) (lf 129207851638955) (lf 2214797329) (lf 2214797329)) (node (lf 96768768688294) (lf 3162419) (lf 96768768688294) (lf 96768768688294)) (lf 499757)) (node (node (lf 79724190736521) (lf 5503533082) (lf 79724190736521) (lf 79724190736521)) (node (lf 12081004712) (lf 7449927727) (lf 12081004712) (lf 12081004712)) (node (lf 132503030800529) (lf 123155772080156) (lf 132503030800529) (lf 132503030800529)) (lf 15638012103)) (node (node (lf 99516339626131) (lf 1013431976446263456) (lf 99516339626131) (lf 99516339626131)) (node (lf 1384615) (lf 2007157) (lf 1384615) (lf 1384615)) (lf 16443154611) (lf 14832738445))) (node (node (node (lf 84122371432583) (lf 16174948497) (lf 84122371432583) (lf 84122371432583)) (node (lf 6936696433977169445004) (lf 132506789404841) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 7785381948) (lf 15906218155) (lf 15906218155)) (lf 32989308600346)) (node (node (lf 918828891648401546) (lf 16443449557) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 6509830161) (lf 7584194667) (lf 6509830161) (lf 6509830161)) (node (lf 1450033) (lf 3342691) (lf 1450033) (lf 1450033)) (lf 103915929829532)) (node (node (lf 7674638247921714299016) (lf 761885) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 96218610196615) (lf 132506789224625) (lf 96218610196615) (lf 96218610196615)) (node (lf 11289920815357093109778) (lf 131953073193006) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 15638143177)) (node (node (lf 3691192343) (lf 15705358563) (lf 3691192343) (lf 3691192343)) (node (lf 1908905) (lf 136355885252788) (lf 1908905) (lf 1908905)) (lf 64874877435942) (lf 14027382927)))) (node (node (node (node (lf 9799024774) (lf 114362766901390) (lf 9799024774) (lf 9799024774)) (node (lf 10268893333) (lf 128108608643239) (lf 10268893333) (lf 10268893333)) (node (lf 102815948431499) (lf 7986896951) (lf 102815948431499) (lf 102815948431499)) (lf 12282405017)) (node (node (lf 2885804043) (lf 123709085524113) (lf 2885804043) (lf 2885804043)) (node (lf 8117414157133615890572) (lf 1117020816129196200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 2048222) (lf 15906218125) (lf 15906218125)) (lf 1126003273486450858)) (node (node (lf 96216999387275) (lf 123709622493337) (lf 96216999387275) (lf 96216999387275)) (node (lf 123705863938193) (lf 130307833036972) (lf 123705863938193) (lf 123705863938193)) (node (lf 7583703057) (lf 1179664) (lf 7583703057) (lf 7583703057)) (lf 1745097)) (node (node (lf 10403111059) (lf 1843423) (lf 10403111059) (lf 10403111059)) (node (lf 127005338427527) (lf 1990771) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213631667) (lf 1917034) (lf 133603213631667) (lf 133603213631667)) (lf 14027432139))) (node (node (node (lf 10134610055) (lf 1712209) (lf 10134610055) (lf 10134610055)) (node (lf 3959644179) (lf 127558852821158) (lf 3959644179) (lf 3959644179)) (node (lf 129204361715851) (lf 66528373178456) (lf 129204361715851) (lf 129204361715851)) (lf 16711606425)) (node (node (lf 13624369291) (lf 1522279351851835410) (lf 13624369291) (lf 13624369291)) (node (lf 1318945) (lf 138004616012003) (lf 1318945) (lf 1318945)) (node (lf 495422350444249102) (lf 3326211) (lf 495422350444249102) (lf 495422350444249102)) (lf 1548349)) (node (node (lf 11745239183) (lf 136904298930329) (lf 11745239183) (lf 11745239183)) (node (lf 1417385) (lf 7584210991) (lf 1417385) (lf 1417385)) (node (lf 132503030849705) (lf 1245208) (lf 132503030849705) (lf 132503030849705)) (lf 15503777927)) (node (node (lf 14161240211) (lf 53332220182560) (lf 14161240211) (lf 14161240211)) (node (lf 1035927981128999046) (lf 1126034063570518194) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 15906513101))) (node (node (node (lf 13355901063) (lf 14027399313) (lf 13355901063) (lf 13355901063)) (node (lf 102814874558603) (lf 1908841) (lf 102814874558603) (lf 102814874558603)) (node (lf 11879686315) (lf 16846315755) (lf 11879686315) (lf 11879686315)) (lf 136351522816152)) (node (node (lf 95117487743115) (lf 16443416787) (lf 95117487743115) (lf 95117487743115)) (node (lf 270361) (lf 1126029664987136170) (lf 270361) (lf 270361)) (node (lf 96768768688270) (lf 3350935) (lf 96768768688270) (lf 96768768688270)) (lf 499741)) (node (node (lf 114908697059469) (lf 1810525) (lf 114908697059469) (lf 114908697059469)) (node (lf 1368103) (lf 62129856716849) (lf 1368103) (lf 1368103)) (node (lf 797232803100295312) (lf 1425454) (lf 797232803100295312) (lf 797232803100295312)) (lf 14564335817)) (node (node (lf 99516339658901) (lf 1859683) (lf 99516339658901) (lf 99516339658901)) (node (lf 15637749927) (lf 8121131123) (lf 15637749927) (lf 15637749927)) (lf 1548469) (lf 15906480269))) (node (node (node (lf 92919001391241) (lf 132506252353741) (lf 92919001391241) (lf 92919001391241)) (node (lf 8117288054694580748428) (lf 136904835915945) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 7248511036) (lf 12685025453) (lf 12685025453)) (lf 138001394393259)) (node (node (lf 1171471) (lf 16443482325) (lf 1171471) (lf 1171471)) (node (lf 794657) (lf 132507057873101) (lf 794657) (lf 794657)) (node (lf 3288719405) (lf 3187075) (lf 3288719405) (lf 3288719405)) (lf 491552)) (node (node (lf 7674638256168252850316) (lf 6510321693) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 127005338443943) (lf 132506990739664) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 1490998) (lf 102816619602099) (lf 102816619602099)) (lf 15638012041)) (node (node (lf 3691175955) (lf 16242229475) (lf 3691175955) (lf 3691175955)) (node (lf 15637749897) (lf 8121147507) (lf 15637749897) (lf 15637749897)) (lf 64874877435926) (lf 14966939847)))))
set_option maxRecDepth 65536 in
private def p2521792 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd160a381450689 0xd621bac1d70395 0xd721acc371059e 0xd661ac82cd05aa) (w 0x72a1bbc1430385 0x4ea109c213042e 0x5140e14217821a 0xc06180836486f3)) (q (w 0xdc616582d106e1 0x2aa180c30106d9 0xc0c1af437b8126 0x2ec1a4437d86da) (w 0x5a4003437f817e 0xcd619f83348703 0x5aa19fc17905f9 0x6c40df416b82e2))) (q (q (w 0xa3a1c2c0bf0707 0x86413a438781ca 0xe2e11282748713 0xe360d4802d034d) (w 0xada1c7c10d0269 0x99c193439184f6 0xda414c83648727 0xe5e072813a872b)) (q (w 0xe66028810b026d 0xb8c17081d9054d 0xb4416683728737 0xc16182836a859b) (w 0x75e0eb81dd05c9 0x7761b982d306b9 0x77416782cb06b5 0xbc15c828083bb)))) (q (q (q (w 0xdce12e835486b7 0xe7608c81250571 0x6fa1cfc1cf0415 0xaf415643a1836e) (w 0xba60ad82e8855b 0xe8e0b881770351 0x21d2c2970615 0xc7a194c32b0652)) (q (w 0x6bc0df42bd857a 0xcae09e81c2863f 0x5fa10ac2150395 0x56c0bf43a780fa) (w 0x46408f813682ff 0xeae07981368753 0xd2a187c297061d 0x5141a5c35d0286))) (q (q (w 0xd141a5412b8256 0x3b607a80ec868b 0x72a1a5c23b0395 0x33c0cb424b8496) (w 0xc5407e82a486bb 0x89611281ca854b 0x6b21d6c1670309 0x8fc17643af82ce)) (q (w 0xec607e8314847f 0xece18c816705e5 0xb1a1dac2ff0645 0xa6417243b783e6) (w 0xeee04980a88773 0x93612682470395 0x892125c2450495 0x5ec0d3421f843e))))) (q (q (q (q (w 0xc64193417582ea 0xeae1d5813a844b 0x3521dec16705dd 0x96413543bf8582) (w 0x38414e828e8783 0xf1605f826a8787 0x9b21e3c317064d 0x4c10243c9841e)) (q (w 0x83c13443cb8412 0x3d4147426984b2 0x38414743cd853e 0xf460e78294879f) (w 0xc521e3c267078d 0x96413643158532 0xf5614c82de87a7 0xe421ebc08b0359))) (q (q (w 0xcb40004391862e 0x61978000865b 0x332197c3310199 0xcec19640cd8666) (w 0x619b8000865b 0xd6a0bec30302f9 0x1c41184303805a 0x7060d881c08663)) (q (w 0x8fa199c0930335 0x8dc179423f846a 0x484163423785de 0xc5219bc2df05ca) (w 0x31c139433b85f2 0xb8a1adc2630442 0x91419d43d98656 0xcee0088006848b)))) (q (q (q (w 0x6fa1edc2c105c1 0x75414743dd817e 0x25c0d541d5852a 0xf8610f827287bf) (w 0xcda1f1c31b064d 0x70a1f2c1c50536 0x640754345868a 0x72a075c28f051a)) (q (w 0x9240e543e78542 0x7b41ba424984a2 0x5940c241ed8476 0x6e40af81a884a3) (w 0xfa61e680ea86eb 0x6a21f5c07b0151 0x58c17843ed82ce 0xcc417743ef85f6))) (q (q (w 0x54c171433185da 0x1a40d443f18582 0xfce015820880d3 0xb7a1a5c1e90695) (w 0x84410a42df83d6 0xb7e16f8336842b 0xa4a19bc0e907a1 0xa121fac0e9039e)) (q (w 0x97c135428584ee 0xfde08681ac84bf 0x21fcc2430781 0x6fa047c08f0122) (w 0x50419740918366 0x9840e5413f827e 0x9041e2414184c6 0x4f40e041b384b2)))))) (q (q (q (q (q (w 0x8f411982ec84c7 0xcbe01f80aa847b 0x8c21e2c04b0271 0x3bc09d43fb8466) (w 0x54409c43ab8756 0xffe0f381e487fb 0x932200c1690351 0x254050440386b6)) (q (w 0x3dc077440580ea 0x58c17d82ee81ef 0x102606f8134880f 0x102e0d5806d034d) (w 0x82a046c08d0155 0x4c14a420b87fe 0x75c0e543ff8022 0x103e14c828e881b))) (q (q (w 0x104615b81eb0575 0xada11ec23d0661 0x2bc1a244138582 0x26400580a700ba) (w 0x7e40e78137052a 0x6ac017800707fe 0x48409381250576 0x8fc20982a5056e)) (q (w 0x42420881cb0472 0x5ac1d8817101aa 0xbb411e82ef00e2 0x71c198400b864e) (w 0xa419d400b8016 0x5b2017c137026a 0x1c60d581a50632 0xbe0d5840b005d)))) (q (q (q (w 0x8dc19f41278206 0x7bc163416b85de 0x6a20b6c2e105ca 0x6a11ec1ad0232) (w 0x9ec14a423f839e 0xbb60bb81a6854b 0xcc607c80f50269 0xb92176c17105d9)) (q (w 0xc64200433b843e 0xc9c0d1813a8763 0xf60fa803c87ff 0xdca0fac10d0575) (w 0x1bc178437384b2 0x72a1d8c3b10632 0x4e2110c221044e 0x104a113c00f002a))) (q (q (w 0x87c1f24401820a 0xa6417041c7838e 0x8a611481ca843f 0x72a1f2c29f051d) (w 0x82214dc2bf0536 0xafe133821b009e 0xd3a20ac1d90551 0x90e1b683630486)) (q (w 0x9360e2824d0715 0x5b2005c3170015 0x7bc15c438b8546 0x10160dc8404882f) (w 0x97a203c319080d 0x33c1c540c18182 0xe2e0b483b084bf 0xbf611b82fd05dd))))) (q (q (q (q (w 0xa521d8c1c5058d 0xec4153441983fa 0xa3c0ea82a8854f 0xd2e1a5827283ab) (w 0xb2615b84110591 0x26217bc2f706d5 0x77c01143b180ce 0xc3e18782e483bf)) (q (w 0x5aa208c319034d 0x1404c416b82ce 0x75607281d48837 0xba20ec15f01a9) (w 0x108618d841f821a 0xaf212ec25d0579 0x12c09d42bd836e 0x10460b384108847))) (q (q (w 0x81a212c31b056d 0x48415b41cd839a 0xa9c0b642b78592 0xbb419880d4854f) (w 0x6240c680d48593 0x109e14c83e88663 0xdba205c1030815 0x3aa214c2d505a6)) (q (w 0x1f41a740eb8532 0x2e41a4407d86be 0x87417240b5816a 0x10ae08484108693) (w 0x992216c0b7037d 0x996050809d0076 0xbc2183c30706d5 0x34c1ae442f82ce)))) (q (q (q (w 0x37606e813886bb 0xba218c2f70615 0x53406a4433824a 0x5141ab44358292) (w 0xf4607383d0886f 0x1a0b0c1610351 0xbdc1744439812a 0x9ec1b242e986d6)) (q (w 0xf9221dc309060e 0x10f613d83e581be 0x10fe0a7814b01a9 0xd8a156c2ad06d1) (w 0xcf2220c3850726 0xba40048279011e 0x6c40be817f0336 0xdb41b5815b060e))) (q (q (w 0x86c13a400986be 0xd2c15f408f84ce 0x71c10c8267011e 0x2fc05d8363068e) (w 0x100c047417d815e 0x8820cdc26702ff 0x5fc1a941c784c2 0x11041b0421b868e)) (q (w 0xce412d822e8443 0xaac000825304aa 0x67403f8081004e 0x5f404983bb06f6) (w 0xb2c168836906ca 0xd9c17381b106be 0xd1c0e383528003 0x2c4127827104ea))))))) (q (q (q (q (q (q (w 0x6fc1a780af0176 0xdf41ee8363085a 0xd8a013c1b10646 0x2fc05d80b10436) (w 0x40134093815e 0xd3a000c325062e 0xcca013c0b70126 0x884000836b02b6)) (q (w 0x61b081b106be 0x24e17982370461 0xa52040c0810651 0x3da0adc1390406) (w 0xb441b240f78022 0x6760a281c082fb 0xd9a0d8c38506c5 0xb4c16a8009078e))) (q (q (w 0xfa2004c37d0646 0x8641c983d5055e 0xda41b38365072a 0xd5c16782d305aa) (w 0x9e13380268383 0x71e1b081b104c6 0xda41ca82450675 0xc24183819d06ca)) (q (w 0x71c013835f0646 0x6c41ab80090382 0x109a000c00106c2 0x5141b4400984f6) (w 0x75c0f981ca833b 0xe541a441c185c6 0x1fc04041c786d2 0x23c1ad824a8103)))) (q (q (q (w 0x99c1c4408f84ce 0x114021832c83af 0x11611d81c08087 0xd820e0c21905c9) (w 0x48415c41b18362 0xb0c1f341f3822e 0x8a210dc2e305ca 0x8a610d82218446)) (q (w 0x8be0aa815301a9 0xdaa122c3b506d5 0x3f41e7424b85fe 0x94e1c18360849f) (w 0x6c612980270361 0x94e1b882cd06dd 0xf7a12ac10302d9 0x986192825b8216))) (q (q (w 0xd22131c0530275 0x4640de4275853a 0x9e619281a9035a 0xaae092811d0355) (w 0x108a157c0530271 0x47c10f42bf821a 0x94c19142cd824a 0xba6192838c85a3)) (q (w 0x5260818149026d 0x4e217fc03b0395 0xdda0a6c14d01b6 0x30c1a38357015e) (w 0xca61d08352862f 0xae218bc317015e 0x61c06a432d83c6 0x44419643338316))))) (q (q (q (q (w 0x9ec1de4111864a 0xc7419282f505ee 0x69c174811285eb 0xc94155431d864a) (w 0xa601480988557 0xdda020c041068d 0xcb61ab8347017e 0xd4a19cc0bf0385)) (q (w 0x2fc056433b811a 0x6e40b1831c867b 0x71c0c8822e8697 0xc8c16782d506d2) (w 0x8bc0a9834a86b7 0xd941b481c70012 0xd6c183830906f2 0xca405f835706be))) (q (q (w 0x70a004c32d017e 0xc8c096c0bf025a 0x5bc14e83be838f 0x4f409f834905c6) (w 0xb4c1b382d506ca 0x5be1678369043a 0x22400e84390745 0xb0401280d500f2)) (q (w 0xb8c040829d0536 0xce409e816f0692 0xd941af83250482 0x874169836705aa) (w 0x9ac03d82cf06d2 0x71c05f8259067a 0xcb41ab83170646 0x232012c00906fa)))) (q (q (q (w 0xd4c19180bf025a 0xd5c004837d004a 0x6aa012c18f0013 0x62c06a4081820e) (w 0x134074823e825b 0xdd2042c01d010a 0x25c21c416f864a 0xa7415580d4838f)) (q (w 0x5bc117834905c6 0xd9410e8085038e 0x8fe16782d506d2 0x35413e81bb0855) (w 0x1c0c58187010a 0x25c19281670126 0x9141b64085812a 0x4b2042c0850317))) (q (q (w 0xc940b381a90376 0x8fc042818b02de 0xc20d408586ae 0xd9c0db82f4825b) (w 0x9641b6835306ca 0xcb40048025010a 0x5be1ab82d305aa 0xb6016831f0821)) (q (w 0x7941e4832f040d 0x9ec145833f0392 0x94403780ed085e 0x5ac01680990106) (w 0x2fc19282590316 0x2140b7812d0116 0xb61968009004a 0x61c13c81670315)))))) (q (q (q (q (q (w 0x24012808502de 0x202004c02d065a 0x18a012c3250376 0x240d8402d84d2) (w 0x55413a400986c6 0x216125836c8103 0x3b613e80e9000d 0x35204fc1ed013d)) (q (w 0xc241af412d8372 0xc141b2415586ca 0x5be090805882d7 0xbcc049806f0351) (w 0x6de08b80d48317 0xc940b9817b05dd 0x5ee0f281cc82e7 0x2e605e80b90681))) (q (q (w 0x8a05ec29d02d9 0x8e02c805f03b6 0x10ba02fc0ff03bd 0x25c01240ff8632) (w 0x73618c83ee804b 0x5fa0cdc0c30335 0x54c114417f8186 0x236059808c83b7)) (q (w 0x44a059c11d01a9 0x91c1f041df822e 0x36c1c741ed84e2 0x5960b2800681b7) (w 0xe6a114c17d06cd 0x40c06a423f854e 0x91e0b38092848b 0xc8c13782d70385)))) (q (q (q (w 0x96618c83ae8497 0xc8a134c03107e5 0x854102426f8452 0x9c60378230840b) (w 0x91213ac2d50645 0x9e609c813b01f2 0xeaa145c11305d9 0x2c41a1429b8216)) (q (w 0x2d41a842a78176 0x2dc1a640b58172 0xaae17d83148173 0xd5205cc0b10171) (w 0x912058c0bf0162 0x33c05e42d782c6 0x6ac16b81a8817b 0xb5e07383c48353))) (q (q (w 0xba012c02501a9 0x70c0df813d035e 0xbce17680d485df 0x3ba056c07b0159) (w 0x3dc09b40ef8022 0x40c09440f7826a 0x9b612b826c85eb 0xa52182c08b0151)) (q (w 0x3a40e783e30502 0x17401c80c88613 0x4841dc405d80c2 0xb3c191431787aa) (w 0x1160228272863f 0x85a139c2cb0645 0x144003432d81c6 0x83219ec2630673))))) (q (q (q (q (w 0xc6c1fb420b8416 0xa560728294867f 0xf8c1ff80190415 0xd0e21483228033) (w 0x52c093434b86ae 0xd3605b81c2824f 0x8f2177c10d05dd 0x5ac191423d864a)) (q (w 0xd6e10e82e286ab 0x3521b7c31907d9 0x4d4204828707b6 0x5821b8c10d087e) (w 0xd8a0b0c007038e 0x7b2013c027017e 0x6fa0a0c24d0282 0xd5a0f6c1af004e))) (q (q (w 0x6d406680430032 0xfc01381bf0122 0x2a4078835f00fe 0x25c013808b0156) (w 0x35200cc1b1038e 0x10e03b809b02de 0x1fe18981790329 0x25e0bf81b306c5)) (q (w 0xfc03d80430111 0x22c01380ab0152 0x33621b83688087 0x7400c80970085) (w 0x70a021c1b1038e 0x88406640f1804e 0x26c06a806305ea 0x71c00e807900ee)))) (q (q (q (w 0xfac044409b827a 0x10c078809b012e 0x640f6808b004e 0x660d881c7003a) (w 0x4b2021c37906d1 0x10d406e40978376 0x71c00c8009009e 0x3440cd80c30002)) (q (w 0x15e02b809e8137 0xfc01380ad0111 0x3361108042813f 0x11c07c806306ae) (w 0x1e40138007006a 0x30c00f809f00e6 0x18c0f082fe81a3 0xd5c07c80fd019a))) (q (q (w 0x1e4068804b0026 0x7c0618027013e 0xec11180628027 0x15c03c82208097) (w 0xdb41be830f0186 0x7c061804b0492 0x12e00982410136 0x9241be80270495)) (q (w 0x9040cd83630076 0xb402583690026 0x7c0cd83630186 0x3c2009c0130482) (w 0x4e009802d827a 0x6fc0d7826d0141 0x9c07c8061041e 0x7c0cd83630186)))))))) (q (q (q (q (q (q (q (w 0x6a025c0130136 0xec00381cb03a6 0x3e407a8059006a 0x1e400f80c3010e) (w 0x6e025801300e6 0x4c00d80f900c1 0x2009c01f0186 0xc9401383050746)) (q (w 0x4c000814901aa 0xbdc186401b80f6 0xdb41be83fb05e2 0x90403f81710322) (w 0x584002801d0112 0x52406a80770036 0x25c061832504c2 0x89a00dc0010026))) (q (q (w 0x99411d80890656 0x52406a80770142 0x25c0cd8027003a 0x6c00c80010026) (w 0x5441ad401f8186 0xedc19182cb06d2 0xc1c06a80770142 0xc6c18c814906ce)) (q (w 0x4009809706be 0xee061801b0032 0x96c0d581610489 0x6c00c801f0076) (w 0x400980970186 0x7e109805a8037 0xcc0f481cb0042 0x1e40398007020e)))) (q (q (q (w 0x25c01c809d0146 0x2400c80010026 0x86061819b0036 0x1dc04e803502c1) (w 0x66c004801901aa 0x400980970186 0x352010c01b0042 0x27401c80338746)) (q (w 0x30c00d80090032 0x66c0008013012e 0x35401c801e8033 0x4c00c807900ee) (w 0x66010801d0186 0xc1c00ec2d30645 0x6418d831906ce 0x41af801b06ae))) (q (q (w 0xfc01380ac8033 0x904135401b8032 0x27412b80550112 0xd8c06180270142) (w 0x400980970336 0x71a00dc01b0032 0x7e00c8001009a 0x134003802b00e1)) (q (w 0x7c00d807300ee 0x400980970032 0x11c20580068027 0xc1c13d83cc8033) (w 0x6e0aa837d06be 0x6c09e825f0339 0x6e1be80f106ae 0x9dc080825f0559))))) (q (q (q (q (w 0x10f41f2840906ce 0xdf40aa83210036 0x3c409e835f060e 0xe2c17480068037) (w 0x7e17d816302ee 0xd4c1c8825d06cd 0x640d781bb024a 0x7c06a81030292)) (q (w 0x4f40a3834705ae 0x6c18c832701e2 0x5541be835f060e 0xb3409340198002) (w 0xaac119840c803f 0x7bc00f80d5039a 0x7e18c821f0772 0x6c00f801906d1))) (q (q (w 0x41be835f060e 0x660aa80f1027a 0x641ab814501e1 0xc541248192803f) (w 0x2cc16181a705d6 0xda4075821f059a 0xdf40aa80d5003e 0x41af83070632)) (q (w 0x6400d80f1027a 0xc9c0bb831c8037 0x10ec0b180d30632 0xc1c00c801b080e) (w 0x661af800106fa 0xc8a00dc27306cd 0xd5c167801f8032 0x58c0b9818a8043)))) (q (q (q (w 0x484210402b8632 0x3bc09a4035824a 0xfc10b4039826e 0x39c131403b8156) (w 0x12e18d82ee808f 0x8400c801b004e 0x7f4148401b8002 0xa7406f813905ca)) (q (w 0xd32010c0d5087e 0x156069816d027a 0xee408181fd026d 0xa64146843f0042) (w 0x1541a7402186da 0xdb414c80210322 0x8600d83690002 0xc6c200810d05e5))) (q (q (w 0xda41b683e50042 0xe92010c0010036 0x7fc14640558032 0x43418d82bb064e) (w 0x5b202ac0550002 0xc2a02bc2e10866 0x7f414640618032 0x4dc030829705ca)) (q (w 0x9c195801b06d2 0x18e062814080c3 0x40c01683a502d9 0x8417b805500c2) (w 0x6c1b480010032 0x434114801e8043 0x12c0b6401f8002 0x7c01c80f7019e)))))) (q (q (q (q (q (w 0x6c1b48001004e 0xbb200fc021005a 0xda413f83710636 0x7c140810d0036) (w 0xddc1a3401f8002 0xf4a009c0130043 0x8641b1820f004e 0xb92025c01b06d2)) (q (w 0x12c00d8369005a 0xa5c00c84308097 0xda4025829906da 0x9d41b2404b8036) (w 0xd5c00c804b00ab 0x8d4138401f803e 0x18601383a08097 0xd4a00ec01d06cd))) (q (q (w 0x4e01380610026 0x2a41d3806502b9 0x2440e1813f066a 0x6641af802700fa) (w 0x400f82e70032 0x4e2009c013069e 0xc9c0158287065e 0x43406a808b047e)) (q (w 0xd5c093802f0352 0x7c18c80270026 0x7b4000801b06d2 0xa14005402f81fa) (w 0x86c0f881288017 0x3540e581090582 0x6400582fb05f2 0x7b414b8001003e)))) (q (q (q (w 0xb541b482a10546 0xbc1ca835f01b2 0x2e00c801d0036 0x107c06a827d080d) (w 0xa640058357024e 0x6c1b4802f0546 0x7b4000801f0632 0x69c086827c8017)) (q (w 0x9c195800a8033 0x7612a80568017 0x6b404a808d06a5 0x7041c0800706c6) (w 0x4dc008803f0732 0x2c00e810d026a 0x6c1b4801f0632 0x40098357005a))) (q (q (w 0x78c08782ba8003 0x4603380688017 0x43409b80f3042d 0x6e03680288027) (w 0x7619381a10275 0xd4200fc3590645 0x105a014c0bf016e 0xc6c209402d83ce)) (q (w 0xd9c15e8352805f 0x1640fc81f3072a 0xdc1b980c900b6 0xa0c14f80d5004a) (w 0x99c004805f064a 0xd641aa40578006 0x15e0b3815f00ae 0xd1202cc12b0385))))) (q (q (q (q (w 0x16e1338009016a 0x15e02d804900ad 0xc0c0ee828f06a9 0x47c09081ab0222) (w 0x8a02dc107064a 0x2c402c4023806e 0x124011403784ce 0xd5c064805b006e)) (q (w 0x6340c080d5004a 0x57c0b3800900ae 0x4ea011c2670006 0x9608580510302) (w 0xbc1a140238046 0xde083827f02d6 0xa6414981fb062d 0x59c06a8181006e))) (q (q (w 0x940c6835702be 0x43421240238046 0xce07a8032804b 0xca01bc0c7011d) (w 0xdbc18c82590232 0x7d2019c167030a 0x42401740498636 0x9601a8024805f)) (q (w 0x36a01ac05301b9 0xcf409d405781f2 0x6ac00d81a680b3 0x38407e82928037) (w 0x48c08d841080b7 0x1861c0833e80bf 0xcb2032c187036d 0xc240b5406780a6)))) (q (q (q (w 0x8941844069844a 0x1c60a5834a80db 0xf2c17182c303c9 0x7640bd40738006) (w 0x10a203bc003038a 0x1a41ab832307c6 0x740c2406d80da 0x38c033820b002e)) (q (w 0x76001806d00a6 0x1c4157802106ad 0x1074140833702d6 0x6341bf8185075a) (w 0x5aa010c01d04ce 0x3b4036c34b048e 0x1401080e301d2 0x8600e83250006))) (q (q (w 0xd0c13e823702d5 0x474171821f042a 0xec40dd81a703be 0x35413c823d06ae) (w 0x3c00a81830312 0x63419280030042 0x40c0ac4015803a 0x14c07182630272)) (q (w 0x1413e806c8043 0x6ec053406d864a 0x8c402582390762 0x59c02f83ad047a) (w 0xc44140833101fe 0x1b407483f5066e 0x5401080090196 0x99c0018005031a))))))) (q (q (q (q (q (q (w 0xa2c0cb4015803a 0xc0e7805b06ba 0x861338009064a 0xd5c01083010685) (w 0x4e200ac015003a 0x5402980e30656 0x5600e826706fe 0x12e0c280fd0839)) (q (w 0x3f40cb83050745 0x241fa837f064a 0x74133801500ce 0xfd4084804b00f6) (w 0x8b202dc01501d2 0x76401682b905b2 0xb6133832503f2 0x55c08f83050355))) (q (q (w 0x17e192829d05c6 0x17c19182cf06d1 0x12a02fc08506ae 0xac402f406d86ba) (w 0x3c02d802d040e 0x241bf806d00f6 0x741fa826700ce 0x5407481cf054a)) (q (w 0xa641a2400f866e 0x19c1bf83f5001e 0x3e00e8267002a 0x62406a802f003d) (w 0x7e0c6827f02d6 0x10ac11e81bb0131 0x7c0b3818901aa 0x7e0028003031a)))) (q (q (q (w 0x7c016c30100a9 0x540338357001e 0xb41ab400f803a 0x87407e8414802b) (w 0x76007801507ea 0xda404083f105e5 0xad41528085063e 0xe7c10383250042)) (q (w 0x3a40e78337003a 0x3c0268357002a 0x7603b82a8802b 0x741fa830105a1) (w 0x38c15f814d07fa 0x56007804d002a 0x99c02e401d831e 0x860b38354803f))) (q (q (w 0x2bc014808f0171 0x861ac8020805b 0x79400f800d040d 0xbc11781c900e6) (w 0x9fc010821d03b6 0x74026800302ce 0x6340c480d5001e 0xc94039400d802a)) (q (w 0x47409282c1034e 0x7e10e815306b6 0x42413e809306a9 0x8f404c81bb034e) (w 0x160018005064a 0xd6400280690645 0x62406a800d003e 0x160078015031a))))) (q (q (q (q (w 0x141fa82990085 0x7400a800f005a 0x62421a400586ae 0x5400280e30272) (w 0x6c4002c00f009a 0x3e0c480d4801b 0x24c037806b0065 0xa6a00ac1670766)) (q (w 0xe0a001c00300a2 0x1140eb401d804e 0x43418d8174803f 0x4dc10082ba8043) (w 0xc4105402d864a 0x394128402f841a 0xce16d83d88063 0xdaa021c0bf06a1))) (q (q (w 0x8941b540458632 0x27401e8404809b 0x34c04a81b900ea 0xd0201ec0af054e) (w 0xdaa02ac0bb016e 0xbc41b5405b82c6 0x17e173828080bb 0x9fa033c16906d5)) (q (w 0xeb41b5406985ce 0x1b617e836a80d7 0x212038c41106d5 0xb9c0b5407385ce) (w 0xae015836a80ef 0xdaa030c06106d5 0x1d40524015802a 0x8140e281d080eb)))) (q (q (q (w 0x8440f583cb0392 0x4741598325058e 0x1d401e833a80f3 0x67c03c80bd0166) (w 0x13c09880070346 0xf2c08a8113007e 0x7ac0fb82690412 0xc941db82c70422)) (q (w 0x474162811d0566 0xdf4191403d8566 0xf44086805e80eb 0xc6c02f4047808e) (w 0x39401d4079808a 0x1ee0c680008077 0x9406a82010025 0x6c2012c02b0092))) (q (q (w 0x1e41644049838e 0x56022801480fb 0x2c028839700d1 0x13c1fe400b821e) (w 0x47c0d5404581ca 0x6da027c325022e 0x14609c813b01f2 0x59203fc15106ad)) (q (w 0x52c1ab40238046 0x21608183568103 0xca2043c1890001 0x34011823d0092) (w 0x35400081b10486 0x40c68243010e 0xc8a043c0270486 0x99c043407380e6)))))) (q (q (q (q (q (w 0xd8c1fc836c810f 0xf02044c2670052 0x2241a88043010e 0xcc4000404384ce) (w 0x12406083528113 0x341b18023047a 0x4021808704ce 0x3602180890362)) (q (w 0x5941eb40238666 0xd84023810d0076 0x3400483250016 0x80c03283968017) (w 0xe1c14a815b01f6 0x24072800b00be 0x752005c001001a 0x74005403b849e))) (q (q (w 0x7615b802c8017 0xb61ce82010751 0x2005c0270015 0x1a420080238046) (w 0x3400483250016 0xc94082801c8087 0x2c03480430046 0x9ba00ec00d0012)) (q (w 0x2e00e800b00ee 0x2a00ec1870019 0x20c19c400b84ce 0x74002806b00a2) (w 0x4005800d01ca 0x160d8800d0012 0x1bc04c83330005 0x9f4010833f00ba)))) (q (q (q (w 0xc94069802b00b6 0x9f200ec00b001a 0xc9400a8071005a 0x262010c1030016) (w 0xe4027811f0816 0x35408180210006 0x9f2011c01d064a 0x56005801500ae)) (q (w 0x43400981bd0035 0x33c00e832504fa 0x19c036401b8046 0x53c01a8007005b) (w 0x2c00a8003064a 0x8c00d802505a2 0x34004800b003a 0x6e00283010362))) (q (q (w 0x6c400680230011 0x6e002801b00f6 0xac02d81b90031 0x200cc00b064a) (w 0x6c00c80d50042 0x6c40068009000a 0x14c0e38060803b 0x1d2009c27d0026)) (q (w 0x1c01a814f04a6 0xc009802500f6 0x1400d801d002a 0x34004800b0362) (w 0x540018013005a 0x2c192801d00f6 0x6c4002801b0032 0xe133800d0012))))) (q (q (q (q (w 0xec1ab4005864e 0x2e14a83568013 0x822006c00300c5 0xc02640138006) (w 0x6600183e2802b 0x7a00dc003005d 0x4341ab40038006 0x7e09a8356803b)) (q (w 0xd5a010c13906ad 0x3941ab40238216 0xae0998356804b 0xd5a016c07d06ad) (w 0xc41ab402f80b2 0xd602283568063 0xa01cc05106ad 0xa9a001c22b00fe))) (q (q (w 0xb7c009400d801a 0x740d84013843a 0xee0d281b0803b 0x6c2021c0850361) (w 0x540d840238046 0x6600c81b0802b 0x6c2016c02d0361 0x440d84045812e)) (q (w 0x11e02581b08023 0x6c2018c0310361 0x10c007404980f2 0x641b3400f831a) (w 0x12c0be83228097 0x152026c01500ee 0xe0578003001a 0x7401082890035)))) (q (q (q (w 0x340158418801b 0x10c00e816d05c6 0xe001837e801b 0x400480490009) (w 0xcac0064005809a 0x4401a803d0006 0x11c00b8177000e 0xf0c147800b01aa)) (q (w 0x74021802300be 0x1340008005004a 0xa3c16e8032800f 0x1fc0408003005a) (w 0x140128007003e 0xe00a804d0002 0x940078031005d 0x16000804d0006))) (q (q (w 0x140c180450075 0x4001800f031a 0x1405c81c2800b 0x3c00f813d031e) (w 0x402680250006 0xa401b8054800b 0x14045818f065e 0x9400181890072)) (q (w 0x2aa003c04d0002 0x1404580070172 0x62401c803f031e 0x13400080250006) (w 0xe1b483790003 0x4f40a18349068d 0xfc0098040800b 0x103c06b8005025e))))))))) (q (w 0x17c00080030532 0xe19180770032 0x4002c2d30095 0x400280730006) (w 0x15004e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2521792 : (runProg 5 (evenMask 217) (s2521792,get4 s2521792 0) p2521792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h43 h79 h92 h95 h96 h103 h107 h109 h119 h123 h126 h128 h136
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u32 := (R (R (R Z4068 u43 43) u96 96) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u62 := (R (R (R Z4123 u43 43) u107 107) u126 126)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u103 Z1999 103),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z529 15),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1023,(R u63 Z3023 63),Z1023,Z1023⟩,(R u92 Z1369 92)⟩,⟨⟨Z185,Z2052,Z185,Z185⟩,⟨Z720,Z2690,Z720,Z720⟩,⟨(R u82 Z1115 82),(R u63 Z3241 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1491⟩,⟨⟨(R u15 Z308 15),Z2223,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z793 32),Z2783,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u32 Z1187 32),Z3895,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160)⟩,⟨⟨Z404,Z2368,Z404,Z404⟩,⟨Z952,(R (R Z2907 u119 119) u128 128),Z952,Z952⟩,⟨Z1267,(R (R Z4054 u43 43) u107 107),Z1267,Z1267⟩,Z1850⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u103 Z2008 103) u119 119),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z613,Z2630,Z613,Z613⟩,⟨Z1058,(R u63 Z3036 63),Z1058,Z1058⟩,(R u92 Z1424 92)⟩,⟨⟨(R u65 Z231 65),Z2056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R Z2699 u114 114),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1126,Z3317,Z1126,Z1126⟩,(R Z1496 u95 95)⟩,⟨⟨(R u103 Z330 103),Z2265,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z2805 u114 114) u126 126),(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,⟨Z1211,Z3909,Z1211,Z1211⟩,(R u98 Z1739 98)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2456 u47 47) u64 64) u176 176),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z963,(R (R Z2934 u61 61) u185 185),Z963,Z963⟩,⟨Z1280,(R (R Z4120 u43 43) u107 107),Z1280,Z1280⟩,(R u98 Z1936 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u103 Z2040 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z632 15),(R Z2643 u119 119),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1069,(R u92 Z3112 92),Z1069,Z1069⟩,(R u92 Z1436 92)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2732,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1158,Z3488,Z1158,Z1158⟩,(R u62 (R u32 Z1504 32) 62)⟩,⟨⟨(R u103 Z342 103),Z2269,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u82 Z907 82),(R u63 Z2817 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1218,Z3931,Z1218,Z1218⟩,(R (R Z1796 u97 97) u107 107)⟩,⟨⟨(R u65 Z452 65),(R Z2484 u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z970,(R Z2961 u123 123),Z970,Z970⟩,⟨(R u92 (R u82 Z1316 82) 92),Z4154,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,(R u98 Z1944 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u103 Z2045 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2678,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1107 82),(R u127 Z3163 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1447⟩,⟨⟨Z287,(R u98 Z2152 98),Z287,Z287⟩,⟨(R u15 Z784 15),(R Z2750 u119 119),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3706,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1532⟩,⟨⟨Z400,(R u62 (R u45 Z2332 45) 62),Z400,Z400⟩,⟨Z935,Z2897,Z935,Z935⟩,⟨(R Z1234 u96 96),Z4028,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u98 Z1837 98)⟩,⟨⟨Z498,(R (R (R Z2511 u17 17) u33 33) u50 50),Z498,Z498⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2994,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,(R u92 (R u82 Z1329 82) 92),(R u103 Z1986 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u103 Z2002 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z541,Z2594,Z541,Z541⟩,⟨Z1051,(R u63 Z3025 63),Z1051,Z1051⟩,(R u92 Z1370 92)⟩,⟨⟨(R Z191 u66 66),Z2053,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z721,Z2691,Z721,Z721⟩,⟨(R u82 Z1119 82),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u64 64) u191 191),(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z1493⟩,⟨⟨(R u15 Z314 15),Z2242,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z814,Z2795,Z814,Z814⟩,⟨(R u32 Z1190 32),Z3896,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160)⟩,⟨⟨Z405,Z2370,Z405,Z405⟩,⟨Z960,(R (R Z2909 u119 119) u128 128),Z960,Z960⟩,⟨Z1268,(R (R Z4115 u43 43) u107 107),Z1268,Z1268⟩,(R u103 Z1894 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u103 Z2009 103) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z618,Z2636,Z618,Z618⟩,⟨Z1063,(R (R (R Z3093 u28 28) u64 64) u188 188),Z1063,Z1063⟩,(R u92 Z1428 92)⟩,⟨⟨(R u65 Z232 65),Z2057,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2716,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1129,Z3318,Z1129,Z1129⟩,(R Z1497 u95 95)⟩,⟨⟨Z332,Z2266,Z332,Z332⟩,⟨(R (R Z828 u79 79) u96 96),(R u63 Z2808 63),(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,⟨Z1212,Z3914,Z1212,Z1212⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z964 u81 81),Z2947,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1282 u81 81),(R (R Z4121 u43 43) u107 107),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u98 Z1937 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u103 Z2041 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z2645 u119 119) u123 123),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z1072 u81 81),(R u92 Z3113 92),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R (R u92 Z1441 92) u96 96)⟩,⟨⟨Z244,(R u98 Z2145 98),Z244,Z244⟩,⟨(R u15 Z781 15),Z2735,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1167,Z3495,Z1167,Z1167⟩,(R u62 (R u32 Z1513 32) 62)⟩,⟨⟨(R u103 Z345 103),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u82 Z910 82),(R u63 Z2821 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1224,(R (R Z3950 u43 43) u107 107),Z1224,Z1224⟩,(R u98 Z1826 98)⟩,⟨⟨Z486,(R Z2485 u128 128),Z486,Z486⟩,⟨(R u82 Z997 82),(R Z2964 u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z4158,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1948 98)⟩⟩,⟨⟨⟨Z139,(R u103 Z2046 103),Z139,Z139⟩,⟨Z702,Z2679,Z702,Z702⟩,⟨(R u82 Z1108 82),(R u127 Z3165 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,⟨⟨Z288,(R u98 Z2154 98),Z288,Z288⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2752 u119 119),(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3756,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1534⟩,⟨⟨Z401,(R u62 (R u45 Z2335 45) 62),Z401,Z401⟩,⟨Z948,Z2898,Z948,Z948⟩,⟨Z1248,Z4029,Z1248,Z1248⟩,(R u98 Z1838 98)⟩,⟨⟨Z512,Z2525,Z512,Z512⟩,⟨(R u82 Z1009 82),Z2995,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u82 Z1332 82),(R u103 Z1989 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u103 Z2005 103) u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z546,(R Z2616 u179 179),Z546,Z546⟩,⟨Z1053,(R u63 Z3029 63),Z1053,Z1053⟩,(R (R Z1393 u95 95) u123 123)⟩,⟨⟨Z194,Z2054,Z194,Z194⟩,⟨Z722,(R Z2696 u114 114),Z722,Z722⟩,⟨(R u82 Z1120 82),(R u127 Z3255 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R Z1494 u95 95)⟩,⟨⟨(R u15 Z317 15),Z2261,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z816,(R (R Z2801 u114 114) u126 126),Z816,Z816⟩,⟨(R u32 Z1191 32),Z3900,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u98 Z1735 98)⟩,⟨⟨(R u1 Z423 1),(R (R Z2376 u109 109) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z961,(R (R Z2910 u119 119) u128 128),Z961,Z961⟩,⟨Z1273,(R (R Z4118 u43 43) u107 107),Z1273,Z1273⟩,(R (R Z1903 u97 97) u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u103 Z2010 103) u119 119),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z2641 u119 119) u123 123),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1064,(R (R (R Z3094 u28 28) u64 64) u188 188),Z1064,Z1064⟩,(R u92 Z1429 92)⟩,⟨⟨(R u65 Z237 65),Z2063,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R Z2722 u61 61) u181 181),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1139,Z3325,Z1139,Z1139⟩,(R Z1499 u95 95)⟩,⟨⟨(R u103 Z333 103),Z2267,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2811 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,Z3918,Z1214,Z1214⟩,(R u103 Z1779 103)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z966 u81 81),(R Z2959 u123 123),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1285 u81 81),(R (R Z4122 u43 43) u107 107),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u98 Z1942 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 Z2043 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z650,(R (R Z2646 u119 119) u123 123),Z650,Z650⟩,⟨(R Z1074 u81 81),(R (R Z3118 u123 123) u128 128),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R (R u92 Z1442 92) u96 96)⟩,⟨⟨Z275,(R u98 Z2148 98),Z275,Z275⟩,⟨(R u15 Z782 15),Z2745,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3553,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u62 (R u32 Z1515 32) 62)⟩,⟨⟨Z380,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z380,Z380⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2824 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,Z3952,Z1227,Z1227⟩,(R u98 Z1828 98)⟩,⟨⟨Z491,(R Z2486 u128 128),Z491,Z491⟩,⟨(R u92 (R u82 Z998 82) 92),Z2965,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,(R u82 Z1323 82),(R u98 Z1949 98)⟩⟩,⟨⟨⟨Z172,(R u103 Z2047 103),Z172,Z172⟩,⟨Z718,Z2680,Z718,Z718⟩,⟨(R u82 Z1109 82),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,⟨⟨(R Z296 u66 66),(R u98 Z2157 98),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u15 Z786 15),(R u62 Z2755 62),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1182,Z3774,Z1182,Z1182⟩,(R (R Z1552 u96 96) u126 126)⟩,⟨⟨Z402,(R u62 (R u45 Z2339 45) 62),Z402,Z402⟩,⟨Z949,Z2904,Z949,Z949⟩,⟨(R Z1260 u17 17),Z4030,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u98 Z1839 98)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z3017 u114 114) u126 126),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u103 Z1991 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u103 Z2007 103) u119 119),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u92 Z594 92),Z2624,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1057,(R u63 Z3031 63),Z1057,Z1057⟩,(R u92 Z1423 92)⟩,⟨⟨(R u1 Z206 1),Z2055,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z723,(R Z2697 u114 114),Z723,Z723⟩,⟨(R u82 Z1121 82),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R Z1495 u95 95)⟩,⟨⟨Z329,Z2262,Z329,Z329⟩,⟨Z818,(R (R Z2804 u114 114) u126 126),Z818,Z818⟩,⟨(R u32 Z1202 32),(R (R Z3907 u43 43) u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u98 Z1736 98)⟩,⟨⟨(R u65 Z443 65),(R u127 (R u103 Z2416 103) 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z962,Z2912,Z962,Z962⟩,⟨Z1274,(R (R Z4119 u43 43) u107 107),Z1274,Z1274⟩,(R u98 Z1932 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2011,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u15 Z630 15),(R (R Z2642 u119 119) u123 123),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1065,(R (R (R Z3096 u28 28) u64 64) u188 188),Z1065,Z1065⟩,(R u92 Z1430 92)⟩,⟨⟨(R u65 Z238 65),(R (R Z2088 u33 33) u43 43),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z777,Z2731,Z777,Z777⟩,⟨(R (R Z1154 u31 31) u151 151),Z3327,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,Z1500⟩,⟨⟨(R u103 Z336 103),Z2268,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u82 Z906 82),(R u63 Z2815 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1215,(R (R Z3929 u43 43) u107 107),Z1215,Z1215⟩,(R u103 Z1791 103)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z967 u81 81),(R Z2960 u123 123),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1288,Z4153,Z1288,Z1288⟩,(R u98 Z1943 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u103 Z2044 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z652,Z2647,Z652,Z652⟩,⟨(R u82 Z1103 82),(R u127 Z3161 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R u92 Z1446 92) u96 96)⟩,⟨⟨Z276,(R u98 Z2151 98),Z276,Z276⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z2748 u119 119),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3613,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u62 (R u32 Z1516 32) 62)⟩,⟨⟨Z383,Z2329,Z383,Z383⟩,⟨Z917,Z2869,Z917,Z917⟩,⟨(R Z1229 u96 96),(R (R Z4023 u43 43) u107 107),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u98 Z1836 98)⟩,⟨⟨Z497,Z2488,Z497,Z497⟩,⟨(R u82 Z1000 82),(R u62 Z2966 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u92 (R u82 Z1325 82) 92),(R u98 Z1950 98)⟩⟩,⟨⟨⟨Z184,Z2051,Z184,Z184⟩,⟨Z719,Z2682,Z719,Z719⟩,⟨(R u82 Z1113 82),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1482⟩,⟨⟨Z300,(R u98 Z2160 98),Z300,Z300⟩,⟨(R u32 (R u15 Z787 15) 32),Z2782,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u32 Z1184 32),Z3866,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160)⟩,⟨⟨Z403,(R u62 Z2345 62),Z403,Z403⟩,⟨Z950,(R (R Z2906 u119 119) u128 128),Z950,Z950⟩,⟨Z1262,(R (R Z4039 u43 43) u107 107),Z1262,Z1262⟩,(R u98 Z1841 98)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u82 Z1012 82),(R u63 Z3019 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R u103 Z1995 103)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2521792 ok2521792)
