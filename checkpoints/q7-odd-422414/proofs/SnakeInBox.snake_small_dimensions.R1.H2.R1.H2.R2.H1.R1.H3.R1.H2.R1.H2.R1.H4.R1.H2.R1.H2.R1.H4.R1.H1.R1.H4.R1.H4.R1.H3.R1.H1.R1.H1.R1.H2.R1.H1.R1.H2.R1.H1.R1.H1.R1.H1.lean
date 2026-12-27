import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 14832787659) (lf 105563317338136)) (node (lf 114910844559497) (lf 35738222026781) (lf 66528037642313) (lf 16643981366)) (node (lf 12550627475) (lf 14564270217) (lf 134706483585203) (lf 136355683172466)) (node (lf 15637815465) (lf 14295916691) (lf 4722929499900524331068) (lf 15637815465))) (node (node (lf 13355901063) (lf 16443154611) (lf 14832803997) (lf 117658213859356)) (node (lf 15944596496403) (lf 4362592303) (lf 4501501008774590709802) (lf 126456722931776)) (node (lf 10335993998) (lf 14027432077) (lf 134706416484532) (lf 10335993998)) (node (lf 12684992683) (lf 1761367) (lf 4722915986902753198142) (lf 12684992683))) (node (node (lf 11476787339) (lf 35737953558553) (lf 15101296848) (lf 15033720928)) (node (lf 14429642899) (lf 581699) (lf 7449927759) (lf 131955220676686)) (node (lf 319523) (lf 936862535504150670) (lf 16577880295) (lf 319523)) (node (lf 97318524477583) (lf 972895731106496662) (lf 3350935) (lf 97318524477583))) (node (node (lf 11745239183) (lf 1116998273120665752) (lf 4353927053985891008550) (lf 126455514972206)) (node (lf 1269787) (lf 127008023109831) (lf 132507192074417) (lf 15033401440)) (node (lf 1368103) (lf 123709085573265) (lf 1121531563521802424) (lf 1368103)) (node (lf 97318524526737) (lf 123709622509721) (lf 102264245534736) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 14765670602) (lf 126454038577176)) (node (lf 936845489248256140) (lf 68723839311901) (lf 132506789404841) (lf 113262180548666)) (node (lf 86322065875085) (lf 58829174317131) (lf 1108019665061036210) (lf 86322065875085)) (node (lf 1400875) (lf 16309182611) (lf 1056863) (lf 1400875))) (node (node (lf 84122371432583) (lf 12685058197) (lf 1008927826794610844) (lf 131951865233436)) (node (lf 99516339626131) (lf 1581121) (lf 68727060930637) (lf 136352327729216)) (node (lf 1228942) (lf 4058707078566841499662) (lf 8121147495) (lf 1228942)) (node (lf 11879686285) (lf 4353854988144777773078) (lf 8658067569) (lf 11879686285))) (node (node (lf 13624500363) (lf 66524816023577) (lf 63229100089443) (lf 16241680498)) (node (lf 3246879176145877778452) (lf 11953940565911115726914) (lf 16175194319) (lf 123159664394326)) (node (lf 1368227) (lf 1712209) (lf 2039929) (lf 1368227)) (node (lf 131403384971407) (lf 1777753) (lf 3178821) (lf 131403384971407))) (node (node (lf 13892706443) (lf 4501284810151336165402) (lf 128108608413863) (lf 136351119769646)) (node (lf 12550643867) (lf 963883583378350214) (lf 1085498367919587504) (lf 15435907174)) (node (lf 96218610196615) (lf 132505178579089) (lf 8389615731) (lf 96218610196615)) (node (lf 132503030849705) (lf 136904298930389) (lf 123154966773776) (lf 132503030849705)))) (node (node (node (lf 9597689991) (lf 133603213615283) (lf 14094516378) (lf 136349643374616)) (node (lf 10403094675) (lf 103916399665309) (lf 136905372803241) (lf 12483117114)) (node (lf 121508719730837) (lf 13893197963) (lf 2007157) (lf 121508719730837)) (node (lf 58827026554891) (lf 14832804051) (lf 1007711) (lf 58827026554891))) (node (node (lf 110512261243017) (lf 65424633258023) (lf 1843297) (lf 11678277678)) (node (lf 954862087519248530) (lf 4722659250934043246624) (lf 1957999) (lf 868419)) (node (lf 53328528777241) (lf 131405666967755) (lf 7986896983) (lf 53328528777241)) (node (lf 15906218125) (lf 135804250415315) (lf 8658034785) (lf 15906218125))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 16242204834) (lf 11677384750)) (node (lf 119307280507017) (lf 14228750536) (lf 16040714415) (lf 133055269191766)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 136905775456473) (lf 10773348927599370633250)) (node (lf 1071953480082833550) (lf 53332287348761) (lf 3309923) (lf 1071953480082833550))) (node (node (lf 113811198697607) (lf 103916399583387) (lf 9076870068535266394310) (lf 548918)) (node (lf 102814874558603) (lf 14027399367) (lf 1990771) (lf 15436054630)) (node (lf 1035920284480454790) (lf 132506252353681) (lf 8255332411) (lf 1035920284480454790)) (node (lf 106114751766673) (lf 123709622395033) (lf 133050571571216) (lf 106114751766673)))) (node (node (node (lf 10134610055) (lf 1089970077883973778) (lf 68725987057693) (lf 10469425180)) (node (lf 14161207443) (lf 851282596235411612) (lf 1117024664621220008) (lf 12483264570)) (node (lf 990895282651873428) (lf 14832738507) (lf 136905641320661) (lf 990895282651873428)) (node (lf 837765199746654370) (lf 16443449557) (lf 974911) (lf 837765199746654370))) (node (node (lf 9597722763) (lf 4353710854812276670486) (lf 4722803383716452892704) (lf 12886237248)) (node (lf 118207768879251) (lf 12953551032) (lf 7584210991) (lf 117661569302606)) (node (lf 35736342700049) (lf 131405532717255) (lf 7986667575) (lf 35736342700049)) (node (lf 4058562945784431820814) (lf 135804116164807) (lf 8657838145) (lf 4058562945784431820814))) (node (node (lf 43433863553039) (lf 864792845361676440) (lf 1892455) (lf 113261375242286)) (node (lf 972861642219094152) (lf 127007486189767) (lf 4722875450107926216752) (lf 15033253984)) (node (lf 1417385) (lf 123709085573321) (lf 136905641107641) (lf 1417385)) (node (lf 62126769446959) (lf 136903762043093) (lf 85771570872336) (lf 62126769446959))) (node (node (lf 97316511015053) (lf 103366643826842) (lf 9076870068535266164902) (lf 15435874358)) (node (lf 1269907) (lf 14564335817) (lf 4501537041969656250418) (lf 1015914)) (node (lf 11342766217) (lf 14430150867) (lf 68727329366109) (lf 11342766217)) (node (lf 132504104607913) (lf 8265118743802991411352) (lf 10939990040) (lf 132504104607913))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 14832787611) (lf 113259898847256)) (node (lf 792713258540826760) (lf 68723839311931) (lf 66528037642281) (lf 1015862)) (node (lf 12550627467) (lf 15638012041) (lf 135805995212979) (lf 16241361010)) (node (lf 12416524425) (lf 16309215443) (lf 1056891) (lf 12416524425))) (node (node (lf 13356032135) (lf 12685090997) (lf 14832738461) (lf 123155772080156)) (node (lf 29139004497941) (lf 4228341815) (lf 1941613) (lf 12885770304)) (node (lf 10335993998) (lf 15906611405) (lf 136355885252788) (lf 10335993998)) (node (lf 11611234445) (lf 52232641470487) (lf 2023663) (lf 11611234445))) (node (node (lf 13624270987) (lf 66524816023607) (lf 15101264080) (lf 15436374118)) (node (lf 14429642887) (lf 614467) (lf 7449927727) (lf 133054732320846)) (node (lf 352291) (lf 1071971074416656526) (lf 16577880279) (lf 352291)) (node (lf 131403519221903) (lf 1108004270019068054) (lf 3178789) (lf 131403519221903))) (node (node (lf 13892722831) (lf 1531963) (lf 128108608643271) (lf 11677810734)) (node (lf 32437539397651) (lf 118211393151111) (lf 132507191877809) (lf 16107044965)) (node (lf 30239724216359) (lf 132505178595473) (lf 9187586568371679461560) (lf 30239724216359)) (node (lf 132503030849709) (lf 136903762043081) (lf 105562780467216) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 120960373571738) (lf 10201415704)) (node (lf 936845489248256136) (lf 106115557187765) (lf 136904835915977) (lf 117660227125306)) (node (lf 103914386186389) (lf 58829174300683) (lf 1108019665060905138) (lf 103914386186389)) (node (lf 58827026571307) (lf 1089988771796639890) (lf 1056831) (lf 58827026571307))) (node (node (lf 92919001325703) (lf 16443220149) (lf 6510338135) (lf 133051376877596)) (node (lf 99516339658901) (lf 4722659250934311747632) (lf 68727060930605) (lf 12885917760)) (node (lf 10335993998) (lf 4058707078566841466894) (lf 8121147479) (lf 10335993998)) (node (lf 15906250925) (lf 4353854988144777674774) (lf 8658067553) (lf 15906250925))) (node (node (lf 15944059559947) (lf 106115288703129) (lf 106993846205060452603936802) (lf 16643981347)) (node (lf 3246879176145877778440) (lf 1679561) (lf 16175194287) (lf 126458199326806)) (node (lf 1400995) (lf 62128917192783) (lf 4722911483303528562744) (lf 1400995)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3342661) (lf 792729753094504590))) (node (node (lf 113811198697611) (lf 4501284809600976371738) (lf 131407143526599) (lf 11677958190)) (node (lf 1286299) (lf 1035941177416278150) (lf 1085498367919390896) (lf 131956831289446)) (node (lf 127005338443943) (lf 132506252353737) (lf 8389615723) (lf 127005338443943)) (node (lf 106114751783057) (lf 123709622493337) (lf 126453501706256) (lf 106114751783057)))) (node (node (node (lf 10134560903) (lf 133603213598867) (lf 1810525) (lf 10201563160)) (node (lf 12013707411) (lf 103916399599773) (lf 1117024664621465768) (lf 131953878499386)) (node (lf 121508719730829) (lf 113263389532298) (lf 68727597867123) (lf 121508719730829)) (node (lf 102816082665643) (lf 16443416787) (lf 1007679) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 4353710855362368127014) (lf 4722803383716721393744) (lf 442403)) (node (lf 1237015) (lf 106115557171377) (lf 7584211051) (lf 16107044931)) (node (lf 35736342732817) (lf 114912858300559) (lf 7986896951) (lf 35736342732817)) (node (lf 1433647) (lf 119311441748119) (lf 8658034753) (lf 1433647))) (node (node (lf 918828891648401546) (lf 136902151184553) (lf 827491) (lf 102266258800686)) (node (lf 101715094446217) (lf 1630279) (lf 1080995317645164718) (lf 136353804124246)) (node (lf 1384611) (lf 123709085573325) (lf 136905775456441) (lf 1384611)) (node (lf 1071952929991475342) (lf 66526426882073) (lf 3342691) (lf 1071952929991475342))) (node (node (lf 13892968591) (lf 102816351084699) (lf 9076870068535266394278) (lf 13825065014)) (node (lf 10537361547) (lf 14564270279) (lf 4501537042520553046098) (lf 16107044970)) (node (lf 1035923583015338118) (lf 8265082710607389065360) (lf 8255266875) (lf 1035923583015338118)) (node (lf 132504104607917) (lf 136904298930329) (lf 136349106503696) (lf 132504104607917)))) (node (node (node (lf 11208351879) (lf 1482805) (lf 15101305045) (lf 102265050841116)) (node (lf 12013756563) (lf 864795044384964764) (lf 4501501009324950700106) (lf 113262583201856)) (node (lf 990895282651873420) (lf 15906480331) (lf 136905641320629) (lf 990895282651873420)) (node (lf 783720904639398026) (lf 14564368533) (lf 909407) (lf 783720904639398026))) (node (node (lf 10403029131) (lf 1515577) (lf 123709890961617) (lf 13825761358)) (node (lf 10268893319) (lf 12953551024) (lf 7449960551) (lf 123159127523406)) (node (lf 53328528744465) (lf 113813078204559) (lf 16712130803) (lf 53328528744465)) (node (lf 4058562945234340462606) (lf 118211661586583) (lf 3162371) (lf 4058562945234340462606))) (node (node (lf 9731956875) (lf 1116998273120764072) (lf 4353927054535982596166) (lf 117659421818926)) (node (lf 972878684850667668) (lf 113812943986823) (lf 4722875450107926020144) (lf 131956428636256)) (node (lf 1482921) (lf 132505178595529) (lf 136904835801273) (lf 1482921)) (node (lf 62125695688721) (lf 119311441764505) (lf 10939924496) (lf 62125695688721))) (node (node (lf 114908697059469) (lf 103366643761306) (lf 9076870067985174806694) (lf 868406)) (node (lf 12550627467) (lf 15638077641) (lf 135806129692883) (lf 133057014022256)) (node (lf 15637749927) (lf 133605092925651) (lf 4722929499901061333084) (lf 15637749927)) (node (lf 132503030800529) (lf 9150593986187843240088) (lf 95667712540696) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 14832722075) (lf 117657945423896)) (node (lf 936828446616682632) (lf 68723570860085) (lf 136905372803303) (lf 105565599039546)) (node (lf 3394471143134332141588) (lf 8560262142083443769480) (lf 133605898215603) (lf 16644014200)) (node (lf 15637881001) (lf 14430134419) (lf 1056887) (lf 15637881001))) (node (node (lf 13745036271623) (lf 12416622741) (lf 123709890928797) (lf 126454307012636)) (node (lf 46731190542357) (lf 4228341807) (lf 68727060930667) (lf 131954281152576)) (node (lf 1261718) (lf 14832738445) (lf 2023543) (lf 1261718)) (node (lf 15906218155) (lf 52232641372183) (lf 2015470) (lf 15906218155))) (node (node (lf 11476885643) (lf 66524279136297) (lf 123709823844560) (lf 1335402)) (node (lf 963853893275631750) (lf 680003) (lf 7449731119) (lf 136353267253326)) (node (lf 417827) (lf 1071971074416623758) (lf 16577781975) (lf 417827)) (node (lf 96218744414351) (lf 1108004270018969750) (lf 3326245) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 4501284810151336230954) (lf 135805324288199) (lf 131953073193006)) (node (lf 10537361555) (lf 127007486173319) (lf 132506789224625) (lf 16643981413)) (node (lf 30239724199943) (lf 132506252353741) (lf 1121531562716496056) (lf 30239724199943)) (node (lf 106114751783081) (lf 119311441666201) (lf 113259361976336) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 63225610002451) (lf 14765670554) (lf 131951596797976)) (node (lf 936845489248239752) (lf 106115557187757) (lf 136904835915945) (lf 123157785346106)) (node (lf 121506572230805) (lf 13893214411) (lf 1099011914909499570) (lf 121506572230805)) (node (lf 32438747488267) (lf 1744981) (lf 1007735) (lf 32438747488267))) (node (node (lf 92919001391241) (lf 31339772796967) (lf 6510338127) (lf 136349911810076)) (node (lf 117108525703317) (lf 4722659250934311747616) (lf 132507057627309) (lf 14362001475)) (node (lf 18143888220177) (lf 4058707078016750108686) (lf 8121147447) (lf 18143888220177)) (node (lf 12684992653) (lf 4353854987594686316566) (lf 8658067521) (lf 12684992653))) (node (node (lf 24740957921293) (lf 136902151184565) (lf 106994141352965631956762658) (lf 16644333688)) (node (lf 101715094462613) (lf 1745097) (lf 16040911055) (lf 14362165334)) (node (lf 1466531) (lf 53331750412305) (lf 4722911483303528431672) (lf 1466531)) (node (lf 1071953480082866342) (lf 53332287348809) (lf 3318163) (lf 1071953480082866342))) (node (node (lf 11745222791) (lf 103916399648939) (lf 131407143297191) (lf 12482723894)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 1085498367650955440) (lf 133056342933606)) (node (lf 127005338427527) (lf 123709085524113) (lf 8389615675) (lf 127005338427527)) (node (lf 132504104607919) (lf 136903762026649) (lf 9664544784) (lf 132504104607919)))) (node (node (node (lf 11208302727) (lf 837768498751226002) (lf 68725987057749) (lf 10940022812)) (node (lf 10403111059) (lf 106115557138589) (lf 1080992019110232232) (lf 133053390143546)) (node (lf 846763051944411276) (lf 7315529805) (lf 68727597867093) (lf 846763051944411276)) (node (lf 96218878664843) (lf 14295916693) (lf 974959) (lf 96218878664843))) (node (node (lf 900812294652502150) (lf 4353710855362368126998) (lf 4722803383716721393696) (lf 1335350)) (node (lf 47832447000599) (lf 106115490054320) (lf 7584211047) (lf 16643981379)) (node (lf 53328528777233) (lf 114912858267791) (lf 7986798679) (lf 53328528777233)) (node (lf 4058562945784431853606) (lf 135804250415303) (lf 8657969249) (lf 4058562945784431853606))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 860261) (lf 105564793733166)) (node (lf 119309428007049) (lf 56630687948871) (lf 1974385) (lf 14362312790)) (node (lf 1417379) (lf 132505178595533) (lf 136905775325369) (lf 1417379)) (node (lf 1450033) (lf 66526963769369) (lf 3187075) (lf 1450033))) (node (node (lf 7600842263877932630150) (lf 846779546229620890) (lf 8781695141208057757862) (lf 14362001462)) (node (lf 12550643867) (lf 15638012103) (lf 4501537042520553046066) (lf 16241279082)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 70926889492573) (lf 11879653543)) (node (lf 132503030833297) (lf 136903761928345) (lf 9664692240) (lf 132503030833297)))) (node (node (node (lf 13355835527) (lf 12416622771) (lf 15101305037) (lf 105563585773596)) (node (lf 14161240211) (lf 4362592315) (lf 4501501009324950700074) (lf 117660629778496)) (node (lf 990895282651824268) (lf 14832771277) (lf 136355885498580) (lf 990895282651824268)) (node (lf 837764100167843978) (lf 16443482325) (lf 909375) (lf 837764100167843978))) (node (node (lf 13624254603) (lf 35737953558581) (lf 123709823844560) (lf 14362001443)) (node (lf 14429659287) (lf 12953518256) (lf 7449960527) (lf 126457662455886)) (node (lf 53330676293657) (lf 131405532717199) (lf 16712130791) (lf 53330676293657)) (node (lf 97318524510375) (lf 135804116164759) (lf 3293443) (lf 97318524510375))) (node (node (lf 9731956871) (lf 1116998273120764056) (lf 4353927054535982596134) (lf 123156980039726)) (node (lf 972878684850667656) (lf 127008023060679) (lf 4722875450107657584688) (lf 133055940280416)) (node (lf 1482925) (lf 114912858284177) (lf 1121531563521933528) (lf 1482925)) (node (lf 62126769446929) (lf 123709622509769) (lf 95667175669776) (lf 62126769446929))) (node (node (lf 97316511015049) (lf 102816283967642) (lf 1908841) (lf 16107044918)) (node (lf 1269899) (lf 14027399305) (lf 135806129692851) (lf 136355548954736)) (node (lf 12416589993) (lf 118211795902611) (lf 4722929499901061333052) (lf 12416589993)) (node (lf 132504104607889) (lf 9150562459341049888920) (lf 10200989720) (lf 132504104607889))))) (node (node (node (node (lf 1335431) (lf 63225610018867) (lf 14161633435) (lf 123155503644696)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 132506789404873) (lf 12482797626)) (node (lf 3394471143134332141580) (lf 1663051) (lf 1108019665061036242) (lf 3394471143134332141580)) (node (lf 15637749897) (lf 133605092909203) (lf 1056879) (lf 15637749897))) (node (node (lf 40133852274697) (lf 16443187381) (lf 123709890863261) (lf 10469851164)) (node (lf 86321931657363) (lf 4228309039) (lf 68726792478765) (lf 133053792796736)) (node (lf 1261710) (lf 1695823) (lf 8121147507) (lf 1261710)) (node (lf 12685025453) (lf 4353854988144777773126) (lf 8658067577) (lf 12685025453))) (node (node (lf 13624369291) (lf 66524279136281) (lf 1859683) (lf 16107462768)) (node (lf 1253401) (lf 811075) (lf 16175194343) (lf 13825441870)) (node (lf 811043) (lf 1071970524325265550) (lf 1117028513516142806) (lf 811043)) (node (lf 131403384971431) (lf 1108003719927611542) (lf 3350935) (lf 131403384971431))) (node (node (lf 11745222795) (lf 4501284810151336230938) (lf 135805324288167) (lf 133052584837166)) (node (lf 10537361547) (lf 127008023044231) (lf 1085498367919587536) (lf 1015909)) (node (lf 56628540203047) (lf 123709085556881) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 97318524493969) (lf 136903762043033) (lf 117657408552976) (lf 97318524493969)))) (node (node (node (lf 89070240874630) (lf 102816485367955) (lf 14765605018) (lf 133051108442136)) (node (lf 10134659219) (lf 106115557187741) (lf 136905372803273) (lf 126456320278586)) (node (lf 103914386186381) (lf 13758980235) (lf 1108019114164240562) (lf 103914386186381)) (node (lf 58827831894059) (lf 14564368595) (lf 1007727) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 30239992635415) (lf 6376054863) (lf 10469998620)) (node (lf 954862087250813074) (lf 4722659250934311682080) (lf 15906472108) (lf 15435874371)) (node (lf 35736342732825) (lf 114912858300615) (lf 7986896999) (lf 35736342732825)) (node (lf 15906349229) (lf 119311441748167) (lf 8658034801) (lf 15906349229))) (node (node (lf 86321394720907) (lf 136901614280857) (lf 15436898466) (lf 1335420)) (node (lf 119307280507029) (lf 1745101) (lf 16040911023) (lf 131955757547606)) (node (lf 1859747) (lf 62127843434513) (lf 4722911483302723125304) (lf 1859747)) (node (lf 1071953480082866318) (lf 66526963769431) (lf 3162467) (lf 1071953480082866318))) (node (node (lf 13892706439) (lf 103916399648923) (lf 135805189808295) (lf 12885426230)) (node (lf 10537361555) (lf 1646665) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 783718705347707014) (lf 132505178546321) (lf 8255332459) (lf 783718705347707014)) (node (lf 132503030849681) (lf 136904298930377) (lf 131951059927056) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 1089973376486105250) (lf 68725987057741) (lf 95667980976156)) (node (lf 12013723795) (lf 106115557073053) (lf 1117020816129196200) (lf 136351925076026)) (node (lf 990878240020267148) (lf 14027432139) (lf 68727597867061) (lf 990878240020267148)) (node (lf 102816082649227) (lf 14832836821) (lf 974943) (lf 102816082649227))) (node (node (lf 5033385995) (lf 4353710855362368028694) (lf 4722803383716721328160) (lf 12483584058)) (node (lf 10268893331) (lf 106115490054320) (lf 7584211023) (lf 1015875)) (node (lf 53330676293661) (lf 131405666967695) (lf 7986798647) (lf 53330676293661)) (node (lf 4058562945784431853582) (lf 119311441649815) (lf 8657969217) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 136901614182553) (lf 893029) (lf 11677491246)) (node (lf 828746454143238280) (lf 118211393167559) (lf 4722875450107926216784) (lf 126458870415456)) (node (lf 1482915) (lf 114912858316945) (lf 136905641238745) (lf 1482915)) (node (lf 35737416622097) (lf 123709622509781) (lf 83572547584016) (lf 35737416622097))) (node (node (lf 1187857) (lf 103366643826858) (lf 9076843046387410583718) (lf 15033172022)) (node (lf 12550627475) (lf 13490512009) (lf 4501537042520552914994) (lf 16643981418)) (node (lf 12416524455) (lf 1728595) (lf 70926889492541) (lf 12416524455)) (node (lf 106114751733905) (lf 9150593986187843240136) (lf 85772107743256) (lf 106114751733905)))) (node (node (node (lf 11208417415) (lf 12685058227) (lf 15101304989) (lf 113260167282716)) (node (lf 14161436819) (lf 4362592311) (lf 4501501009324950503466) (lf 123158187999296)) (node (lf 10403111055) (lf 15906513101) (lf 136355885498548) (lf 10403111055)) (node (lf 11879686315) (lf 14832803989) (lf 778303) (lf 11879686315))) (node (node (lf 10403045515) (lf 35737953558569) (lf 15101296856) (lf 14362632278)) (node (lf 118207768879239) (lf 106115490054320) (lf 7449960495) (lf 13825294414)) (node (lf 53330676293649) (lf 1071971074416656582) (lf 16712130775) (lf 53330676293649)) (node (lf 97318524510351) (lf 1108004270019068102) (lf 3326211) (lf 97318524510351))) (node (node (lf 96216999387271) (lf 1116994424494424216) (lf 4353927054535982366758) (lf 11677769774)) (node (lf 972878684850651272) (lf 118210990497927) (lf 132507192074449) (lf 136354475212896)) (node (lf 98967590600866) (lf 132506252353743) (lf 1121531563521933496) (lf 98967590600866)) (node (lf 106114751783085) (lf 136904298930391) (lf 9664118800) (lf 106114751783085))) (node (node (lf 114908697059465) (lf 1548349) (lf 66528037642343) (lf 16241279030)) (node (lf 1532059) (lf 15638143177) (lf 134706483716275) (lf 16107143280)) (node (lf 11879653513) (lf 16309199059) (lf 4722929499901061201980) (lf 11879653513)) (node (lf 7084346957107568115856) (lf 9150593986187843141784) (lf 102264782405656) (lf 7084346957107568115856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1972383c383077d 0x1952384c5e903b6 0x178a385c1db03ba 0x1c2e38585dd03b2) (w 0x1c3625a84b70d79 0x1372387c2f905a1 0x12e433047118e16 0x130c33247138dd6)) (q (w 0xac2389c713096a 0x59c230471583ae 0x1c660ee82b08e2f 0x194238dc3e505a1) (w 0x168238ec2a1053e 0x90c119471f896a 0x5ec24c4721853e 0x1c9600c83448e47))) (q (q (w 0x1c9e00c8043001d 0xd14394c3170e1d 0xd5c1ae82d08e57 0x1cb60b381b486bb) (w 0xac2397c3490871 0x254093473183b2 0x2ec09447338252 0xd4409d84388e6b)) (q (w 0xa7414f866c8e6f 0x12cc25d86ea8e73 0x19a4295865a8e77 0x14ac29c86808e7b) (w 0x1b4c29686748e7f 0x1cac1a3473f8e7e 0x14a429686788e57 0x1a0429b86ee8e83)))) (q (q (q (w 0x11fc38847418e82 0x1d160c781b68e87 0x1d1e0a68213001d 0x148a3a4c2830555) (w 0x7640da474b844e 0xbe41e2474d854a 0x11fc22f474f85e2 0x153a3a8c5290976)) (q (w 0x14a42d3875388fe 0x1d5e10e82148eab 0x1ca23acc2830559 0x10fc220875b871e) (w 0x1a623aec40f081a 0x57a3afc6ab051e 0xfc422147618496 0x1d961af84428ec7))) (q (q (w 0x4a23b3c5450b49 0x2f40924769817a 0x1db612880de8ed7 0x3a3b7c073024d) (w 0x2f406c47718c7e 0xfc43b6477387c2 0x19ca3b6c2d102be 0x3a3bac65100e6)) (q (w 0x194431a877780ce 0x1db631f876c8ef3 0xaf23bdc29d055d 0xdac221477d83f2) (w 0x1e062d686e08eff 0x3a3c1c64f001d 0x190400747858c72 0x1e2631b800e8f0f))))) (q (q (q (q (w 0xa623c5c0e501ce 0x1e3615c82bd034e 0x171416485c10b95 0x1e461ac82d08f1f) (w 0x1e423c9c2e1067d 0xd4c2204795883a 0x1d8612887608f2f 0x1c6a3ccc3110d35)) (q (w 0x150c1df471b87b6 0x1a435d479b8706 0x1a4007479d8f0e 0x1e74215863f0d72) (w 0x10b421786c88f3f 0x2f43cfc79f0f43 0x1e8e0938125016e 0x1e9635d80730cb9))) (q (q (w 0x1a723d3c23b046d 0x196a3d4c69f0856 0x1e9421586b900e6 0x1a6c26886548f57) (w 0x1ebe1a982d08f5b 0x3f400747b18d36 0x18fc3dac0f90f67 0x153436f47b7885e)) (q (w 0x1a7429c866e8f73 0x1ef631a800e8f77 0xaea3dfc195039d 0x90c36947c183be) (w 0x1a0a3e1c69d0cea 0xf3c34047c58a72 0x1b7a3e3c6770cea 0x1f2633b869f0486)))) (q (q (q (w 0xb423e5c0730255 0x1a409347cd8836 0x57a3e8c0fb0f9f 0x193c33587d383be) (w 0x18d414687608fab 0x1cc0e747d78cda 0xa9c0ef86528fb3 0x1f6e31b866d0ec2)) (q (w 0x18d433987d1001d 0x1f7e2b4857e8fbb 0x1f563ea81e50cd5 0xb223f0c63f02bd) (w 0x193c0af47e38b92 0xf841f9873e8fcb 0x5442e085c48fcf 0x171604c840c8b83))) (q (q (w 0x19543f4c067024d 0x19bc3c282a701f6 0x2dc09247eb8d0a 0x1fac3f7c0f70fdb) (w 0x7943e947eb8d0a 0x1fc60cf82768fa7 0x1a2a3f9c0ff0255 0x1e123fac68d0856)) (q (w 0x1a6c1c287f780d2 0x1a403386588ff3 0x1ff6033812a8ff7 0x19523fbc7f70d35) (w 0x14b435447ff854e 0x13442d248018cde 0x20160f682b69007 0x1dda403c4b10b49)))))) (q (q (q (q (q (w 0x1dde09281270182 0x20262fd80730c05 0x1aa2405c0f90249 0xd12406c5ad0b4e) (w 0xd7c37f480f85ae 0x121436548118d8e 0x169c36f48138d9e 0x122423c48158b56)) (q (w 0xc64220481782d6 0x206e0f982ba9033 0x8a41cf81110161 0x2c240ec08f0223) (w 0x1022085c0910216 0xa04317481f8622 0xa2433548218506 0xa2437c48238c2e))) (q (q (w 0x131434d48258c4e 0x18c400748278caa 0x1edc07c87f69053 0xe7c08680b09057) (w 0x18ec007410d8122 0x20be0cb81ce905b 0x13ac27482fb092d 0x12ec25a86f29063)) (q (w 0xbe417f84ec9067 0x1bcc25f8664906b 0x12e42598662906f 0xf3c3344837906e) (w 0x12fc36c48398cb6 0x843c3483b8cba 0x110c35d80fd068a 0x4a409380950b46)))) (q (q (q (w 0x166c2c484da907b 0x2d411b483f894a 0x7440b086771083 0x168c292883f03aa) (w 0x1aec039823b0b3e 0x1532421c42f0856 0x211e36e88458a26 0x49c05d80b70f65)) (q (w 0xf4c30388498252 0x1aec03986410dbe 0xd12425c42f0856 0x1904424484d85ca) (w 0x8ec3aa86d6909f 0xb641ff883c8eab 0x210c1a483450eaa 0x168c425884f0c0e))) (q (q (w 0x1aec03986df0742 0x6723aac42f0856 0x7c0e881d303c6 0x25407e80ff018a) (w 0x168c09481271092 0x210e14482ac907b 0x1cc3aa883d0db5 0x190421786bb0742)) (q (w 0x1d5621586d90dc2 0xa1c41ec18f04d1 0x3ac34686231097 0x167c2c880e101fe) (w 0x9840ad825c909f 0x5640ae825e84bb 0x1b84427812684c3 0x10ac3aa865d0db2))))) (q (q (q (q (w 0x143428887b88eab 0x16242928541089e 0x181c1e988470c82 0x149405b8099012e) (w 0x10ac36f823b0b12 0x167c2c487148f73 0x3e43dc8124908f 0x1b843aa806f0f3e)) (q (w 0xe84217842b0d76 0x9ec04d82188eab 0x82c13347b984ee 0x13d2429c28710a3) (w 0x1b5c22485910a4a 0x1b7c37085130db2 0x215e07f827890ab 0x1b6c42cc4a50939))) (q (q (w 0x624022819b03da 0x1644159827904ee 0x216e36c86410b36 0x128c25284e90db5) (w 0x6142be885d8b46 0xaec13f822304be 0x16442c4826110b6 0x144c36c86d70892)) (q (w 0x1a3410186df0dc2 0x1b742a288550416 0x1d5436486770a86 0xa343f882ba90b7) (w 0x82c346885b0ec2 0x151432088550406 0x1b242a186dd0cee 0x164442c47f18eaa)))) (q (q (q (w 0x3a431148598b36 0x167c2c482ab0512 0x1a3242dc1d504f2 0x874111885b0e92) (w 0x16240ea817d04b6 0x216e34f823b0b3e 0x128c42e81851061 0x168c42c849d0db6)) (q (w 0xa6a42cc59b0b22 0x88c12d815901ea 0x216242fc27704fa 0x82c346885f0312) (w 0x1fc442d88550406 0x19dc36b86dd0892 0x1b8436c85450a86 0x4923f8c7550d92))) (q (q (w 0x216e05e885981fe 0xc7c257486184ba 0x614431c4ed09d2 0x13b2433c5a310cb) (w 0xb2c18f8869892e 0x219c435c831095e 0x135a433c5450b46 0x96a436c4a508fe)) (q (w 0xc4a437c15902ba 0x103420888718632 0x4aa43ac07310e7 0x6740228041017a) (w 0x52c12e886f10c2 0x21de020812690c3 0x49c039886f0335 0x67243cc14b10ee))))))) (q (q (q (q (q (q (w 0x21e402280ff10de 0x1d540a588610d72 0xab2430c7f1085a 0x1fd43108821026e) (w 0x16243d480ff01d6 0x1fc43aa823b0b3e 0x7fe0be81fe90f3 0x1b040b3818f0e99)) (q (w 0x1af432c86890d7e 0x21ee2cd869b0ce6 0x21e643c876904b9 0x21f60a9815704b5) (w 0x217c07b821d0431 0x3a42fc87d0a86 0x21f643e887f80de 0x1740ff886710f5))) (q (q (w 0x10b443e882d00da 0x151443c803f0fe2 0x3e4437886110be 0x1ae407c887e83ff) (w 0x21e401f81ff0c7e 0x7fe3f8842d0eaa 0x1eac2f3813f0e29 0x8ec2cf85890f52)) (q (w 0x18c3f8842d0eaa 0x49242fc1ff024e 0x217c43e88618182 0x217e0ff812700d2) (w 0x10b435c876b04b9 0x219e09f884684bb 0x1d540ff885f04b9 0x1c6c1e041ff8fe2)))) (q (q (q (w 0x2e4208830d0676 0xf542a6425d870a 0x21be252857a90bf 0x21e62c8820b09e9) (w 0x18da43dc20309e9 0x11243d180ff10f2 0x1914324825f0a26 0x54c0ab86350c86)) (q (w 0x1bc0348525001e 0xf0243ec5430a8a 0xc3419d8429072e 0x3e41c28411081a) (w 0x492440c87d0182 0x21f4060888101ca 0x60c0c2830490fb 0xfec08a822304be))) (q (q (w 0xccc210805305a2 0x1044206830d0676 0x49404c808f04c2 0xc1607c806300d2) (w 0x6da1fdc2230531 0x63c1fd82bb03aa 0x9840cd827d0fea 0x15c2cf859b012e)) (q (w 0x1eac366863f00e6 0x1e8c18287f1085a 0x1a4037877101f2 0x3e409281ff0eaa) (w 0x1bc3aa887d0ee2 0x10443841ff80d2 0x3fc13e8411081a 0x80c10583770d12))))) (q (q (q (q (w 0x112429284f509e6 0x19cc35e86c30a26 0x1ae435f85450a86 0x10b43aa859103fe) (w 0x30400741ff8fe2 0x4ac18883058186 0x14942a648718822 0xd54257487d8b12)) (q (w 0x22062d184ed09d2 0x220e2a285430dd9 0x220c36585410da1 0x166c2c4886c910b) (w 0x221e143826890db 0x18843fa884b0cb5 0x30c00f81d30d9a 0x3ac130800f033a))) (q (q (w 0x25407080ff01fa 0x16442d18129024e 0x212e3aa81ff0b3e 0x22260a9815704bd) (w 0x49c04a80c30f65 0x88c13c47b38252 0x2224425488b843a 0x4a405e863e9097)) (q (w 0x7fc3aa884b1092 0x212e07f812683ff 0x202a444c64f0f65 0x1bc3c1888d8182) (w 0x1b1c36a888900d2 0x1fc4216875503fe 0x1bc446800e83ff 0xef4438488980d2)))) (q (q (q (w 0x22243d948718256 0x7fc32686c50da6 0x7fe3aa87f1085a 0x3ac3fa88530c41) (w 0x167c2c880e101fe 0x1b4436a8675024e 0x1d560ff853f0a76 0x5840b381d10cb9)) (q (w 0x149411b87f18b46 0x82c11c48538b3e 0x1a34448c167111f 0x67c0ef87b90cba) (w 0x57c05a88530566 0x19dc36b86dd0c0e 0x94c3aa842b0c82 0x167c2928255049a))) (q (q (w 0x7fc29d853d0476 0x224e425868c8eab 0x22562cf85890e92 0x225e215823b03aa) (w 0x1fc442983a508c1 0x1b5c36e8449112e 0x10ac37086d90cee 0x14f411d859b0a4a)) (q (w 0x14fc3aa87a90a76 0x212430243a583fe 0x862230c63f027a 0x3fc4458279012e) (w 0x18fc13f82830d16 0x1b540948461055a 0x1d543d483a50d92 0x14ec11d859f0b12)))))) (q (q (q (q (q (w 0x1a2a1d2c1ff0a7e 0x6240c7820304fa 0x166c29281bb0466 0x6240dd47558b3e) (w 0x167c2cd828d0f72 0x214e0c781ba8f73 0x94c0af87b90fea 0x179c43387a9049a)) (q (w 0x1ae433a816700c6 0x1b2c364863f0d9a 0x14f411d859f0b36 0x1e843d580570a76) (w 0x166c42947b98a7e 0x167c11948678b3e 0x22660d0819a912f 0x80c44dc27904fa))) (q (q (w 0x3e4433868d112e 0x59c034806f0f0e 0x1b6433b86d70d76 0x6cc3dc842b0c82) (w 0x1e841d280570f56 0x8ec0ff853d0a7e 0x1a444d41ff8a4a 0x10bc35d83a581fe)) (q (w 0x10444c47b98c82 0x190407f827904fa 0x16ee2ea85ba912f 0x22660a880010b86) (w 0x152a0c5c18b0322 0x225c346419188fa 0x80c0d9805710ce 0x1aa429f87a8913b)))) (q (q (q (w 0x228607f827c913f 0x1fd2451c1890406 0x10b434486371112 0x219c0dd88a3114b) (w 0x227402b859f0b36 0x1afc1d28690913b 0x191437a842d0416 0x80c0d9889d0db2)) (q (w 0x3c07c8754913b 0x18fc35c806900de 0x1e8402b842b0d9a 0x214c34647558a86) (w 0x22743aa86d9112e 0x15c2cf859b0406 0x167c29282330366 0x3e41c288728eab))) (q (q (w 0x1e84033806d0f0e 0x1e963d2865d064e 0x20b407c838510e9 0x214e3fd865900da) (w 0x3e412e885f0bf5 0x19ac334800f0a26 0x1cc03786670c62 0x1fec29f854310a6)) (q (w 0x9763d2842d0f56 0x18c62c485250eaa 0x9762c4852504b9 0x9723aac59109e9) (w 0x8d212ec63102ce 0x167c2c884f70746 0x82c3dc868c8c63 0x1cc31887b98406))))) (q (q (q (q (w 0x1b2436f86bb0a26 0x151429e86dd0f42 0x149437086d70a82 0x1cc1d2485384ba) (w 0x10b431f86b90d16 0x190c44443a58856 0x10b444bc5450d7a 0xf543f68604913b)) (q (w 0x1bc3b880f910fa 0x10ac21686b900d2 0x2274365853d0da6 0x21f612e88530856) (w 0x1b2c289853d0da5 0x1bc244ec8850daa 0x14fc2a286ef0a26 0x10ac442887d113a))) (q (q (w 0x19ca12ec25d10a6 0x974429c6351112 0x9742158675085a 0x151a12ec25d0cee) (w 0x91c303487d89e2 0x3e433b88a38f46 0x1aec034806f0f0e 0x1ee436448a78f42)) (q (w 0x19dc3d087ab0366 0x13d43dcc53b0dba 0x1b7c29d86dd0892 0x1b642c88525114e) (w 0x16441d184f8914f 0x1ee433b81670472 0x149422485130dbe 0x1eac36486d90b3e)))) (q (q (q (w 0x228c36f43a38f42 0x1ee629d84f98cee 0x1ee436e83a3114d 0x1bc034878701f2) (w 0x13e21d1c7a10d76 0x3e41d186d70a7a 0x1aec034806f0f0e 0x7540dc43a38f42)) (q (w 0x166c3d28167057a 0x1b5c33b80570b3e 0xe8c29f87c90a8a 0xe8e12e81ff0dc2) (w 0x149407f88791149 0x1e961cd80b089f3 0xca27cc4f90745 0x1e8c2fc47b98602))) (q (q (w 0x180a451c82d1112 0x218445180690f46 0x229600c81249147 0xe8c21684f91146) (w 0x151c224825d048e 0x13e6278854908b2 0x1b1c32788890da9 0x1e8c07c87708c9f)) (q (w 0x1ae4302806f00d2 0x91c27c88970f47 0xe8c215842d04ba 0x1bbc2a286d289f3) (w 0x14f429f86ca912f 0x21ec1d24897912e 0x11242c8852510f2 0xe8c21584f9112e)))))))) (q (q (q (q (q (q (q (w 0x1b1432688889147 0x10b4451853f114f 0x6e227cc4f90746 0x90c35148a383ae) (w 0x222435f48a98dee 0x193a455c6450d9a 0x1b4c453864f8a26 0x1244440464f8c9e)) (q (w 0x1a2c10f828d02be 0x63c15b86cf074a 0x6e40dd81d503b6 0x15c0ff859f0b36) (w 0x18c2f387ab0c7e 0x10ac29f842d0d72 0x228c44f43a58746 0x18c0b385e7074a))) (q (q (w 0x14fc44b86b90f56 0x166c27c864f0a92 0x10ac45580570b3e 0x1b421d2c3a3085a) (w 0x1b4a27cc53b0a7e 0x193e27c87010a86 0x150c32488890d85 0xe9432782470f46)) (q (w 0xe8c215842d04ba 0x974429867484bb 0x9761d1842d0856 0x3121d1c2f105d9) (w 0x15fa1d2c0030012 0x1b542c88589113a 0x1eae07581268f47 0x8e4123820b0c9d)))) (q (q (q (w 0x217a429c525046e 0x974093485f848e 0x59c44786d09103 0x8ac10f865b0a1a) (w 0x101c0ce829903a6 0xae415e8347034e 0x14940598021003e 0x3fc31f859f0b46)) (q (w 0x1eac07e80f90ee2 0x1e8c22c844f0252 0x1b54143863f0832 0x1fd433a87ab0c42) (w 0x1b2435c888101fe 0x1e8e12e87a103fe 0x114440c3a50255 0x5ec42e85809113))) (q (q (w 0x22240ce828b02be 0x7440e782b70342 0x19042c885890b46 0x12942c0485d8db2) (w 0x21740f686db1113 0x217636c85910b12 0xd12447c27f0571 0x1714095489d8042)) (q (w 0x3f444045c581f2 0x74c0d3819c9103 0x168c00f82b9057a 0x1e1c09380ff0252) (w 0x220442e84130b8a 0x223c21586411092 0x1e8c21586e103fe 0x91c318485d84ba))))) (q (q (q (q (w 0x1b7436f820b0a26 0x10ac29285410a7a 0x7fe0ff82bc913f 0x63c44f872d0dad) (w 0x75433b884b0d1a 0x1b842cf859b03fe 0x217432e86070db2 0x10ac320825d1092)) (q (w 0x3e43c341ff8f46 0x212612382368f47 0x167c2928241046d 0x217607f812b0166) (w 0xe8e1a383a30685 0x2dc05d87870622 0x4ac42e8607113f 0x1e8435d85a301fe))) (q (q (w 0x227e2d1889e90bb 0x73c451c18904d1 0x4ac070884f0cba 0x167c2c885a3113e) (w 0x1a3414187a10d76 0x19dc22c87f110ba 0x904420485d8f52 0x14943f8885d0c0e)) (q (w 0x19dc36487a90b3e 0x21060cf819c8fe3 0x1e1c42ec01f0251 0x1972453c0fd01f2) (w 0x210445381d3109e 0x1b6432085a301fa 0x2252320c12704c6 0x4ac44f86070482)))) (q (q (q (w 0x754320868d01fe 0x1ea412e84590fe2 0x1aec36c86e103fe 0x224a320c6770f42) (w 0x1f2428986310416 0x150429e86dd0dbe 0x149433b86410dae 0x1b2437081ff04ba)) (q (w 0x1fc63e182ac8c83 0x1624133820b09f2 0xa0c33a859f0b22 0x74c42081d089f3) (w 0x3fc27c87f4909f 0x10ac23086d501c2 0x97432081ff0f52 0x11861c8842883ff))) (q (q (w 0x13e62cf85890eb1 0x8da320c2030469 0x7fc093475982c2 0x52c0e941ff84ba) (w 0x213a44ac5a30292 0x1842427c8950b46 0x21e244fc2410486 0x192431b84490a26)) (q (w 0x193432286350c86 0x9f4453c783001e 0x304005814b029a 0x149409588710186) (w 0x150c2a2853f04ba 0x1c3d9487183fe 0x3f407f80f9114e 0x14fc12e852510e2)))))) (q (q (q (q (q (w 0x21c60ff85430a8a 0x229e36e842d0d85 0x22ae33b842d0ce5 0x22b636f842d0d89) (w 0x22be363842d0dc1 0x180a458c0ff0819 0x1624292842d10be 0x124208485f8a26)) (q (w 0x30c06083bd0f0e 0x1a3407f827d0256 0x217c42a82030416 0x22ac45688af0ed2) (w 0x14fc12e8871114e 0x7fe0ff85430a8a 0x162413c827f0afd 0x1034209887b0b22))) (q (q (w 0x8da12ec5910a4a 0x91c2a6485582ce 0x21c61ad82d090bf 0x167c2c8820b04d5) (w 0x22b60b381ba90f7 0x22be3d482410c09 0x1a32459c06f0251 0x22d6101820b04fa)) (q (w 0xdca45bc4a30b01 0xdce27484eb05f6 0x1ae2318c5130c61 0xac245cc6bb0856) (w 0x6240e948bb8486 0xa0415648bd82c2 0x159a45fc59f0b12 0x14fc33a48c18606)))) (q (q (q (w 0x6da462c6811187 0x1ed420848c783b6 0xb7e1dc82df1193 0x10421dcc7a11171) (w 0x22b23d0c101070a 0x49245cc59f0b36 0x232e07c84110132 0x8d2466c1670371)) (q (w 0x59c43348cf8416 0x234e059823691a3 0x21ea46ac1010819 0x69c0e748d7831e) (w 0x5d40e748d98342 0x5c246ec17111b7 0x73c0e98175003e 0x1140e948df8b46))) (q (q (w 0x20b2470c5a3109e 0x49a471c787085a 0x164427948e5880a 0x167c2cd88c691cf) (w 0x23ae04b812491d3 0x21fa476c27f055d 0x18d631a88ab00d2 0x21fe36b842d0d79)) (q (w 0x2d411a48ef91a2 0x1e5620d879491e3 0x10f2479c43f0886 0x1cc41448f586be) (w 0x1b441648f780de 0xfc07c88f70cb2 0x1cd247cc129024a 0x52c44d48fb80de))))) (q (q (q (q (w 0xc04046489b84fa 0x167c2c4871891fb 0x11f427686a48e33 0x1cc32a48ff83b6) (w 0x19940eb85ee9203 0x24160d981d91207 0x1d4a481c70b1205 0x22223a9c5970b12)) (q (w 0x3f43c24907850e 0x2426204840f013a 0x1cc485c4cd02e5 0xb441ac8341067e) (w 0x18e4484841b083a 0x1a74217869b0f52 0x1aa423e855c921b 0x6d23a1c74309ba))) (q (q (w 0x1c2c342890f831e 0xd8409586a501fe 0xd0426484d10f5a 0x2434037801f068e) (w 0x1ea40b0859f0b36 0x1a8c34e842f0d36 0x129427386a4921b 0x148c28449118946)) (q (w 0xbcc1ac84429227 0x103c20d841d05a2 0x1a6c3d480230f6a 0x18e4486869d085e) (w 0x245638581b8921b 0x1954487c70b121d 0x1aa248bc59f0b36 0x13444854919848e)))) (q (q (q (w 0x21743da81269217 0x2454352491b8c72 0x5bc233817509da 0x18e42cf859b02e6) (w 0x1bc039805702c2 0xcf4199890100c6 0x1a74217869b1236 0x246c19e85a5121a)) (q (w 0x243434e842f0d36 0x1bc00f812a921b 0x246e1eb82d0922b 0x24761e383c305ae) (w 0x104248fc7b50249 0x129426d49218706 0x4ac3fc84109247 0xb841a347f98f6a))) (q (q (w 0x13343c94925899a 0x1a6c1ac87b08f27 0x249e20e82d08f63 0x1022494c2870c39) (w 0x11fc2a5492b8836 0xf1a497c247125b 0xb42498c01f0046 0x13441a14933872e)) (q (w 0x8c1a0493580e6 0x6c3d949378036 0x243431c88c90f67 0x24e616b833e9193) (w 0x1fde34d806f0fed 0x24ee46483791219 0x1aa249ec7b50eed 0x2cc2b186011092))))))) (q (q (q (q (q (q (w 0xf1429080b10ee6 0x56c0bb817b02f2 0x5cc0b7854505ba 0x107c16883dd127a) (w 0x167c2cb8909083a 0x24ec33781610c72 0x24344648383070a 0x5e648686390f66)) (q (w 0x1a943518357121d 0x132426887ad05a2 0x8c49b83470e9e 0x5842cf859b003e) (w 0x1fdc1bc869b03fe 0x5e434f842d070a 0x24523b9c90d1192 0x1a6c3b9868501fe))) (q (q (w 0x1dce0bc869f085a 0x242c1a383bb0255 0xe143fb87730f6a 0x5e434f842d0d36) (w 0x5e648686391192 0x4aa3b9c87b0d4d 0x232618287ad81f2 0x18e40e78049001e)) (q (w 0x5c40ba8179121a 0x243431c82e102e6 0x1ed4095490b8046 0x5ca487c6390046) (w 0x157435448dd91ba 0x103248ac5110a26 0x237416e82d10836 0xeec1828049061e)))) (q (q (q (w 0x10b434f87b5121e 0x243431c890b0d36 0x1aa2485c02302f2 0x1a8c35285650ea2) (w 0xbcc17a84cb02ee 0x1a84175817302e2 0x242c2d1846d0672 0xb4c0bc81610c72)) (q (w 0xb2c18943398046 0x8c021833b05d6 0x1ca440c82d088db 0x151416e83c307ae) (w 0x1a7c182838508da 0x10c34d800f085a 0x18e401183390676 0xf1a19cc179121a))) (q (q (w 0xce448683850182 0x18e40bc8043001e 0x1dda236c90d0a8a 0x3c236817301f2) (w 0x5e448686390086 0x5cc464890c82e7 0x2372236c639001e 0x1d723a8c5a30a8a)) (q (w 0x1a7c1ee83bf0802 0x1d440238339085a 0x5cc0bc846d0092 0x5e43cc8639121a) (w 0x10b43cc477788da 0xde41eb83be8f33 0x18e43a8830f05a2 0x1240b98339121a))))) (q (q (q (q (w 0x11b43cc869f0eee 0x18e448687b302f2 0x13ac0c0849682e7 0x1644443417989ce) (w 0xcc42d243398b3e 0xf5c1ee82d088db 0x1dde17183c68ea3 0x1e662cf85971091)) (q (w 0xb423d9c3ef05a1 0x144c279481985e6 0x23263a883c0910f 0xccc22084050249) (w 0xe143fb48dd8252 0x7fc3d4890b878e 0x4a4193833b11ba 0x11f41a7871091bb))) (q (q (w 0x162426384770d4a 0x1c462f181730b36 0x112447385130d55 0x11442d287110d42) (w 0x1aa402e806d0d46 0xe141ef86a70f0a 0xf1c1e283770706 0x4a402186390b2e)) (q (w 0x10bc34e842d0d3e 0x1032388c8dd0d36 0xf0c3a888e78632 0x743da800f070a) (w 0x4a402186390e22 0x10bc34e842d0d3e 0x247a388c8dd0d36 0x24360948639003a)))) (q (q (q (w 0x243e18c84011191 0x232448fc3170881 0xec421f4937921e 0x1c44486890f126e) (w 0x10b4217869f0d3a 0x10fa388c8dd0d36 0x63c35148dd8ea2 0x1a1432a870b036e)) (q (w 0x103c48480ff00da 0x15c388859f0b36 0x11041b283670d4a 0x1fda46ec8dd0252) (w 0xcfc1a387b10702 0x22cc484490d8d36 0x237434e842f0d36 0x1fdc09448dd8e22))) (q (q (w 0x1a7c1e3842d070a 0x243e46e81ff0f52 0xc743d883911191 0x1d3c1c882d0926f) (w 0xc7449b81ff078e 0x168c4854937921e 0x1a6c49b8341067e 0x1124351490b8e22)) (q (w 0x1a8428984f3126f 0x14fc2a286a70d52 0x23241e283770706 0x1a7c355841d0ea2) (w 0x165c2c8890b085a 0x2334337490b921e 0x132435086a50e16 0x15c4808063099a)))))) (q (q (q (q (q (w 0x1ec41a0833f126a 0x1ea4217869b0836 0x166c487890b0d3a 0x1482480c7110b3e) (w 0x242e2ae8565044e 0x7404f8041001d 0x1044095827904f6 0x9fc143868501fe)) (q (w 0x10bc3fb490f8c72 0xe0c1c4812b0d3a 0x10bc34d493b8806 0xf0c3da869d05b6) (w 0xbcc38886390822 0x24542bf42db9202 0x243c16d893b0d4e 0x187416882f305ea))) (q (q (w 0x1aac20f841b083a 0x1c442c885890826 0x63c19c42db9202 0xb6e16d84408673) (w 0x23fa487c41b124d 0x165c0dc845f03aa 0x243a22fc59f0b36 0x18e4217869d05be)) (q (w 0x117a16fc9010e22 0xb84350866f02ce 0x1a1222fc5a305a6 0x23fe13f828704f2) (w 0x178c22f882b0249 0x15c49a80630caa 0xb7c34d8343003a 0x240438882db0b46)))) (q (q (q (w 0xd0c00e890885bf 0xed434e842f0d36 0xb6c2d182df087a 0x195216dc9010e22) (w 0x16243a142df8672 0x6da1dac70b0b36 0xc743e6445f80b2 0x240416d82f111ba)) (q (w 0x18e417187f885b7 0x1a7c216869b0e22 0xb6e16d87a91202 0xc14388c0fd0f9d) (w 0x1a7c216869b0c72 0x59c22e474385b6 0x1a14101827c88bb 0x1fe62cb88790eaa))) (q (q (w 0x111c23b83b50d41 0x2454352851d0ff2 0xd2417d836b1216 0x10435381730886) (w 0x13da1dac05b00ce 0x111e2cb85910416 0x49a27bc23b0469 0x1aac1dd8383076a)) (q (w 0x10743a8841b05a2 0xc1407e866f0e86 0x1fe21dac2db0c72 0x24542088049126e) (w 0x147607e86ab0d4e 0x159414d815904b1 0x88410a852304f6 0x124227850f0a0e))))) (q (q (q (q (w 0xb74350851d1242 0x3f41da83bf05ea 0xc1406080bd0cde 0x106c20e82d10ea2) (w 0x1d0c16d8639083e 0x10340238304876b 0xb6c31c83830812 0x18e4182451d876a)) (q (w 0x1032415c2db0ff3 0xb7c35148dd876a 0x2374023840885bf 0x13ca415c3b51056) (w 0x23762cb8591122a 0x1aaa480c17d04b1 0x1a8c350844911ba 0x10f40b982fb08ee))) (q (q (w 0x103c18782d108a2 0xed43a1863901fa 0xeec1bb851d0d4e 0x20ac1bc82db0766) (w 0xc1616d8639060a 0x12521dac1670f31 0x14762ae8561030a 0x1a123a1c1810ac9)) (q (w 0x1014289825d10f2 0xb6c1de85970d56 0x112429f86a90cde 0x150c35385450d42) (w 0x1ed42068411060a 0xef431c86a30186 0x1dca12ec2db060a 0x59c0c786a10a82)))) (q (q (q (w 0x5cc47089170caa 0x47c070866f0d46 0xd8407f868505b6 0x10bc34d835f0d4a) (w 0x169412e87a90d3a 0x47c217869b068a 0x97434e87b50042 0x11020b9c2db0c72)) (q (w 0x1ea420281730662 0x97434e842f0d36 0x1a6c19e812682e7 0x97434e8173085e) (w 0x25c47f8580860b 0xbfc1a289110e4e 0x16442c4844305e6 0x104c35182db0c72))) (q (q (w 0x106c16887b10d56 0x1874217869b061a 0x103418287a9083e 0xc1612e869d02e6) (w 0x2643fb8173024d 0x97434e842f060a 0xb7c30e417385b6 0x3fc07584d10d0a)) (q (w 0x103c010890d01c2 0x1aac34d89090812 0x1ea434e842f02e6 0x110a16fc2db04ba) (w 0x2643fb834105e6 0x1ec420e82d105b6 0x1a6c3d482df0836 0x5cc12e869d085e))))))))) (q (q (q (q (q (q (q (q (w 0x47c0108340860b 0xc1420847278f6a 0xb7c20d87b10e4e 0x1a6c3d482db0c72) (w 0x5cc12e869d085e 0x97625284d682e7 0x47c20e87910681 0x1eba16dc4110812)) (q (w 0xbcc16d42df86b2 0x1104221841d05a2 0xcfa16dc92b05be 0xaec17982010992) (w 0xb7c14c82d10886 0x55c204841b083a 0x3fc3da815302aa 0x166c3a2430581d6))) (q (q (w 0x18c18246398b3e 0x4a4092806f00e6 0x18c1a042db85b6 0x1cc1a3430586c2) (w 0x17e4007472789a2 0xaf411182ba8bf3 0x56c0ae82010ee7 0x42dd85c88f33)) (q (w 0x28401380250592 0x4b406480cb014a 0x1b0c46b8688804b 0x9e33986bf0cb2) (w 0x1d5c10a821f0571 0x326267844e814b 0x32e10282091131 0x148a22ec47f08b9)))) (q (q (q (w 0x32428445bb8456 0x17262d18799043e 0x11762cd859708b9 0x1ea61e18391087d) (w 0xaea0a9c153001d 0x4a403a82990386 0x1d4416f83b306ce 0x5540ab8441087e)) (q (w 0x3fc07587b50806 0x18da3d7c37901fa 0x1934289827d088e 0x1e0c0a5814d0c92) (w 0x97a223c00f0f7a 0x18de15d82b902fa 0xa6413081a70579 0xdac16847b18c6e))) (q (q (w 0x1ec2415c7990f6b 0x104415821904fa 0x111c005806700b6 0x168c4854447824e) (w 0x237417d82d091bb 0x10fc20f841d088e 0x49405e83b30886 0xe0c1bc83850f5e)) (q (w 0x16c093444786ee 0xefc17882d08f5f 0x107420d85a30886 0x2376223841d0ea2) (w 0x10fc18b82f91235 0x111c46e84090882 0xd943cc87b0888f 0x3ac20184410ea2))))) (q (q (q (q (w 0xf841ef812501fe 0x17400e83c7078a 0x111c061812900da 0xc7421f44478b46) (w 0xb3c1fe87b18886 0x11fc26e48dd8596 0x242604a812891ff 0x103418c833d0625)) (q (w 0x49409380990822 0x1dc2486c00901f2 0x1afa488c82d085e 0x245e0ed89158c72) (w 0x1a2248dc3f10189 0xa3413d4915922a 0x37c3b089151257 0x2c436081db018a))) (q (q (w 0x110c41582fd06d6 0x1043fd85e51236 0x20b431d806700b6 0x641658057085e) (w 0xb343ae841f024a 0x1b323b0c447121a 0x76c495868b0c72 0xdac058876d0d9e)) (q (w 0xfc4221882b05fa 0x107c16682cb121a 0x111c2f3865b0eba 0x1db63c781508c73) (w 0x1e3e15e81a70571 0x16c02086390189 0x643b0877100ce 0x111c02b890d024a)))) (q (q (q (w 0x1d861a784da8c73 0x1b3436784a503b6 0x20ae2cd8589098e 0x164448ac83d0d99) (w 0x14442bf491b8b3e 0xa1c48d865a926f 0x188436a868b00da 0x38448684470ee2)) (q (w 0x18e407580ff01fa 0x1a2402b89169237 0x1794036865901fe 0x3f4486882d00ba) (w 0x20f435f4917885e 0x1a2403682870cb2 0x10bc416861f0d8e 0x24342cf85911236))) (q (q (w 0x3ac07f80fd01c2 0xbe421f46398c72 0x245c360483d8882 0x20ac2694917885e) (w 0x1ae436a865b0bce 0xc4c1c784089237 0x24f61b2893b85a2 0x1dc4036805d1235)) (q (w 0x1d7407e893d121a 0x111c31c8441087e 0x1d7407e893d122e 0x243c31c8441087e) (w 0xfbc48946398c72 0x3c168814d029e 0x110c1c7838b083a 0x1bc3cc82db0882)))))) (q (q (q (q (q (w 0x18c19e833700d2 0x168c31c84d10992 0xb6a19bc90d088e 0xb7a31cc4050806) (w 0x10fc19882db071e 0xcdc09386390882 0x1afc21786cc85b7 0x179c21785e48c73)) (q (w 0x1b1c41f86be8f33 0x2334365483f83b6 0x16436a882b0cea 0x166c0ed883f085e) (w 0x196a415c7990b3e 0x1b0241fc659085e 0x20ac48bc6cf085e 0x15643e982bc9057))) (q (q (w 0x29446e85090a36 0x18ec3e9c0bb0192 0x1f4a48dc5a3105a 0x246c21787b70c7e) (w 0x3fc07e81290b46 0x24341c58337024e 0x10fc17c838f05a2 0x1f4e22382db0882)) (q (w 0x10243e9882b107d 0x24f41a48367062e 0xb6c220843f05f2 0x111c19b812701fa) (w 0x1b4444886748fa7 0x165c217868b0d96 0x24ea415c0b30b3e 0x110421f82f90fa6)))) (q (q (q (w 0xb6c19b812701fa 0x3fc07080268fa7 0x6cc16d8337024e 0x224617d8442804f) (w 0xb44228847705fe 0x20ac31f801f0042 0x168c013842f0f6e 0xcdc09380ff0252)) (q (w 0x1f4c20e841b088e 0x29449b850a804f 0x1b5434587b7850e 0x1624217863f0c42) (w 0x3fc48685a30b22 0x100c209844701d6 0x9c19b81270fa6 0x187c3db86c68c7f))) (q (q (w 0x9c31f863b0d12 0x24342d185910b12 0x104c16d80eb01fe 0xcdc09387d30806) (w 0x1b54483868a804f 0x16442c4842f0c42 0x187c48386c68c77 0x245c31c863b0d12)) (q (w 0x104c013883f0996 0x3fc07582db0fa6 0x16242238337024e 0x75c32c40278b22) (w 0xb6e48184c90bca 0x1b62017c02f05a1 0x31219bc6bf085a 0x111e20889210132))))) (q (q (q (q (w 0x18ee2d585b90d55 0x10e231fc2f305d1 0x150c1e147b786a2 0xe7428347d38706) (w 0x241e1bf840d1057 0x198a486c2810ef5 0x6142b0491b8ade 0x239c20849378aba)) (q (w 0x24ee1b3844091cf 0x168249ec5270b41 0xbc423c493f8b56 0x11c189494185f6) (w 0x210a4a1c40d0812 0x16cc15648438b5a 0x251e19184ae928b 0xca24a4c5b70b41))) (q (q (w 0x126a4a5c4b70696 0x25362b584b3094a 0x5e00b82f70069 0x157a4a7c48509d9) (w 0xfac16849518a7a 0x1eca4aac3f112a7 0xd943da47b387d2 0x139c0d589468f6b)) (q (w 0x12b4168495789da 0x153a4acc83509d2 0xd24adc47f07aa 0x257604680890022) (w 0x74a4afc2e1078d 0x258626888db91b6 0x258e023803f0685 0x16824b2c4c50b41)))) (q (q (q (w 0x259e38986610a52 0x4a24b4c0630689 0xd2c26b496b80c6 0x25be05a83aa92db) (w 0x116a4b8c05b0241 0xd3421c497388fa 0x25de209843492eb 0x10d24bcc2d50755)) (q (w 0x172c164497b8832 0x172e2b685a08593 0xf0a4bec043024d 0xcfa4bfc3bf0042) (w 0x152a4c0c343003a 0xf4c42f454b8476 0x261611d82bc9307 0x13b44c3c1850579))) (q (q (w 0x135a4c4c5a303f2 0x208c4a2498b8692 0x25fc17583be9047 0x263e288857a931b) (w 0xbb24c8c0630bb9 0x136a4c0c33f1302 0x14d42d049938696 0x265e1ef851c932b)) (q (w 0x10224ccc3df0879 0x25b24cdc3230636 0xb541d3496d8b6a 0x3fc329499d8cb2) (w 0x26861a58432933f 0xba24d1c5390ca1 0x269623884730046 0x11ea4d3c2e508f5))))))) (q (q (q (q (q (q (w 0x1572391c4710e46 0x6c1a249a9890a 0x26b61c9855c9357 0x19aa4cfc2a3133d) (w 0x88429149af8b52 0x196a4d8c5070a1e 0x4fc4c84995932a 0x26ce2d685a09323)) (q (w 0x15824b9c97309cd 0x40c20849b587da 0x26e616a845a936f 0x110a4ddc2a30ca5) (w 0x9e24dec441072e 0x23aa4dfc0e9051e 0x15042d249c18136 0x271617083be9387))) (q (q (w 0x16824e3c48509cd 0xfc09449c98b52 0xb4c19549cb824a 0x273e12082b0939b) (w 0x5ba227c14f089d 0x53c228416f8292 0x8660a6821888a3 0x6720ccc14b0331)) (q (w 0x52c0cd419d8296 0x5c60a481708337 0x85210bc14d042d 0x5343ab4215829a) (w 0x240e15489028eaf 0x210247bc06911ed 0x53c06448418296 0x16ee1ce85ba8193)))) (q (q (q (w 0x257a4d4c53d1351 0xa9c4cf495f8a8a 0x11360a3844c933f 0xb6a0a3c1470895) (w 0x16d439b42db8552 0x1cde14e87488897 0x22023a4c89511bd 0x534052488180d2)) (q (w 0x1ede2da87b6814b 0x214a295c52b0c61 0x14cc3aa46318546 0x214e15182388eab) (w 0x62a43cc53310f1 0x10ac1d541438286 0x22562dc84348317 0x135a46fc42d0871))) (q (q (w 0x16c44ad49d18b6a 0x25be1e8896e92b7 0x17224e9c5390b41 0x16f400045c982ae) (w 0x62df80008b7b 0x173a0a8c5c302a1 0x17342de45bf8baa 0x62e380008b7b)) (q (w 0x3a0a4c149001d 0x53c007415782ae 0x52e0a5800e829f 0x3a0a6c14d001d) (w 0x190c007415582aa 0x171e324800e8b87 0x3a2e6c647001d 0x193400745cf8c2a))))) (q (q (q (q (w 0x1856322800e8bab 0x57a007c5db001d 0x2c0af4007800e 0x36006815e8017) (w 0x51a0afc2c70899 0x114c0af4147858e 0x51e229814682bf 0x1c82226c5ad0e6d)) (q (w 0x10b44a544538a5a 0x190e25c874c8bb7 0x25ba322c52912b5 0x8ac2e446478a72) (w 0x135c252866a8b93 0x135e33184bb08fe 0x21a2324c4bb0b41 0x193625781ab02b2))) (q (q (w 0x1992390c2a30ca1 0x11b421e44d789ae 0x141c20489430732 0x113c168837f0836) (w 0x2c003814c88db 0xd241b284d68e6f 0x21a612488be8e9b 0x22fe1b2835309a5)) (q (w 0x66a4a5c0190189 0x6840cd495b808a 0x2404e889a92df 0x275e141877a93ab) (w 0x22fe21e88bf0b49 0x247e20e891f0811 0x267245fc41d117d 0xea24cec53506a6)))) (q (q (q (w 0x23dc1a049d9816a 0xb4c16a8659061a 0xe9e4ce8535074e 0xf241d38797107d) (w 0xe0c1c4865b117e 0x1074330891f06ee 0x26bc33243a788da 0xc3c4b7446d86ca)) (q (w 0x1e5e207827d04f2 0x19841a4835f09ad 0x250c4de853b0cd2 0xe9c168841b06fe) (w 0x22fe2d3866a89af 0xe9c29d866909ae 0x14ec45f866889af 0x267c3ae48bf874e))) (q (q (w 0x1d34334491f8ca2 0x22fc20e84410a76 0xe9e33083a709ae 0x143a26bc3911055) (w 0x16821c9c5090726 0x131c2d2474d906e 0x22fe25e85a09057 0xb4420d83271285)) (q (w 0x13b40d584ae92df 0x2534332499d89ce 0x13342d249af8cc6 0x25bc4eec65913b7) (w 0xb441bf83a70a82 0x277e45f866292df 0x45a4f0c5191351 0x278e07381270072)))))) (q (q (q (q (q (w 0x2ba4f2c2970575 0x45c08d808f0452 0x42e940af824a 0x109c49d400182be) (w 0x279e020819a8ba7 0x9e413e89e9851a 0xa242c049eb824e 0x27be29685a093db)) (q (w 0x20a24f8c4c71385 0x27ce005800d000e 0xaec128824b03e6 0x12144ab49f58572) (w 0x247e20e891e93ef 0x3fc32985730b41 0x1cf44b7891f0cc6 0x102420788370706))) (q (q (w 0x25bc20e831706ca 0x27e62b585a08e7b 0x27ee4b7841d0881 0x268c2d0473d8e7a) (w 0x198c2b58365106e 0x1d324fec41d0882 0x27f433549ff8ad6 0x280618b840893fb)) (q (w 0x280e20e89990706 0x1cf450189fd0cb5 0x20fa39ec96f123e 0xc5c1a984090706) (w 0xe2447b491f883a 0x133418683430812 0xb9c1e349fd907e 0xc3c07c88290186)))) (q (q (q (w 0x27f41c188e70812 0x25bc39e841d123e 0x27821d3c3a70a82 0xd7c220473d87d2) (w 0x25bc23689fa923f 0x13242d243a7874e 0x25be437866288db 0x26124cbc53f132d)) (q (w 0x1c84329498583aa 0x26e625d89b88e43 0x5224fdc4b70b41 0x149c42249fd8036) (w 0x281e3e6843e940b 0x267e206899f0ca1 0x267a504c05d0251 0x1f341688a07071e))) (q (q (w 0x198c2b7874c933f 0xe9c3338a0b8a4e 0x283e2b785a0941b 0x103404a80471051) (w 0x28461e1897f0812 0x28364cf8a0d0cd1 0x149c331856f117d 0x23d432c83a70cce)) (q (w 0x267c3348a0d0f9a 0x282c48f8942941b 0xb444cf8a0d071e 0xe9c33386690f9a) (w 0x282e252857c933f 0x11d424c8181130d 0x4a42d2801f0a8e 0x28344348654941b))))) (q (q (q (q (w 0xcc419785dd025a 0xe9c220836106be 0x23dc30b883f0cd2 0x3ac22888290ca6) (w 0x207c2fd80ff01f2 0xfac41f8409081a 0x267c21f83d7071e 0xcc63e682d1074e)) (q (w 0x12a625584a90ed9 0xaf415c81a70401 0x12ae447857c8403 0xaea2bec1390561) (w 0x281a3b6c1f3051a 0xcc6168833107d2 0x16823e6c4df1359 0x12144d248698a5e))) (q (q (w 0x4940678116911f 0x281e00e83c6933f 0xf0a506c1371129 0x7f415d4a13817a) (w 0x94412589f2942b 0x286605e83c4942f 0x103250dc31b0625 0x14b43284a1d81d6)) (q (w 0x28424efc66913be 0x21ba508c3830a86 0xbd4239486f8a26 0xd2c21c4a1f88f6) (w 0x288e07f840e9443 0x277c331856b0cd5 0x289611d82ac93bf 0xf12513c56b0cc5)))) (q (q (q (w 0x862514c54505ce 0x28ae13e827b043e 0x28b6207809d0715 0x2672517c7b50881) (w 0x27c4ea4a3185fe 0x153a519c38b13ab 0x207406f4a358792 0x285c40ec2b901ba)) (q (w 0x28bc1eb843e942f 0x131c243899c946f 0xbc43834a398596 0x28ee1ee85430886) (w 0x10da51ec313081d 0x3841334a3f8832 0x290e29e85a49483 0x2916211842105a1))) (q (q (w 0x28a2523c1fd0579 0xd2c21b4a498186 0x293612a881c9497 0x126a527c53d1055) (w 0xddc18384f30af2 0x185c075840d081e 0x8c0b7449b8832 0x1942279c47308e2)) (q (w 0x199c45f85798a66 0x131c4fb4a518cc6 0xd241a5866513ef 0x199c48d8a5094a7) (w 0x295624782d094a3 0x295e1f183d905a1 0x269623882f31349 0xfb61fa83ed05a1)))))))) (q (q (q (q (q (q (q (w 0x242a1fac2550579 0x14f44d48a59873a 0xc743874a5b890a 0x123c485470f872e) (w 0x28b42044a5d859a 0x297e077840c945b 0x9dc13d809b0431 0xb3417d890a94c3)) (q (w 0x2996434866694c7 0xcc2533c22b0a41 0x1692534c2cd059e 0xe242874a6b8a76) (w 0xd2c25289d094db 0x12b40fa84ee93a3 0x29c617c8a3894df 0x27ca539c4d30b49))) (q (q (w 0x12142274a75895a 0x155c4e885070cca 0x155e331853b08fa 0x14ec28389f1089d) (w 0x7ec53789f293a3 0xd241a684ef0bba 0x19944e8851b0866 0xf242ca85571342)) (q (w 0xe0c4ef8a571336 0x196a2abc66b14a2 0x19742ab899b9346 0x26861c18a1c8aaf) (w 0x19ac20c86171336 0x155c209865d14a2 0x121412e86648aaf 0x11f417a898d14a6)))) (q (q (q (w 0xefc3358663064e 0x263c2ae49d18a76 0x129429d8a110826 0xc74168498f8cd6) (w 0x294e16e89f7143b 0x29be33085370ca1 0x19942ae851914a6 0xe0c1df89d1131e)) (q (w 0x16342ca853b1422 0x277c528899b0cc6 0x22fa2abc65d0aae 0x198a45fc6630ad6) (w 0x22fc335498f93f2 0x3d409345578aae 0x14ec3838994917f 0x198417a84b707de))) (q (q (w 0x29442ab83a70916 0x122e3358a2713be 0x1574288896f0cd5 0x14ec1d383ef0916) (w 0x289c2ab89df14a2 0x14dc2d0448b8cd6 0x12f433086510e0f 0x1ed43318a390ad6)) (q (w 0xe9c534848b0cca 0x122e335855714a2 0xfbc2458413087d 0x277c2ab8a51074e) (w 0x155e03181268917 0x25be26682e108e1 0x17744e8c0eb0aad 0x277e098813b0c2e))))) (q (q (q (q (w 0x27e619f82f31301 0xf12508c30d1459 0x1952392c2e30e4a 0x27624c8c3451322) (w 0x122c4ee49d987a2 0x198c2b7864893bb 0x15e44ee8a518cc2 0x291420745798cce)) (q (w 0x29de05b88f694a7 0x15e4292853d14a1 0x6c0b74a798cce 0x5ec17084cd068a) (w 0x29f6293874c94f7 0x198253fc5130fbd 0x15145284a818c92 0x199c53c86690a4e))) (q (q (w 0x11944c84a518af2 0x128c13f84e713ea 0x17ec2d1857b0fbe 0x199c335851313be) (w 0xd2449e84bb0cc2 0x122c32c84350866 0x19a43338a7d0cc6 0x29e452888390af2)) (q (w 0x1196333891b0cba 0x198a251c3191265 0x1464283457993fe 0x1c4c537898e8fbf) (w 0x139a48dc66b13ba 0xd54438498f8636 0xd6c247899c90e3 0x24e24c8c4c905a2)))) (q (q (q (w 0xe1c1e1493986b6 0x198c2b5864893bb 0x146c0be8a748c93 0x159427384ed133a) (w 0x1e4a4fac4851352 0x11c09349ff861a 0x11b432c4a51868e 0x193248dc91b0916)) (q (w 0x87c10a464d8636 0x26764c7899c94df 0x19aa0bcc64d02f1 0x1984292864d8c92) (w 0x1196232891b0a82 0x27844fa83551321 0x11f44c58a7a9237 0x262e170896f08f6))) (q (q (w 0x21a641b856910d1 0x262a03ec07d0065 0x129433084cd0a8a 0x198c228883710d2) (w 0x1994333848b0cb2 0xe0420648698cd6 0x14f424284f28703 0x14c42b4874c89e7)) (q (w 0x23dc1ad880e9317 0xde41c284c905a2 0x103c186840d10d2 0x104c20c861701d6) (w 0x1194335848b0cb2 0x2cc092480f8cba 0x203c32d85310752 0x104c075840d06ee)))))) (q (q (q (q (q (w 0x119420c86170cce 0x126a434c65d0cd6 0x198c2b484490976 0x126e32e84650826) (w 0x21a441c8a4f0e99 0x196c298849b0cc2 0x19ac3338569101e 0x104c4d0449b8cba)) (q (w 0x19ac24d84190c2e 0x266c407c65d08ca 0x26461c48a5e90d3 0xd6c24389ab08f1) (w 0xdfc41482d105ca 0x103c2068311061a 0xd121adc541099a 0x20a417284cd11ee))) (q (q (w 0x21a42bc835b01e6 0x106430b849b1322 0x1194209865d0cd6 0x1974397848b0cb2) (w 0x198429a8648890f 0x19ac407865b090e 0xd6c18389ae890f 0x122c32c866b081e)) (q (w 0x15b448d874c86b7 0x57c1ad80f50ca6 0x26442788459099a 0x106430b848b0cb2) (w 0x1194209865d0cd6 0x1934330435b8a76 0x1f8c2df89a306b6 0x121c1e48839079a)))) (q (q (q (w 0x105c24d880f0cb6 0x195c32f866b082a 0x27121adc4650cba 0xb842a283c50132) (w 0x11c417f8722882b 0x121e07c88f6882f 0x276a24dc17502dd 0x57c25045798a7a)) (q (w 0x19262a089da82bf 0x3ac3d58a770249 0x19644ef85fb0c9b 0x106430b835b0916) (w 0xd6e32e84650cd6 0x48a232c71b1431 0x14942d2465f81ca 0x1c8e20f84408e37))) (q (q (w 0x1cbe16b8387077d 0xd0c1d784870815 0x1d4420e830d067e 0x19641ad8a6905be) (w 0x262c32d43af8916 0xcc2243c66b075e 0xcc653482df1462 0xcc43f1c41d1421)) (q (w 0xd6c53483af090e 0xcc6278848b0cb2 0xebe3318a391501 0x29a416f83310885) (w 0xcc6245865906b6 0x1c6c1d7871b0e99 0xb7c1988667074e 0xd6c245865914d2))))) (q (q (q (q (w 0x2992198c66b144e 0x15ac26686610962 0x122c32c83310cc6 0x107451643af8cd6) (w 0x1c6e3d983df090f 0x13341f789670cd1 0xcc4331856b0992 0xe9c335848b0cb2)) (q (w 0xefa3a6c35b075e 0x2654407c38305ae 0x15ac1d783a70e9a 0x12c426686630cc2) (w 0xd6c33583310b46 0xb42198c48b0cb2 0xc8c273435b873a 0x2cc11a43af85a2))) (q (q (w 0x198629f85a48917 0x19aa331c20b10a5 0x21a6198874d8b56 0x1ecc1f4841d145d) (w 0x16a42d386650cd2 0xcc4434865d0cd6 0x246e1a987b290d3 0xcc43a684430cb9)) (q (w 0x106c21f474d90d2 0x19944c5c7b512cf 0x19ac2d585a90cba 0xcc63a688690662) (w 0x250a332c2530ac9 0xe74533474d86f2 0x26462b082b910d3 0x16c4cac0fd024d)))) (q (q (q (w 0x14861cc85209337 0x60424c49a18abe 0x145425449a385fe 0x162c21a45158a2e) (w 0x7c04c81488a2f 0x25de4bb840e9357 0x26be33d84bd0ce5 0xfc4efc0e50f79)) (q (w 0x284607f866c93eb 0x286630c890d0cd9 0x17f244ac4191129 0x9243404a278896) (w 0x297e05e85fc9463 0x297a532c0450295 0x10c434087c707aa 0x120424184a88f8f))) (q (q (w 0x120e25989228903 0x10e2254c0e713bd 0xaba491c3d10856 0x15ac44449df83ba) (w 0x297e0ec82ae9113 0x29a6213842505a1 0x9f253ac0ff0821 0x2c3de4a77843e)) (q (w 0x3d413d4a79801a 0x29f625e867a94f7 0x2a0623889f108a1 0x1cac22881c108e9) (w 0x194433c8a810a82 0x19ec41a84bf0976 0xbcc17f82cd0962 0x126a53eca7d0ce6))))))) (q (q (q (q (q (q (w 0x19f20e0c01b0382 0x126e33d84b314fa 0x12fc25887750689 0x29f633d84bd0ce6) (w 0x141a540c00714f1 0x742541c399071e 0x7bc0e7405f80be 0x2a1e0f181ce950b)) (q (w 0xf1c06180c10f79 0x2dc0954a898a8a 0x1cd43de4a8b81f2 0x290c1ff4a8d9516) (w 0x1c9c1888a89151a 0x12fc32884b10eea 0xe3c1af84bb0cf2 0x12cc33e835505a2))) (q (q (w 0x12f4339849b14fa 0x1ac1a343ff8cf6 0xb441c7881e94fb 0xd0c387849b06aa) (w 0x19ea1aac4b100d6 0xd561aa867d0966 0x207e4b0817103a5 0x19ea1aac31106a9)) (q (w 0xd561aa8651097e 0x1032243c48705a1 0xe5c1c7896181f2 0xb943de849b05a2) (w 0xd541ff84bb0cf2 0xe242044a8d8cf6 0xb3c186841d090e 0x1ef4170849b151a)))) (q (q (q (w 0x19ec25d867905ca 0x249a243c35507fe 0x21040e94927872e 0x25843de4a8d83a2) (w 0x19ec25d867905ca 0xb441c783ff06aa 0x1022547c49b061a 0x1ef4547840f013a)) (q (w 0x19ec25d867905ca 0xfda1aac35507fe 0xd541cb870f13ee 0x12cc33e849b090e) (w 0x19ec25d867905c2 0x7bc0e8435587fe 0xd561aa89ae87ff 0x121e1cb838f0819))) (q (q (w 0xbb224dc0730689 0x21ca176c2f30042 0x14342a349f78132 0x3dc3de4a8f889e) (w 0xd842204a9181f6 0x2a5612882bc9527 0xa5453c4a9783ee 0x92c15c4a79852e)) (q (w 0x279254dc2951533 0x84c13c49e583e2 0xd1418c8818953b 0xae240cc5a30686) (w 0x5fc00b4a9f852a 0x231200bc0850112 0x2a02462c3d507a2 0x5c2550c297052a))))) (q (q (q (q (w 0xc0c4ae4aa388de 0x5c20c3c08d030e 0x1d1c5364aa582f6 0x146c2844a6d8f7a) (w 0x5ac0e64aa78422 0xa341458a809553 0x9ec04d82769557 0x4640d68052955b)) (q (w 0xd3c2ef4aaf822e 0x258c3de4ab18cfa 0x9445404963812a 0xb641684ab38496) (w 0x2ad60ff85a485b3 0xf1252cca590ab9 0x53255bc3bf1356 0x103255cc0970032))) (q (q (w 0x9044234abb872e 0x2af607c8410908f 0x1eb255dcabb05a1 0x90415647ad8182) (w 0xa042cf8589157f 0x2b0e12082349583 0x532562c0c30f0d 0xe4450e4ac7812e)) (q (w 0x28761788411081e 0x207c0b881590339 0x88410a4ac9951a 0x2b22565c50f0a0e) (w 0x2a32564c81f008a 0xf12566c1d3008a 0x1c9c3adc3450eb6 0x238a171c2e30eee)))) (q (q (q (w 0x4a409380c301fa 0x238a567c3b90f5a 0x2b3c033806d111a 0xbcc1754ad18772) (w 0x2b561e383c315a7 0x143a56bc3830a1d 0x2b661c185070442 0xe0c56c82150a1d)) (q (w 0x2ad42688ad095b7 0x2b760cb8a2a95a3 0x2b0e2cb859f1585 0x2b7e07e80f911c5) (w 0x275a55dc8e71575 0x227c1564ae183ba 0x74a571c59f0b12 0xb8a572c14b0292))) (q (q (w 0xb8e26880730186 0xd0c1708049103d 0x2942573c4d1068a 0x5ec0b74a5180d2) (w 0x2b02574c47108f6 0x4cc4864ac1825e 0x4e438c490d83ae 0x128618384a095d7)) (q (w 0x15f23d1c0fd0f45 0x49405b86070482 0x1e7433b859f0b12 0x17a40eb832700de) (w 0x49c568865d00c6 0x1e76266884c8afb 0x4a405d8ac10c0d 0x1e8c346862300de)))))) (q (w 0x15f433b80ff01d6 0x17448685e88afb 0x3ac56f868d0c46 0x2b4432e858901fe) (w 0x109b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,7674741834561635860620),(18,136127569817955574348880391086603411529738),(19,131406740594783),(23,954875282531164297),(47,8781442908838572466311),(62,7379494858986439647366),(82,106115355795602),(87,8117522241875204046988),(100,16040878255),(101,16616688732438838669006218255830958086),(133,954867036932235413),(134,121508115734677),(136,121508719665298),(161,2170465435547780508135207559380998),(163,194620672491619),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,14315123789751604543522),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,876498424257900584413914808362),(183,95668787273862),(184,126455112851590),(185,12885680192),(188,74962293218733705947341000),(195,8597119583838369095820),(197,4353868498943659786262),(200,8596759265629327753272),(204,102266259734699),(205,95669055742090),(206,102266125508746),(224,11879637135),(255,16577724511),(256,8855306451275415355536),(266,102266662445202),(267,133053390684339),(268,133052988022930),(302,38690238422653799192395856),(304,136351858401432),(356,15052993570294320398402),(364,1040448076048335047),(365,8818327372738400362545),(367,123709286916303),(369,1108003719726096519),(374,1035947225669755031),(386,1013423729169449105),(408,95663820357678),(411,123159127605343),(412,37782879894063338901184538),(426,14563532854),(429,134705007132872),(430,116562259992721),(441,596759038729692485308101558416),(448,120960574505107),(457,1108019114164265138),(465,71939572733228475556675718),(466,117657945956491),(467,1094498417932353582),(471,72846562326917117336223944),(474,36573806500493921026777110),(476,123159665295455),(502,136903761952921),(506,136902151110809),(509,851282596570955932),(511,8892402596457726746766),(522,1040450275608486035),(523,614092617278964055144870387910),(547,8966027431620168048774),(549,4169401061505165893649),(550,562985691509096496),(551,1884387),(552,1982691),(553,544971292731129894),(558,36574175471427834958241839),(559,33248374904215516744073233),(560,1008927826727501980),(562,1108003719524958361),(566,16510755023),(576,20771641885508748347590385332159676450),(577,4722929494952654798896),(579,14564368538),(581,5571448169104933314610),(589,1071971074416623791),(592,7489927593560938135594),(593,121510599155912),(596,86322065752118),(597,58337459774754462762958956),(619,1108019114164330709),(633,75264524673637914204553384),(635,6825826766117115674646),(636,4612113896130075885600),(650,20771641895413477735266988153133924386),(651,3579091739248066813984),(654,75264709168105197135397064),(656,134706416525492),(661,309521584070567438007627341874),(677,6825871834553210798184),(683,13892796561),(700,16711999695),(702,1008920122427695169),(733,136355885326525),(734,14942159955973048975366),(735,3187043),(736,15089887040847405711394),(737,1035908187906162790),(738,14765154446),(739,1089951383434608754),(740,73451099055210529446862992),(741,38690238445171796456489019),(742,1080944184179867760),(743,702641815480746012),(745,123708816728209),(746,1116972981198831736),(749,508960089509019662),(764,684627416971264024),(778,80273610948714),(792,74654342466926646715949078),(794,1008886590477164598),(795,1116998823077904536),(796,117661569466463),(797,12885958753),(799,977398780709625990),(800,6604465837232668205078),(801,4169256927072885227558),(802,4464621029226963206169),(803,3579091736498079719449),(804,16309346511),(806,113809990819886),(807,135797740027990),(815,86321730314382),(816,16712057047),(817,4353949547791886106646),(818,9187586561773535764649),(899,38690127728674708889518135),(900,8264925050529462878257),(901,864786795631353905),(902,126457662546031),(903,14832836817),(904,1695883),(905,131956831797359),(906,38688024583651682209234961),(907,35667370426252419142180911),(908,4169392038360845123601),(909,9187568543526802849994),(910,11677474879),(911,38690127764709004070862910),(912,102266258841646),(913,15101198493),(914,74357719529374510963351687),(915,113813011087535),(916,119311240405195),(917,8781627576767011668110),(918,33249260347934903160397866),(919,74357903996815247991709843),(920,38689795484596856347287584),(921,1204366),(922,10268819591),(923,810746350761476242),(924,12482781247),(925,131956831281259),(926,9187573055923462873301),(927,16644751479),(928,16644882551),(929,9187586552975295127721),(930,33249407921889691860066318),(931,1094477525801844870),(932,9113727496545490886798),(933,136355885252793),(934,990910129817370828),(935,1108003719860527254),(936,123709622509772),(937,4464621029226829250616),(938,4280162592940209135666),(939,102266997989522),(940,6161743979463638966294),(941,4990062086944559027944035955425422),(942,15101296794),(943,851266649557827642),(944,38689795687284129889910801),(945,123709018415257),(946,132506252411087),(947,15973802199),(948,14429659278),(949,14429667481),(950,132504104689837),(951,13892968602),(952,963850593868234838),(953,12953493680),(954,78620316319790),(955,9076766473647597731975),(956,657604169670508590),(957,4722659249834732945440),(958,132504104665257),(959,132506252411081),(960,123153960140865),(961,80273610948732),(962,864771402066083904),(963,1008886590141939808),(964,837749804301860922),(965,837755852756664378),(966,869296995013394588),(967,12953518253),(968,1013426478418354380),(969,1040449725382910154),(970,123709890896079),(971,8117490733172097663130),(972,963883579619401744),(973,133605160050886),(974,1040445877024571527),(975,8265105195616082903135),(976,118211057508499),(977,123155705282656),(978,977380085656101010),(979,6825826766117115576342),(980,9076811512942943707286),(981,1286286),(982,14429610126),(983,10335953035),(984,15101264077),(985,136904298930380),(986,132506252378321),(987,4169401061505165950993),(988,977373487780929670),(989,117660630048832),(990,80273610948662),(991,8781442908839042203787),(992,106115489980589),(993,1117010368217661497),(994,8322474071),(995,1116975727226069046),(996,1117015865775882297),(997,113811198787734),(998,616568497394432799194505437393),(999,13892796555),(1000,13893066891),(1001,133605160050838),(1002,869293696008290350),(1003,7121294494496553648182),(1004,1071970522580246698),(1005,58337533818464525743546426),(1006,842253403660337206),(1007,9187586567821520969938),(1008,963869287847886934),(1009,8929237559253554290893),(1010,98967590600828),(1011,123709622001783),(1012,11745312907),(1013,7084238848719030050874),(1014,10336018579),(1015,12550611091),(1016,5030567478075590503226951418216480),(1017,12550586510),(1018,1008923976758190138),(1019,864771402401169472),(1020,968379483135492160),(1021,78624410157102),(1022,96217603424395),(1023,864786790262235191),(1024,136352327721024),(1025,16510476463),(1026,1085473625686343855),(1027,2015343),(1028,684625763676569624),(1029,1228947),(1030,136352327803005),(1031,9076892577736236327113),(1032,1013424823445880910),(1033,9187528005075795230806),(1034,136354475286653),(1035,74357830308926940444483753),(1036,74659323799481612492202126),(1037,132504104698029),(1038,8154433764214355206280),(1039,71939572701685683831554182),(1040,85766269542459),(1041,430850286242682140104818278432),(1042,85769021038653),(1043,927847088032440384),(1044,783706608773414958),(1045,16510755047),(1046,927821796849270862),(1047,8781492448984833310859),(1048,74962293218737005958398120),(1049,16107036775),(1050,1085498366644265136),(1051,16107552879),(1052,9150548926544216793134),(1053,123156980162656),(1054,15101296841),(1055,963883581632667694),(1056,102266461053066),(1057,4611978786491785805853),(1058,38690238458686994794610744),(1059,28714386540300845317300241),(1060,36574359754197344006119446),(1061,1532046),(1062,67707446655114165885853761),(1063,9113529338161618075786),(1064,36876480528639309231087642),(1065,4353697344013394558998),(1066,35667111987164711735386134),(1067,12617998514),(1068,1532054),(1069,14429937817),(1070,11208343687),(1071,38690090871222504912248857),(1072,14429667475),(1073,1085498367650693292),(1074,8892402601955956195497),(1075,3948031106177191690254),(1076,134706416558269),(1077,74962293218733703799603368),(1078,37783396483988588099002448),(1079,316950433490470860305430569052),(1080,132505379938511),(1081,115462546604170),(1082,945852139351171210),(1083,11476877451),(1084,4280162592940209168439),(1085,4243179011357081419802),(1086,1117028512710705267),(1087,1035951073422786655),(1088,117661636952203),(1089,135804115370086),(1090,135797337276502),(1091,37783433413511580656353362),(1092,4722929494952654897212),(1093,102816753819802),(1094,1761427),(1095,5050929130655156665074382561460424),(1096,128108205899977),(1097,123154832556090),(1098,37782510954694209209368605),(1099,135797739929686),(1100,2028404384168011861222355525255174),(1101,842270998531358858),(1102,8781587041617827709063),(1103,1116976274834137143),(1104,12550815914),(1105,6309335946452093329434),(1106,10335936647),(1107,1089994268951330911),(1108,1116998267818156087),(1109,123159127515190),(1110,33249260347934903093248014),(1111,554661822215434069496056717367),(1112,14765670587),(1113,13892763783),(1114,67706118485021866007650355),(1115,8744333220418295660604),(1116,3800457151388492054542),(1117,38690090632502035633012768),(1118,1071952928111419431),(1119,12550643854),(1120,9187577545777181294729),(1121,136905774252086),(1122,1112442440247590937),(1123,34156212967058508525740046),(1124,8302003222551595630742),(1125,1654931),(1126,33249260347934903160397838),(1127,35667554709024130099240982),(1128,32342566131844918475612174),(1129,5571448169104933314598),(1130,120960373448851),(1131,34760565345026766501437466),(1132,1071960626908471438),(1133,1071952929991499918),(1134,1117016417008984216),(1135,4722803380417381130272),(1136,9113529338161618182286),(1137,8265069166818728394847),(1138,14832722062),(1139,14094540954),(1140,4169392028464300826638),(1141,12013748371),(1142,6973445756352802979872),(1143,4665508868241111789130602829438990),(1144,35666521691354353029759001),(1145,15101264079),(1146,1085491220020134095),(1147,113809252540462),(1148,10066968622),(1149,13892788359),(1150,8006823787225169404044),(1151,38690090848701209247350832),(1152,864792845361750168),(1153,1080959577744744497),(1154,1080943079768596527),(1155,1108019114164265114),(1156,10403078286),(1157,9187586567272167833812),(1159,15101305032),(1160,7896134285344537362527),(1161,74962477708690242424701106),(1162,529875212224760240690902196250),(1163,1080981572138434655),(1164,9150449786876590481433),(1165,1121520016837714127),(1166,74357239909522246041436310),(1167,132506252443855),(1168,133605092835482),(1169,4722803379867624931353),(1170,1040449725315760270),(1171,123709890961608),(1172,7084252354570109820987),(1173,869297544030929050),(1174,38690090871222506590363704),(1175,316949224417054773988259455001),(1176,1108003719927357575),(1177,121510599164104),(1178,114363102478511),(1179,1121531563521802409),(1180,8892402618450711232713),(1181,123709823754385),(1182,38690127778220902934364222),(1183,37783433399996382519738430),(1184,9076870067984033980582),(1185,120960373604556),(1186,4464404833902378024992),(1187,15906611372),(1188,36876591438814822623879230),(1189,963853893275631759),(1190,563012083009732682),(1191,9187564047074940551344),(1192,1121530463204991160),(1193,1013429226861822105),(1194,123709622419609),(1195,1085498367651061968),(1196,72846562326914918312706221),(1197,95669055742107),(1198,62871522110316104501043340),(1199,1040449725517127830),(1200,14765670547),(1201,71938761044935444219871286),(1202,38690127764698557099524143),(1203,15101264085),(1204,1071971074416623761),(1205,13892763793),(1206,4169459615997977436239),(1207,9076843046387410723023),(1208,84672462856331),(1209,4888650045273050147465160106459206),(1210,38689205319405182029922321),(1211,61056436064227560790884384),(1212,35667112131297494145032214),(1213,38690238350587407785787421),(1214,13624361099),(1215,1108004270019068039),(1216,71939572733229025648525512),(1217,38690090871222504845139993),(1218,12952477745),(1219,128106058088617),(1220,1112521613071884457),(1221,132506252411089),(1222,74357424381469331744735432),(1223,8892402627796627202251),(1224,75264709159087551580479672),(1225,38689795687284131098124336),(1226,1163403),(1227,75264635363109005894017224),(1228,1121520017039089872),(1229,1187979),(1230,1085498367650955467),(1231,8117544759873340907660),(1232,75264709159093598961467572),(1233,1117024664621359281),(1234,609138438975003871660796985550),(1235,74357719596934552620417159),(1236,1121530463808970968),(1237,116009685147786),(1238,9187586561773535928531),(1239,13825335350),(1240,9150693079674101858514),(1241,37783433399996382318174270),(1242,9187586568370404130969),(1243,115462278439051),(1244,35667259750294327170621519),(1245,837765192430837806),(1246,15101239504),(1247,106115422896285),(1248,1466515),(1249,16309403879),(1250,9076838534540707905743),(1251,9187564047075276284112),(1252,37783433399998032659595326),(1253,1228939),(1254,7342299588977828159502),(1255,38688024583651132520529945),(1256,13892821137),(1257,38690127728669760617431095),(1258,116011027513491),(1259,4722929468561154244640),(1260,35666890770368059538858009),(1261,16510673103),(1262,9076892577736235860115),(1263,38689795484596856615600145),(1264,9187573055923462799573),(1265,120956816359563),(1266,106114483200145),(1267,95669055742095),(1268,7121294495597475487887),(1269,869297544366506138),(1270,38690238463185095320150045),(1271,38690127778218153081290807),(1272,16309428455),(1273,810743601982406702),(1274,707150363245985846),(1275,927826195768303754),(1276,71939572746743123132670154),(1277,38690127764709003466760254),(1278,91819019985034),(1279,1040449725382910157),(1280,120960373629133),(1281,1121529912979284173),(1282,4722929499351238246456),(1283,9076766473643772469383),(1284,10067517575),(1285,38690238463189494776291388),(1286,3579091739248066830365),(1287,38689980177243966513332286),(1288,10402349110),(1289,1108004270019068057),(1290,132504104698001),(1291,547234786479624204836165189678),(1292,56220806572727744059539488),(1293,130305953980554),(1294,114912522723482),(1295,9076870067985174831270),(1296,38689795628729638756933664),(1297,14765605051),(1298,6825871803763126665248),(1299,45943350546417413804965905),(1300,1040450275608019079),(1301,1089973925570625682),(1302,1089992070465749194),(1303,132506252443860),(1304,1116928445541433369),(1305,8929188018558074314926),(1306,8006463455270622003256),(1307,132506252443863),(1308,132506654998729),(1309,133605764030665),(1310,990905181410640010),(1311,38690238350587407248916509),(1312,5719040136093387677746),(1313,16712057063),(1314,14832697501),(1315,132504104665233),(1316,127008090284167),(1317,38689795628729639025369120),(1318,9187473962985214648456),(1319,16712081639),(1320,130855776862347),(1321,111064097464474),(1322,1121528814004502732),(1323,136903762043084),(1324,9187586567272167874776),(1325,9187568552323835470040),(1326,9187586567272771813577),(1327,38689795484596856615723040),(1328,1089974476467503274),(1329,9187586567271094034633),(1330,94018647244934),(1331,134706416484541),(1332,123709890822301),(1333,16712098030),(1334,74357904041835846471565366),(1335,103916332540050),(1336,132506655072457),(1337,1108017465165201582),(1338,14094516411),(1339,851283146058317978),(1340,7121294485150973870134),(1341,103366643761309),(1342,8781582535272575656075),(1343,4722929499351238279228),(1344,98967590600758),(1345,1108019114164297941),(1346,8892402596457995182222),(1347,8892402596458196713614),(1348,8523364151435707105334),(1349,10268860558),(1350,8781487944834846146698),(1351,74962514606684188628893874),(1352,102814740168758),(1353,123709823770769),(1354,106114684625049),(1355,106114214731921),(1356,106115490029721),(1357,106115020071065),(1358,1094478076094660755),(1359,106115221594269),(1360,869298643206905910),(1361,1112498520643133574),(1362,128108541042822),(1363,9187586567821520756917),(1364,8781690607368437842089),(1365,869298644482064438),(1366,103366643761299),(1367,66498447057536491931697290),(1368,1080943080842584118),(1369,869296444452053046),(1370,15973744735),(1371,9076770979995400331402),(1372,98416425296010),(1373,119311106113690),(1374,14094516371),(1375,38688024583653881769361433),(1376,3505174140419878133785),(1377,3505174138220519301142),(1378,8265109701964690702432),(1379,98416425255046),(1380,589328979572258664293644484742),(1381,9076892583233458749586),(1382,8781487944834846253198),(1383,123159127900255),(1384,15033819231),(1385,1035947225132884102),(1386,74357424376962983069401222),(1387,1108019114164281522),(1388,1108019114164281525),(1389,9076892583233794293906),(1390,8929066401023344656523),(1391,1008919576631623775),(1392,38690238422629056958955537),(1393,74959009054183119290556448),(1394,8781438389294415822982),(1395,64987437582162320977649798),(1396,74357719596934552016502918),(1397,4169392038360845066257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248445388b51585 0x181c47180430082 0x30c05e80c11156 0x2b3c42681250166) (w 0x8622bec57d0772 0x213613d827d0516 0xcda45ac745066d 0x1b6c2d284c711de)) (q (w 0x2b4432e81ff0e12 0x1a3402d88ab00ae 0x1040218921109a 0x30456780c311c6) (w 0x15f434f83b9024a 0x166c2cf88b491df 0x1a344778ad10cba 0x10c0208921109a))) (q (q (w 0x49406180c111c6 0x1a7c56780570772 0x2344455457d8afa 0x1b6c2d284c710fe) (w 0x15c568865d0e12 0x2b7c02e80ff0d1a 0x6dc567857d03fe 0x19742cd859f031e)) (q (w 0x3fc346805715a2 0x15f636c8acf0afa 0x2b4432e83390dc1 0x224c3d5862301c2) (w 0x1042384c1270db2 0x49404c8ab5067a 0x1a403787870f46 0x1e222bec57d0e12)))) (q (q (q (w 0x170c4f5816710ce 0x23dc266814d0c2a 0x49400c805700d2 0x131c46386c08e13) (w 0x167c0c788b910fe 0x10b456886590b36 0x213434483370afa 0x20b402d80410bca)) (q (w 0x1e7c49086350e12 0x10b456884110132 0x49400c80570afa 0x1ae406088e28e13) (w 0x64384833d0086 0x15f4216842b024a 0x18d446b83368e13 0x741e38383114e))) (q (q (w 0x1ae432c8adf0d12 0x10b42158ad103fe 0x3e407f80e10afa 0x23a219bc709023e) (w 0x1e2430a85cd031e 0x18c03784c9001e 0x3f407c833711ee 0xcde02b870901fe)) (q (w 0x196607f87450f11 0x2f42fc88470c69 0x185409f8659024a 0x167c47b800f0f3e) (w 0x1a402b857d0b36 0xb6c465806f00c6 0x10b45688063067a 0x196619b81730afa))))) (q (q (q (q (w 0x80c105827d0d11 0x1044908ac3114e 0x20b431a86030086 0x4940598019017a) (w 0x1ae4446833702e6 0x15f4215842d0cb2 0xa0416d82ae8c6b 0x1a2430f805d026e)) (q (w 0x18d407f80eb15be 0x162419b81730cb2 0x15f42168ad10b3e 0x3042fc4337956a) (w 0xb8423d46358c0a 0x1c263e182b08cb3 0x1b2a3cfc3370251 0x167c55a84cd10aa))) (q (q (w 0x2b4432d83b90b2e 0x1cb2423c57d0856 0x1fd436686cb031e 0x169407f81d5099a) (w 0x8ec4578127057a 0xcdc0ff859b0b3e 0x10ac568865b0772 0x2cc05d88470afa)) (q (w 0xd1c50e83428773 0x1dc41dc86748feb 0xcdc2be842b132a 0x21ec2e343b98f3e) (w 0x3fc3c48adb031e 0x53c093861501c2 0x30c4ca88290f7a 0x211e16e82d08afb)))) (q (q (q (w 0x7fc3cf857d0771 0xcdc399833715a2 0xcde1708ae883ff 0x273a1dcc1db0bc1) (w 0x1d6c4af457d83b2 0x11e23adc2e1124a 0x11ac227447985c2 0x1e7e0c7826488d7)) (q (w 0xf1c1e1801d15a5 0x6c00e847a90cf 0xf0c16e8aba90f7 0x26409542dd878e) (w 0xe44207487f81f2 0x14aa449c9b70716 0xe441c5452b8416 0x22ae0b386d6914f))) (q (q (w 0x992457c48508e5 0x8161518205050a 0x1e72142c0b51091 0x1624422479d80de) (w 0x246c22048458b2e 0x22d60ff843f1093 0x49a00bc0170609 0x13444c430581ce)) (q (w 0x112427a404b8096 0x172a026c5910b2e 0xb5419545cb8b52 0x22e61a784dc9133) (w 0x1c7638e87ff0cdd 0x28823ffc8ab0ced 0x14e44ec48ab8b6a 0x234607481249197)))))) (q (q (q (q (q (w 0x1bfa46bc4b712d9 0xe0c28348e38b6e 0x17c40f586a691d3 0x2c00385c691df) (w 0x7940ef8006921b 0x27660d0819c92db 0x287600580070f11 0x1de4510c2a30f11)) (q (w 0x49409380bb00ce 0x1b40944ab58366 0x28843de4abb8176 0x2aec561c0fd1443) (w 0x3e43f64acf956a 0x26ee15389ba95a3 0x26ec3eb82a50ca1 0x72c26781708faf))) (q (q (w 0x5240e64ad3839e 0x2b7e00580070296 0x2ba60cb806715a5 0x2ba40a5814d1141) (w 0x250a574c7ef1576 0xfc4fe4aed89a2 0x2ba24fec1cf039a 0xa9c4f94ae984a2)) (q (w 0x2ba415d8aab051a 0xaea574c2510496 0x2ad23ebcae90fae 0x2b3c3eb4ab58fda) (w 0x1f5c55a80f915d2 0x3450e47d795d2 0x2acc0ef8650956b 0x2ab2574c2a3054a)))) (q (q (q (w 0x2dc07b8121037e 0x19c0a6827495df 0x2bbc55d8127037e 0x2ba43ed82b301fe) (w 0x3fc13d4aef8fae 0x27cc579c19f15e3 0x23fe47f867895eb 0x2bd41538af31565)) (q (w 0xacc57487db15de 0x1f5e128824b0fae 0x27f23edc0fb04f5 0x3456f4aad955a) (w 0x2ab6556827a95bf 0xe4c3a54ae98326 0x1b43c24aef8a12 0x2bd626581cc95e7))) (q (q (w 0x19bc1518abb0fd5 0x55a3ebc7d70e3a 0x2bca3f5c06700da 0x1b40a54af380ce) (w 0x2bd426581d1032a 0x3ec3c24af783c6 0x287c1744af981ee 0x2bf6151866e95f7)) (q (w 0x2bfe35082d50d39 0x732580c22304ed 0x2c160be8b0382ee 0x4aa57ecafd0d09) (w 0x236413d4b0780da 0x1de40934b098326 0xa8409280bb016e 0x2c02585c7d7053e))))) (q (q (q (q (w 0x5dc0e54b01843a 0xa745084b0d82fa 0x1f5e58587d7053e 0x28461a683510d81) (w 0x1a3407d80f70f0d 0x2c3e06485089617 0x13b2433c38510cd 0x162c4ba4b118f6a)) (q (w 0x133c2d249758b3e 0x1ce639c8afc9627 0x2bf603680671441 0xa8c5404b158252) (w 0x30c58a4a1d943a 0x77c0e581951442 0x9341298afd143a 0x134456a4b158e72))) (q (q (w 0x4ac546809d099e 0x2c5e0608009000a 0x14fc58b81c90b49 0x133c43341c9962a) (w 0x2c5c0e48073039a 0x2c54060800d03be 0x1ce412682530a7e 0xf0c1e489748393)) (q (w 0x4b41ef867710cf 0x27d404e86190786 0x1843ba85df024a 0x14fc00280c115a6) (w 0x2b4a4bac2a30366 0x25d457e89f590ba 0x77c3eb85fd0392 0x93412982a31502)))) (q (q (q (w 0x71c2d249758e72 0x71e0e4853f12ea 0xf0c43383df1615 0x49430d809d025a) (w 0x1784060800d052e 0x18457e82bb0d12 0x14fc03681c100e6 0x65456948678e72)) (q (w 0x7c50e8a2103be 0x17fc43381290182 0x94c3eb81c9038e 0x19b20e3c739049a) (w 0x7264dd8721054a 0x30c56141c7838e 0x4a409380c110cf 0x16742c588fe92eb))) (q (q (w 0x23fc4e68a8891ff 0x7540f6867d069e 0x167c2ce82230576 0x15c0e386810e72) (w 0x49404e877500ce 0x177c03687790182 0xa94328897500c2 0x133c56a48ff8546)) (q (w 0x67458149cd8b46 0x23fc12f81e5139a 0x19c0608125013a 0x25d4036877900e6) (w 0x71c3eb82610e72 0x23fe15182a50ca2 0x734036817702e1 0x150c2d24975839e))))))) (q (q (q (q (q (q (w 0x2a264708126939b 0x2884561c0450e91 0x4a409380c10186 0x2c0c4468afc9607) (w 0x26ec3b385a51607 0x218258ac8ff0cda 0x3f43c44b1781ca 0x2bf420181269633)) (q (w 0xbc43a783bf0182 0x1ec422183750e9f 0x132c2d18077087e 0x19b44dd8b1509a2) (w 0xe1c56a4b1b91fe 0x162c51a8b1a95ab 0x1a3c23f823b0b32 0x1a4c0e38697099e))) (q (q (w 0x19b44dd8b150996 0x19143464a3591fe 0x132c3478693146a 0x17fc11d8b15099e) (w 0x26ec0e386970fae 0x2b4a0e3c8ff0cda 0x1e240228645961a 0x4a409380c10186)) (q (w 0x71c2f081eb00c2 0x1ce447f866d1376 0x218607b8860838f 0x1b40308067001d) (w 0x26ee0618b0691ff 0x52c1c288750f59 0x1eb60cb80ff1376 0x21d61268253000d)))) (q (q (q (w 0x1b4579829f0ef1 0x1eb40e34a358366 0x2c3642581c6960f 0x9f258ac0ff038d) (w 0x19c58a8125158e 0x71c5838b0d00da 0x26ee07f89ba960f 0x1ef2586c47709a5)) (q (w 0x17c2414c829054e 0x216258ac5f50a26 0x10413d4b1b8186 0x113a58ec0fb024e) (w 0x2c6c0e34b1f898e 0x9f422382189637 0x10402187d71116 0x20a407d8125024e))) (q (q (w 0x71c4308b071636 0x19d4153865a9117 0x49c55c82789637 0x2c8602c832a9573) (w 0x27aa28bc59f0a2d 0xe9400c8b23958e 0x1c7407f8125024e 0x2132592c7d71116)) (q (w 0x2c9e38e88290082 0x64593809713d5 0x2ca638e8125024e 0x285a4f5c21313d5) (w 0x10a416889550062 0xf242b088388063 0x107432e81350a2e 0xe4428185010062))))) (q (q (q (q (w 0x103c4db85dd0826 0x104021805b04fa 0x2ca44f58829018a 0xa34145861713e6) (w 0x64592871d051e 0xc61d08125024e 0x2482280cb1d1571 0x20a459385178086)) (q (w 0x494093801910c2 0x18fc58685a48bbb 0x26dc40e85050a06 0xe94593827d081e) (w 0x24020804300d2 0x49c0e0817f0032 0x2c9415e818103f2 0x2c6c01882a71556))) (q (q (w 0x494280871d0bba 0x49409380191646 0x35a018c0ff0e3a 0x2ec01580dd0f4a) (w 0x1776036884a8057 0xc230bc28b0571 0x5fc06b45dd8bba 0x1e9607d81268c7f)) (q (w 0x19c0df814d04f9 0x28d407f8829857a 0x212c3f780310fae 0x27ae4fb81249073) (w 0x27ce07b807300ce 0x17e250bcac70249 0x20e4018806713e6 0x3dc09349f38bba)))) (q (q (q (w 0x20e43d285f89573 0x27cc55c89f30bba 0x46419280528bbb 0x28d409347a5822a) (w 0x31458388289073 0x31c018806d024a 0xc441c81270bba 0x2c0415c45dd81fe)) (q (w 0x150454748298516 0x27ce55c85dc9073 0x3dc4f5c00913d5 0xc44f980730bba) (w 0x177612982bc8063 0x14324f9c3c9087d 0x5b40e84a358806 0x2bbe2d18aee9573))) (q (q (w 0x2c061b3836d05a1 0x2c1e00c801f03a1 0x67226ec4b909b9 0x2c14586c1d10082) (w 0x2c760be817702b2 0x28e616687b51471 0xafe0bb8175057d 0x2c8e24284c709d1)) (q (w 0x13ac27784c7092d 0x2c9e3da843c964b 0xb42594c4cb0b49 0x3d42064b2b86de) (w 0x9762d4825c965b 0x13b2597c1db09b1 0x16c43824b318992 0x1a7a40ac8150dc2)))))) (q (q (q (q (q (w 0x36a31dc63b0f02 0xf4c2ff47818fae 0x15145814b338d2e 0xf4c2fe4b038cea) (w 0x98c5818b358d02 0x2c0e15282a30ca2 0x254572801f1511 0x168c0948127074a)) (q (w 0x22643ba4b378a7e 0x110c1a48b3700ae 0x19e42fe88c50cee 0x1944581853d1186) (w 0x167c2ce82630792 0x1a0a44cc2a3054a 0x77c15d827f0afe 0x94c12685111502))) (q (q (w 0x162c17d85650aba 0x110c21f84130b26 0x137c267851c8b27 0x1841ba48c38aba) (w 0x25d446c848500e6 0x77c15d81a11186 0x15742b0824d1502 0x164c168839d126e)) (q (w 0x164e3d88443087e 0x8ac0c081a71501 0x15842b282b9057a 0x19dc1e88675038e) (w 0xa7433783c90b26 0xa8c13182a50ca2 0x230e17d84988b27 0x49c40f80c114c9)))) (q (q (q (w 0x1cc268891d138a 0xb441ba839105c6 0xaf40f681eb0e9e 0x71c3d88443087e) (w 0x2cd41ea86750cee 0x19442fe85930d02 0xa7413183c90cde 0x71e44c82a3054a)) (q (w 0xa761e783d30c0d 0xa7430883d10dbd 0x1b241ea8604853b 0x10fc17d835a8b27) (w 0xdd21adc4430f62 0x242c21e82cd059e 0x3f40a4474f94b2 0x164c369489981f2))) (q (q (w 0xc3c205429d853a 0xbd44c64593883a 0xf44305490b877e 0xf4436e491d8db2) (w 0x6bc56f49378c1e 0x2cde02081cc9607 0x37c3e388c10065 0x2a04114822b0f02)) (q (w 0x2aec3eb83c90cee 0xaf40f281df03d6 0x98c32887390572 0x71c3eb82a3054a) (w 0x230617e80328f03 0xaf440e81e503d6 0x2aec39c8443087e 0x1e043288b398fae))))) (q (q (q (q (w 0xa8c15282630792 0x1ac57341c7838e 0x2b9e59b81d08f03 0x2cde16589550efd) (w 0x143a59dc0c115c9 0x12444314b3d8a76 0x2b5e2a18ad6967f 0x18525a0c2550571)) (q (w 0x93443a800b001a 0xbd42b2487584a6 0x20ba5a1c53f077e 0xb540c5482f80ce) (w 0x9ec0cb8ac6968b 0xa7c34e4b4784f2 0x133c4e14b498cea 0x7e40f98a809697))) (q (q (w 0x7c40fb8a80969b 0x2d4620f875c969f 0x16825a9c7510885 0x16825aac56d0e7e) (w 0x12fc3a24b57897e 0xa0409b82ae8e8b 0x2d6e1ee892696b3 0x2d760ff842f0cea)) (q (w 0x2d7e05b80bb0f79 0x25ba013c02703fd 0x131c4e3496f8a8a 0x2a8e0118aa2938f) (w 0x205a4ebc5ad13ad 0x16a42414817898e 0x2b662a18ad88907 0x81239bc00d0e6d)))) (q (q (q (w 0x169c53f42058ada 0x22262d4888894ff 0x2822554c4cf1551 0x168c5874b618176) (w 0x19662668658961f 0x1cba50ec00d1439 0x150c56d472f8a86 0x292e2da8a4a95b7)) (q (w 0x2d0a45cc4b71171 0x10ac3234b4387c6 0x28162d38a048c8f 0x207a437c56f10dd) (w 0xc3c0481f89a2 0x2b862db8ae08f03 0x15f240cc3971031 0x133419b457d853e))) (q (q (w 0x225609b8894866f 0xaa4c1c5391305 0x3e44f5402b82b6 0x2cfe0ac8b3e96c7) (w 0x27ea49ec5a71279 0x16b42bf49fb8b6a 0x115622a848096cb 0x6da22bc4570a29)) (q (w 0xa7c4e744818542 0x976259825c8a2b 0x1c6a4e7c5b10871 0x1344564471b87d2) (w 0x2d9e15087309593 0x27125b4c5a70b41 0x132449c49c58a8a 0x2a9e29d8aa69273)))))))) (q (q (q (q (q (q (q (w 0x232a32cc5450cb1 0x150c40748cb8856 0x292e2168a4a901f 0x22aa437c5af10dd) (w 0x13343ad48ab885a 0x206638788188eb7 0x15f256ec00915b9 0x151419b457d8b6e)) (q (w 0xae002802a866f 0x27ea49ec5691279 0x16ac51f442d885a 0x28fe2db8b6693f7) (w 0x25e2507c531141d 0x134433c86730a6a 0xd345904b67899e 0x244a215c42b05aa))) (q (q (w 0x6450343938726 0x281e1448b649227 0x16641d483771579 0x79453c43a98b3e) (w 0x18643eb82bd0572 0x10e409d81350bfa 0x1ce40e3859f0b16 0x194403085df00da)) (q (w 0x29e61518263054a 0x72a2adc55b09d1 0x3141d2801f13b2 0xaf415d87d71116) (w 0x27660948127012a 0x4d44fd4abd8e72 0xae455086190d06 0x7ac2ef859f0fae)))) (q (q (q (w 0xa8c152865103ca 0x19f451382630e72 0x167c0f581ed0bbe 0xa943288739038e) (w 0x72a513c2a304c6 0x289c4ec49f593ea 0x98c15286510e72 0xa8c33b8a790546)) (q (w 0x2a407287a493b3 0xea2054c009052a 0x167c1948307038e 0x30433a80b30b3a) (w 0x15c40583a98546 0x7c54647a58e66 0x3141d28b67144f 0x3141d28a2694f3))) (q (q (w 0x71c1d08a789643 0x167c57e81290166 0x98c15286510f4a 0x219c33a41c78546) (w 0x2bf40938129038e 0x98c15286510f4a 0xe8459041c78546 0xa8c152865109a2)) (q (w 0x1e9613181290e66 0x294402282e1103d 0x1e9433a80c31442 0x134409481270e66) (w 0x19440e386730eea 0x71e13182a3054a 0x8a406b80b7159d 0x2aec15c83f10066))))) (q (q (q (q (w 0x28740e387d71672 0x1ce40f581df03ca 0x276415182a50ca2 0xea457e41c784c6) (w 0x71c55e877500ae 0xa8c152865104c6 0x71c55e8afd1016 0xa8c13182a50ca2)) (q (w 0xea649881ca838f 0x11023d2c261056d 0xd4433b84431032 0x7b42ef867d0b4a) (w 0xd2426881d103d6 0x7ac0f68ab090cf 0x19cc4eccabd1263 0xa94328873910ce))) (q (q (w 0x219e0e382a304c6 0xa9432889d9038d 0x276615182630e72 0x11a601184691549) (w 0x8c0948963024d 0x276433984d1068a 0xa8c152865110ce 0x2c0a433c1c70692)) (q (w 0x132c27584ed030a 0x19f415e82bb0ee6 0x18449885df069e 0x71c1a488670eea) (w 0xa9413187390ca2 0x6940ce41c78546 0x29fa151c1cd15ce 0xb5437842a5850e)))) (q (q (q (w 0x2c340e648678d8e 0x276602483a292c7 0x187246fc34b11bd 0x1144fe4a218262) (w 0x11cc50f849893fb 0x287e04d81248933 0x25e62cf859912f1 0x29fa53cc0670609)) (q (w 0x8ac2af4ab18826 0x17a41a786ba957b 0x2c0e0308128959f 0x2c360398b630fd5) (w 0x25b4005800d15c9 0x1752590c1df03ca 0x2ce6003800b001a 0x265223dcafb08f5))) (q (q (w 0xb4c0c54afb80ce 0x1b4428986d48317 0x2d9607c85cc85a7 0x2d9e146828b15bd) (w 0x9e25b5c09504f1 0xf4c4bc495b92b6 0x2db61a7848292f3 0x1c005800d029d)) (q (w 0x2dc6006814896df 0x2dce37f85130df5 0xada498c9310ce5 0x19d25bac25303ca) (w 0x28c0254b35966a 0x12e08381050142 0x25fa050c54311d1 0x1d9a051c5430706)))))) (q (q (q (q (q (w 0x10645254105899e 0x3d607a840e820f 0x24ca3b3c2891111 0x23a61e183c705e6) (w 0x24ce17d82f90ac9 0x15921e9c3d31409 0x14f424689510a42 0x5fc40e4a0584a6)) (q (w 0x13d25bbc2bd087e 0x13d6299820b0ad2 0x2de602280491241 0x2dee0e380310bfd) (w 0x183430084a513d9 0x16442d384c9004e 0x11fc2528b2e93db 0x18c2fd860d0bae))) (q (q (w 0x27b41a2849b12ae 0x166c2d384130c12 0x181421786030c16 0x21bc324860e93db) (w 0x1842597c60b0826 0x28e43068b2f0af2 0x106c20e82d10c26 0x110c0ff4b2f83fe)) (q (w 0xbfc4f6861096fb 0x2cbc5be87b305e6 0x106c168841f0bee 0x27b60ff8613083a) (w 0x27b40ff841d16a5 0x10424f6c1ff0f2a 0x18d407e8b2f92fa 0x232630288c90186)))) (q (q (q (w 0x18443008513140d 0xef42d2874f004e 0x104c4648403024a 0x184c20f85f70b22) (w 0x183c580836b05f6 0x106c16882f10f36 0x18140ff841d0ea2 0x2df44f68603085e)) (q (w 0x18140ff841d0ea2 0x1d3e4f68603085e 0xe861d080c30c69 0x18d625c84b71011) (w 0x1c005800d0bf1 0x2c00386149013 0x1c0a548c9801a 0x1c41649ed801a))) (q (q (w 0x9a25bfc00d0016 0x12fc3744269838e 0x1c841984b818986 0x14bc22489b88e43) (w 0x1d160e387449707 0x28b25c2c1c70f3d 0xa9c33647298e52 0x15c44284a2d838e)) (q (w 0x2e1e0fc85dc90a3 0x1a425c4c0590d85 0x1bb25c5c5710ade 0x14cc11a4b8d8a6e) (w 0x63c33d4b8f8416 0x16c42d04b918cda 0x3400387869727 0x4d40074b958016))))) (q (q (q (q (w 0x4c42eb4b978b9e 0xec0294b99826a 0x3a01dc11d0232 0x1c2e141198016) (w 0x24325cdc00b001a 0x131c239490d801a 0x239c474840c973b 0xbfc3cd48e98706)) (q (w 0xbe43cd42f585ea 0xc444854b9f85e2 0x142c2318097029a 0xe7426b80a30f36) (w 0x248417a82d10946 0x1034473854311d2 0x71c2e542f58706 0x99e0e382668b97))) (q (q (w 0x1b42246c48d0cc9 0x1592485c5330a72 0xd6e1f9856106b6 0x1fe17e807f0065) (w 0x1c2e482870b0d49 0x241626284bf0d7d 0xf84310842712a9 0x2e8e0f582ba9743)) (q (w 0x2e960e380310d11 0x2a125d3c0270b49 0x7c415d4a8580c2 0xb54260832a9753) (w 0x5a60b481d08657 0x2eae09380e70ee1 0x3a4280c5010249 0x2ebe0d78aac975b)))) (q (q (q (w 0x22fa4d3c16d134d 0x3a42ab4bb180c2 0x3b607687709767 0x49a3f6c0e50fd9) (w 0x12cc2e54bb580c2 0x2ee607387ae976f 0x2eb25ddc3111355 0x3dc3b84bbd851e)) (q (w 0x2f062428950977f 0xab25e1c3f30ac1 0xa0c2d68bc5838e 0x2f261b884ea978f) (w 0x2f2e0f481e30fc1 0x16825e6c0c90b49 0x2f462b68bcf838e 0x2c025e9c3610885))) (q (q (w 0x110c5eac43f084a 0x2f662e9895517af 0x282a5edc4131111 0x3844514a0b8a22) (w 0x71c09481270e92 0x1a2c5e3869c9147 0x18143f6862097bb 0x179c3b881390266)) (q (w 0x2f7e030806d00ce 0x1d2400f80450ee1 0x1812544c0951512 0x18843b8812f1576) (w 0x49c04a87ab01fa 0x1a745ee8bdf0252 0x1b3c50586cc97bb 0x1694505c4cb161e))))))) (q (q (q (q (q (q (w 0x15b45ee87c30a76 0x1a2c34e82830b5a 0x197e05b865e961f 0x1b40338ad10ee1) (w 0x4a4544812697bb 0x90430285a517ba 0x2a2633a868b178e 0xfcc23e88d70d91)) (q (w 0x13d428885610abe 0x1ae436684a50892 0x168c26584d10d9e 0x1f0c12086051512) (w 0x1b4434e8bc70476 0x13d6365868b0cea 0x2f7c09380e104cd 0x15b434586750416))) (q (q (w 0x1a7427a868b0506 0x90c5e344f58da2 0x233a544c89711af 0x2a245ef81290166) (w 0x71c2d288970486 0x116426786d11216 0x1a7433a8b0f09ea 0x290409344f58d16)) (q (w 0x1b32544cbdf119f 0x1cf43da4b0f8976 0x2f8614b87e097bf 0xaf414b82510fc1) (w 0x14dc5e84be38576 0x2a6c5f14be58d96 0x2f9e0bb87e097c7 0x7325f4c95511e5)))) (q (q (q (w 0x17745f04beb82c2 0x1f8a5f6c2bb0ee6 0xa545f047e3859e 0x8cc0d08bea97c3) (w 0xaec15e823b07f6 0x1ae425e86cc8467 0x3845ee812697d7 0x1b4c14e89ce97bb)) (q (w 0x1ae214ec6c903fe 0x11fc0ea80731172 0x193c45186cb0d9e 0x2d2c27885a90b4a) (w 0x7b436781eb0bce 0x282c34584f50ada 0x15b40f686cf0b52 0x1eaa451c4f50d16))) (q (q (w 0x188445cc0a90fd6 0x7ac34588a3050e 0x13d40f281df0fc2 0x146c12685609147) (w 0x2fc6143888897df 0x214e0b080b310a5 0x1f825eecbdd04cd 0x2c343f048b99172)) (q (w 0xa1c46781e503be 0x15b40e388b90c42 0x13d40f281df03d6 0x19d445186d10416) (w 0x1cc5f548a38d16 0x71c5f182329173 0x74446c8be6919f 0xaec15e87731172))))) (q (q (q (q (w 0x22e625888a309ea 0x25d62d1854112e9 0x6844ba8bcd0725 0xfd415d82bd0532) (w 0x13d4451877317c6 0x1b241a6829c961b 0x23c20f8116853b 0x14e46e812500a6)) (q (w 0x1ae43b880e5053a 0x184039806d0bce 0x5dc1298ae703a2 0xaec15e8be1052e) (w 0x6844ba85a4853b 0x1dcc14e89758532 0x228c58682bd0576 0x16a43834b0d89ea))) (q (q (w 0x132c26786cf0d96 0x19d40e38b0d004e 0x22e427a868b0ada 0x82c2b68bdc8e0f) (w 0xaec13f868b0da2 0x71c14e8232961b 0x242c34586d10416 0x13d44518707161a)) (q (w 0x272436742338cea 0x8cc14ec0270996 0x19d40e387071216 0x22e427a868b0ada) (w 0xaec5f189748467 0x1b22383c773057a 0x1dc409d80e500a6 0x744030806d0bce)))) (q (q (q (w 0xa5c0bb825315ce 0x181415d82bd17c2 0x236403085e680a7 0x14c3108299025a) (w 0xaec38380538c0a 0x13d411988a30ee6 0x1b3c2d48a0a8e0f 0x1a2c2b687070996)) (q (w 0x13d445182bb04fe 0x14c467868a8e0f 0x8cc45187730576 0x1b44105890b09ea) (w 0xa7434586750e0e 0x19d40e387071216 0x22e427a868b0ada 0x8ce29d87c280a7))) (q (q (w 0xb4214ecb010885 0x181227ac3ed13c2 0x19c5634707957e 0x290455d8125024e) (w 0x14c101856d038e 0x228e345869d0506 0x1c1a45cc06d0189 0x16b433a81c71146)) (q (w 0x2a24345869d0506 0x14c101856d038e 0x1c1e345869d0506 0x1f82451c56d1365) (w 0xae40f281df043a 0x270410a48cf8576 0x1c1c02988cf043e 0x8564aa843e80a7)))))) (q (q (q (q (q (w 0x1b2a383c01b1549 0x16e45ac48cf961e 0x25d63e181908b73 0x10fa222c3710889) (w 0x21424d9ca2f07d2 0xfac5804851838e 0x1dfa4f0c43f0882 0x8ec15c4a0b87de)) (q (w 0x2a2625b84da9483 0x275a029c0530da9 0x12fc3664abf83b2 0x6d41188264961b) (w 0x16b40e38a24961f 0xe644ac4a258506 0x2f0426388630aca 0x225c36586cf1026))) (q (q (w 0x2c3432d49598a92 0x2c3e0e38b0e96b3 0x204c39e84c71621 0x168239ec6cb0d9e) (w 0x14c0e3873f16b2 0x1a2c34e85ad0ada 0x2f92588c1ff0daa 0x228c36a4bcd8b5a)) (q (w 0x15b458748a3838e 0x13d412c4b0f8506 0x13b418f815d06de 0x131c5918b3f10c6) (w 0x256436788130bce 0x2c3c0ea81d903ae 0x228c48586cd031e 0x2c445ac8bcd08b2)))) (q (q (q (w 0x196c33a868b03fe 0x96634e86d500a6 0x20d41b7c32305a1 0x6c44a344f589d6) (w 0xbfc18084ef011a 0x26f45178443124e 0x7540eb85e706e2 0x59c32186cf089a)) (q (w 0x6c6366818f0daa 0x13ac4de836f145d 0x179c2638a3906e2 0x7540ec81d70d9e) (w 0x1f0c0d886cb089a 0x1a7412c865b0cea 0x6c634580530daa 0x1ed21b7c1c70369))) (q (q (w 0xd6c30244eb8836 0x225c226823b0482 0x61e0c384ee889b 0x1ecc1f98323064a) (w 0x179c1b884430882 0x7540ec81d70d9e 0xdbc0b3844c8c87 0x1524366818f0c86)) (q (w 0x1a7412c8b590362 0x1b54029865b0cea 0x71c13241b18d16 0x2d621b7c20b04b3) (w 0x16ac5aa444d80a6 0x71c0ff86d50d92 0x1b32226c44d0d16 0x15b41344643831e))))) (q (q (q (q (w 0x256624186cc9147 0x2142587c41d0f65 0x27c43654b11850e 0x2d5625c84c30d9e) (w 0x14c32d81c70b42 0x16ac0ff868b0ada 0xae25acc6d50d92 0x2f843f08bcd849a)) (q (w 0x2f765f681f903e6 0x120c06281d507e9 0x6435c8b630696 0x27c409284cd0d9e) (w 0x38436685a5024e 0x14ec33a85370d96 0x113436a86c90362 0x190c4514b5996b2))) (q (q (w 0xd444ac46438cb6 0x7cc0f886cf0bce 0x75412682530fc2 0x190c13f82bb0572) (w 0x1b54029868b16b2 0x113622686c90362 0x1b34321c1c716ad 0x7fc36485ab1216)) (q (w 0x19d4345844d0ada 0x113636a80530cb6 0x2d5e2d38b5517a1 0x91459b84570d9d) (w 0x1ab431882370c0a 0x15fc17781c70c7a 0x59c2d3856d0b02 0x2d5c5d384f1110a)))) (q (q (q (w 0x104c20e841b05a2 0x38409280b30eba 0x261411b42458da6 0x49402b80b30372) (w 0x2cc3d341b9824e 0x15c0ea8129057a 0x2452177c1bb036a 0x15b433a81c7048a)) (q (w 0x196c0d8844d0d16 0x91636a873f00a6 0x6d40b388850b49 0x1b340c78bcf004e) (w 0x91413f82bb03aa 0x71c369873f0b4e 0x1a2c36a856d0cea 0x196c0d88b5509e2))) (q (q (w 0x71c177424580a6 0x2d540b386cd031e 0x115e4f886ce85df 0x1b2c5aa8bd10b52) (w 0x1ecc22142ef85de 0x1b545d382ee8c63 0x4c04142ef8a76 0x76c06281ad0bce)) (q (w 0x1cf4094873307f6 0x2fb415d83f5057a 0x6d40dd81d500ae 0x1b340c78b55038e) (w 0x19d412282ef0a6e 0x196c345844d0362 0x71c132823100a6 0x1b340c786d50ada))))))))) (q (q (q (q (q (q (q (q (w 0x6c433a824505de 0x6d6029865b0d16 0x110422184270f65 0x9961a484828463) (w 0x7545ee86cf0462 0x9fc14382bb0c42 0x1b5412286cd036a 0x6d622681b10d16)) (q (w 0x151c5d384c3179d 0x91633a890b08b2 0x1ae41af8ab10881 0x1b4425c84c50d9e) (w 0x15b40e385a10daa 0xbbe36a85a71216 0x99c2cd80e10371 0x1b542b681c705de))) (q (q (w 0x6e6368820b1216 0x3840718b510c41 0x17440a3875481c7 0x9640c680e30b7a) (w 0x2144105863d0d5a 0x2e12071c6d10ada 0xbba0a3c20b0ada 0x51c0dc816501c6)) (q (w 0x19d4368856d048a 0x1b4c16986d50b4e 0x51e075812481c7 0xa1c52086210916) (w 0x1b540e380e304fe 0x19d4368820b1216 0x71c3cf86cc81c7 0x1b4410586d50ada)))) (q (q (q (w 0x14c32d81b50cea 0xd244ac418d8d16 0x7545ee82310d9e 0x9fc14382bb0c42) (w 0x11340da80e3031a 0x196c34586d50362 0xdc4220405380a6 0x6361cb84f481c7)) (q (w 0x2f0a0d8c35f09d9 0xda459541b584aa 0x7ec0fa87e08373 0x99e2098a4a848b) (w 0x228a177c24909f1 0x1ecc21f43698506 0x2c3c221442786ce 0x109c220444d8882))) (q (q (w 0x122e02c8480884f 0x1882068c0d10109 0x20cc37444ed8266 0x90c15644f58e76) (w 0x1bd425e86c28b37 0x174612186188b7b 0x218a31ec20308a5 0x68414d46ad8326)) (q (w 0x283a39dc27904fa 0x1c455c473d897e 0x15ac2b486f48eab 0x1e9e16a87168f3f) (w 0x20ce0d781a71645 0x1aea442c07103a5 0x12cc3604915898a 0xd2c2f74959897a))))) (q (q (q (q (w 0x1af24c2ca110bca 0x28462628a0f8986 0x1a0a520c56b0db1 0x16a436d4ab18ad6) (w 0x14e429a86789657 0x16844b28a0e96ab 0x177c12085d692cb 0x1afc45586f2941f)) (q (w 0x227c51885fc96af 0x227c48c86009463 0x180c25e860a9233 0x27b600589ec96b3) (w 0x1cda466c4c31199 0x1cc20fac1f503f6 0x256c13b41fb8486 0x264e0ec899292b7))) (q (q (w 0x1b02245c1d70915 0x177a5c2c4c50972 0xab40eb85f30486 0x12450d4bc3855e) (w 0x1a6c02c85e29437 0x18a414486fe97a3 0x2f86242856497bb 0x3b2240c1890901)) (q (w 0x1cc45ee40ed81e2 0x3408c40f1855a 0x15b43494119800e 0x16cc0fd47318dfe) (w 0x115622a84dc83f7 0x176226ec0bb1059 0x1bca5f1c137027e 0x1e9a5f2c6ff0ad6)))) (q (q (q (w 0x84413c47a78a72 0x2fae387811697cf 0x18b25f6c2910fc1 0x1f1436a45d18ba2) (w 0x1b2c29b86748f8b 0x342e74b5596aa 0xaba5f9c00b000e 0x39c4b84bf58542)) (q (w 0x1c00685cc92e3 0x39c30a4bf78016 0x13a40d7886297f3 0x131422487a697f7) (w 0x2ff640085a08f4f 0x13a25ffc51b0abd 0x67c4f64c01835e 0x3429985c69807))) (q (q (w 0x301654080070016 0x301e299852f0cf1 0x2e366038b8d0cfd 0x2e2c34a85730de9) (w 0x1b442b786cc9813 0x30362b786f89817 0x1ba4379892d0ded 0x303e0f98b6e925b)) (q (w 0x304634b85730ded 0x1a42609c22b0a11 0x15ac34c4c158ada 0x16ac37f4c178ae6) (w 0x15cc33d45b58b6a 0xd2c2414c198cda 0xee61dc86929837 0x1c860188a2d0e41)))))) (q (q (q (q (q (w 0x28b6336852d0d2d 0x2ea260ec28704d1 0x4f43524c1f851a 0x14dc3044c218c1a) (w 0x4ec2f34c238bfa 0x4ec2ec4c258c0a 0x18b25cccb990bee 0xf4436a4c278832)) (q (w 0x7f45fb4c298c26 0x309c3824c2b83e2 0x30b60fb85dc984f 0x30be30181310c3d) (w 0x3052618c1f10569 0x30343814c15982e 0x305437c479f8f3e 0x2a0c4d84c0d982e))) (q (q (w 0x305e0ed8482982b 0xf12618c2971861 0x14a43764c33882e 0x14bc3804c358a4e) (w 0x30ce1708c32986f 0x30e634c818f0df1 0x230c4e28bbb0f25 0x1264170896f082e)) (q (w 0x30d461b86ee882f 0x30d617083c49777 0x2dc6005800716e1 0x1caa61bc1b309a5) (w 0x29ca61dc2e1099a 0x12244314a738366 0x30fe0ac81f9187b 0x115625c845509b5)))) (q (q (q (w 0x136e2ff85730c15 0x118620784610821 0x1f3a48ec91d0d99 0xf443454c4181ce) (w 0x3f44744c438bfe 0x7cc60082ba988b 0x22417e80349803 0x10c03a4c478106)) (q (w 0x312e14b881a9893 0x31362f980590d89 0x1fa5c4cb890be1 0x6cc385407f8022) (w 0x123629e848c8e17 0x30aa1d0c0bd0741 0x71c1354c2b83ee 0x1d6e2a2875a84d7))) (q (q (w 0xcaa542c4cb1509 0x1344442432b885e 0x31162a18c44910b 0x10aa5b5c09716d5) (w 0x574054442b898a 0x28160ad8a048153 0x23a25bbc25116ed 0xa8438a48e98a86)) (q (w 0xa1629682848e2b 0x264a321c5730c85 0xa9c4664993898a 0x7ee15381fa919b) (w 0xb724dcc5351371 0x16c42a642dd8a8a 0x16c626281b68a9b 0x22ea627c2a10555))))) (q (q (q (q (w 0x51406548bb853e 0x51615382388197 0x11522a7c5290a9d 0x4b402544558b4e) (w 0x27262b489c88097 0x126a390c59f0e41 0x71c5c7449b89a2 0x298e17c8a62971f)) (q (w 0x264a279c4c709e5 0x71c2dc49938b6e 0x22ee2d988ba8b73 0x105a619c5451865) (w 0xb3c51e44178a8a 0x28f6439838b0722 0x17fa628c1a513d9 0x1b82629c5e10276))) (q (q (w 0x15ac3054a419482 0x15ac2f64c558c26 0x15ac3664c578bea 0x316e0ed8b6c98b3) (w 0x317630785710bfd 0x1e1a62fc0590655 0x26f41fe4c619772 0x23741ba8c638886)) (q (w 0x49c021840a98cb 0xa2c59c4c6781fa 0xa2c4864c69851a 0x1ca42204c6b851a) (w 0x31b64aa84428e53 0x31be21f83eb145d 0x2572638c34f0655 0x1a3247ec44311fa)))) (q (q (q (w 0x1b02345c68b079e 0x1c3638686eb0982 0x257637a84bb0dd9 0x230622188c101bd) (w 0x14023e0c2970f81 0x5ec20b4c7381fe 0x13344b786591866 0x30ce1c18408882f)) (q (w 0xd9c58087510f51 0x1bdc62d85f286cf 0x1af23d4c6690dfa 0x15c43494c75897a) (w 0x1a2e345869698ef 0x1b6263cc1e50579 0x9da63dc68d0ae6 0x68c6234c7d837a))) (q (q (w 0x92451f41a3839e 0x311e09d85e28493 0x31fe18880fd081d 0x23fe579813f11fd) (w 0x3206342813d0bfd 0x173a641c0f70249 0x1732642c0f701d2 0x1a8a643c1030202)) (q (w 0x311c3004c898ae6 0x32266448684988f 0x322e3c485730c29 0x1ee606d87b901ad) (w 0x17525b2c0fd16c9 0x1752646c0f701f6 0x12ec30a4c8f9772 0x10ac2f14c918b86))))))) (q (q (q (q (q (q (w 0x2bfc34d4c938d36 0x31d663a86e895ff 0x1afa19fc871067d 0x31d663a84bb0982) (w 0x325604d809d0a1d 0x325e09f813d0bad 0x2be407d81371909 0x321604880d895f3)) (q (w 0x178a64cc1370b9d 0x2f8e5f1861d026a 0x1eca64dc8f303fd 0x20645e94c9d861a) (w 0x134454648199526 0x1cc5724c9f80e2 0x10c1a24ae589a2 0x2c843df800a9943))) (q (q (w 0x2408188928f7f 0xe0607c83809127 0x328e369842f0d89 0x32965d3876702e5) (w 0x1e0c2e685cf0c2a 0x329e0ff841f0826 0x2672654ca6306e9 0x13244fc817905fe)) (q (w 0x32ae22081fe82f3 0x13613e82030099 0x1962656c3ef0885 0xb8420a8ab7029e) (w 0x32be1c288d4882b 0x31262678c49081d 0x250a658c3791389 0x21bc33d4a019402)))) (q (q (q (w 0x19a41448bf49967 0x19a62c487050c5a 0x90c3a7881d02e5 0xbf421d823b048e) (w 0x7fc20d841d05a2 0x255442f874e97eb 0x7fc2cb85890792 0x5e6538817890bf)) (q (w 0x1ea636287a90e09 0x18345ee812f1289 0xa24639869894e3 0x175a65ac27f1042) (w 0x30c5044cb78266 0x32e607280ae9413 0x18bc2fb82ef0c35 0x32ee097884285df))) (q (q (w 0x5ca5aecb5d0ce5 0x2d6c0ff4cbd974e 0x2bac2fa4cbf9956 0x32fe65f8b7c9983) (w 0x250a661c4030249 0x1102662c2cf06fe 0x33260ff8cc7921e 0x1a22665c0570e89)) (q (w 0x10bc3634ac19582 0x4bc09c85d8999b 0x277606089dc999f 0x17da668c4050685) (w 0x4e43064cb7996e 0x281c2ec4cd38bde 0x2c562c88b150bea 0xbbc411824914e1))))) (q (q (q (q (w 0x54c24c42498b3e 0x1e740a7879d0292 0xbbe58a85f28293 0x12664818ccf0561) (w 0x187a411cccd0da9 0x152538c621085e 0x10bc3614b158352 0x217c5ae4ccd8da2)) (q (w 0x2d8c062485f8596 0x335609381250032 0x22dc2734cd781fe 0x139e20985910b12) (w 0xa1c2738753122d 0x14c21786bd0d12 0xf242d2854119ae 0x1d8c3a7824705fe))) (q (q (w 0x29c46518b7d16ba 0x7fc664883d083e 0x144c42f44e7997e 0x2df441e84e7199a) (w 0x208c6518cc903fe 0x32ec41144e7997e 0xf7420f874f14e2 0x5cc5188443107a)) (q (w 0x167c27380270ec6 0x1924273ccc903fe 0x7fc0bc87648ea7 0x5e665f84e71992) (w 0x1cac24d80630931 0xb342cf858905e6 0x107c0bc84e71992 0x7fc3a7844303fe)))) (q (q (q (w 0x4e400744999462 0x494037844690bf 0x26c42018401024e 0x168c3b1883d089e) (w 0x139c66482cd03fe 0x1d8c24c84478ea6 0x22de66481ff1956 0x2a3c2dd874b0571)) (q (w 0x10140378125158e 0x27e439588810802 0x16943b1883d05e6 0x111c45b817316fa) (w 0x332416681ff0ea6 0xaf2223ccbf09ce 0x11d40e0816f02ee 0x1bc2288ba70a8e))) (q (q (w 0xbfc179872b0936 0xb3424c817316fa 0x111c65f84e71992 0xd02223c1ff0882) (w 0x139c1a0c127080a 0x7fc22182f3107a 0x92433444999992 0x333c07c841113aa)) (q (w 0x1a419e8ca705b6 0x28c424c806f00c6 0x20f40b9841f0e9e 0x111c2d184d1004e) (w 0x139c1938cc903fe 0x7fc664876302f2 0x926423879a82f3 0xb6e33a842f0ce5)))))) (q (q (q (q (q (w 0x111e301842f0c09 0xb6c029842f1581 0x6740ac8aa285b7 0x5d459f4499909e) (w 0x5d62798485173a 0x5e60ff844d02f1 0xf02273c591140d 0x5e40ff843b1986)) (q (w 0x19c56187e889e7 0x5cc48c8aea8cd3 0x211e21f81fe8ea7 0x22060ff83e1087d) (w 0x4e40638a310e31 0xe744e289968e33 0x5e21c8c3df0722 0x207a132c1dd04ca))) (q (q (w 0x31409448b7832e 0x14ec53049978e66 0xe0c4878a00940f 0x29860bc81ff173e) (w 0x7fc1b5890f146d 0x139c3144aa382f2 0x139e0ff8413083e 0x9fc5ee80eb0235)) (q (w 0x2c041908cd3128a 0x211c1f083d70ea2 0x1bf41218b7309ce 0x7fc2cf8aa30cfa) (w 0x1bfa08dca6102f2 0x280208dc11b1546 0xbc41df43b18762 0x173456e89e889cf)))) (q (q (q (w 0x3fc639884b009a 0x21e427986930186 0x22340bc890f05e2 0x151437584490cfa) (w 0x1bcc01389cd0df6 0x211a026c1ff1546 0x2dcc02683b18762 0x5e45d38aa30dfa)) (q (w 0x46c0b98027139a 0x17c4575860e809b 0x17cc57586108237 0x46c2cfca31108a) (w 0x28c457582ee90f3 0x2c0417884650e9e 0xc7420d841f121e 0x1340bc81ff0826))) (q (q (w 0x220408d42ef94c2 0x27a633f87010486 0x21160ff89f31089 0x211642288811461) (w 0x2b824f9c75d03fd 0x17cc34b862d0266 0x27cc07f80eb108a 0x28041bc8b0113d2)) (q (w 0x29840bc81ff05de 0x3f42e342ef809a 0xbbe1778cbc908b 0x4cc65a846515c5) (w 0x2c0431782f10bea 0xc7420d841f121e 0x1196341817903fe 0x184c1eb8b011981))))) (q (q (q (q (w 0x5e40ff8881087e 0x1a0c23287050486 0xbbe65e804d05de 0xed407e87e90ccd) (w 0x19fc38088830b8e 0xfea1dac88d0a86 0x119615e82bb04c2 0x165c2c4886f1259)) (q (w 0x32ca2c4c51309aa 0x104c0bc858917ea 0x1ea433485d48b13 0x2f43a783b50b12) (w 0xbc427980b30186 0x5e420d890f1602 0x7fc446804d09aa 0x5e41d882ef0a8a))) (q (q (w 0x19a43c143b585de 0x13cc22e80c30cd6 0x5e40ff890f05e2 0x22342a286f10d06) (w 0x1c0c37884490762 0x15141da87050df2 0x1340bc82ef0a86 0xd4c3a88c9a809b)) (q (w 0x136026817903fe 0x5e44878b9f14c5 0xf7c21f853f03fe 0x245a026c1ff009a) (w 0x208c20d87b5194a 0x107c0268a710c72 0xbbe0bc841303fe 0x14c217886d0d79)))) (q (q (q (w 0x106c3da891719ae 0x7fc1a486391046 0x328c177854102f2 0xa3463943b1809a) (w 0x20fa1dac7570e6e 0x28d448887e9182e 0x2c406c83b50176 0x2ddc40e874b0496)) (q (w 0x10ec2a0844f0762 0xbbc5b1890f05fa 0x2c043cc876702e6 0x208c20d87b5122e) (w 0x107c0268a710c72 0x5e40ff83490826 0xbbc4378ccc85df 0x328c41187b5122e))) (q (q (w 0x5e4209804d0c72 0x106c3c881ff0836 0xbbe0bc81ff063a 0xff405d833911f1) (w 0x1a24423883d071e 0x14c5388911085e 0x3fc07c80eb01fa 0x7fc50089f301c2)) (q (w 0x13431c82ef02f2 0x142a19cc04d1046 0x7c45943b19072 0x63c1d38885076b) (w 0x5e40ff83590312 0x1a4c314828704d2 0x103407080ff01d6 0x1734379859106fe)))))))) (q (q (q (q (q (q (q (w 0xc9c408838118fe 0xbbc1a9835905a2 0x5e40ff833906be 0x91c5f4860c874f) (w 0x7fc1af867d06a6 0x212c349445d82f2 0xe9c37d845d0a56 0x31fc1c085cd00de)) (q (w 0x1b3c19382ef1022 0xb4433e86fd009a 0xce41a9835906be 0x21e21d3c1ff02f2) (w 0x5e40ff833906c2 0x175a22ec243074e 0x13e42f0426584ca 0x3ac1328aeb199e))) (q (q (w 0x7fc1b0837f081a 0xd641a982d102f2 0x182a132c17903fe 0x90c13285ed0e32) (w 0xe9c0bc81ff06c2 0x292132c2ef0672 0xe3c1cc8a8f0702 0x2e9c423864907fa)) (q (w 0x7fc19c8359009a 0x17f2279c2ef02f2 0x28c413285df15d6 0xce41b084f302e6) (w 0x9961d3817903fe 0x7fc0bc835317d1 0x99619c826509f3 0x13e430884f30ea5)))) (q (q (q (w 0xd8413286810be6 0xe9c0bc81ff0672 0x2ccc295811a84cb 0xce41b0845d1462) (w 0x14c1d3817903fe 0x7c23a445d809a 0x119409489a3018a 0x10240758333065e)) (q (w 0xff41c784870702 0x9c5d388470a8e 0xd641af82ef009a 0x11440bc81ff0672) (w 0x46c59a859e804f 0x9c0b98a3108ba 0x7fc19c8361009a 0x46e13283a702f2))) (q (q (w 0xd4c1778953108d 0x7fc0bc833906b2 0x9c3a9411b8236 0x1a0413283a70c22) (w 0xce41b0811b0be6 0x175447d817903fe 0x5e408d82df0702 0xbbc19c8c7f03fe)) (q (w 0x17d438c83a68237 0xce40bc81ff06c2 0x13cc01342658236 0x46c309826502e6) (w 0xb7c1c0878311f6 0x31fc0ff81790236 0x49a013c2ef0672 0x3fc08dc40f0666))))) (q (q (q (q (w 0x5e419c82ef004e 0x3ac20f89f2804f 0x7fc22382db0c3e 0x9960268053085e) (w 0x7fc01387951169 0x1e540ff42db82f2 0xb6c13242ef82f2 0x29c45f8891684cb)) (q (w 0x104c20d841f0f6a 0x13431c81ff02f2 0x2e9c29d8728865f 0x1a24197843f07d2) (w 0x14c21780271046 0x7fc1328173009a 0x13466a426585b6 0xbbc08d432f81fe))) (q (q (w 0x99419780ff02f2 0x1d9c52681728237 0xb443da82fd122e 0x5e431c882314e2) (w 0x106c20987b1009a 0x9c1f9843f083e 0x9e16d81ff0236 0x4aa026c0fb0f5d)) (q (w 0x5ce061811b80de 0xdac1b2890f0429 0x7fe6678cb682f3 0x27ba132c52d0cf5) (w 0x9c2d042db804e 0xcbe48c866e85df 0xcce2d785a70dfd 0xce64ac84b70de5)))) (q (q (q (w 0xf121c0c18f0b61 0x1bf21d3c01d0032 0x1a821e2c5a70b52 0x2ff2204c66f0a6e) (w 0x150c4ee442f804e 0x1a6c09f85e4888f 0x4fc2f6445d8d76 0x13e614a8bcc89e7)) (q (w 0x182a295c0270b95 0x10d22a3c6a3027a 0x99437b4435804e 0x16260fb808c84cb) (w 0x29a22c8c0c3158d 0x13cc36c45978efe 0x181c09c85e889e7 0x12f4351459f992e))) (q (q (w 0x9c5e745a18d36 0x1a6c26086a08b63 0x18e60c788ac8b97 0x14dc334c027127d) (w 0x256419c86be8cd7 0x1d2e1b684428e33 0x19ea3a7c05b0c29 0x1d5a3a9c6e90a6e)) (q (w 0x16b43524767812e 0x118c28347918b52 0x14dc33e45078aba 0x1d0c2ee47998dd6) (w 0xccc382474384a6 0x1ea60f285dc8667 0x31e2411c0591199 0x151c36c483984a2)))))) (q (q (q (q (q (w 0x2b2c04b850e8a8f 0x1b6241fc5430786 0x2f12423c6bb097a 0x311c34f486d8502) (w 0x16cc355486f8b3e 0x178a2d9c80d0e0a 0x1342eb480d96da 0x175e09781330bf2)) (q (w 0x173c07d87af199d 0x7fa2ebc5d70bee 0x175c061812900ba 0xa8452f45d790c2) (w 0xcce1e2833290f3 0xf1625285a90af5 0x15ee26381591879 0x17a05fc0bf1451))) (q (q (w 0x1d1c44d405f82da 0x22d6074876a9103 0x10da47cca31189d 0x238c3554437804e) (w 0x65c0a547918f22 0x2446013896491c7 0x245e2da8b2b0dc1 0x2e4a28ec39d0a39)) (q (w 0x4dc36d4919804e 0x14cc380492d8c52 0x149c340493f8a5a 0x1bda4a9c93f0cfe) (w 0x1be24acc6c5097a 0x10e24b2c6c7097a 0x9c2254439804e 0x10ce01384328897)))) (q (q (q (w 0xeb21d5c0270755 0x9c19443ad804e 0xcb6013832c8653 0x24f23dbc0270f6d) (w 0x9c4e9493d804e 0x274e0138b689347 0xcc24eec02713f5 0x9c44a4331804e)) (q (w 0x273e01389ce912b 0x2eda4f4c0271419 0x9c32149ef804e 0x272601389c88c87) (w 0x252239ec0270e79 0x9c38f4949804e 0x25ee013897a8e3f 0x1c0a013c02712ed))) (q (q (w 0xd7c65649778b56 0x1ecc2a8898e93e7 0x23d24c7c35f0992 0x27cc4c0898f121e) (w 0xd7c264853f0a7a 0xc8c4e38980931f 0x26061af8cc68647 0x263c4c083ef14b9)) (q (w 0x312c27c890c9303 0x1244332498f970e 0x14f419586ec8ccb 0x1b0c2a485a50c9e) (w 0x193e22683491302 0x2e1c15d88d91219 0x16419881ed0ee6 0x16b4353864f00ae))))) (q (q (q (q (w 0x11341b885f10e06 0x11364c086c30b16 0x22c1f780130069 0x2e1c1fa81290886) (w 0x15c5c481fd06e2 0x19fc31c86948027 0x2e1c15d890d051a 0x1bd42c585870ee6)) (q (w 0x199c00984c70dda 0x4e4c0844d0996 0x124412989a10cc9 0x21a42af403582b6) (w 0x1104486824d0572 0x4c27184e103e6 0x4e22685a3006a 0x1c0a01aca331161))) (q (q (w 0x4e00986a70b5a 0x161457f845b0d41 0x16b434e444d8b0e 0x32744fc445b8daa) (w 0x13861ef84c906be 0x138e30085ad0c25 0x18e637885ad0d41 0x193e2c280b50755)) (q (w 0x6da0a2c1670289 0x26062c585871872 0x16b436380590be9 0x16b434d49a197a2) (w 0xddc1d649f38d8e 0x28bc1f4843c875b 0x157426f85a493f3 0x28bc1f4851913f2)))) (q (q (q (w 0x13ba009c0130a76 0x16b437c455d9202 0x5f44a384ee9203 0x282c48749f982b2) (w 0x2fba009c01313f7 0x1dfc4874a018a76 0x2c3c52e890e8eff 0x282e00984f10b46)) (q (w 0xb3c26f89ad1285 0x13242d18b27087a 0x1ca61ef872889bf 0x13c450584df07d2) (w 0x282e2d289ad8026 0x110c43484e50acd 0x13c415c82bd1366 0x10ec4ab4a0d8026))) (q (q (w 0x26b450685511366 0x6c0b849ad9416 0x15543bf89b28037 0x193a2aaca0b135a) (w 0x243c21e464f85aa 0x94c1268ade935b 0x2bd438381ce9417 0x162c2c381b68e0f)) (q (w 0x2fdc2d487e4836f 0x28ce129824d141b 0x295c2288ab70cb1 0x149418882e1061a) (w 0x28d65c6890b127e 0x17c2526c3a70829 0x183c1ab86fb0896 0xf9c52b86dd067e))))))) (q (q (q (q (q (q (w 0x24fc1e483df07b2 0x28d43c982e1099a 0xcda19fc90b171a 0xe9c5268a7d08a2) (w 0xb8451a8925067e 0x2e344858525099a 0x27452485c6867f 0x2f450989cb024a)) (q (w 0x242c1f38b8d0a4a 0x3042e34357927e 0x112e18281290186 0x49c06180c11089) (w 0x31242d248458252 0x223420985c701fa 0x1edc36e49cb908a 0x272c1d383c907be))) (q (q (w 0xcfc5c6852500ee 0x272e4858845127e 0x28d64cd805d0b8d 0x223442289cb0be2) (w 0x292c36148459216 0x243a19fc845067e 0xf7c221843f14c6 0x149419f86dd108b)) (q (w 0x10fa19fc93f1216 0x18ac1ef89cb883e 0x297e09e812f0dba 0x24fc48585251089) (w 0x30b44f28c04908b 0x4c42f8862b09f2 0x1a9c42286dd0276 0x183c49f833f14be)))) (q (q (q (w 0x2e3219fc90b06ae 0xcfc37d85251056 0xd641c882de867f 0xe4620f862a86af) (w 0x110a38ac1390e29 0x132c543482b831a 0x24fe1a48438908b 0x6ac4a7c4c7129d)) (q (w 0xcfc33f41ab938e 0x49407285c6867f 0x29864b88b6114bf 0x17c2538c4b905dd) (w 0x4dc315813f14c2 0xbba530c13d0c1e 0x13141774a7d867e 0x2ec5dc85c6950f))) (q (q (w 0x18ac2f88a61016e 0x4f409b813f0c1e 0x233450286ec94c3 0xae40ea81a7121a) (w 0x1c0412a83f509f2 0x3022466c33f1232 0x1c8433f88cd177a 0x199c361860f098a)) (q (w 0x15c03380690276 0x1a9c5dc83050be2 0x2dc2e348cd94c2 0x28d43d549198176) (w 0x2464307813b0be2 0x1e415d4a8f919a 0x30243344aa3822a 0xcfc551828f0e06))))) (q (q (q (q (w 0x18433384c5054e 0x19fc09385570d86 0x17c4547808f012a 0x233448c860f0276) (w 0x2462334ca610d4e 0x4d430785f11336 0x19a6334862b0262 0x2432466c1f71219)) (q (w 0x492530c2510496 0x3e451a4a8f8cd2 0x3ac31581350be2 0x19a63348a8f0252) (w 0x4a409280e51469 0x2a7c46682bc951f 0xacc08a48cd93ca 0x44c0464aa380f2))) (q (q (w 0x1a52089c37101c6 0x44c14786fb0a56 0x1dcc48687030306 0x23c2628aa30576) (w 0x18c51a86670d86 0x279419f811f00c2 0x16bc1774113919a 0x2a3c08987aa919b)) (q (w 0x1b72089c6690dba 0x3022391c6690e46 0xa5459049e5965a 0xe6c062803b160e) (w 0xd4c16f87330252 0x1f0438784d100e6 0x13e43d4890c8077 0xec63247a98f82)))) (q (q (q (w 0x32e42e3403b85f2 0xf5c033806d0642 0x1ea401d844b0ea2 0x135408986690dba) (w 0x2ba01dc7230e1e 0x1d441eb832101d6 0x1c8c38786690dba 0x278c0758aae8897)) (q (w 0x23741fe87a98736 0xbe438786690dba 0xbe622581130e46 0x3a434a87450de9) (w 0x246c1908b89015e 0x19a436e87b307d2 0x199c0ed87230e1e 0xbe408985f10076))) (q (q (w 0x28bc46e87a88077 0xec37d898f146e 0xee08986690dba 0x44e0fc89f90579) (w 0x19a436e841f0075 0x19a420f86dc8077 0x19a436e803b087e 0x71c01886948077)) (q (w 0x17c44b38b0085f3 0x183c01d862b025a 0x29f21fec6690dba 0x22c4604444b85f2) (w 0xff4387838f0896 0x17c433486dd1602 0x183c01d862b025a 0x31aa1fec6c3096e)))))) (q (q (w 0xc0428080550b12 0x249c07f899b083a 0x4b42f88c09183e 0x110c01d860f0c56) (w 0x162633486dd0882 0xff42c484b70895 0x16a438143fd8d86 0x13341d281488e47)) (q (w 0xbe438f86ed1876 0x5a0a4c4d5067e 0x5243d98319064a 0x1ccc09489bd0b12) (w 0xd845e98a931032 0x1b7439183fd00c6 0x18ac09685f10cd2 0xbc60f0076)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1121528813466951794),(11,8929093409974040535073),(13,126455112851599),(18,136127569817955574348880391086603411529738),(19,7453178230496528367648),(21,828755250638954631),(23,954875282531164297),(24,1531967),(26,8929215041255417274542),(29,8929093412725369749537),(37,136128234229114510654125435729395507666950),(38,12550545547),(41,14362820694),(47,8781690607368437637255),(62,7379494858986439647366),(63,114910240563337),(80,134156727894231),(81,133605160050823),(82,106115355795602),(84,869294244422115472),(87,8117522241875204046988),(95,1040450275608043655),(100,16040878255),(101,2028404386284037923462673126735878),(104,65591900248762061748813964),(113,132506252443793),(118,7896048723000072126550),(120,594258371686606753423436406816),(122,120959836577949),(130,15503909039),(131,4612194978516896579613),(133,954867036932235413),(134,121508115734677),(136,121508719665298),(137,8892375600151548928169),(140,810742502202146832),(141,113809789468807),(161,2170465435547780508135207559380998),(162,4353895502396998934550),(163,1286294),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,14315123789751604543522),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,876498424257900584413914808362),(180,8781442908838773768327),(183,95668787273862),(184,126455112851590),(185,118211392782471),(186,75264709154593298808848558),(188,132506252353689),(195,72846488431829688402452620),(197,7342335619424651501590),(198,8892402621749917253808),(200,8596759265629327753272),(204,102266259734699),(205,95669055742090),(206,102266125508746),(209,4827649293459813953034050209955974),(213,1121528813870252205),(216,8892402627797768069296),(218,9187586568371209511065),(219,580990743364321294),(220,132505379938449),(224,11879637135),(227,516155),(228,12483674175),(250,1085466478256726161),(253,4464621008333423632416),(255,702645114417717281),(256,8855306451275415355536),(258,562982392705753130),(266,123709823746201),(267,133053390684339),(268,133052988022930),(280,136904298856605),(281,9113786064782599307321),(290,8892294512816187121750),(292,8966158070098450612428),(300,549472143847866410),(302,563012083009781840),(304,136351858401432),(306,16643973226),(307,995357646566055968),(308,549472143847800858),(309,549471593488007194),(322,4464503913093844484121),(334,123709555376273),(337,8781717634463827353766),(338,4612231017210392829981),(351,106115489931431),(356,15052993570294320398402),(361,1089988765688963158),(364,1040448076048335047),(365,4722915988552020377655),(366,1040449725516693654),(367,123709286916303),(369,1108003719726096519),(374,1035947225669755031),(375,576527830432464958),(378,133606300901530),(380,16241279039),(386,10537255051),(401,41377110018846246344221211236064903368),(404,495439944778072078),(405,463918595744325646),(406,495439394686681102),(407,1116998270905221177),(408,11677450286),(409,16644964481),(411,8523413693780991524998),(412,131955220668495),(415,16241320050),(416,995409880751325326),(426,14563532854),(427,75264487721597473333584079),(429,1121531562246471833),(430,116562259992721),(435,9076811512392784724113),(436,562985691508981786),(439,4501523500931586908202),(441,596759038729692485308101558416),(448,32341680539510592244146190),(456,1089994819713777692),(457,9150693079674101596338),(464,118207634554904),(465,71939572733228475556675718),(466,117657945956491),(467,1108004270018519175),(468,609131486839636622279615561863),(469,531473140380385302),(470,950324398400258070),(471,72846562326917117336223944),(472,9150684072474041794738),(474,13892903047),(476,8855274904080005603375),(482,4612235521361185693788),(489,4612231017210057261081),(502,136903761952921),(506,136902151110809),(509,851282596570955932),(511,8892402596457726746766),(516,126456723071040),(522,74357461274957478961954950),(523,9150666051479267893455),(531,136904298954897),(533,3800466176182080364561),(534,4501537040870077489214),(535,74960484942359143194820670),(537,576514084792107088),(538,576514084792107040),(539,576514084792041504),(540,576514084523606048),(546,1085491220020134033),(547,133605160050835),(549,1089941486756053102),(550,569517103203547629536714440768),(551,1884387),(552,1982691),(553,544971292731129894),(554,20771641885501191638727450233615540258),(555,1094501717406253142),(557,117660630130774),(558,8265069192107898028065),(559,33248374904215516744073233),(560,1008918480274292890),(562,9150454357554413928600),(564,15637995687),(565,16040878279),(566,16510755023),(572,74357719601440901564063910),(573,609138438938087858917432672390),(576,6309281904905026920462),(577,563012083009585200),(579,14564368538),(581,4058639516323945988113),(582,1121523315305357481),(588,74658512003110437374771338),(589,114363102445743),(592,7489927593560938135594),(593,121510599155912),(596,86322065752118),(597,58337459774754462762958956),(619,1108019114164330709),(621,102264782938136),(622,7600747692134249873486),(623,9187564047624293810392),(624,9187564042676491460815),(625,105563317870616),(627,9076770979996205981897),(629,132506252452049),(630,7895909072372920229905),(633,1008885488482263073),(634,16108011631),(635,6825826766117115674646),(636,136902151151773),(640,12617998490),(643,616568497505131286281810755783),(650,4722659247085215547417),(651,1094492917286953099),(654,616568497357498781399420412104),(656,134706416525492),(661,563014832191553595),(675,1008911879848673313),(677,6825871834553210798184),(678,4464643554371925901368),(679,4722911475606074622008),(682,1121528813467476097),(683,13892796561),(685,75264524673640662379733168),(686,596758434119136660111943434392),(700,16711999695),(701,132506654736553),(702,4169256924873861890073),(712,118209513709706),(713,1013425378637856907),(715,1085491220087242909),(717,38690090632502035968614432),(719,1008889889078911009),(720,113262583472192),(728,576527830432464955),(729,16644571265),(730,16107184225),(732,436884901942657053),(733,136355885326525),(734,133054732320879),(735,3187043),(736,15089887040847405711394),(737,1035908187906162790),(738,14765154446),(739,1089951383434608754),(740,73451099055210529446862992),(741,1035941176878686272),(742,1080944184179867760),(743,702641815480746012),(744,1116978473857392668),(745,123708816728209),(746,1116972981198831736),(747,7932942210597533524001),(749,508960089509019662),(750,136902151110825),(764,684627416971264024),(778,80273610948714),(779,106115422945461),(792,136904298856652),(794,684625766025912344),(795,1116998823077904536),(796,126456723152998),(797,15033958529),(798,806210858115325990),(799,6789199049178161004692),(800,6604465837232668205078),(801,576525630670594095),(802,6826088037025628405894),(803,436896997308817433),(804,16309346511),(806,113809990819886),(807,38991658108215576318369817),(812,1040455773166624934),(815,86321931640974),(816,16712057047),(817,4353949547791886106646),(818,9187586566721338089641),(820,133048558166049),(821,37783433363963737209815095),(837,9150593984536695742522),(854,72846562326898423222362283),(899,72846562331425662349729962),(900,5030567478075590503226951418118176),(901,1080969473349263407),(902,131956832059503),(903,14832836817),(904,1695883),(905,131956831797359),(906,4722659247634904195089),(907,35667370426252419142180911),(908,16107815023),(909,1121529363223486666),(910,12886327359),(911,4722915986902954598462),(912,1425471),(914,74357719529374510963351687),(915,113813011087535),(916,9187568543527004217556),(917,8781627576767011668110),(918,33249260347934903160397866),(919,8966090515553747280019),(920,131953878589552),(922,10268819591),(923,98968060395688),(924,12886425663),(925,7084391996402779259034),(926,4722884455656503885871),(927,16644751479),(928,16644882551),(929,1121531561642565801),(931,1094477525801844870),(932,9113727496545490886798),(933,123709555286161),(934,990910129817370828),(935,657605269786771562),(936,123709622509772),(937,15436013674),(938,8781690624410935222407),(939,102266997989522),(940,6161743979463638966294),(941,1040449725315334286),(942,15101296794),(943,851266649557827642),(944,38689795687284129889910801),(945,123709018415257),(946,132506252411087),(947,102266997989527),(948,14429659278),(949,14429667481),(950,132504104689837),(951,13892968602),(952,963850593868234838),(953,12953493680),(954,78620316319790),(955,9076766473647597731975),(956,657604169670508590),(957,4722659249834732945440),(958,132504104665257),(959,132506252452056),(960,968388282986913931),(961,80273610948732),(962,864771402066083904),(963,1008886590141939808),(964,837749804301860922),(965,837755852756664378),(966,869296995013394588),(967,12953518253),(968,16107700353),(969,1040449725382910154),(970,123709890896079),(971,8117490733172097663130),(972,131956831346800),(973,133605160050886),(974,127007553347719),(975,1982587),(976,118211057508499),(977,123155705282656),(978,9150454358653925695640),(979,34760565381070958293868591),(981,1286286),(982,118210050777259),(983,10335953035),(984,15101264077),(985,136904298930380),(986,132506252378321),(987,508960090112655377),(988,55616786497414924738887814),(989,117660630048832),(990,80273610948662),(991,71938207521027039251513483),(992,106114617548957),(993,1117010368217661497),(994,14362312823),(995,1116975727226069046),(996,1117015865775882297),(997,113811198787734),(998,616568497394432799194505437393),(999,13892796555),(1000,13893066891),(1001,133605160050838),(1002,869293696008290350),(1003,12416393279),(1004,1071970522580246698),(1005,103366643761291),(1006,842253403660337206),(1007,9187586567821520969938),(1008,963869287847886934),(1009,1089994819244777677),(1010,98967590600828),(1011,123709622001783),(1012,11745312907),(1013,99517547561103),(1014,10537345171),(1015,12550611091),(1016,5030567478075590503226951418216480),(1017,12550586510),(1018,1071970524324905102),(1019,864771402401169472),(1020,968379483135492160),(1021,78624410157102),(1022,96217603424395),(1023,1035951066040360999),(1024,136352327721024),(1025,16510476463),(1026,1085473625686343855),(1027,2015343),(1028,810742502202212376),(1029,1228947),(1030,475412501027287136226008105008),(1031,1094493471136932041),(1032,1013424823445880910),(1033,9187528005075795230806),(1034,16644833409),(1035,9076883578782177681577),(1037,132504104698029),(1038,8154433764214355206280),(1039,8486434615247936536710),(1040,85766269542459),(1041,3800385093794521276433),(1042,85769021038653),(1043,927847088032440384),(1044,106115422920874),(1045,8892402623949208944816),(1046,927821796849270862),(1047,1071959527463968907),(1048,74962293218737005958398120),(1049,1121528813870096557),(1050,1085498366644265136),(1051,16107552879),(1052,106114617516185),(1053,123156980162656),(1054,15101296841),(1055,8966135552100313743546),(1056,102266461053066),(1057,4611978786491785805853),(1058,1085463729074946190),(1059,123159127646304),(1060,1121520017039106255),(1061,1532046),(1062,8929093429219252453522),(1063,9113529338161618075786),(1064,517946946456313882),(1065,6161892629037869097010),(1066,35667111987164711735386134),(1067,12617998514),(1068,1532054),(1069,14429937817),(1070,11208343687),(1071,44131105699797613446176793),(1072,14429937811),(1073,1085498367650693292),(1074,8892402601955956195497),(1075,1035941172315086919),(1076,134706416558269),(1077,74962293218733703799603368),(1078,4722659249284775673885),(1079,1008911879848984609),(1080,132505379938511),(1081,115462546604170),(1082,1121502422503882858),(1083,11476877451),(1084,4722875425365692899360),(1085,9076870067985174356103),(1086,1117028512710705267),(1087,14161174670),(1088,8965959888621007880326),(1089,135804115370086),(1090,932341341542989959),(1091,37783433413511580656353362),(1092,563012083009683516),(1093,14429921343),(1094,1761427),(1095,5050929130655156665074382561460424),(1096,128108205899977),(1097,1089988771125354635),(1098,563003285641371677),(1099,135797739929686),(1100,11208450182),(1101,842270998531358858),(1102,8781587041617827709063),(1103,1116976274834137143),(1104,12550815914),(1105,562982942729912346),(1106,10335936647),(1107,1089992620221554834),(1108,1116998267818156087),(1109,508960090113040416),(1110,33249260347934903093248014),(1111,75264709154593298808848550),(1112,14765670587),(1113,13892763783),(1114,118210050629785),(1115,69520872422157040416284806),(1116,7895994677055496274063),(1117,544971292731113504),(1118,1071952928111419431),(1119,12550643854),(1120,557138306461838821665126088838),(1121,1117024664621293736),(1122,1112442440247590937),(1123,34156212967058508525740046),(1124,98967590600810),(1125,436896998114123801),(1126,4501550554418812665918),(1127,126458199400534),(1128,12550643862),(1129,5571448169104933314598),(1130,120960373448851),(1131,4612230989720387510304),(1132,1071960626908471438),(1133,1071952929991499918),(1134,1117016417008984216),(1135,4722875442959758254112),(1136,9113529338161618182286),(1137,842269349062525062),(1138,14832722062),(1139,14094540954),(1140,133605092442262),(1141,12013748371),(1142,6973445756352802979872),(1143,8929021365024385925136),(1144,35666521691354353029759001),(1145,15101264079),(1146,1085491220020134095),(1147,113809252540462),(1148,74959009202801906993725487),(1149,13892788359),(1150,68009751991583457846370444),(1151,7084337934513203847201),(1152,8657911873),(1153,1080959577744744497),(1154,13825335343),(1155,1108019114164265114),(1156,10403078286),(1157,133055269232695),(1158,1089970077414260850),(1159,15101305032),(1160,69520835262927376312942639),(1161,1108003719927160967),(1162,1008919573678522415),(1163,16107962497),(1164,1089955232597753970),(1165,1121520016837714127),(1166,1008923974476578905),(1167,132506252443855),(1168,133605092835482),(1169,4722803379867624931353),(1170,1040449725315760270),(1171,123709890961608),(1172,7084252354570109820987),(1173,869297544030929050),(1174,8855446047466539458593),(1175,316949224417054773988259455001),(1176,7600927850414941544502),(1177,1121531561172869304),(1178,114363102478511),(1179,8929233021562488823895),(1180,1085485721589465289),(1181,123709823754385),(1182,563016481593212990),(1183,941322697374892064),(1184,9076870067984033980582),(1185,120960373604556),(1186,4464404833902378024992),(1187,15906611372),(1188,4501537040870949789758),(1189,963853893275631759),(1190,563012083009732682),(1191,1121528813870252208),(1192,1121530463204991160),(1193,16644980855),(1194,123709622419609),(1195,1085498367651061968),(1196,136353267253359),(1197,846779546229653676),(1198,133056342933615),(1199,1040449725517127830),(1200,14765670547),(1201,8781487945385206186150),(1202,13825441903),(1204,1071971074416623761),(1205,13892763793),(1206,869293696008708231),(1207,1044962122311327951),(1208,86321730297995),(1209,4888650045273050147465160106459206),(1210,5030614526448536727981267302121558),(1211,133049564938337),(1212,36573806464478319221088278),(1213,4722929486155286315037),(1214,13624361099),(1215,1108004270019068039),(1216,6862769827944826527758),(1217,4722911482202070376473),(1218,1080977169931051089),(1219,128106058088617),(1220,1112521613071884457),(1221,132506252411089),(1222,74357424381469331744735432),(1224,75264709159087551580479672),(1225,4169450602749730758703),(1226,1163403),(1227,117657945882758),(1228,1121520017039089872),(1229,1187979),(1230,1085498367650955467),(1231,8117544759873340907660),(1232,7600923328670285029391),(1233,4722915982503162921015),(1234,609138438975003871660796985550),(1235,74357719596934552620490887),(1236,1121530463808970968),(1237,116009685147786),(1238,123709555343560),(1239,13825335350),(1240,9150693079674101858514),(1241,136905372737756),(1242,9187586568370404130969),(1243,115462278439051),(1244,3948071662766516789327),(1245,118210050777223),(1247,106115422896285),(1248,1466515),(1249,16309403879),(1250,1040450275608510671),(1251,1121528814205984976),(1252,4612217506412920422462),(1253,15101264029),(1254,16309403863),(1255,544988887132012576),(1256,13892821137),(1257,4612235524110300332094),(1258,116011027513491),(1259,562985691509030944),(1260,589328979830607654717857292422),(1261,16510673103),(1262,563003285104230429),(1263,38689795484596856615600145),(1264,123709823328401),(1265,120956816359563),(1266,1089992070196863099),(1267,95669055742095),(1268,436899747295928349),(1269,13825687699),(1270,98967590625448),(1271,563014832191529019),(1272,16309428455),(1273,113262583619662),(1274,792729753094520974),(1275,927826195768303754),(1276,8892375600151548862633),(1277,136905372737757),(1278,8781442908837834277003),(1279,1040449725382910157),(1280,1121529912375124149),(1281,1121529912979284173),(1282,1121529363625943209),(1283,9187591041181961060522),(1284,14429593735),(1285,75264413790486196592697516),(1286,1080962878159519873),(1287,684626312560058384),(1288,126457662529583),(1289,1108004270019068057),(1290,132504104698001),(1291,98416626581638),(1292,56220806572727744059539488),(1293,130305953980587),(1294,837768498281513023),(1295,12013715603),(1296,7084252339176946802713),(1297,14765605051),(1298,833234654902837280),(1299,71937949244078813296541831),(1300,1040450275608019079),(1301,1089973925570625682),(1302,136351925067834),(1303,132506252443860),(1304,136349642924089),(1305,9187559518733214253185),(1307,132506252443863),(1308,132506655137993),(1309,133605764030665),(1310,8929188015255713890442),(1311,508942495779250208),(1312,15033393248),(1313,16712057063),(1314,14832697501),(1315,132504104665233),(1316,127008090284167),(1317,508960090381475872),(1318,74357461274957478961995914),(1319,16712081639),(1320,130855776862347),(1321,111064097464474),(1322,1121528814004502732),(1323,136903762043084),(1324,9187586567272167874776),(1325,9187568552323835470040),(1326,9187586567272771813577),(1327,8928931279289554354290),(1328,8929093428119875035250),(1329,1121531563387527369),(1330,94018647244934),(1331,134706416484541),(1332,123709890822301),(1333,16712098030),(1334,74357904041835846471565366),(1335,103916332540050),(1336,4722915986902954262575),(1337,1108017465165201455),(1338,14094516411),(1339,851283146058317978),(1340,11745337483),(1341,103366643761309),(1342,8928800659505587011646),(1343,563016481593065532),(1344,98967590600758),(1345,1108019114164297941),(1346,132502896590993),(1347,4722915986900672561199),(1348,4722875449006535335984),(1349,10268860558),(1350,8781487944834846146698),(1352,102814740168758),(1353,123709823770769),(1354,106114684625049),(1355,106114214731921),(1356,106115490029721),(1357,106115020071065),(1358,1094478076094660755),(1359,106115221594269),(1360,869298643206905910),(1362,128108541042822),(1363,1121529913046163637),(1364,1040428282691272873),(1365,869298644482064438),(1366,8781496958631842013354),(1367,66498447057536491931697290),(1368,8255266870),(1369,869296444452053046),(1370,837768498281513018),(1371,9076770979995400331402),(1372,8781690607368437612679),(1373,11745304711),(1374,9187586561771723751605),(1375,4612194960923368480800),(1378,8265109701964690702432),(1379,98416425255046),(1380,69520872417653441661354118),(1381,9076892583233458749586),(1382,8781487944834846253198),(1383,8265069165717538734161),(1384,1253523),(1385,6494042137350315819142),(1386,609139950058419345058776113286),(1387,133605831139506),(1388,133605831139509),(1389,1094498968694898834),(1390,1089973925906169995),(1391,8781460923787441963176),(1394,932341339932147846),(1395,1071953480082833547),(1396,8781496958631842013357),(1398,1076481271315136687),(1399,9150679566676196270258),(1400,12617998506),(1401,864787345521631296),(1403,1085463729074913426),(1404,7084391982655930638369),(1405,1433739),(1406,837765747757408319),(1407,8486466157489234174016),(1408,123709286916241),(1409,11745280145),(1410,1071958427885191337),(1411,1071953480082710663),(1412,8781492448434943377550),(1413,1008891537675518010),(1414,117655193960495),(1415,136904298963161),(1416,4612203964823819755546),(1417,16510673071),(1418,918831641232777354),(1419,14429692051),(1420,837754752641056826),(1421,117659421818943),(1422,1071958978312134825),(1423,16175194339),(1425,1121528814205984944),(1426,74962293209714411527602344),(1427,1085491220020134100),(1428,16510754991),(1431,14094123147),(1432,1085495067505451184),(1435,132506252288153),(1436,1116991675178483832),(1437,71939019155235088450535558),(1438,1121529913046352050),(1439,1121528814339752105),(1440,136902151209113),(1441,1121514518809747640),(1442,35667112144808293027143702),(1443,6936818041062713122950),(1444,117660629778495),(1445,16309346479),(1446,1085473625149415478),(1447,869293696008462390),(1448,15100780698),(1449,123709488234700),(1450,15436791927),(1451,8855364955184449650720),(1452,113259899117592),(1453,123709890961623),(1455,84122774093878),(1456,10268844167),(1457,1687699),(1458,131951798304880),(1459,71938207561566033504755880),(1461,103366643605651),(1462,4612194984014454849553),(1463,124806650757288),(1464,98967590600871),(1466,1121502422705234089),(1467,1013428676367556761),(1468,133605092581515),(1469,10201063448),(1471,927840490828922958),(1472,15435948079),(1473,4243233079294843084879),(1474,131955220668463),(1475,136905372475561),(1477,12483256435),(1478,16242229367),(1479,517946396499173398),(1480,102258205646891),(1482,1008905284121591904),(1483,47153494062834282639663137),(1484,702645114417979425),(1485,1035926881885814886),(1487,133605092892873),(1488,8302030247994227081244),(1489,106115489980561),(1490,13825065023),(1492,106115489964177),(1493,7895913608963064643670),(1494,12617998493),(1495,71939830866031273309479082),(1496,102816082534545),(1497,113812004118673),(1498,11745312913),(1500,10537279627),(1501,136355684073591),(1502,12953542813),(1503,7896048721899419648086),(1504,1121530463808970936),(1505,614061785537713993934566711328),(1507,562985691509096480),(1508,8892402629996791070865),(1509,8892294512816187367510),(1510,136902151209141),(1513,123709555335313),(1514,1013428677441200273),(1515,123709554925713),(1516,123705595469969),(1517,995364244709793852),(1519,9187573055923462873297),(1520,9187586566722344911032),(1521,864776900026572833),(1522,16107135088),(1523,1094478076094881946),(1525,8006828266634064593036),(1526,64684505060910222651138134),(1528,4612194984015327354909),(1529,810742502202245148),(1531,1080962878159519856),(1532,707150363447312490),(1533,1085498367650799792),(1535,9187586567821923385525),(1536,1085498367650832557),(1537,98967926169768),(1539,15436013683),(1540,16241868923),(1541,133055269265494),(1542,1523835),(1543,8892353066758370107560),(1544,136351925100664),(1545,9076892583232049422514),(1546,9150693079674101899474),(1548,12483256374),(1549,4612194984015663063088),(1550,4612235490020338933786),(1551,106115422855313),(1552,8855301930079440609313),(1553,126454038716440),(1554,7895891089862395871265),(1555,1116978477548707933),(1556,963853891463290969),(1557,869293696008462448),(1558,136902151053457),(1559,7600761203479598972961),(1560,869295894763380881),(1561,133605428486346),(1562,9076838534540707881110),(1563,1080995317645164591),(1564,102262903267371),(1565,8523373161384681005198),(1567,1085498367583723689),(1568,13892821131),(1569,7896044216647773003834),(1570,133605092409483),(1573,132504104575133),(1574,9150512881256066572303),(1576,130304208887976),(1577,6862873421734660751393),(1578,10201554968),(1579,9664684048),(1580,117656133787734),(1581,4612194984014454841361),(1582,1089973374606598168),(1583,3800421136337515962385),(1584,8264848490437457002592),(1585,9150598488137800417432),(1587,14765670539),(1588,9150454359204419666040),(1589,8929093430319905046642),(1590,123709018439833),(1591,132506252443801),(1592,4169428079254035374094),(1593,1540283),(1594,15436726383),(1595,1080966173405634672),(1597,123157785567328),(1598,6936818042713524265127),(1599,14765645963),(1600,7084387477404552478753),(1601,12550586515),(1602,7969691581907475783816),(1603,1080966725309087856),(1604,105565599522880),(1605,837749804301860987),(1606,1116995522328051832),(1607,9150292205975515480184),(1608,1035908187906162799),(1609,510089329938044392780948045871),(1610,1108019114163789971),(1612,47153494035810483368894497),(1615,7637789812264853913735),(1616,8781587041621317828747),(1620,616568497431330787092791394448),(1623,120960708993171),(1624,1040450275608535247),(1633,14832787606),(1634,133605428469966),(1635,15101198536),(1637,644073574545883183),(1640,8781645588966497542286),(1641,8855121781696299016225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e15e81850225 0x44c48681ad11f9 0xdc40718a150ee6 0x17c400b86fb03fa) (w 0x183c01d862b025a 0x331a00bc6690dba 0x5c33486dd166e 0x36c05d88c08077)) (q (w 0xc9603388448293 0x19a436e81790075 0x2334380403b802e 0xcfc01d86fb04aa) (w 0xbba0bcc0170fae 0xcfc36183fd896e 0x95438085af0fae 0x162601d86fb002e))) (q (q (w 0xd4c2e389551909 0x5c03f858911f6 0x1b740948125007e 0x5646358c090cd2) (w 0xcc449a86c286a7 0x128c0bc84b9096e 0x1b7422187630882 0x1f5c01d86fb0cd2)) (q (w 0x31ac6048353002e 0x43406c417982b2 0x120c37a410d887e 0xd2437d870306a7) (w 0x331a2c4c03b03aa 0x5e415d85890ec6 0x5e600b86690dba 0x12dc19887fb0f7d)))) (q (q (q (w 0x5640ae84b10972 0x1bb63cf82ee8b13 0x16bc0bc89190b12 0xcfc3eb82550e02) (w 0x1e3c01d86fb002e 0x162625982ee82f3 0xbe419f879f0dea 0x1c0401d86fb0b5e)) (q (w 0x44404081488077 0x10fc2218b77103a 0xaf405b803b07e6 0x5c0bc8a610572) (w 0x207201dc6690dba 0x10fc2218b7700fe 0x35c008807c8103 0x35a088c90d0452))) (q (q (w 0x4440ad817f0216 0x49404083f107d6 0xaf415c803b0252 0x19a436e817914c2) (w 0x4cc1c84017802e 0x5c35386690dba 0x2064cd803b8be2 0x20448c880b0b8d)) (q (w 0x27f201dc03b16c2 0x278436e40818012 0x267a085c03b0cd2 0x17c4099862b0642) (w 0xec21f89550216 0x5c35386690dba 0xec33486dd0882 0x17c4099862b01d6))))) (q (q (q (q (w 0xee00b86a70216 0xa8434a8bb10ccd 0x144257410b838e 0xc0417f808d09de) (w 0xdc4071859714d2 0x16b417741118ba6 0x42c19f84b10e06 0x4e42f8812f0c56)) (q (w 0x5c353803b0c1e 0x18ac0858a7c8293 0x183c09c85f1025e 0x5c35385ad0076) (w 0x13144b486c282f3 0x2c043a582f302f2 0x19a436e842514d2 0x4bc31581390be2))) (q (q (w 0x5c353803b0c1e 0x12e40bc43eb8292 0x1b741f580e30df6 0x183c09c85f10cd2) (w 0x1c0c00b86a70076 0x25451385c682f3 0x1845818bb1176a 0x42c0a481790662)) (q (w 0x4e42f8812f0c56 0x5c353803b0c1e 0x183c09783908217 0x1b7400b86a70076) (w 0x39c08b41498cd2 0x27940854179809e 0x2c041cd838f02f2 0x18ac5eb81490882)))) (q (q (q (w 0x183c09c812f0be2 0x1b7400b86a70076 0xa844a440178cd2 0xf042a282ea8077) (w 0x2574177410b9426 0x5e614488788293 0x27da01dc4b90075 0x112425042eb8202)) (q (w 0x71c01886848723 0x10962678a4287d7 0x65c58488db0015 0x12be02188928943) (w 0xcb21e8c3d11155 0xd244e7432d860e 0x69c0d6808c8cd3 0x28bc18c83228e47))) (q (q (w 0xfa41f783df0992 0x1e442d987b306ca 0x13c438d43238c76 0x1e442d980130e37) (w 0xd44c047338c76 0x38c2fa89a103ae 0x13c42c584cb0662 0x128c35583e90026)) (q (w 0xf7c3c8873307de 0x25cc191863b0b66 0x161c2c286f90892 0x271c43386f10026) (w 0x1ecc1b287330636 0x16cc1ef845b0f22 0xe2a01ac3230c76 0x2d4331431b90fe)))))) (q (q (q (q (q (w 0x3f454681610cde 0x161451186850816 0x11f422643238b5a 0x132c18d8323133a) (w 0x13c402b89a10caa 0x138c1ef845b07d2 0xfbc48780e307e6 0x1a8422487b306ca)) (q (w 0x4c01a85ad0d46 0xc6e31d85b30f22 0x4c38d85870659 0x2bfc18d879113e6) (w 0x16b431d85b307be 0x14f44d24035806a 0xf7c01a8485098e 0x1e4400984f108a2))) (q (q (w 0x1ecc3f1863b0b66 0x1e4400984f107be 0x23d201ac63b0b66 0xd41af84c912ae) (w 0x243a18dc63b0f22 0x1e4447a831b091e 0xc6e01a863b0b66 0x2e0c191c9010d45)) (q (w 0x27cc22d895708fa 0x10f452d86390636 0xd431d801309e2 0x10fa196c5b30f22) (w 0xcb41b58035121e 0x137a196c63b0f22 0x168c01a84f114b2 0x16cc3c88013065a)))) (q (q (q (w 0x11f44dc438b8c76 0x18e419184490716 0xc6c4f9832d098e 0x16cc3c8801308b6) (w 0x1f3421e431b8c76 0x131c4c6890f164e 0x29742d2853f0992 0xc6c00984f10a7e)) (q (w 0x18ec3c885b3006a 0xc03589d8806b 0x224a18dc199033a 0xcba191c19b0092) (w 0xa04428432d9462 0xe2e5808440865f 0xbba0ccc3230331 0x15c41774323806a))) (q (q (w 0x78c5744449838e 0x31d4177444d8996 0x123e2d486c688b7 0xbba26fc5a905dd) (w 0xdb448744e38e7e 0xa44276869c8b5b 0x2a6430244ed8516 0x16ce099812d0d3a)) (q (w 0x1b241b8811301c5 0x188412886050262 0x1dcc15e828f0fc2 0x14c0fe8c1f142a) (w 0x1b2408886208c73 0x18e434e813d025e 0x2ee43f787708223 0x1343b8463b96c2))))) (q (q (q (q (w 0x181402987ef16c2 0x2eb2088c111009b 0x14c08882450522 0x4f431d86048223) (w 0x4bc02642458d92 0x1a740888621009b 0xa2c63941118c72 0x16b446a429180a6)) (q (w 0x1543b8808d0132 0x49c09287af00ba 0x1b242ee88dd0306 0xaec14786210262) (w 0x7dc15e82510c0a 0x14c60f82910fc2 0x1dc402e80828c73 0x18e407d80f700aa))) (q (q (w 0x181409886c911ba 0xa3c12881830c42 0x7dc2ee82bb057a 0x14c60f82910fc2) (w 0x60c026869c8307 0x196c13f88f8809b 0x1ecc0ec877116d6 0x174c5eb865b00ba)) (q (w 0x2f6445f87af11a2 0xd408886cf1762 0x18840c1869d00a6 0x13431080e9009a) (w 0x134310824500a6 0x1360c180530d3a 0x4d4310865f1755 0x1343648c250bce)))) (q (q (q (w 0x60e147827a8223 0x1dc401f804100a6 0x4d431087ed0222 0x30942f3813f0d3a) (w 0x14a088c04d0d92 0x44405d812501d2 0x1b2409a8c250c42 0x14a088c04d0bce)) (q (w 0x91605d812501fe 0x14c07488a5117d 0x914302812d0c42 0x1882122c04d0bce) (w 0x1814601812d14f6 0x1342f38255049a 0xaec15c817d00a6 0x1fbc3ed87708523))) (q (q (w 0x18dc6018053048a 0xa4415d82b902fa 0x49405480c48523 0x92c2d9862101da) (w 0x1342f382b90522 0x1b32054c053048a 0x49c03486b916da 0x7540fc80fb0d9e)) (q (w 0x18143f78a950ee2 0x18843f086d5025a 0x2a414784ed051a 0x91402685e700a6) (w 0x2cdc5348c6e8153 0x2e8406789e28523 0x1fbc09287711396 0x4cc302862101da))))))) (q (q (q (q (q (q (w 0x2a4029869d0272 0x1342f38111048a 0x42400c80d8809b 0x2a6014808d0116) (w 0x2faa076c29317d9 0xe7c058407b80f6 0x1b3429c867a8163 0x4461118abc8213)) (q (w 0x14a122c4a50da9 0x134476439f8a02 0xe7a276c5990b0a 0xe7e02984ed01fe) (w 0x11f4409824509b1 0xa340ef8aac89b3 0x9345ff44ed8326 0x144425284aa8a03))) (q (q (w 0x1614129855f0f8a 0x1cfc4f886cf0b1a 0x242c292839f0d3a 0x179a255cb550cea) (w 0x1f841228c1f0ec2 0x1b3c26686b90956 0x149428089f10b4a 0x1cfc5aa85950b0a)) (q (w 0x1a7402986751216 0xa343f04245873e 0x1364122439f8516 0x14dc39f85950b0a) (w 0x1a72122c6cd0cea 0x27c436781d90bba 0x19d448585990662 0x2d5439f824503aa)))) (q (q (q (w 0x19d44858b551696 0x242c5a58b548957 0x307c34e44d98cea 0x9140ed85e703b2) (w 0x166402984d90662 0x242c5aa87e108ae 0x256a22bc4ab0cea 0x8440ae88130222)) (q (w 0xe7c12682b68b67 0x115c2d981d90d3a 0x75425584d90662 0x1cfc4858537048a) (w 0x19d402985250b32 0x115e2b582ee848b 0xbba255c56b09bd 0x2d2417744d9848a))) (q (q (w 0x6c0e644df848a 0x15c425401b839e 0xd1418682d88b67 0x86216cc35d0686) (w 0xfc43a545e7813e 0x136658d84d887e3 0x14a31cc16d1109 0x20f4168463b8062)) (q (w 0x198e549893b198a 0x24ba255c4b30955 0x18ec177471b8b5e 0x12cc36a85a90ad6) (w 0x11d231dc2450d9a 0x1cce0e88b31066a 0x1f845e5848902d6 0x233c17747458996))))) (q (q (q (q (w 0x2d2401a82450ec3 0x9d407d8bbe8ec7 0x44410e8863037a 0x73a0dec4cb02ba) (w 0x1d144a78193066a 0x116444b84711796 0xcd636984850996 0x25444d489a5037a)) (q (w 0x225c23984710046 0x1b4c24284cb08b2 0x297419a888e8047 0x1b4c2658559044e) (w 0x218a0dec459112e 0x574115822118fa 0x8c0de8be10a42 0x116444b847300a6))) (q (q (w 0x1b3c36984850996 0x1c2434e40238c76 0x13a45d78862837b 0x22ec34e42218996) (w 0x19d402681d503da 0x25d2113c63b0d9e 0x2ab45548221073e 0x132c0298245044e)) (q (w 0x169c2a4863b0d9e 0x152c40243358daa 0x1f0c4214471873e 0x11ce2a4804d0d3a) (w 0x1cc0e8846713b5 0x218c31d86cf0996 0x64c31d86cf0996 0x11c426f446780a6)))) (q (q (q (w 0x11f423386b9097a 0x64c113857b10c6 0x169c16986cd066a 0x132c02982450046) (w 0x302c36a863b0d9e 0x64c0c888628047 0x7b436a85a70996 0x1c1c0ac88628323)) (q (w 0x89e0f684cb0036 0x21ac1238a950c09 0x7b411381930322 0x132c02982450cea) (w 0x6462a4863b0d9e 0x1b542d388cf09bd 0x8c6058191044f 0xb4e59f801a8323))) (q (q (w 0xcd60118c0b0ec5 0x2cfc505839f056d 0xb4c0f684cb0326 0x1b4c19a846783da) (w 0x1b3c26580530322 0x14a0c8c0230c76 0x18ec36784cb08ce 0x1b5428986d30ec6)) (q (w 0x1b4460580230322 0x91c2a6402388a2 0xcd612189448323 0x196c586802309b1) (w 0xd12011cc0b0046 0x12fc17744678382 0x1b4c2aa86c888e3 0x136601a85a70b56)))))) (q (q (q (q (q (w 0x18ec36780230daa 0x13424887f08047 0x18ec36786d509b2 0x15ac23844df8d3a) (w 0x1b5402688428a43 0x152607686210d3a 0xf241f9897b0d91 0x90411985610c0a)) (q (w 0x18842a4823b0f86 0x13434e84df01da 0x1b5426c80230cea 0x9fc029863b0d9e) (w 0x1b3c0fc89868467 0x14c119839f0c76 0x91424487608467 0x15ac31d86cf09b2))) (q (q (w 0xc411944df8daa 0x148432d423380a6 0x148436645499636 0x3b423986208a97) (w 0x204c24486d3073e 0x18ec36780530d96 0x9142a540ed8daa 0x18ec36786d509b2)) (q (w 0x1f8426f86cc873f 0x132c5e587070326 0x18ec367839f0662 0x1164119822b00a6) (w 0x3b6029803101da 0x282c119cb4b10d5 0x2014265844d030a 0x1b3c5a48b1b03da)))) (q (q (q (w 0x3b402980230c76 0x137e62c82ee88e7 0x8ca2a5c473073d 0x152c19884cb089a) (w 0x14c31d86cf0046 0x89a119c47301da 0x122436980ed100a 0x8cc0c2863b0d9e)) (q (w 0x136426182ee844f 0x11cc31d86cf0daa 0x1b2c113865b048a 0x8cc31d86cf0912) (w 0x2a9a113c6d518b2 0x11343f08233889e 0x1244242854b0662 0x8c31d86cf044e))) (q (q (w 0x3b623980ed00a6 0x137a113c2331795 0x204c113865b0986 0x13640118245090a) (w 0x3b423980530daa 0x1cb2119c63b0d9e 0x7b40de444d8986 0x754119854b0662)) (q (w 0x1364026847301da 0x3b631d86cf0daa 0x8a0dec8bb0da5 0x89c0de42339696) (w 0x1340f6869d0466 0x8c31d86cf0cea 0x13642a481d500a6 0x91436a863b0d9e))))) (q (q (q (q (w 0xa9c1cf40238d9a 0x304c4ad41bd8cea 0x8440ae85a3163e 0x132c3568220844f) (w 0x8c31d86cf01da 0x8e02981bd0cb6 0x3b634085a70d05 0x6f60e380310cd9)) (q (w 0x19ec33f80ed0e79 0x194401885410a7a 0xf3416442218046 0xe0c10c42338796) (w 0x15141104245870a 0x149417781c70cda 0x19fc2b7853d01da 0x1dd425f80730a82))) (q (q (w 0x19ec18c8313064e 0x10144be85a511ca 0xae40be8c028443 0x16ac4bd417d8576) (w 0x1a0a189c6830593 0xa0c134439f8b56 0x30456e87bc8797 0x1d221e6c5430186)) (q (w 0x10160cb8add0a82 0x14ec1d885bb1161 0xe8c25d839088e7 0x9f40c485a30cf2) (w 0x264239867f0ade 0xf345a38ac70f7a 0x1f2c03984050cf6 0x8843fa43919522)))) (q (q (q (w 0xe4445883a38b46 0x1f2c20287bd0132 0x2a321c8c0731522 0x7c03985a301fe) (w 0x1cc094876f0006 0x207c23781d2879b 0x1fa2202c0730b46 0x1cc2028499008a)) (q (w 0x5c2022c3cd0722 0x56444c85c50746 0x1240ce87bd151a 0x1cc2d18045068e) (w 0x17120b8c3cd0722 0xc442d187bd0442 0x1141a38171103e 0x1161e680730b46))) (q (q (w 0x21ca0b8c0f90f79 0x11400480f910fe 0xe464ca87bc8443 0x3fc50c42218442) (w 0x49c01a866f025e 0x2c1c0ea80bb0bfa 0xe8e2d186190442 0x19f433d84830d05)) (q (w 0x7541d181ed1262 0x88402285a3160e 0xaa419142218252 0x1b403381708747) (w 0x130417743cd8442 0xf3402289ea880b 0x88403680670f7a 0x45e19081168443)))))))) (q (q (q (q (q (q (q (w 0x8821e6caaf0882 0x88611080eb16a2 0x19f2237c39f0871 0x2c1c46281ef11be) (w 0x18643de85fd0262 0x4a43d5809516be 0x168c0308bb51336 0x19dc1cf80450ce6)) (q (w 0xd3423744738442 0x88433b84730bbe 0x1eaa022c0450ce6 0x18645688abb0ef2) (w 0x6cc09d81350bfa 0xe42237c2210cee 0x17f45688abb0ef2 0x177c2378045118a))) (q (q (w 0x88433b81b308e6 0x8861a08440808b 0x1334094844305da 0xbb41db822085db) (w 0x128a110c4430252 0xd0c1a282ed85e6 0x1104176844285e7 0xcca176c343068a)) (q (w 0x110c1a0c90f07de 0x1e3c01a43438882 0x1b6c1a483428723 0x1a5c12186848687) (w 0x27841f8892688df 0xe0c5c6447397a6 0x13940248ad28923 0x25bc49282e1102e)))) (q (q (q (w 0x19c00185450f02 0x136629e8be08933 0x9e426fc5bb0819 0x13ee29d84fd09f6) (w 0x208a27ec1af128d 0x13ec1d8454983ae 0xbba1d8c1010712 0x4c380454b8b7a)) (q (w 0x15be2d485a70df6 0x22c046803900a9 0x4044ea887280ab 0x151461a408b8012) (w 0x636387818c8c0b 0xae2310c1e30e6d 0x120a31dc12704de 0x15a4307465b83b2))) (q (q (w 0x14c419f46758c26 0x131c457469d85de 0x1ae62648a508d5b 0xd417782a107d5) (w 0x261456786da8d93 0x1b4e29382ee8d97 0x1c7a22dcc0d08b5 0x2f7c0d547098a52)) (q (w 0x1c7e0f582bc8357 0xe6441a87b507f1 0x131c5e084d9129e 0x1e2401088b28e5b) (w 0x29d407e80f90e6f 0x1cf639381c70822 0x71c3fa80fd0e6d 0x134439e887f0062))))) (q (q (q (q (w 0x1a6239bc0730e4e 0x7c3c4473d8906 0x71c3b78129008e 0x124420474580e6) (w 0x1cc268874503a6 0x1cc484876e8e8b 0x1e223a2c7450e93 0x1240e881c7076a)) (q (w 0x1cc2688745039e 0x2e9439b80310e92 0xa9c0188652876b 0x49a1dac3b5038e) (w 0xed4328465393ce 0xed61da81bc8e6f 0x15923a2c0ff0f95 0x62c39347618f66))) (q (q (w 0x7ac040876e8e4f 0xc5c1a2408189a2 0x60415e4763868e 0x123e24786c08ee3) (w 0x2ce43bac5a70fc9 0x15be2b787028f03 0xaf23c7c5a70d89 0x1dd4634479183da)) (q (w 0x59c31e47758516 0x1ea61e786f68c7b 0x189a3dfc99b1915 0xad23e1c61b0ae6) (w 0x23223e6c1f704a2 0x6cc3ea81e50ad6 0x1f6e4cd86148fab 0x1e0a3f0cad116c2)))) (q (q (q (w 0xce23f1c6150ad6 0x1cdc1984339864e 0x1f6626887d88e6f 0x89a2aac5550069) (w 0x131c61f42278996 0x17e267805e8fe3 0x6c23faca330069 0x65419241b18992)) (q (w 0xc96153844c832b 0x5e2226c4cd0ea9 0x2417541798b6e 0x16de2a28a4c85d7) (w 0x22b23aac9790769 0x132c38347fb8986 0x204e0c289f88e0f 0xe8a1c0c1c70701))) (q (q (w 0x14c41d54817838e 0x207e29b81449033 0xec2202c5350809 0x14f40ba43b18a86) (w 0x141e29d850682eb 0x1282085c0bd0215 0xa845e144a181f6 0x3c615080f09047)) (q (w 0x10ba0d1c1590345 0xd415742a1806a 0x1fd419942af8552 0x140629d8500885f) (w 0x1c223bac7750069 0x151420a47098b5e 0x1fd615387fa882b 0x5d21d8c2130761)))))) (q (q (q (q (q (w 0x19c2504175898e 0x68e0f081a28943 0x113a0f0c3eb0541 0x28a150c3c705ce) (w 0x92c00347fb87ce 0x2ac433d483584a2 0x143c27d850c9087 0x1344038816889f7)) (q (w 0x1436535879e82d3 0x1cc00c8b630fc5 0x303407f8127024a 0x21dc60680ff1136) (w 0x214660680ff04fa 0x21e637b856b0e09 0x21fe35885730d0d 0x221633e88ab0ced))) (q (q (w 0xf1c07c82e7029d 0xe0c2a18c4511d2 0x224e26889cc911f 0xb840018c3b156d) (w 0x21ee19b865910f6 0x20c244bc0590375 0x3fc3ae4899834a 0x12b62568b248ebb)) (q (w 0x22b62fa85a70be5 0x22be0ef88d90575 0x61e0d681af030d 0x22ee34b85a70d31) (w 0x22fe31785a90c51 0x1b54378805918e1 0x1baa462c5a90bea 0x17bc1a186cf18be)))) (q (q (q (w 0x1d9c2854343918a 0x2316640868c8d9f 0x143a283c5190a0d 0x23362a183870426) (w 0xbba237c46f0cd9 0xe6429148cf90a2 0x19b429b868e8733 0xca42ed8ace91ab)) (q (w 0x19cc2be860291b7 0x186c144869891bb 0x7a431048219042 0x103c45384108c43) (w 0x3f407c8784914f 0xc8e1f5832291bf 0x3fc46f80fd144d 0x1cc26881270252))) (q (q (w 0x23b609d843891cb 0x19fa47ac4bf0b61 0xeba47cc66d0ae2 0x17a21d7c3970e1e) (w 0x2f8c311869f0266 0x1a941a5869a9203 0xe5e1cb851c9213 0x4a228ec3771195)) (q (w 0x17d2485c0bb0022 0xb42493c5e10ada 0xcac375492f8a32 0x328449c49318d82) (w 0xb5e26482d710e2 0xfc64f083f1121d 0x1b4a49ac16d03a5 0x1d445ea46d38f3e))))) (q (q (q (q (w 0x26b22e9c5d316a6 0xcac2f244e189c2 0x139424a49398bd6 0x12cc34842fb85f6) (w 0x89406c49478d26 0xbc02a40dd81ba 0xbf406f402f83ee 0xd14021841480ab)) (q (w 0x10562a287250f26 0x1b7e36f813f0be5 0x185a4a4c00515a9 0x8444284617849a) (w 0xc7c4a742118f3e 0x1fc4607431f9646 0x181c09b860092cf 0x4bc31149698bee))) (q (q (w 0x88c0d78b9492e7 0x25e6534844092eb 0x2a1455d80b714c9 0xbba4bdcb03176a) (w 0x15ac35549818b42 0x1fe447449858d46 0x150c48988df0a2e 0x150c48945178706)) (q (w 0xa2c5f347f98706 0x261e0368ab89227 0x1eaa476c34d11d9 0x1a8a452c0eb114a) (w 0xe3c06c498f8966 0x125c17f876481b3 0x6444e44938926 0x3661ca80d8913b)))) (q (q (q (w 0x22da4cec5ab0df1 0x2b9a45bc00300d6 0x6744318003154a 0x7b459f801b0342) (w 0x110a4cfc4cb100a 0x266c2e7436786ce 0x269629389c89343 0x189a4bfcc1512fd)) (q (w 0x18b44d289a98966 0x30c06085d4934b 0x3e407f8ada935b 0x9ea447c8e9111e) (w 0x103456580a10b76 0xcb45e349b98706 0x14cc4e6833e937b 0x2cba4e3c5390046))) (q (q (w 0x223c4d680fd0706 0x14cc19f87410a5a 0x29da4d6c5390046 0x65e5a384a1032e) (w 0x12862f681dd0d45 0x1ab65b88b6f0d59 0x119a4e3c4c7138d 0xb844b7865909ca)) (q (w 0x1d8c1684467898e 0x308c1f38a1292df 0x14e401185250262 0x113c41f49c98e82) (w 0x273e1ef8442907f 0x15824ecc383107d 0xdec28c83c30d9e 0x8c26489cc86f7))))))) (q (q (q (q (q (q (w 0x2786299833f0a72 0x2b2c59e80971291 0x8c2928383089e 0x98c299833f0a72) (w 0x27844e389498e82 0x139e273898c938f 0x291431289c90591 0x295c18686f11866)) (q (w 0x25244ec83c907c6 0x8c1c1874104c6 0x1b5c299833f0a72 0xf7c41f42c98a6e) (w 0x14e401183830592 0x1d041318533067e 0xe1c060895e8593 0x30ec0378069029e))) (q (q (w 0x252607e814e907f 0x223c47380c30182 0x26b452b895f8706 0x8c299833f0592) (w 0x30416e49c98a72 0xb241c18adb01f2 0x14cc19f82631392 0x25ba16ec5390046)) (q (w 0x1b3c2b1496f85c2 0x8c08282c88ac7 0x141c1df46cf8a72 0x1e221dfca5705a2) (w 0x141e09387e900da 0x27262d1853d0035 0x27660d088330e0d 0x1dcc3b6818515bd)))) (q (q (q (w 0x1c1a4f0c4cb057a 0x2d4a44cc4cb1132 0xbba275ca3709d6 0xcfc2a549e58ade) (w 0x27ce2b7844a93d7 0x1c0c37d84b30ad6 0xff61fe86fa93f3 0x171a4fec0f70b8d)) (q (w 0xbba50cc06d00ce 0x1e7c2254a2792ee 0x289e51386dc8897 0xbe419f89770dd9) (w 0x5f65e6817c945f 0x2dda518c28f1429 0xbe42384a3387e6 0x243c6374a35867e))) (q (q (w 0x15bc51a4a4d966e 0x27ee4fd89b2946b 0xbe437a84bf144d 0x1e7c51a833f0f3e) (w 0x1102333c6670dea 0x246452f482b9056 0x289e3338abb14f2 0x1bec2f884cb07fd)) (q (w 0x199c36188ab11da 0x24fc44e43ff92ee 0x1b4449b83ff09a2 0x199c03680c3003e) (w 0x183c4bb8431002e 0x1dbc33343ff9232 0xbac1ff85c701ee 0x65a07bc3ff0b8e))))) (q (q (q (q (w 0x3ec001866709a2 0xbe44f540f781ee 0x3de07b879f12ee 0x12240b581e90e65) (w 0x11d427286fa832f 0x16f44ae84b3113a 0x7c01086f508a2 0x49a175c667160e)) (q (w 0x3ec33385bd00d6 0x1e7c07b86dd13e6 0x3dc4f286dc80d7 0xbe43cf833f0b7a) (w 0x112e2b7844a87ff 0x1a9a244c0f70dba 0x19fc63587010b36 0x1bec59481970a7a))) (q (q (w 0x1344244895d0966 0x2d1c13f856f07fe 0xbe403585c7012a 0x3dc36e80170cce) (w 0xbaa035c6f508a2 0x1b74225806b0962 0x15bc36e406b81ee 0x78c486409592ee)) (q (w 0x16f425986fb032e 0x199c26784510dea 0x65e039866681ef 0xaec0f689f90de9) (w 0x78e33388a304fe 0x1a9a1ffc35f05d9 0x15b40f183cb8796 0xaec0f683fc83c7)))) (q (q (q (w 0xda435388a304fe 0x199c17c833f0d86 0xd4a1b4c0950ada 0x7b447786fb06a2) (w 0x78c36e866703aa 0x65c1b441e38552 0x1f043b9890c86a7 0x13441a981d102d6)) (q (w 0x78e0f1866706d2 0x15b40f18c1d0c55 0xbe419f814883c7 0xf2c0f180950ada) (w 0xaea0a4c7030ada 0x5ec4b141e383da 0x93c26c417b82b2 0xf2449b83cf0e02))) (q (q (w 0x11a41a2424f8862 0x17142e3434583a2 0x93c4f4841318fe 0x7b423386a70da2) (w 0x1cc07b86390df6 0x1bd42de895d0966 0xd4e517866708a2 0x7b433f85150d4d)) (q (w 0x199c37a84b30df6 0x7545178977002e 0x18ac51380178c1e 0xd4e0a4818906a6) (w 0x199c03587450b79 0xc443934369945e 0x171c24c86d1049e 0x257407b8451067e)))))) (q (q (q (q (q (w 0x2cc37a84b30df6 0x3842de87cb05d6 0x199c1b4869506a6 0x5a07bca2f0962) (w 0x16f43e580f7016e 0xd4c0708a2f0cce 0x1dba00bc3690d2a 0x1f640c4814901c2)) (q (w 0x27f43e540f78cce 0x526333806b105e 0x11340a480f70d29 0x28bc258866712ba) (w 0x5e51785bd002e 0x165a07bc09505dd 0x65c1a24149831a 0x199c26781b106be))) (q (q (w 0xe8a0cbc0170dba 0x16f43cf82f9067e 0x162437d4197832e 0x1e7c17c833f032e) (w 0x65e15480350dea 0x6840ce806b1905 0x7440e68ae71432 0x65c35382bb099e)) (q (w 0x2542a5406b8cce 0x5ac48681a10fb2 0xcfc15d877300d6 0x1a9c3cf866705f2) (w 0x1cc176406b832e 0x2db424186c30692 0x75437a84cf0e06 0xaa447780170dba)))) (q (q (q (w 0x199c03581ed0df6 0x1bec03983fe80d7 0xcfc17784b30b7a 0x133c00b86dd05f2) (w 0xd437a879f0cce 0xcfc07b401780d6 0x5c4ae879f05f2 0x1ae2668478802f)) (q (w 0x274a04ac4bf0d91 0x12ec1da86130ad6 0x184430485290c16 0xb7c3a889ff07be) (w 0x17f207bc3d70c06 0x65e08285fb054e 0x16bc25e852d08ad 0xa9e3698016849f))) (q (q (w 0x1834309824f0bf9 0xf7c30885a5098e 0x65c2a2860b01ee 0x93e26d82ee832f) (w 0xbba175c5270955 0x274c30942f996f6 0x71c30886090a52 0x12f40cb85ff09b6)) (q (w 0xcfe1ef860b01ee 0x3dc25e803105dd 0xcfc0cb86090a52 0x184c2d3860b0ad6) (w 0x218a07bc3df0c22 0x132c0f68bfb0f4a 0x14a42d382f8832f 0x182c25d856b0c22))))) (q (q (q (q (w 0x17e217cc6130c12 0x139a16bc72f05ae 0x3dc4cc8b2706f2 0x3dc3bf82f90a7e) (w 0xb3416b8a5c867f 0x132439284e10a7e 0xbe429f833f06be 0xb8420a42d781ee)) (q (w 0x243a17cc4c706be 0x3dc16b843d1472 0xbe4487874c867f 0xdac3da80f705ae) (w 0xbba16bc33f06ca 0xe8442c42f98a66 0xd164908016867f 0x1041a9c9211455))) (q (q (w 0x3ec00481270086 0x2e7c487433f867e 0x240c1c0860a86d3 0x1a403386030bf6) (w 0xb5c4ca805700b6 0xdae19f85ff0c02 0xdac1c0c3a10249 0xf2e3e98c5c8747)) (q (w 0x4a21fec525102d 0x17e21ffc36b0742 0xff41d383c3013a 0xf2c1d183ff0c6a) (w 0xcfc2ff836b0742 0x180416b860d01ee 0x144c1e2860a867f 0x184c30680170cea)))) (q (q (q (w 0x10fc20982d706d2 0xdae07b86110886 0x32a41268c1f1011 0x1d0c1ab83691322) (w 0xb5c07b84430f62 0x10fc1b5853f067e 0xda421f436b81ee 0x3dc21f43a381ee)) (q (w 0xc7429f8ca8878b 0xff63a5890e8797 0x3dc1d183c50796 0xe8e07b844305ae) (w 0x10fa1e2c0f70885 0xb5c1d183c506ae 0x32c416f43a381ee 0x12dc12743c581ee))) (q (q (w 0xdac5bd83c50c06 0x14b416b860d0b5e 0xf162fe83a30c22 0x16bc1b58b7b049d) (w 0x17f41d186110a5a 0x18341e28609096a 0x3de07b844305ae 0x93e07380e50295)) (q (w 0x2ee45048b170bf1 0xdae1d2897085af 0x167c15489d112d1 0xe8c4fb85f88747) (w 0x4942cf836b114a 0xb5c154896901d6 0xb5e154859f12d2 0xbe21b5cad7002d))))))))) (q (q (q (q (q (q (q (q (w 0x184c00b86750b56 0x180c2fd8921098a 0x17e403487e90086 0x229444687ab01d6) (w 0xbe65bd85fd0c0e 0x266c504888d0bf1 0xbe630382f91732 0x1b5c2f48c5f0d75)) (q (w 0x19f21d1c6cb0cba 0x215a1e2c60d016a 0x270c3cf43ff843a 0x169c2aa86f6887b) (w 0x267436c86f30df2 0x112c2d486f88897 0x1a342d58c388897 0x1d222bc44b031e))) (q (q (w 0x49409383a50032 0x1d4420e8a3688cf 0xd2234c3df0666 0x7e408944799052) (w 0xccc3b684790f02 0x624587843b006a 0x313419586ee8227 0x317c378443b8d8a)) (q (w 0x22b421d85a71022 0x6c4220834906e2 0x1e043f881f9030a 0x8c19984d50eda) (w 0x21545cd443b806a 0x20245408175016a 0x162c2c2876d16de 0x12261f981b3006a)))) (q (q (q (w 0x24c224cc849091d 0x12d619385ef00b2 0xf1426dc64104ed 0x8ec2c585850cfa) (w 0x184c05a84da89c3 0xa3427085a90d06 0xfcc1298489141a 0x162c2c2823b0876)) (q (w 0x11a4011811308f2 0x119a244c189006a 0x126419381b301fe 0xfcc01a8a0d03ee) (w 0x193c48f8b7e8933 0x2dbc40481751736 0xfcc24c8b87169a 0x44c23c83c90366))) (q (q (w 0xe440c484690046 0x44e01a8489057a 0x44c19981f90f01 0x11e424482bd0722) (w 0x1b1a089c189006a 0x262c22144698f1e 0x2a043d38b9a88f3 0x110a244c035049a)) (q (w 0xaf4434856705f6 0x11e217dc0350572 0x307c21744798226 0xd5c1b48ca91322) (w 0x14fc22187b1087e 0xd5e19980350046 0x12660ae828d140d 0xbec43481810acd))))) (q (q (q (q (w 0x126421782bd0572 0x126619980350a7a 0x136e2fa85a90bdd 0x59410682070285) (w 0x161411b823502c6 0x1acc1e281438b16 0x50a103c5a90dc6 0x1b9c35b8613016a)) (q (w 0x16a433e4143840e 0x9540a142078d06 0x10fc24c89910476 0xccc0c48035002e) (w 0x184a0a1c20706ae 0xd5c2c5858511e2 0x8ec1468b41040e 0x14ec3a18a0d0722))) (q (q (w 0x83601a83331402 0x8342d483c50469 0x2d0413b823b0406 0x1d0c506828d0722) (w 0x81c0a18a010a76 0x44c23c833306ae 0x62401a858b0b0a 0x27ec34941138896)) (q (w 0x44c61c88bb0b52 0x1f92089c44b031e 0x185c0a1cb950b56 0x83601a876d170e) (w 0x44c22b8917102a 0x1b8c2d486e68227 0x1b5c2d586f086af 0x115e4f880168897)))) (q (q (q (w 0xd4146828b0285 0xe7e1cf867688f3 0x2e6a0dbc1d5036d 0x1e040ba8499864a) (w 0x6cc10e8b4d16de 0x7cc0fc81d50226 0x87601a82b9006a 0x1d5a270c5a90c25)) (q (w 0x2bc4293c767143e 0xd415c842f033e 0xaec01a419f843a 0x11420cfc19f043b) (w 0x13fe0ba8bc109fe 0x24cc534811705a1 0xfcc47e41178462 0x23aa118c29d1602))) (q (q (w 0xa7610b821904de 0x14a637885a90dd5 0xaf4506828d0a4d 0xccc10f80350bba) (w 0x1d822b3c19f0a97 0x24c29d8117059e 0x29bc10b878d0136 0x31208bc21f006a)) (q (w 0x49431d846700de 0x84c3a183df07e6 0xccc0d980350a76 0x85c4758218842f) (w 0x7dc0c0811704de 0xacc0d38333141a 0x67c10f80350ace 0x22ea10bc555022f)))))) (q (q (q (q (q (w 0x160c3c0828d04b2 0x9fc1018113006a 0x159e10b819f043e 0xb3c5418445155d) (w 0xf32222c9b109ae 0x168c4c4814906e2 0x26c04f8093088a 0x87c53782990012)) (q (w 0xd43f8844f02b2 0x31444189b88127 0x49c0598019103e 0x9bc1098a95024a) (w 0x80c278809304da 0x159c3f8844f033e 0x85c0768117006a 0x24e0cf821f053a))) (q (q (w 0x2d343c084ff0931 0x75415981a703f2 0x44c0d980350126 0x24e08b819f043e) (w 0x45e34685ab0d31 0xd43f888330285 0x96408b4217902a 0x83413f82030b06)) (q (w 0x67c0498917102a 0x2e1c40a40938226 0x160c1b7419f806a 0x3844698124841b) (w 0x160c15e823b04d2 0x45c0b3858b0b0a 0xd413f819f08f2 0x50a137c113073e)))) (q (q (q (w 0x14ec13781a71826 0x24c089820d002e 0x113c13f839f102a 0x67c23c811708b2) (w 0x1214088821684df 0x2054137844b0a7a 0x5d42808450842f 0xc94225426f890a)) (q (w 0xadc0ea81b304de 0xd410b8815049a 0x50a14ec39f0226 0x85c01a819f1036) (w 0x2bbc00b419f853a 0x22ec0d7820d1062 0xfd43b980ed0f02 0x44c01a8a95057a))) (q (q (w 0x1164227827f0126 0x5c5778862842f 0x97c130820d030a 0x113c049811301da) (w 0x9fc0cf89fb08b2 0x27ec45d42238446 0xaf410b819f0446 0x6344d94217806a)) (q (w 0x59c2d981ba831b 0x162c2c382531556 0xd40898217057a 0x6c444b8468853b) (w 0x1dd44568167030a 0xa3415e829d01da 0xd42c58587042e 0x1bba0d8c19f0226))))) (q (q (q (q (w 0x1fc410bc6f10b4e 0x155401a828d0eea 0x13240c68764853b 0x1a3c1b78678831b) (w 0x4c278845102ea 0xa7413f81130b06 0xace0d9819f0362 0x111601a8a4d08c9)) (q (w 0x111414a82970f01 0xa7415982170fe2 0x6c60cf80350362 0x1fc454a82230de1) (w 0xaa414b875f0fca 0xa7601a82bd0ee6 0x204c14c8a370875 0x97a159c19f02b2))) (q (q (w 0x10ee0cf82b3149a 0xfd45c381870fc9 0x1dcc15e829d0876 0x67c0d88371006a) (w 0x12244e78022853b 0x6344a782bd16fe 0xd43c088c90026 0xd20c6c19f06e2)) (q (w 0xfd424b443b8ee6 0x2f242778303098e 0x6340d781870e46 0x6c421d8371006a) (w 0x2e1c1594187833e 0x10ec1b88035057a 0x6360c3819f0362 0x2a5437782230d2d)))) (q (q (q (w 0xa742d382bd170e 0x63414781870fe2 0x67a0c3c21d006a 0x169c37b418d93f6) (w 0x1dd44ad41af8df2 0xd40c381f303f2 0x6c60c680930366 0x5a10bc325042d)) (q (w 0x75410b42238a1e 0x6340c380ed0226 0x162c2c3845e81db 0x7f4456811303aa) (w 0x85e0c68035030e 0x1d942208ccb05e5 0x131c10b846906be 0x6bc0d888bb01da))) (q (q (w 0x67c0c381d5031a 0x61e08981b681db 0x8720c6c9c3002d 0x16a4379419f830e) (w 0x1e6c1e541af8df2 0xccc1ef8443087e 0x15dc02541b1922e 0xf24012404b8aea)) (q (w 0xa3c5fb88bf091a 0xccc01a828d0516 0x183435984db06ae 0x2012c3090616) (w 0x94349820b0412 0x5940a0822d045e 0x1acc10381670a52 0x243c51140018616))))))) (q (q (q (q (q (q (w 0xa2c5fb848d07de 0x412c8693051a 0x160c24f849d060e 0x9fc08980350b0e) (w 0x14a40d789170666 0x3b4247820702ce 0x38448787968003 0x123402583ef0f66)) (q (w 0xa2c1478bf7117e 0x24c0d98035051a 0x58c0a083570666 0x81c0b3852902ca) (w 0x183435984db122e 0x57a012c0ed0dfe 0x32c10585bf006e 0x814134825902a2))) (q (q (w 0x425380250d26 0x161c2c186b30dfe 0xd5c0cf827f0226 0x5940b18141035e) (w 0x81c0b3852913b6 0x161c46385a301da 0x3b426d81130b16 0x9620d82308003)) (q (w 0x177421781ad084e 0xd40008187057a 0x3b448b8333033e 0xf1405a84e08003) (w 0x24bc4c84037840e 0xd42b0843f0f62 0x40dd404b8b46 0x6089858b0b0e)))) (q (q (q (w 0xfcc2b288910095 0xccc48b800104aa 0x62d180ed006a 0x882025c0ed0665) (w 0x136c02c848f1236 0x168c07681f70e86 0x12c01a800100ae 0x12c01a8253057a)) (q (w 0x109c58785608127 0x283415c82010456 0x24c065c035085e 0x12c2d180ed0366) (w 0x246c1cb843e8127 0x1334110835905be 0x6b401241418b46 0x136c2138ba903e2))) (q (q (w 0xd40a0848f00b2 0x12c000805701da 0x3b448b809302b2 0x9653580168003) (w 0x12e0768341122d 0x1694195853d0a51 0xbc402c81b10046 0xd243ca890f091e)) (q (w 0x245c000804b0886 0x12e076833300ee 0x42478a430685 0xccc1ef80770b6a) (w 0x110448d80ed122e 0x245c199804b087e 0xc94294400181da 0x81c199811312a2))))) (q (q (q (q (w 0x1544065404b81da 0x245c19981b30096 0xae411582bd03aa 0x3b45068035085e) (w 0x1de29e82fa8097 0x8ac0258a010ac2 0x109c2178a0d0572 0xccc01a800109b6)) (q (w 0x23f2025c0ed122e 0x7c412a81ad0b5a 0x109c02583911752 0xccc00084db006a) (w 0x136c61680ed122e 0x3b419980350002 0x1a4c2d486988003 0x14fc1ef898c8097))) (q (q (w 0x10fc27b89908127 0x82c01a858b0b0a 0xe42065c017040e 0x50a076c78104be) (w 0x44e01a8253049a 0x2fea0a0c4b50d81 0xcca0a8c2bb13c2 0x162c00083310f22)) (q (w 0x2a540cb415f806a 0xcc40f6815f030a 0xccc01a858b0002 0x7b43b980ec82bf) (w 0x162c00083310666 0xccc526815f006a 0xd41fa80ed902a 0x8a455d88c082bf)))) (q (q (q (w 0x245c50683f31682 0x7b40f281df03d6 0x4198825502be 0x57e07680350b16) (w 0x28042b08077087d 0xd415c822b01da 0xc5c04c840a80ef 0x243c07c8441024a)) (q (w 0x1dc1f787b30fd6 0x7940ef8a0d085e 0x419881ed122e 0x58e07680350b16) (w 0x74c48785c90e51 0x58c0948997003e 0x1dc1ef83e907de 0x245c506842f0572))) (q (q (w 0x7b40f281df03d6 0xd42c580010662 0x27d20b1c15f01da 0x162c00083310bba) (w 0x1d620b2c0ed006a 0x61e2c582070b0a 0xb5406583c91031 0x3242878529002e)) (q (w 0x8c0c381cd099e 0x152c05980990182 0x272411d87d9091e 0xa3402580ed0bba) (w 0x1b40338155043a 0x245c15e842f02ca 0xd42c580010662 0x1b403381551016)))))) (q (q (q (q (q (w 0xcc415e842f02ca 0x58c01a858b0002 0x3b429e8b288097 0xb4c2c580010662) (w 0xcc40b1804b0996 0x12e076858b0002 0x300a065cb4b002d 0x10bc15e81e500ee)) (q (w 0x162c00083310342 0x5f448b804b006a 0x1de02580ed006a 0x14ec50086650285) (w 0x3b403b8555006a 0x7b459f84788287 0x419884cb006a 0x58e07685550b16))) (q (q (w 0x5c0b1820d022d 0x62413f81a10286 0x1dc2aa839f0096 0x154c2d2414381da) (w 0x2dd41268c5109d2 0x7b42658143100a 0x4198803500ee 0x1de02580ed0b16)) (q (w 0x6840d2855b1009 0x162c0008331006a 0x50e03b804b01da 0xadc3968163133d) (w 0xcc400981430226 0x13c401a858b0002 0x684217401381da 0x57c009821d057a)))) (q (q (q (w 0x1252009c04b006a 0x27b41f785011696 0x7b40f281df122e 0xd42c580010662) (w 0x57e03b804b01da 0xeaa0b2c2bd0069 0x245c16a83f3006e 0x13442658529091e)) (q (w 0x8c0af8013099e 0x162c00083310b0a 0x4e03b83c901da 0x4c1ef8b29122d) (w 0x162c00083310a76 0x45a009c07701da 0xadc13f816306de 0x50c2aa8113073e))) (q (q (w 0x419885830996 0x62407680350b16 0x4e00980170096 0x59421781a10439) (w 0x2102009c04b0026 0xcc4009804b15f6 0x5f201bc58b0002 0x77c4f680370516)) (q (w 0x3b4025801303ca 0x162c01a80010662 0x1f542c488c88003 0xa2c5558bf70a72) (w 0x40ef81e50062 0x1cc668876e8027 0xd245bf844109a2 0x464464848316da))))) (q (q (q (q (w 0xae41ff87e517ee 0x7940ef81eb0026 0x138a009c02303aa 0x22c06240358002) (w 0x119c092812700ba 0x4e063801301fe 0x137a01bc00105dd 0xea2025c0a1048a)) (q (w 0x323203bc5a30ff2 0x2a7437640ed80da 0x233a089c00112b2 0x3b4018811304da) (w 0x1b42ea807312b2 0x434089ad00ce 0x21cc04f88a08227 0x1cc0768113013f))) (q (q (w 0x3b6033806d0baa 0x1442887470f3d 0x12bc51e41138012 0x128417585f4822f) (w 0x4543414383ba 0x1b1c2b586be82bf 0x5962b586e882c7 0x5f60b182d510ce)) (q (w 0x26020c3c2d70c01 0x44d141898002 0x67e0008448832f 0xb6a0d6c0011221) (w 0xe0c00b41af8002 0x6de2a180168363 0x5a0ddc53b002d 0x142400b41cd8a36)))) (q (q (q (w 0x7de285801683a7 0x1142102c747002d 0x141400b420789e2 0x83600082b08413) (w 0x86210bc0010555 0x421c421989e2 0x8860008434843b 0x5a116c37f002d)) (q (w 0xe1c00b422f8712 0x96628180168463 0x10da134c0010b01 0x4219426d8002) (w 0xaae000857e853b 0x147a158c541002d 0x146400b42b389e2 0x84e109801685a7))) (q (q (w 0x1dea156c0010559 0x241c00b42d78002 0xbbe4d8801685b7 0x260a178ca03002d) (w 0x42d842f38002 0xc0e26b801685f7 0x298a184c79b002d 0x2a0c00b430b89e2)) (q (w 0xcce3978016864b 0x5a1a0c80f002d 0x2b6400b434395b6 0xd66000851486af) (w 0x21321b7caa7002d 0x13c456e437f89e2 0xe1e2788a668707 0x21a21c4ca6d002d)))))))) (q (q (q (q (q (q (q (w 0x2a7400b439189e2 0xe4e1c98016872f 0x5a051c0a3002d 0x13c450240a18142) (w 0xea64e68016873f 0x5a1d5c649002d 0x2de400b43c59596 0xbd617a801687d3)) (q (w 0x5a1ffcb9f002d 0x4321440b91d2 0x10ce000854e885f 0x5a21ac4f11775) (w 0x311400b44379476 0x10ee2788ca88873 0x5a013c001004d 0x13c44a94445992a))) (q (q (w 0x112e61980168893 0x5a124c249002d 0x220400b4447888e 0x666278819888a3) (w 0x1c5222cca01002d 0x198c00b445f8002 0x11e6000886c88d3 0x248a244c0011045)) (q (w 0x4202448f8002 0x125e0008a88880b 0x5a24cc501002d 0x89c00b43b18762) (w 0x12760008520844f 0x127e27880010d39 0x5a257c893002d 0x13c451541ab8356)))) (q (q (q (w 0x135e278879e896b 0x116a26dc7fb002d 0x13ec00b445b8002 0x3c600080f089bf) (w 0x229a270c7df002d 0x13c447c44e389e2 0x13de00089de89df 0x5a27dc00111e9)) (q (w 0x244c00b44ff919a 0x140e44780168a03 0x29c2282c83f002d 0xefc00b45098002) (w 0x11c60008470877f 0x5a285c563002d 0x1f4c00b437b86f6 0x145627885e68a1f))) (q (q (w 0x23b228cc97f002d 0x257c00b451b8002 0x145e28b80168a3f 0xa9a290c7f9002d) (w 0x5a000c4f10002 0x13c41e542a786d2 0x12e025801686d3 0x45a00bc077002d)) (q (w 0x14bc01b407789e2 0x18c0728900822f 0x1d6a1e5c129024a 0xa7c1f544f180e6) (w 0x132c0f68150853f 0x14a60ac886482a3 0xe5e1cb88e304f5 0x32c227804b0725))))) (q (q (q (q (w 0x26ec0db8501072e 0xe5e26b80368097 0x1f2c26888b71675 0x27a297c9bb00e6) (w 0x27e3d6837f0706 0x27a297c04b0a5e 0x544103852f082e 0x10ec153404b8096)) (q (w 0xf7c3d8843f0886 0x170a04fc53f176a 0x1ef401880cb0cd6 0x14be29980368877) (w 0x1f8c3c187870876 0xc43f488610f7a 0x12c04f87191376 0x1444155404b82a2))) (q (q (w 0x3fc3b7804a813f 0xa7c25e80368097 0x26ec572882d0096 0x14ee0d888728877) (w 0x10ee4dd843b0c29 0x3fc3e5810518e9 0x12c14f80370182 0x4142e1404b8876)) (q (w 0x26ec025853710c2 0x12c43087bc8097 0x10ee089804b9376 0x10ec57284d70a75) (w 0x1fa407f89bb0096 0x23940c4404b81fe 0x1aac2b6804b0e72 0x10ee02586850d9e)))) (q (q (q (w 0x1ff22a0c5cb006d 0x1243ec454381ce 0x126039892515ca 0x152e34484bd0d21) (w 0xcc22a7c449006d 0xda2a8c59d097e 0x104c1104555938e 0x158e5048c608ab7)) (q (w 0xda2b3c8ab0ce5 0x88433b456f906e 0x15de1a6821c8aeb 0x17f433b81310625) (w 0x18641e483e707be 0x15fe1aa83968627 0x160e2248581837a 0x24ec2ef43138626))) (q (q (w 0x112417d4585825a 0x16022c3c66d09de 0xc4c2c0c0230a62 0x2b444cd87bc8627) (w 0x17f42ef858996c2 0x19b22c5c131026a 0x165e13f828718e6 0xd542cdc1bd006d)) (q (w 0xc84057459d8fce 0x1ec55740af85a2 0xb3c1eb839b074a 0x11040938125015e) (w 0x1ee075841f107a 0xc8626b83130b3a 0x19bc6168aa10575 0x1840e8439b827a)))))) (q (q (q (q (q (w 0x79e0b584cf03ce 0x1ef22cec5b90c31 0x169e5048b171772 0x11fc19880cb0cf1) (w 0x6f4241825d03b6 0x288c60c41db8d06 0x17f418b87e7006e 0x1ec42c2844106aa)) (q (w 0x19da12ec619037a 0x186412e83178b16 0xe3c458846484bb 0x19dc213843f0716) (w 0x18642c485fd0262 0x86c22a8650871f 0xe3c0ea8b4f03d6 0xe3433e83490d02))) (q (q (w 0xe2c0718441084e 0x16242fe81310cee 0x186434186710c66 0x17f410a867681c7) (w 0x38c2ef812d026a 0x1862071c25d0c32 0x86e1f88215862e 0x97610a841d01c5)) (q (w 0x38c18bc5ad0c61 0xba1c6c25d042a 0xbe487841b06da 0x1dcc1c6826104be) (w 0x86c10a80e3057a 0x14ac336426184ba 0x19f425c873f0026 0xf7404280630d06)))) (q (q (q (w 0x1d2c1b68b150602 0x854071890f1336 0x7f412e821b0bfa 0xc5c13081eb0ca2) (w 0x4e10a80e304ba 0xbf4019807f0e69 0xfcc12a8443103a 0x107463640339466)) (q (w 0x4c2ef812d0bfa 0x1fe30c80e3042a 0x19f453f81db0cf5 0x104c3418a4d0b2e) (w 0x8541a480330d02 0x4b42fe80e300fe 0x4e30c80130bbe 0x177c09783f10bf9))) (q (q (w 0x19bc09b86770266 0x35a009c6190026 0x1743de403396be 0x5fc019407f80b6) (w 0x19ea019ca9513c6 0xcc55040e398b6 0xaea019c0130572 0x2acc14b811d0352)) (q (w 0x19ea019c0130066 0x19f41a481dd0906 0x4fc33b82910882 0x4c34180330cde) (w 0x125a019c5890bbe 0x107c33b417f894a 0x177c009866f027e 0x19ea019c0330b12))))) (q (q (q (q (w 0x1f3c3de417f82fe 0x1fb40d4c8fb0952 0x38c33e41db8026 0x2a8454a80e383f2) (w 0xc143288039022a 0x19cc3418a7901ce 0x177c009803303b6 0x2d7c0a340338b12)) (q (w 0xce00980330073 0x5fa01cc0390025 0xa44221867d0692 0x1a0c09f81d70cee) (w 0x29e432885890bbe 0x39c0198125019e 0x38c55040cf8026 0x33c33782b9057a))) (q (q (w 0x39c3288125019a 0x4c341803914f2 0x19cc01985890bbe 0x4c01980a70352) (w 0x272c009807b0067 0x142432840398026 0x6f4384867903ce 0x2a8434085a70e7e)) (q (w 0xe6c31b828f1832 0x19bc09d85df169e 0x17f401c8677027a 0x166a066c0130066) (w 0xa3c60c85a70e7e 0x177c5a7839b0c6e 0x4f433780130276 0xcc2fe80390cee)))) (q (q (q (w 0x33c2588528819f 0x2a8415e80cd0cfa 0x177c5a7839b0c6e 0x4f433780130276) (w 0xcc2fe80390cee 0x4f43b9866e819b 0x33e06680330bfa 0x3ac3d580790229)) (q (w 0x177c14a8a9f044a 0x4f409d80cf0cde 0xcc2fe80130cee 0x3ac5a84013819a) (w 0x4e01c80128067 0xda01cc9c71459 0x20ec01b4079908e 0x33e36f86a8819b))) (q (q (w 0xda071c133001d 0xd24247417f8aa2 0x20d401480de8353 0x92c128800a8053) (w 0x5be15f816e81bf 0x1e120edcc530d19 0x79e58b8bb91412 0x25ca10ac0c11589)) (q (w 0x288434f421b827a 0x1e1a10dc1870436 0x896504899b111a 0x97632e84fb0db1) (w 0x98608c813517e5 0x189c147c1350bd9 0xe0c32984b4857f 0x131419142fd81f6))))))) (q (q (w 0x145c3dd43178caa 0x19bc4c283170a66 0x102a18bc7f715e6 0xd0c1b58445012e) (w 0x295c1774323836e 0x239c0db844f05b6 0x7d404343438362 0xd2c1a6867d0bbe)) (q (w 0xbba043c01304da 0xf404386770c62 0x1ef417b86730086 0xd0c05183090682) (w 0x239c168841307fe 0x6dc16d840d068a 0xdac10983570362 0x1ec44f0646))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66528171900990),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,442401),(11,591800326289641298431027765362),(13,8781686103768810471592),(17,1753174),(18,16712056946),(19,909811793634459680),(20,65289115477105685801607303),(21,828755250638954631),(23,557139818357095703337430646929),(24,1531967),(25,1843357),(26,1117010363520237630),(27,67078129041470),(28,1117025211222253623),(29,549504033309073455),(30,1035946122130898998),(34,16577323062),(36,69823399115038421580660870),(37,14429937839),(38,14362001441),(41,14362820694),(42,7969934802677914607764),(47,1040428282691068039),(53,9076843046386672459942),(59,64685132250198831694733427),(60,8265069153623246372926),(61,123709622034584),(62,7379494858986439647366),(63,80274080784438),(64,932351237483012235),(69,113262248444051),(73,75264118786712700272099528),(74,864758206584152111),(79,1103450636370542652),(80,134155586953330),(81,118761685311602),(82,106115355795602),(84,534852967607865303783185719431),(87,66498742439654141279289496),(88,995394484165582994),(95,1040450275608043655),(100,16040878255),(101,15503581298),(102,8264925038435170517054),(103,9150593972439249518625),(104,65591900248762061748813964),(108,959382729375531144),(110,972877035583225992),(111,869296444452053131),(113,44131105699797613446176797),(118,1116995523670302840),(120,8855139752660340957216),(122,120959836577949),(123,123709487775768),(130,15503909039),(131,4612194978516896579613),(132,14362271850),(133,65289927305010855409819782),(134,68010047157495888950247560),(136,1121531562716274869),(137,12550561915),(139,549502383840616510),(140,810742502202146832),(141,113809789468807),(160,594280739692317511422292131887),(161,475412500879722194133181775921),(162,4353895502396998934550),(163,1286294),(164,8892402623949208682653),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,132504104689839),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,549504031027347503),(177,13825433678),(178,126452226809958),(180,932341891634372743),(183,869298093853827206),(184,85221413273654),(185,118211392782471),(186,1121528813870399662),(188,4612194960922563051549),(189,8781699620065317871785),(190,1035941172247978055),(191,783693413291483198),(193,869297543829495962),(195,1008911879848075288),(196,7600923316574919065662),(197,7342335619424651501590),(198,15973802098),(200,36574359997414816983998489),(202,132502896615563),(203,549499633517707319),(204,963865989313028211),(205,95669055742090),(206,102266125508746),(207,64878904459323),(209,71937543406702542388838534),(212,941305654273114137),(213,9187564043226246914162),(214,8486430082507760713775),(215,549505682375163959),(216,14430134386),(218,9187586568371209511065),(219,16577650802),(220,132505379938449),(221,16712130674),(222,516150),(224,11879637135),(227,516155),(228,12483674175),(230,136905640812658),(233,1108019663919792242),(237,8264979098125117898785),(240,1116998268892332096),(241,132504104698031),(243,968379483538202688),(251,1108019662846050418),(253,4464621008333423632416),(255,702645114417717281),(256,8855306451275415355536),(258,842271545871089778),(259,1859699),(260,124808731189362),(262,292768064398032928),(264,12550840443),(265,102816350888050),(266,1008924524165546080),(267,292768064666533936),(268,98968060182643),(269,1008911880117485601),(270,53332220182560),(272,53332488683552),(273,1108009767241400434),(274,123159731904608),(275,1085498914386649202),(278,14295916658),(279,14161174642),(280,118211661160562),(281,123314123386405015691821122),(290,118211661430963),(292,8523368657785053610098),(295,94018781536390),(300,135803847467122),(302,8264925038435170517051),(304,54408008319310177917214753),(306,16643973226),(307,995357646566055968),(308,563017030879117372),(309,549471593488007194),(310,53332488618016),(311,9187564043224099496110),(322,4464503913093844484121),(327,648576626967453725),(328,132506251927705),(334,53332488683600),(335,12885418039),(336,9076820519592106573959),(337,8781717634463827353766),(338,4612231017210392829981),(339,1013431426623348850),(341,563017031415988284),(342,292768064666533920),(343,292768064666468384),(344,16577781874),(345,136355884990579),(351,702640713821331489),(356,126451823632439),(361,136905641074802),(363,292766965087731744),(364,8781690627161794420878),(366,119304998051895),(367,123709286916303),(369,1108003719726096519),(373,4612231017211802509374),(374,1071980420332642446),(375,9150693070327313481842),(376,1121520016703463538),(377,544999332425162777),(378,128107534303346),(380,1008924524231794712),(381,67078129041467),(382,842267698117304435),(385,1108009767979884658),(386,10537255051),(388,118761685827698),(389,1121531561172869235),(393,119307481538614),(395,105562915332160),(397,71939572733228474483179691),(399,1121528813870227632),(400,123709621690422),(401,124259243868274),(402,1108009767711449202),(404,495439944778072078),(405,463918595744325646),(406,136352327991353),(407,4243043903368260198426),(408,11677450286),(409,7969961827575354515570),(410,4464404833902378016800),(411,8523413693780991524998),(412,16107036751),(415,1013428126544494616),(418,118211057238130),(425,7933009781635583000722),(426,14563532854),(427,124259243827314),(428,292764215570333721),(429,1121531562246471833),(430,116562259992721),(435,9076811512942943191185),(436,616566683267725524062543413363),(437,124259243802738),(439,1121520564580032626),(441,596759038729692485308101558416),(445,75264709041990662532579442),(447,7121285479051029528691),(448,118207835881496),(449,842269347921617011),(451,134704403030131),(452,74357276676870016575881270),(453,123709823811729),(456,134705007009907),(457,9150693070325165736050),(459,64878904459326),(460,136355885293748),(463,1121523313761656947),(464,118207634554904),(465,594280740356679555341418758231),(466,117657945956491),(467,1108004270018519175),(468,15973671026),(469,15503843442),(470,950324398400258070),(471,8892402627797499715784),(472,1117028509824475250),(474,639039),(476,8855274904080005603375),(479,616568497025389828030118559858),(482,9076816013242089488498),(485,8265073695707928616993),(486,68010194627865137105731722),(488,4169401057656271274009),(489,4612231017210057261081),(500,118208976740466),(501,12885426239),(502,136903761952921),(506,136902151110809),(509,851282596570955932),(510,123709890953361),(511,118211527385202),(514,549495785227149374),(516,126456723071040),(517,118207835979890),(522,71939609635728220680216774),(523,9150666051479267893455),(530,16711999663),(531,136904298954897),(533,3800466176182080364561),(534,4501537040870077489214),(535,64878367170607),(537,544992736429408312),(538,136354877857907),(539,123709488177266),(540,118207567454322),(541,968379484745498679),(542,15973802107),(547,118761685409906),(548,16643973235),(549,120960709116018),(550,1040445325188653191),(551,1884387),(552,6899865994574192230514),(553,544971292731129894),(555,16175128690),(556,1121515067424546930),(557,1035941176476090430),(558,8265069192107898028065),(559,292764765258981393),(560,1008918480274292890),(562,9150454357554413928600),(563,7896134300738774040720),(564,123709823262834),(565,16040878279),(566,16510755023),(567,1116998273186873401),(568,549504032906395695),(569,123708950913169),(572,292766415130460189),(573,609138438938087858917432672390),(576,6309281904905026920462),(577,563012083009585200),(579,14564368538),(580,9150233614644433772576),(581,4058639516323945988113),(582,1121523315305357481),(583,436896997979717657),(584,126458267328631),(585,9150634525732053311656),(588,1121523863517569138),(589,114363102445743),(590,563014831788507183),(591,549502383840485438),(592,864770300876505137),(593,121510599155912),(597,563014832191529022),(598,614091104940949280307501441192),(599,118211392954482),(602,842266599142604915),(619,1007731),(620,1121528813870317752),(621,1121514514984001650),(622,7600747692134249873486),(623,8338874180054748971122),(624,9187586558474799693938),(625,963881381267652723),(627,74357424381469331744760014),(629,132506252402892),(630,1071962826737049773),(631,102262836715574),(632,1040449725315539094),(633,1008885488482263073),(634,16108011631),(635,4169256928723025002513),(636,136902151151773),(637,549504032906371119),(638,15906611389),(639,1017931725836279922),(640,869297544567668850),(641,127008022642802),(642,69823841881953629843873906),(643,837765748294303802),(644,549504033309048879),(645,5050929131561629601293677544792178),(646,16712056955),(647,118761685434482),(650,116010557792371),(652,74962477632123001310863474),(653,436897547668365329),(654,950312853528043545),(655,1040456322922422386),(656,118207097659506),(659,12483764403),(663,549502383840280631),(669,968387179918213234),(672,69520835551157752464670782),(673,96217804750987),(675,1008911879848673313),(676,3800385099292549177361),(677,113262180819002),(678,4464643554371925901368),(679,1116959785515597886),(680,11677851755),(682,8891880143159843840055),(683,13892796561),(685,121502545149984),(686,596758434119136660111943434392),(689,8265109705263225643104),(691,7600567518458448101408),(695,1080959576268783678),(698,1008856899971891232),(699,436897547668422673),(700,16711999695),(701,132506654736553),(702,4169256924873861890073),(703,977345998043463734),(704,119311373852726),(705,136354005409846),(707,1116994969887686710),(712,118209513709706),(713,1013425378637856907),(718,5755821035899322810416),(719,1008889889078911009),(720,113262583472192),(731,8523368657784717566090),(733,136355885326525),(736,15089887040847405711394),(737,1035908187906162790),(741,1035941176878686272),(742,1080944184179867760),(743,702641815480746012),(744,1116978473857392668),(745,123709487816849),(747,7932942210597533524001),(749,508960089509019662),(770,1040450275608486038),(778,80273610948714),(779,136902151200949),(784,1085466478256726191),(798,6604479370572142665775),(799,6789199049178161004692),(802,6826088037025628405894),(803,436896997308817433),(806,113809990819886),(812,1040455773166624934),(813,4612194984014522097711),(815,86321931640974),(816,16712057047),(820,941318849084194848),(837,9150593984536695742522),(854,75264709154589447095156904),(860,132505044304011),(868,864758206584176687),(869,1080987069696835665),(871,96215253868599),(899,8892380108696830992554),(900,549505682576826430),(901,1080969473349263407),(902,131956832059503),(903,14832836817),(904,1695883),(905,131956831797359),(907,35667370426252419142180911),(908,16107815023),(909,36574359997423614083653657),(910,12886327359),(911,106115221545105),(912,1425471),(917,8781627576767011668110),(920,131953878589552),(922,10268819591),(923,11677581358),(925,7084391996402779259034),(926,6862697761007087337520),(927,16644751479),(928,16644882551),(929,1121531561642565801),(932,13892968595),(935,657605269786771562),(936,123709622509772),(937,15436013674),(938,4464575984432314523670),(941,1040449725315334286),(942,15101296827),(945,1071970524526592142),(946,132506252411087),(948,14429659278),(949,14429667481),(950,132504104689837),(951,13892968602),(952,128106058154153),(953,12953493680),(955,9076766473647597731975),(956,657604169670508590),(958,132504104665257),(961,80273610948732),(962,864771402066083904),(963,1008886590141939808),(964,837749804301860922),(965,837755852756664378),(966,869296995013394588),(968,132504104665263),(969,1040449725382910154),(970,123709890896079),(972,131956831346800),(974,127007553347719),(976,118211057508499),(977,123155705282656),(980,1116950988214444119),(981,1286286),(983,10335953035),(984,15101264077),(985,136904298930380),(986,132506252378321),(987,508960090112655377),(988,55616786497414924738887814),(989,117660630048832),(990,80273610948662),(991,837749804771623035),(992,106114617548957),(993,102265051373596),(994,14362312823),(995,1116975727226069046),(996,1117015865775882297),(997,113811198787734),(998,869298093518168209),(1000,13893066891),(1003,12416393279),(1004,113811266068650),(1005,80274080710762),(1006,842253403660337206),(1008,10268844138),(1009,80273610948731),(1010,98967590600828),(1014,10537345171),(1015,12550611091),(1016,132506654875817),(1017,12550586510),(1018,463901001343385614),(1023,1035951066040360999),(1024,136352327721024),(1025,16510476463),(1026,1085473625686343855),(1027,2015343),(1028,810742502202212376),(1030,475412501027287136226008105008),(1040,102265050898493),(1042,85769021038653),(1043,927847088032440384),(1045,1085498367181193392),(1046,927821796849270862),(1047,1071959527463968907),(1051,16107552879),(1052,106114617516185),(1053,123156980162656),(1054,15101296841),(1057,1007670),(1058,1085463729074946190),(1060,1121520017039106255),(1061,1532046),(1063,9113529338161618075786),(1064,1458299),(1065,6161892629037869097010),(1067,12617998514),(1068,1532054),(1069,14429937817),(1070,11208343687),(1071,44131105699797613446176793),(1072,14429937811),(1077,74962293218733703799603368),(1079,1008911879848984609),(1080,132505379938511),(1081,115462546604170),(1082,1121502422503882858),(1083,11476877451),(1084,16644006008),(1085,609138438938087859467591475374),(1086,1117028512710705267),(1087,12483256387),(1090,8855446010080929431584),(1091,37783433413511580656353362),(1092,563012083009683516),(1093,14429921343),(1094,1761427),(1098,563003285641371677),(1100,614091105863399060789456642216),(1101,842270998531358858),(1103,1116976274834137143),(1104,12550815914),(1106,1286279),(1108,1116998267818156087),(1109,508960090113040416),(1111,1071962825931726990),(1112,14765670587),(1113,13892763783),(1114,118210050629785),(1116,7895994677055496274063),(1118,1071952928111419431),(1121,1117024664621293736),(1122,8265006138415116664865),(1124,98967590600810),(1125,436896998114123801),(1128,12550643862),(1130,126456320417850),(1131,4612230989720387510304),(1132,1071960626908471438),(1133,554659402592731777021990486030),(1134,62265288029301453409869856),(1135,105563519238208),(1136,9113529338161618182286),(1138,113812339810368),(1139,14094540954),(1141,12013748371),(1145,15101264079),(1147,113809252540462),(1149,13892788359),(1151,7084337934513203847201),(1152,1008911880117420065),(1154,13825335343),(1156,8855365002463449587776),(1157,10268778631),(1159,15101305032),(1162,1008919573678522415),(1166,1008923974476578905),(1171,102264246067216),(1172,7084252354570109820987),(1173,869297544030929050),(1174,8855446047466539458593),(1177,1121531561172869304),(1178,8781690606818346254471),(1180,69520835334965726346870798),(1182,563016481593212990),(1184,9076870067984033980582),(1185,120960373604556),(1186,4464404833902378024992),(1187,131953878491194),(1188,124804972822662),(1189,963853893275631759),(1190,563012083009732682),(1191,1121528813870252208),(1194,123709622419609),(1195,1085498367651061968),(1196,136353267253359),(1200,14765670547),(1202,13825441903),(1203,8892371099849449701553),(1205,13892763793),(1206,869293696008708231),(1207,71939609631222971718238350),(1208,86321730297995),(1210,8744765601171123798112),(1212,123709018407069),(1213,132502896451729),(1214,13624361099),(1218,12885909568),(1219,1071983716719779975),(1223,105560700477504),(1225,4169450602749730758703),(1228,1121520017039089872),(1229,1187979),(1232,702641815950508060),(1234,74959156763271189135605788),(1235,74357719596934552620490887),(1236,85769491177500),(1237,116009685147786),(1238,16643973175),(1239,13825335350),(1242,9187586568370404130969),(1243,115462278439051),(1246,74960485050447180499214368),(1247,106115422896285),(1248,1466515),(1250,1040450275608510671),(1251,132499137585207),(1253,15101264029),(1255,136904298914000),(1256,13892821137),(1258,116011027513491),(1259,562985691509030944),(1260,75264524651096822968082605),(1261,16510673103),(1262,563003285104230429),(1267,95669055742095),(1271,563014832191529019),(1277,16712081633),(1279,1040449725382910157),(1284,14429593735),(1285,75264413790486196592697516),(1287,684626312560058384),(1288,126457662529583),(1289,1108004270019068057),(1290,132504104698001),(1291,98416626581638),(1293,130305953980587),(1294,837768498281513023),(1297,14765605051),(1298,833234654902837280),(1300,1040450275608019079),(1302,136351925067834),(1304,1085473625619013777),(1307,132506252443863),(1308,132506655137993),(1311,508942495779250208),(1312,15033393248),(1314,14832697501),(1315,132504104665233),(1316,127008090284167),(1317,508960090381475872),(1318,16175079577),(1319,16712081639),(1321,111064097464474),(1322,1121528814004502732),(1323,136903762043084),(1337,1108017465165201455),(1338,14094516411),(1340,11745337483),(1343,563016481593065532),(1346,132502896590993),(1349,10268860558),(1350,8781487944834846146698),(1354,106114684625049),(1355,106114214731921),(1356,106115490029721),(1357,106115020071065),(1360,869298643206905910),(1370,837768498281513018),(1373,11745304711),(1375,4612194960923368480800),(1379,98416425255046),(1380,69520872417653441661354118),(1382,8781487944834846253198),(1384,1253523),(1391,8781460923787441963176),(1394,932341339932147846),(1398,1076481271315136687),(1400,12617998506),(1403,1085463729074913426),(1404,7084391982655930638369),(1405,1433739),(1406,837765747757408319),(1407,8486466157489234174016),(1408,123709286916241),(1409,11745280145),(1410,1071958427885191337),(1413,1008891537675518010),(1415,136904298963161),(1416,4612203964823819755546),(1417,16510673071),(1419,14429692051),(1420,837754752641056826),(1422,1071958978312134825),(1423,16175194339),(1428,16510754991),(1432,1085495067505451184),(1439,1121528814339752105),(1441,1121514518809747640),(1442,35667112144808293027143702),(1447,869293696008462390),(1449,123709488234700),(1450,15436791927),(1451,8855364955184449650720),(1452,113259899117592),(1453,123709890961623),(1456,10268844167),(1457,1687699),(1458,131951798304880),(1459,71938207561566033504755880),(1462,4612194984014454849553),(1464,98967590600871),(1471,927840490828922958),(1472,15435948079),(1474,131955220668463),(1475,136905372475561),(1477,12483256435),(1479,517946396499173398),(1480,102258205646891),(1482,1008905284121591904),(1483,47153494062834282639663137),(1484,702645114417979425),(1485,1035926881885814886),(1489,106115489980561),(1494,12617998493),(1497,113812004118673),(1498,11745312913),(1500,10537279627),(1502,12953542813),(1504,1121530463808970936),(1507,562985691509096480),(1517,995364244709793852),(1522,16107135088),(1528,4612194984015327354909),(1532,707150363447312490),(1536,1085498367650832557),(1539,15436013683),(1542,1523835),(1544,136351925100664),(1548,12483256374),(1549,4612194984015663063088),(1551,106115422855313),(1552,8855301930079440609313),(1555,1116978477548707933),(1556,963853891463290969),(1557,869293696008462448),(1559,7600761203479598972961),(1560,869295894763380881),(1563,1080995317645164591),(1568,13892821131),(1569,7896044216647773003834),(1573,132504104575133),(1578,10201554968),(1579,9664684048),(1581,4612194984014454841361),(1585,9150598488137800417432),(1587,14765670539),(1590,123709018439833),(1593,1540283),(1594,15436726383),(1595,1080966173405634672),(1597,123157785567328),(1603,1080966725309087856),(1604,105565599522880),(1605,837749804301860987),(1607,9150292205975515480184),(1608,1035908187906162799),(1609,510089329938044392780948045871),(1612,47153494035810483368894497),(1615,7637789812264853913735),(1623,120960708993171),(1633,14832787606),(1641,8855121781696299016225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc940d883df05dd 0x22c41914087836e 0x92401e41f58362 0xf60d888e714ae) (w 0x28c1e480870ae9 0x6dc00981030712 0xbba043c4130646 0x6dc0d88303007a)) (q (w 0xa8201ec1f5010e 0x30c01e81b1036e 0x112c206804702e2 0x2d6c2ba40478362) (w 0x11c20983c90026 0xc2423583a8808f 0x80201ec03d008e 0x2a6c1cf82bd169e))) (q (q (w 0x1e4c1fc83f704aa 0x2afc08b866f0cf2 0xb3c16583550026 0x1a0c2b484d50ca2) (w 0x108c07a866d0642 0x153a023c30d0626 0x19f42b4835502ea 0x295c0114087840e)) (q (w 0xd5401b85310892 0x159a08bc4d7037a 0x8741a48117008e 0x301c0438682808f) (w 0x4c1e480470afe 0x1c72023c3210cee 0xc4c02381c9177a 0x177c0f7831e808f)))) (q (q (q (w 0x19cc1a5834d0cfa 0x160410e834913fe 0xf240098117008e 0xdc60383210cee) (w 0x160c0de84d706aa 0x1b447f8786808f 0x144c179408780ce 0x4c4428672822f)) (q (w 0x7d625b867c82e3 0x2bda100c0fb0705 0x1e002800702da 0x1e12150cc990f09) (w 0xb6e0078787027e 0x85a17bc06d1269 0x60446142178486 0x1e74172847509ca))) (q (q (w 0x1d24572844d02da 0x80429e84cf040e 0xb9626789a68403 0x2d9a100c2011625) (w 0x133c0f681e30fe2 0x1c64018803683c7 0x804011853109ae 0x145443941e383c6)) (q (w 0xc8607f8076863f 0x9e4190820f063d 0x9e6033820101fe 0x3fc13e88eb0969) (w 0x1de1388076863f 0xf320c4c4d70311 0x7fc669859f0292 0xcd409287ef011e))))) (q (q (q (q (w 0x1dc0c482170286 0x14f402280ed053e 0x9c4103847b0a4a 0x9e413f831f037e) (w 0x1b40f18201099e 0xc82022c06100ce 0x71407f8275041e 0x1dc10f88a080ef)) (q (w 0x1140b581c516e2 0x12d2022c84b0402 0x1cdc19381990116 0x17fa022c04501fe) (w 0x1de0e38697022e 0x2c62047cad10a0d 0x50e55d811781f2 0x1e320a4cb110c59))) (q (q (w 0x1aaa0c4c2b90456 0xda0ccc8211252 0x15ac01b41bf8976 0x78e2178330838b) (w 0x6402b87f50f79 0xac2100c8f700d2 0x2e6c32c89db09c6 0x2ad430a818f0402)) (q (w 0x55c0a9814f04fa 0x26ac563814b02aa 0x26400c806911ee 0xf3c0c540698802) (w 0x66441086848317 0x6666488036831f 0x26ac2db894112dd 0xeec1d98415077a)))) (q (q (q (w 0xb2446a4201899a 0x1a7c4ee86aa841f 0xd6430942178c3a 0x1bc2038126843f) (w 0x662138c099018a 0xc4426b8201180e 0xc9c1da81b106f2 0x66613880c30132)) (q (w 0x185429c885102fd 0xc4457287bd158e 0x66405e80bb0046 0x66604c8327076a) (w 0x49a100c49116a9 0x1a60cc840f00d2 0x13341008c0d006d 0xc9c1da83470962))) (q (q (w 0x1a407f811f0332 0x14e40bf88c8823f 0x5540a981571916 0x840118ae50f7a) (w 0x3fc07e811f0776 0x26419383b500d2 0xedc1ed872a8043 0x266128877c80d3)) (q (w 0x47e26587c115bd 0x5fe16581f30959 0x30320ccc55309d1 0x21c403c42018422) (w 0xfd454a8b9502fe 0x19dc4e381c70ee6 0x7b412e4079859e 0x1e633b89c700f2)))))) (q (q (q (q (q (w 0x71c63d81ed0199 0x3363468677138e 0x271c0e381e30db1 0x2c7456f417f8cee) (w 0x312c0f1c773057a 0x1e412f425d8996 0x1cc03089d906e6 0x2e5446c89751802)) (q (w 0x5fc26587730576 0x1a340bf84cb163a 0x33415e80cd18f6 0x3364a686b680f3) (w 0x1adc16282c7110d 0x5fe296845709ae 0x5fe0bf8a4f0d69 0x864e280210c09))) (q (q (w 0x12627880c10091 0x12f4343887f0aa9 0x9d652b802084e3 0x7b441c8a9b023d) (w 0x71625d81c4823f 0x9c213cc7170cad 0x1ac40a88687038e 0x169412c887282a3)) (q (w 0x844310882f01fe 0x6fc43f885109ae 0x14dc1938151053e 0x132c358817f0d5e) (w 0x1ac42b586b682a3 0x1ac425d8537006e 0x5441da817f0d5e 0x14dc35884bb04f2)))) (q (q (q (w 0xb1c160817f0d5e 0x5fe02b812682a3 0xb1c16180cd0d61 0xb5a066c1510d66) (w 0x33433841518502 0x6fe0f481d0819b 0x15020f4c4291285 0x5ac0df427187d6)) (q (w 0x282464741bf899e 0xcc3704279962e 0xb06097813d0c5e 0xb043558bbd1819) (w 0x107401787e48587 0x31cc3ae8c1f0516 0x4b437085f5181a 0x1aac161862f0262))) (q (q (w 0x40c606402f8582 0xf1c04d82e7029a 0x6dc42881b10816 0xb9c0d883c68583) (w 0x1d0436442c3836e 0xaa60d987130552 0x1e42162c1b30add 0xcc23242c78fae)) (q (w 0x9a16bc1ed13f6 0x3ac0308a1b03b6 0x2c1414c81d109d2 0xc9c0ac8177030a) (w 0x222c62184cb076a 0x30020c2c1c70d1a 0x61450e825f13b2 0x132c15d8773057a))))) (q (q (q (q (w 0xc416382d703da 0x12c39041858e42 0x7960f28a1c83b7 0xde41598aed0cc1) (w 0xa661c3822b059e 0xf8c2af87710929 0x222c0c2853f0ac2 0x2b4457e42b3820a)) (q (w 0x144c38d42c78ed2 0x61434985990d2e 0x71c34785ff0cda 0xacc1c8829885af) (w 0x71c34c810505ae 0xae439081db058e 0x77c0f241db9116 0xd3c39e41df8392))) (q (q (w 0x6140e38693076a 0x7540f585e10d22 0x6160e381c9057a 0x76c01180770d31) (w 0x72a03bc1c70cda 0x141c57e811710ba 0x287415d81a116c6 0x1dc126825303be)) (q (w 0x71c0e483b5064e 0x50c0474077830a 0xc40e381c900ee 0x1dc06581c880ef) (w 0x16641d6408f8062 0x2d41da868f05aa 0x8c0e3866d0bfe 0xc4047844f0646)))) (q (q (q (w 0x1d5434b414380ee 0x2d40a183c50376 0x71c347866d0bfe 0x23c22783230046) (w 0x2aec018800500ee 0x141a03bc0310392 0xed419381c716c6 0x1dc08b80310392)) (q (w 0x6f2018c1c70062 0x1014018c031053e 0x23e018803680ef 0x14e417d414398ea) (w 0x6f60188234830b 0xa720e3c1eb0d49 0x130c04741c98692 0xc463b80368397))) (q (q (w 0x77e1f3850e83b7 0x21ca0f2c5330cf9 0x3e4004822f13b6 0x7960f287990a4a) (w 0x2d6c37e81910db5 0x21ca0c8c3c907c6 0xe7416881910666 0x25c30681f70a22)) (q (w 0x240db840b0172 0x3e420688e703ca 0x79401b4097845e 0x7dc2938560806f) (w 0x1bfc143809f0376 0x239c20f87b30c52 0x8bc07c840d0826 0x1d204fcc0d0d26))))))) (q (q (q (q (q (q (w 0x9461581c3067a 0xa0c35287ab0576 0x1bfc21482ab04fe 0x14288839d039a) (w 0x104c20888e70012 0x64611780f9081a 0x140c88a1703ed 0x1a4c07c822f0012)) (q (w 0x27e04f81bb181a 0x21cc3a488370069 0xc411780f90012 0x19f404f80970e62) (w 0x113c065889a806b 0xd4002820509be 0x2600480f9045e 0x15ba01ac031093d))) (q (q (w 0x13d404740978062 0x135c3a4856e813f 0x3e601881e50012 0x3e43608339006d) (w 0x76a01bc1130062 0x1c64004803703ca 0x18c091400981f2 0x3e6120845e806f)) (q (w 0x65a0c8c0310669 0xb7c1ba41978062 0x1ec449982d31602 0xfcc12a81b50886) (w 0x65c33e41b58376 0x2e605c83c28387 0xaba0e6c0310419 0xc411b41db8062)))) (q (q (q (w 0x83601882ac83cb 0x2512117c0310471 0xc449e42358062 0x8e6018842c846f) (w 0xa1214cc0310661 0xc438442858062 0xa7e01884aa853b 0x1272066c0cd0465)) (q (w 0xc422d42338062 0xab601884f68557 0x14220d7c031035d 0xc423842af8062) (w 0xb1e01889a48567 0xbaa0afc03102bd 0xc400042d18062 0x6b601881ac8003))) (q (q (w 0x14ba16ac031072d 0xc40e242d78062 0xc601882c4838b 0x23a162c719011d) (w 0x25f44db42e78962 0x2464385cd0362 0xbee061812485d7 0x6f2188c2e70b49)) (q (w 0x30c205431f8406 0x1aa175c2eb01fe 0x6ec1d8406b8a8a 0xc960dd84e08643) (w 0x8ba198c53d0d59 0x14fc1b343338a72 0xcf64b3844e866b 0x236a1a0c53309f5))))) (q (q (q (q (w 0x14d45a24343864e 0xd560dd850a868f 0x23a1acc1b70a31 0xd402943679702) (w 0xdd601a802286e7 0x23a1c1c56b011d 0x235c37b4387980e 0x1be433d86a30d22)) (q (w 0xe36606808e8713 0x2d521c7cb8b011d 0x10321c8cc070646 0x13fc19143978362) (w 0x1b5461483468737 0xd1e36a8613016a 0x49c05b80fd0f05 0x10ac14c8abb0252))) (q (q (w 0x1b541a6832b00ae 0x23a1a3c683068e 0x57c363439d920a 0xeb6059822e873f) (w 0xec62f5813b0c11 0xece03080730bc9 0x31041dac85d15c9 0xede1d985e50e92)) (q (w 0x7b462587730231 0x12dc1d885ef02d6 0x21bc5cc83b70982 0x46609d80c70862) (w 0x172c02f824f024d 0x12c40e783270ee6 0x4f42d0405f80c2 0x291c37541cf864e)))) (q (q (q (w 0xce20b5c17702d6 0x73c0b58adf1896 0x46409e84b100be 0x71a02fc4b70982) (w 0x17c313416b83de 0x4c425e84b702d6 0x2b9202fc119027a 0x2040e3c96b003e)) (q (w 0x31c30e8c2f0e92 0x71a040c13d0262 0x28520e3c7491882 0x1c340418121021e) (w 0x1840b68015003e 0x97a00ac1c703d6 0xaf43b981771416 0x12c40f580150346))) (q (q (w 0x239434d401580c2 0x17c04080150107 0x5609e80c70232 0x7ac0b584b70105) (w 0x17e258806103a2 0x17943b780e91599 0x2e6409d84b10766 0x31c09e801500be)) (q (w 0x20425e85ec8103 0x4f409d801500be 0x17e1298330802b 0x1dcc02f857b04bd) (w 0x31c0fe8c4b148e 0x17c4e886c080bf 0x17e14c84b9098a 0x155c1b1810f0111)))))) (q (q (q (q (q (w 0x1af40fe8a1500c6 0x130c262805f0e26 0x154409886270532 0x15440638547002a) (w 0x15442f68431002a 0x185200ac13b002a 0x310400a860b0fda 0x327a02fc8a50aa2)) (q (w 0x4a457280e9003e 0x17c03987490ede 0x1dcc404401f9882 0x18340df81ed1896) (w 0x130425b82990c12 0x4a202fc603098a 0xa64262830509ba 0x47c38c40818cbe))) (q (q (w 0x173202fc05f0102 0x2b44040c82d096e 0x19e08f806700da 0x312c54d809916fd) (w 0x19c14c84c5170a 0x5400f805f16b2 0x12f41d988ae803f 0x17e25885ed0aa2)) (q (w 0x154425e87d90c3d 0x68402f81350c4e 0x92c13081f30576 0x17e00f8b990132) (w 0x2e5c011818b0d71 0x18b405980b7017a 0x189447d8bc10f72 0x8a41478b990c3e)))) (q (q (q (w 0x131426182610456 0xae414c855103e6 0x26402f8791057a 0x17e00f8b990b2a) (w 0x17c2f784b30bd9 0x4d44d4862880cf 0x7e00f805f00ce 0x29e44528ad1001d)) (q (w 0x2dc1e5405f9202 0x240462088fb001e 0x17c14c84c50bca 0x10c400f8015030e) (w 0x19e0a3890080bf 0x1e146208a79104d 0x4fc03380bb016e 0x7c0c3890100be))) (q (q (w 0x20b200fc0150862 0x2d54047405f82be 0x114c45e826a8107 0x43e1418234818f) (w 0x53a08cc015011d 0x2ef420883230086 0x6c407587ab114a 0x28244d0411f911a)) (q (w 0x4c4446811f1732 0x282444689a08243 0x17ca0bbcb9902d7 0x6bc13c418b835e) (w 0x5400984d70316 0x4c40bb81210276 0x7940b0806a8243 0x4ee1ec837a80d7))))) (q (q (q (q (w 0x47c0bbc53305a9 0x4c40b580150026 0x62e299811e82d7 0x47c10c89bf0719) (w 0x2e6427c8b170316 0x48400a801302d6 0x5ae299819e8243 0x486218812105f1)) (q (w 0x158a0c5c0f70c0d 0x22cc3c3419f962e 0x68e58b8c41042a 0x1b6403c8c5b0db5) (w 0xa64370819f0bd2 0x3ac092821514f2 0x60c09081a30d76 0x49409382150082))) (q (q (w 0x1e1a03cc12101d6 0x98c4308b0b0f5e 0x8942f441839412 0x62c03c8623025a) (w 0x2e1404740798242 0x15c41a086148347 0x223408b814f0646 0xc8a0d7ca090026)) (q (w 0x1e2441684c502d6 0x49c0608063029e 0x282400981af024a 0x22842c8812482d7) (w 0x21840d7c14b01fe 0x5ae4cd816b1412 0x6fe2f0812d0c35 0xe3a0e3c9ad011d)))) (q (q (q (w 0x1e4c24941cf8a66 0xf7c1d784a303f2 0x132451b882b07ba 0x18a20e8c35f0eca) (w 0x17aa0f9c5ef025a 0xf7c3c985f3053a 0x110422189270632 0xf5c47941f996a6)) (q (w 0x7e60fc821585be 0x1e4c316829d0c49 0x110c3e1831907be 0x4b410a8b530882) (w 0x62c0e881f303f2 0x7e60b580790242 0x187c3178c5b0c4d 0x8560fc816b0bb2))) (q (q (w 0xda42fa82a50be5 0x10fc2218413054e 0x26b421785ec844b 0x854096822507be) (w 0x6fc03c801309aa 0x7e4090818b02d6 0x2d6c3d884ea83f3 0x62c0fc81f3146e)) (q (w 0x5ae0b580790242 0x5ac03dc07b1395 0x4b4317416b80f2 0xbec0d741f98bea) (w 0xdfc1a241af81fe 0x49c0d780410086 0x5ae0b5886101fe 0x6be316812d0be5)))))))) (q (q (q (q (q (q (q (w 0x85629f830b121d 0x7b40f982a5058d 0x7e410a81af08ca 0x12c03d81bf054e) (w 0x4840c5816b0532 0x1e421f84130886 0x6fc5ad8440837f 0x4b4313421580f2)) (q (w 0x11940ea84830bda 0xd241b281f303f2 0x6fc1ef8751042a 0x1e4090818b00f6) (w 0x4860b582990096 0x174c1fd81a10c89 0x1c7c5d181eb00c2 0xa6402581211412))) (q (q (w 0x10fa03cc07902d6 0x1a40104121854e 0xc3c52940698eb6 0x2a54128863e82d7) (w 0xdaa006c091001a 0xfc006814f029a 0x53c0a68392801b 0x62e29087688123)) (q (w 0x2f43b5800d0ed1 0x7da006c0790316 0x26c22383e70732 0x62c00681550462) (w 0x6dc3b58769007e 0x242c03e400d80f2 0x8a406d80d707ca 0x2f43b487730572)))) (q (q (q (w 0x1f603c824b02b6 0x2c4408b400d801a 0x51c07085cf01fe 0x2234009800d0f06) (w 0x2f43b58769007e 0x201c11b409b80f2 0x35c2a281ac81af 0x1a5a06bc4d70a66)) (q (w 0x35e07080d70292 0xe7a086c3e10219 0x3426b80130a66 0x26c03682991166) (w 0x52603c80bd0ed2 0x3ac3c6825501ad 0x2f4459876b01fe 0x5243b4806d0532))) (q (q (w 0x1e4006807d0136 0x4fc370400d8026 0x51a03cc6ab0bea 0x3402e89010186) (w 0x34086806680fb 0x30c092801100ba 0x3741f0807c80cf 0x4600880c300ce)) (q (w 0x1a842f5813f0dad 0x1f6107808e80cf 0x4a204dc4d70581 0x68a008c0c30022) (w 0x21bc14c8b5b146e 0x4a402e806d00de 0x4400680130a66 0xb0a06bc0c31492))))) (q (q (q (q (w 0x30c04d80d70186 0xf04661843e8137 0x284416a40d78186 0x10d4036829900de) (w 0x21bc00e80d707be 0x26c006801100ba 0xbba00ec0c30252 0x6c41ef83d7089e)) (q (w 0x6dc504886f0a1e 0x30c008809b003a 0x2a3414c4011801a 0x7e453f81ae803b) (w 0x1e541538b0106d2 0x110c209841b09d6 0x17607b843f0f62 0xe2c2c981ff0f09))) (q (q (w 0x1741eb875116b6 0x2f403d888d0022 0x1ec0c7800d024a 0x1760068125017a) (w 0x173c009832f0645 0x3ac46f8117029e 0x3402e80e101fa 0x4a02ec88d0022)) (q (w 0x237c08b85cf065e 0x3407080fd01d6 0x1740d8888d0022 0x173c097838080f7) (w 0x7fa04dc88d0022 0x26e04d876b1336 0x3dc096899b0bc5 0x26c30e87850ed6)))) (q (q (q (w 0x26e4468011001a 0x107c41e80af12f1 0xde403d809b0ed6 0x17c14c405d80ba) (w 0xe842998b03006e 0x4f41918013001e 0x1e1c3c2814f027e 0x1744468011001a)) (q (w 0x1174299815e806f 0x2f420589710026 0x29e414c8711001a 0x5dc00a891480bf) (w 0x1c4453c8299030e 0x924180808480f7 0x108c522844f07fe 0x1ec1cb83230842))) (q (q (w 0x21bc02d804f0026 0x174006803700be 0x16c1508786806f 0x86c48080bd0246) (w 0x2234008800d006e 0xa843d1403780ba 0xdc07e804f81d6 0x44006888d00ba)) (q (w 0x16e1ce8298806f 0x36c016815704b5 0x42c1ca80d906fa 0x341b0836d1602) (w 0x2f41f083350022 0xa62016c3e10886 0x52c2628081150a 0x19414c405f905a)))))) (q (q (q (q (q (w 0x1ee25d808e80cb 0xba040c1ef0531 0x1740c388c50ada 0x13a017c037001a) (w 0x34446840b0872 0x135c01780bd0022 0xd4a017c05d006e 0x10c020802f10c2)) (q (w 0xde01780fb024e 0x55409c87691011 0x3c03a815702a6 0xbc43087850096) (w 0x175a007c011001a 0x21843c2802d0ba6 0x3c008800d005e 0x217c1d0400f806e))) (q (q (w 0x1f443c288d11766 0x340178861001e 0xb407140378022 0x1e1401b85d70b9e) (w 0x44006800f0fa2 0x492007c02f10c2 0x240405e818315f2 0xbc008800d0436)) (q (w 0x4f40f34011801e 0x22d40c3886f033e 0x34017800f0022 0x52c2c888a0801b) (w 0x2ee446880c310c2 0xb240e585c2801f 0x322c57283370532 0x28240a787890f7a)))) (q (q (q (w 0x53c26b83228023 0x1ef42998322805b 0x4402f808f029e 0x282458b8bb9005a) (w 0x9040f2400f801e 0xb64cd82be8023 0x2ec305402f977a 0x3fc0988615024a)) (q (w 0x84c5de8627005e 0x292017c4d710a2 0x214401780379382 0x2b4445287be805f) (w 0x17645287da809f 0x4dc313804f0426 0xbc351854709e6 0xbe218885109ae))) (q (q (w 0x13e09280b700b9 0x13c07380e50c29 0x13cc09b8627114a 0x13e21886a30a8e) (w 0x1bca02ec0190e9d 0xd740dc86bf0472 0xa5c54b88c880bf 0x25a042c04f052a)) (q (w 0x92c15a81eb03fa 0x42401780511192 0x13c04287cd001a 0x25ac02e80d080a3) (w 0x30c40148bf880bb 0x17411c86be8053 0x45408e80290e1e 0x23240fe80ab0de6))))) (q (q (q (q (w 0x4240178c31056a 0x13c04287cd001a 0x354046402980a2 0xfc30a405d8e1e) (w 0x1740e480890152 0x14408a811d0826 0x13412a86f7079e 0x92c46481f1001a)) (q (w 0x13c04287cd0052 0x34c02f808c80bb 0x23240f8805d015a 0x42401780290496) (w 0x13c04287cd001a 0x3bc08a402980a2 0x2140288029014e 0xa408c860a8053))) (q (q (w 0xa60068109005e 0xbc014801f011d 0xb4014c00d0212 0x25ac581805a805b) (w 0x2d840168615016e 0x182c0068109005e 0x189c09a85ed0262 0x2b4405240298052)) (q (w 0x1c4430a402d90a2 0xd3435f88fb15a2 0x1f842f68029043a 0x13e2bb86be805f) (w 0x15843a1822b1191 0x1cc56440518572 0x31d414c88fb0ede 0x1ea4366405b9702)))) (q (q (q (w 0x185202ec5450a7a 0x28a401fc03f013a 0x1da405e8a130ed6 0xae40d3805080bf) (w 0x1bdc028c25507ea 0x17402f86cd079e 0x98c017805b0792 0x1dac1d3803e805f)) (q (w 0xf3c36687691426 0xfe1e480510dee 0x98c016802f011d 0x23240158614805b) (w 0x6ec15c81a705fa 0x1fbc12a83f50c2e 0x216c366402b977a 0xfc01586f7079e))) (q (q (w 0xb442c86908057 0x1f44027402f8176 0xac01787ef0c2a 0x17b4014802d0d22) (w 0xf9c02f402b8fc2 0x14943a9810904ca 0x2ca414c402b8056 0xb540258322805b)) (q (w 0x41425880c90ea6 0x1bdc218891d0cc2 0xbe015860b07aa 0xa44558b290de5) (w 0xd201fc6bf005e 0xc7c428403589ae 0x1ba45a286be809f 0xbc012842509a2))))))) (q (q (q (q (q (q (w 0x182c36680b50212 0xfa028c67b0056 0x1edc2f6403f9006 0xa40f681eb0de6) (w 0x2d9c50582b680b7 0x664402405d89da 0x168c0ce81a1034a 0x13d459f805d0036)) (q (w 0x168c29e805b006a 0xbc3668051007e 0x13445ab401b95f6 0x14fc01486611652) (w 0x2cc200dc01b005e 0x1bcc0478c750cd2 0x99402d86e9053a 0xa4017801b0dee))) (q (q (w 0xd423e8432806b 0x182c37b82470dd2 0xbc00d867b0056 0x232c3054035820a) (w 0x238201fc67b0056 0x18540b680ff00da 0xfc1bb840d12c2 0x2c4c01a86cd15f6)) (q (w 0xfe01780290ab6 0x1c1c0bd88990635 0x1760b0828480a3 0x14602884e90546) (w 0x13b430a816910d5 0x169443e80510642 0xa7403b86f30d7e 0x1b3401f86e900b6)))) (q (q (q (w 0x2bec01782e7006a 0x182c00d86f704ca 0x6f2017c67b0056 0xfe3668035816a) (w 0x19ec015860b048e 0x14ea028c8510406 0xea4257801704e6 0x8144b680510362)) (q (w 0x99437b8afb0422 0xbc26b88510036 0x5c191803e802f 0x6c37b824704ca) (w 0x135c33d802b0c16 0x113c01788510406 0x5e01784d70196 0x6e3308109011d))) (q (q (w 0x9bc19e81a9129d 0x6c41b8b8102ea 0x5c14c80290a1a 0xac30586610d9a) (w 0x13343a982e68037 0x9143bb402f8036 0x19ec05980b50d9a 0x135c3888205045e)) (q (w 0x182c2d18c0d0422 0xa6437481670056 0x13343a9867b002e 0xbc42882030036) (w 0x185407f897c8037 0x247412280a314ea 0x44c10888510792 0x1592017cc0d09ae))))) (q (q (q (q (w 0xbd44958a5710ea 0x6ec08183e911ce 0x844428824509ae 0x3fc29d403f981a) (w 0x303426b801b007e 0x14628e8872807f 0x14402183a50fe5 0xfc36680ff004e)) (q (w 0xa42188c0d005e 0x6c015860b0cf6 0x9bc615894e805f 0x1ba42f686f30692) (w 0x1dc28d88ab043a 0xa421886cd123a 0x6c35f802b0c16 0x28c4313403f802e))) (q (q (w 0x17b437986f90832 0xa428d88ab0442 0x6c35f802b0c16 0xefc166824880a3) (w 0xfa4495405b94ae 0x123430a88c901fe 0x14cc3a980a308b2 0x1441e4808f0cf6)) (q (w 0xa6400d89050116 0x146017803f002e 0x5c14c801b0739 0x147c124401b805e) (w 0x4ec02fc53305ba 0x6c29987530646 0xfc29f80510d22 0x2e0200dc67b005e)))) (q (q (q (w 0x23c5c7883708ae 0x2ef43488c0d0532 0x5c07581250166 0x1bdc33d824704ca) (w 0x189c015860b0036 0xbe289854c802f 0x1be201fc247009d 0xf5411080170832)) (q (w 0xac305801b0dee 0x64c14c40178052 0xae51284d88037 0x191a027cc19011d) (w 0x8b4192405195fe 0x2160b081e480ef 0xa62044c241178d 0x251c047408d908a))) (q (q (w 0x1bfc25986f8812f 0x1864083867c8137 0xa7c33e409d8ce6 0x65c01140a38cf6) (w 0x2a60cb804c814f 0x2ae1e480210d15 0x732056c02100a5 0x170406640af83ba)) (q (w 0x3260c781908187 0xa62066c1f50ce5 0x129c06140d1899e 0x30e1368269062a) (w 0x1c40b6884f05c9 0x1bdc25986fc80e3 0x35601c808e81a7 0xf206bc0cb0531)))))) (q (q (q (q (q (w 0x92206cc73f0a5a 0x36e20d841d16b6 0x26a06ecc0d0589 0x1a92069c0d311ae) (w 0x135c16240e393de 0x1a8c07186aa81cb 0x1ec33d40e38d0a 0xd1c2fa407b8cf2)) (q (w 0x3be265829881cf 0x53207bc741011d 0x2f1a07dc22318ce 0x30341c340fd8f92) (w 0xb341f18248820b 0x3cc0b541078596 0x11c015868281e7 0x4261fe843e8057))) (q (q (w 0x16a085c4ef011d 0x16e29e81b105e2 0x436023802106e5 0x5d208ac2d31369) (w 0x45e29e82071652 0x2122054c00d0151 0x109a08cc8f3121e 0x20ea08ec109161e)) (q (w 0x1b62091c5510052 0x5c36c40298052 0x4b6606809e802f 0x110463182ff12ad) (w 0x29340e888f313f6 0x1192097c4c906be 0xed4566413183da 0x13443b780730e92)))) (q (q (q (w 0xde01b8850826b 0x27fc186831d0895 0x14e4299805304ea 0x5a09bc20f135a) (w 0x1c4409ec1350aa2 0x4de01b8137011e 0x2b209fc44f0721 0x4fc1d580470a62)) (q (w 0x1c4401b813d011e 0x7b456f4037826e 0x55c41684c50532 0x261a023c15302aa) (w 0x44415c40ad83da 0x12146008331049a 0x2e2088c53d170e 0xdc16240b9870a))) (q (q (w 0x50a09bc4d70a66 0x78a09ec4d70a66 0x2b44023414383da 0x50c12e81950262) (w 0x5dc2a881ed015a 0xdc09e84c70222 0x71a023c137002e 0x2b660680370e32)) (q (w 0x6c4227851f03d1 0x6ec09d811f0646 0x14c29c80dc823f 0x11c01b80ad023e) (w 0x115c10782aa815b 0x11e01b8047015a 0x13a056c4c70221 0x94c3e3404f935e))))) (q (q (q (q (w 0xaec0758aa1024a 0x306c0b881d5057a 0x27433b867d0ce6 0x1a0c01b80170cee) (w 0x2b42244111808e 0x3064088808f180e 0x44601b8047135e 0x1fc08fcc5b0bbd)) (q (w 0x2d8c3d588a50ef2 0x19f4341809d0ce6 0x13a03fc0170cee 0x4fa027c047006e) (w 0x1fc027809d88ae 0xde01b80470222 0xfa027c0710b99 0x303403e407f816a))) (q (q (w 0x446107812c80fb 0x46647983ef0231 0x100c09288b9024d 0x74c0c48559087e) (w 0x134c5b180a5078a 0x113c0dd80250646 0x4b609782aa814b 0x4de088820f006e)) (q (w 0x32a096c20f0259 0x32e62d829905a2 0xa6209dc16d0531 0x6cc03a406d80da) (w 0x4f60f6829880eb 0x1c4a0a1c1b30335 0x18414c41478366 0x1ce039829880c3)))) (q (q (q (w 0xa620a4c1b3106d 0x6cc4ea415391b2 0x57e171829882b7 0xa620b4c1b3066d) (w 0x1f2c14c416b9576 0x5c624d829882db 0x226a0bac1b313cd 0x6cc22841778366)) (q (w 0x60e5da829882f7 0xa620c3c1950531 0x6cc04541898ede 0x62e0d9887a8117) (w 0xa620c8c8e50531 0x25ec14c41938d9e 0x66653c8298832b 0xa620cdc1b30745))) (q (q (w 0x6cc23340ed81da 0x5be0d9816e833b 0xa620cfc4f10531 0x1c14c41a38876) (w 0x69617b8298800f 0xa620d3cae50531 0x150c14c404b8096 0x21e04382988353)) (q (w 0xa620d6c25d0531 0x12414c41af959a 0x6e621282988093 0x48a098c1310531) (w 0x4d414c41238366 0x13e0278298826b 0xa62038c0710531 0x31c14c41b395f6))))))))) (q (q (q (q (q (q (q (q (w 0x136006804c818f 0x49a0dec7110269 0x6fe00681251296 0xde0238013006d) (w 0x133421e82d70755 0x14e41c64047826e 0x11e0238137809a 0x1a4c2f083b916d9)) (q (w 0x72e52680368393 0x35a0e8cc0d038d 0x44408e81cf0392 0x1a4434c803703a2) (w 0x8a023c0470d12 0x30340e7805b030a 0x11c01b81d10222 0x6ac24c8330808f))) (q (q (w 0x1fc416b8185890a 0xdc6068047025a 0x6ae4a3804783a2 0x8c05981610665) (w 0x62420b8129035e 0x52438c820700e6 0x13d40d584b10416 0x12c40c641ab808e)) (q (w 0x46438c41c989ea 0x11c01b81c90356 0x4be01b812f0357 0x4f40d681cb0261) (w 0x6ac023812f120a 0x1fc408b8184808f 0xdc0d58047025a 0x104c1528682808f)))) (q (q (q (w 0xcc30c8313087e 0x1d0460c807a822f 0x2f6c21f407b808e 0x292096c0330626) (w 0x19b4143812d036a 0x19f434180330c32 0xdc03d80470cf6 0x27ec03d80370232)) (q (w 0xeac03dc03700f6 0xdc3368681022e 0x104c23440a5808e 0x1a0406588890bbe) (w 0xcc30c82870cf6 0x45c34180a50ce6 0x1ec01b866d0cfa 0x632052c0470d02))) (q (q (w 0x1a0405284c7022e 0x1ec01b80470cda 0x104c5f88682814b 0xcc30c8313087e) (w 0x32e33d80ad0cfa 0x45e01b81190149 0x19cc08e811f01ad 0x19ec0658683022e)) (q (w 0x1ec05280ad0cfa 0xde01b80470cda 0x31c05980e102d9 0x11e43174047971e) (w 0x1fb4480407b8486 0xd7c03982ec814b 0x187c09985e4815b 0x45452a8564818f))))) (q (q (q (q (w 0x178a065c3ed0376 0xe940d440e1801e 0x5ac3f68782822f 0x63c11a41198332) (w 0xcb41e98600823f 0x1aac0d18023149a 0x18bc09985f4825b 0x2e61f380b8825f)) (q (w 0x4c65c58533013d 0x13a08bc64d022d 0x21ba027c0090e22 0x1860308087014a) (w 0x3082043c98f0d49 0x12cc36d892d0c9a 0x29604387190052 0x6240948853035d))) (q (q (w 0x1c644a3820b00e6 0x4c429980d1039e 0x4c62998b8b0062 0x9d204bcc0d012d) (w 0x34403982e10ec6 0x186c0758396827b 0x1a2452584130832 0x1a64098868d027a)) (q (w 0x14e40118a2d0d26 0x8c02d809711aa 0x25c29c88d5145a 0x14140c540978262) (w 0x133413a8021059e 0x264c344413d8376 0x14e446a8023027a 0x7ec2528697055e)))) (q (q (q (w 0x4c43468c0d0d32 0x1a4c01b86850d22 0x83c01d416b812e 0xee01b8685181a) (w 0x14e40c2c05b0045 0x7ec34b803b055e 0x4c404b816b181a 0xee34980370d0a)) (q (w 0x2160598085035d 0xee4a381370075 0x60a04bc4f5038d 0x83414087c301d6) (w 0xa451f80af0bda 0x304439885730486 0xdc01d80971912 0x2be09880d6812f))) (q (q (w 0x25a052c0a50151 0x26b46068031015e 0x4a40428126812f 0x1f2030c03700c2) (w 0x38a042c037010e 0xec0c980af806e 0x343dd808e81c7 0x316c07082168253)) (q (w 0x1eec09e869b1212 0x30340988085011e 0x21c35186a5012e 0x38c01b869f0d56) (w 0x303401b80870252 0x303404d808e810b 0x226044860a8137 0xec0428bc70135)))))) (q (q (q (q (q (w 0x19408a82d881c3 0x275a032c0d10376 0x38411d80650942 0xe342598719006e) (w 0x25c04281110136 0x12cc04481310076 0xec042809b071a 0x53c09d801c80cb)) (q (w 0x1cc068804f0e22 0xe3438c80650012 0x13e01d81930222 0x196027814900f9) (w 0x17c23182d306a9 0xc8c0d885030612 0x1b2429c802305ba 0xec098803700ca))) (q (q (w 0x13c0a48097181a 0xdc01880a4809f 0x13c0268539181a 0x322404381e08063) (w 0x16c164404f806e 0xdc02780af0f76 0x13e018803b0262 0x4c44d680d7013d)) (q (w 0x66409a405f981a 0xec06981d080cb 0x201c1c6404f809e 0x21602781310376) (w 0x21429c81850591 0xc401d8131009e 0xee0a4838c8063 0x13e2f681330c4d)))) (q (q (q (w 0x201c60680a90061 0xec098805f0376 0xc6018804d0a72 0xee03981af02d9) (w 0xdc0188c8901a9 0x17c0c885a080bf 0x322404a805f806e 0xc401c80370d46)) (q (w 0x2a2c03881a6810b 0x1c610380730e22 0x1cc121820b008d 0x227c0ca80ce808f) (w 0x20aa030c0610486 0x20607783710102 0x1f463a8b810379 0x131c01b806080fb))) (q (q (w 0xe6018803900fa 0xe3429c83a90045 0x73c018807d098e 0x1a34055802e80c3) (w 0x152c34c869708de 0xdc030859500fa 0x25940238704805f 0x227c0388958808f)) (q (w 0x30340238bc70486 0x184018807d098e 0x43a023c02f010a 0x12fc37c86f71152) (w 0xdc042802f008e 0x654300402f80c2 0xe434f8015003e 0xc401780158246))))) (q (q (q (q (w 0xe5a00fc03700c2 0x57c0b8870f0f16 0x1f415882e10042 0x72010c0610a96) (w 0x84011811700ba 0x225430d864d0bfe 0x1a5c34680ab00e6 0x1f4263854b0d32)) (q (w 0x17c00f80610062 0x1a40ea821e8043 0x1cc158815f0092 0xdc08c80c8805f) (w 0xec1d2801c8073 0xe4309828502c2 0x1c14039802f0046 0xc403e84c712ca))) (q (q (w 0x7602f801f00c2 0x5c419684e500d5 0x57c02480690166 0x131c039819f05c2) (w 0x235c4ac402f8b2a 0xbe158802f0073 0x309c44a82830185 0x22a42e886e50c96)) (q (w 0x2f1c121823d047e 0xbc01189bd0c9a 0x7c02f8021003a 0xc4606807d00c2) (w 0x8400e80fd006e 0x7401c803700be 0x76030805f0042 0x7400fc4bf0711)))) (q (q (q (w 0xc400a803700c2 0x47a00ac03700c2 0x152c34b846f00ca 0x7601b80610d0a) (w 0x2594382806500f5 0x7401b80610d56 0x5409686a88043 0x2562017c0370062)) (q (w 0xbc5e38243015a 0x184263801d0042 0x76018807d002a 0x5403e84c70159) (w 0x740c640218062 0x7c018807d098e 0x31a00ec061006e 0x182a00fc04f097a))) (q (q (w 0x180a017c5ed0272 0xbc25e85e50272 0x842d0801f0522 0x5401b80310102) (w 0x13a00fc01d00c2 0xd7c4bc8c6308e6 0x7c25f89050d46 0x5451c801d001a)) (q (w 0x184018807d006e 0x14f40168030802b 0xb200ec07d002a 0x8b4206401f8a7a) (w 0x742bc89048043 0x5603e801500c2 0x5433c84c301ed 0x540868c0d037a))))))) (q (q (q (q (q (q (w 0x6f200ec1bd097e 0x19ec00e80d90566 0x7600a86811832 0x1a0a016c2330d55) (w 0x12e41b9402f957e 0x19b4017867c8063 0xbe00a80370cde 0x130c0824039837a)) (q (w 0x940de80150cf2 0xe600e80390992 0xcc30c81d902a1 0x742bc80388077) (w 0x161a00ec0150026 0xe600e8015019a 0x5400e80cd0215 0x11c0dc8c06808f))) (q (q (w 0x5433b40398072 0x177c007859c808f 0x19b45c28b910916 0x7401c81d90ce6) (w 0x5433e80370cde 0x5433e84ef0062 0xf4007c0470072 0x35c5aa4031802a)) (q (w 0x540668c19011e 0xbc018800f003a 0x5401b866e801f 0xe600e80dc8063) (w 0x5409f80a30d05 0x6c42738998808f 0x10c03a404987be 0x3ac3d588a5081e)))) (q (q (q (w 0x112406b405d883e 0x19b202fc0470072 0x5401b866f0076 0x5433e805f001e) (w 0x273c1b4843e806f 0xf7c00e810907be 0xdc01c853100a6 0xbc06b400f801e)) (q (w 0x4a007c00f008e 0x4c007402f802a 0xac336400f802a 0xae018800f002a) (w 0x5434089af0001 0x544d74031803a 0xac0824015803a 0xac63a8031005e))) (q (q (w 0x76018802f003a 0x54606809d011d 0x1bc2007c00f003a 0xa2c007401581ce) (w 0xae102800e803b 0x3a017c103001d 0x3fc00740318202 0xe6074800e806f)) (q (w 0x3a01dc277001d 0x9f4007404784f6 0x6e00d800e80a7 0x3a02fc28d001d) (w 0xa4c00740618426 0x1a63ee800e80cb 0x3a035c76d001d 0x26dc007407182b6))))) (q (q (q (q (w 0x1f61b7800e80f7 0x3a040caf1001d 0x1cec0074085983e 0x2265d6800e810f) (w 0x3a04ac8b5001d 0x5dc0074097977a 0x2760bd800e8137 0x3a04fc0f5001d)) (q (w 0x288c00740a39162 0x2a6639800e814b 0x3a045c08b001d 0x32bc00740ab844e) (w 0x2be53a800e815b 0x3a061c4b5001d 0x1d7400740c790ae 0x336280800e8193))) (q (q (w 0x3a067c113001d 0x228400740d381da 0x36657c800e81ab 0x3a025c04b001d) (w 0x1e840074045808a 0x3e175800e81bb 0xe6c1ab83590121 0x319a048c1b70362)) (q (w 0x6dc04885230606 0x2461ab80a10362 0x5637080150d8d 0x62206cc0d90f45) (w 0x12c04140e1806e 0xaa070c0e118ea 0x38442884d70366 0xdc036812681c3)))) (q (q (q (w 0x106c010406d81c2 0x38600e8a988043 0x1864341828903b5 0x24a071c66f0066) (w 0x2dc2049c1b11686 0x1aaa00ec01d00be 0x1a8c352869b101a 0x19dc525867281cf)) (q (w 0x7c03640e98cfa 0x1cc0a98046803f 0x6c0d28154808f 0xc4017806d01a2) (w 0x8c29880e48063 0x11400d8031008e 0x35c03680d10096 0x2b445ac407380da))) (q (q (w 0x26bc4b2851305e6 0x34402380230002 0x11400d808d01a6 0x7c00381550096) (w 0x5740ac81870062 0x1cc025806d008a 0x6036807308ae 0x1862003c2b3002d)) (q (w 0x10641838413013e 0x30a00dc5db1496 0x6403a401f8296 0x50a018c127024a) (w 0x26c061821902ba 0x18340bc85f6808b 0x11e07882410c26 0x22c0618877003d)))))) (q (q (q (q (q (w 0x14022401f8002 0x12e000801f0006 0x12c0008169070d 0x26a025c4d7040e) (w 0x1b60008711158e 0x12e26b804b06e9 0x30a039c1d703b5 0x1fb416d40758082)) (q (w 0x64031890110de 0x18e3888125024e 0x10a419d84870781 0x1c405680dd11ce) (w 0x25c04d814d0256 0x5cc000871100da 0x1d603a804480e3 0x5bc00e81c11529))) (q (q (w 0x7609281270032 0x11e385804701c5 0x19ea046c2b30c29 0x1a8c30585ed01f2) (w 0x155c000804b097e 0x114000401f803e 0x7e00f80050006 0x2f401185310739)) (q (w 0x7c000812509ae 0x114388808c808b 0x2ec011853109ae 0x7c5688125017a) (w 0x50c06a401f8002 0x43d78085158e 0x11609281270032 0x49c00080c100e9)))) (q (q (q (w 0x1b40ce404b824a 0x6400080450096 0x1d2022c125024e 0x4093804515a2) (w 0x19ca00fc037003e 0x3a022c6030482 0x210c047404b8afa 0xdc133839680db)) (q (w 0x1d600f800f001a 0x80c1d640858d36 0x23601b836b0816 0x1aac35085370389) (w 0x7c351808508ae 0x1a7a042c69f0cde 0x27204dc601091e 0xe43d781bf000a))) (q (q (w 0x7c000821b10de 0x242422b8050800b 0x19bc00f80050136 0x180434f80850046) (w 0x402d8c3680a3 0x23202dc01f004a 0x2c7c350853702ce 0x94000805b08ae)) (q (w 0xb4000405b803e 0x16c3dd86a3010b 0x49a028c0510cde 0x21202dc31711be) (w 0x14602886a31002 0x1202042c4130149 0x4095805300ae 0x181c2be8676811b))))) (q (q (q (q (w 0x3c006800100ea 0x3446e8051003e 0x4028801f001e 0xd144be853a80eb) (w 0x31540cb409b806e 0x65a04fc3d10bfa 0x65a052c6771482 0x29404f867302c6)) (q (w 0x2e145f281c2813f 0x45c28005013e 0x26a002c0750046 0x5f43234075803e) (w 0x182204fc905011e 0x27c309860b038a 0x4482806d0002 0x115c03a8b550046))) (q (q (w 0x4204fc005003e 0x181c33b87ff016a 0x1d40118b55013e 0x14400f800108ae) (w 0xfa429d4005800a 0x28a008c0370102 0x91405080110b76 0x23c03ac8510402)) (q (w 0x27e13f80a88103 0x22c0df804700a1 0xcc08e80370002 0x13f42ae4047800a) (w 0x124049801105ea 0x2ac22b81bb006e 0xd462a4011804a 0x182201ac905011e)))) (q (q (q (w 0x1141208a0f0a92 0x440118b55006a 0x1ed405580870406 0x84028804708ae) (w 0x47401280370002 0x46002801f0066 0x19f41a7865b0d05 0x19cc08e85df0cf6)) (q (w 0x2d5403640218002 0x4401e802108ae 0x24140028051003e 0x36c1cb40118002) (w 0x80c4284021803e 0xcb44d6839d006a 0xce00080230022 0xcc39f88430739))) (q (q (w 0xf2019c0110002 0x7c019833f0096 0x22c0df800500a2 0xd2002c0370002) (w 0x23c42888430406 0x1d0422780910046 0x44196800508ae 0x160008905003e)) (q (w 0x31c0d08175024d 0x12008c03701aa 0x1a8a019c01f0756 0x19bc3508537005a) (w 0x2f92016c0330002 0x23c4218c550afa 0x1c4404e817316aa 0x11b40008b81006e)))))))) (q (q (q (q (q (q (w 0xcc016801f0376 0x5cc015402d800a 0x7c42880370e22 0xac0378126806b) (w 0x1442880370e22 0x1d041b34005803e 0x4019802d000a 0x4403081be805b)) (q (w 0xd9a008c001006e 0x4c29c8033000a 0x16000802d009a 0xefa016c1650de1) (w 0x6ec08381b111ce 0x5fc1944033803e 0x2f94013834b060e 0xcc3708c290d8e))) (q (q (w 0x115c00b80370ad6 0x7c012858f099a 0xd404d4027800a 0x2d40a24045803e) (w 0x1140118c55005a 0x401388510406 0x80c11740278b1a 0x315401f8878808b)) (q (w 0x163400f82c10166 0x1fc43c403f804e 0x11e2c6802318aa 0xd403a803f089d) (w 0x9e00f8027008e 0x243c00c84370189 0xdc0648125024e 0x9e00f8027019e)))) (q (q (q (w 0xce05380370065 0x40028017097e 0x1c404d4035804e 0x20c002801f006e) (w 0x5c25f8027006a 0x1201ac001000a 0xd44d68001000e 0x6404e4005804e)) (q (w 0x40928127074a 0x12c40194007803e 0x273a00cc01f004a 0x20c00f83df0242) (w 0x7c01284b10032 0x7c0db83108033 0x1a00cc019135a 0x1400c8007806e))) (q (q (w 0x7c01e4005804e 0x42002c007000a 0x111a002c005003e 0xc642144007803e) (w 0xdac01580fb00f6 0x1426d81b10172 0x4600f80770376 0x6643c81fb17c9)) (q (w 0x2fc00389490041 0x1400f83e10122 0x9b41838084800f 0x861a880590686) (w 0x1f8c013c0bb0235 0x315a019c0370e22 0xd6520858f0042 0xd45b0899b0fc5))))) (q (q (q (q (w 0x45f2803302c6 0x7c22b80cf000a 0x7c05e85028067 0x1c2c0e6403d800a) (w 0x1f1400d8068807f 0x2ec02b808f0a72 0xdc0028125024e 0x8c0a480a50046)) (q (w 0x8ca00dc0010116 0x19f437986ff0a72 0x9c04e40478002 0x11c00d80278e22) (w 0x401b803d0046 0x6e0198005003e 0x2d845b287af0b99 0xdc01340098012))) (q (q (w 0x9e002801f0002 0x6e00f84570035 0x1e43d78b610fc5 0xa4568856b006e) (w 0x18c47d80d88053 0x48c014808e8067 0x6c02680130a72 0x52a00dc0050002)) (q (w 0x140468053016e 0x12014c01f0056 0x266c01440098012 0xa60028b61006e) (w 0x8630f80210bb1 0x9fc02b82ad1271 0x5e401080890f56 0x8c00a819b0002)))) (q (q (q (w 0x3c0a080228043 0x16c0ec8028801f 0x145b08ad10012 0x2600d8001028e) (w 0x113c00280950021 0x436581470042 0x7c36580e7001e 0x4004870b0036)) (q (w 0x58c01a8be4801f 0x9c073800f0552 0x6c00080090e16 0xcac01c817e801f) (w 0x19c480845d0d96 0x3c02680330012 0x272004c01b000a 0x7c00080371336))) (q (q (w 0x9c2007c00516c2 0x2f40ef40118812 0x42010c01f000a 0x20940394011930a) (w 0x44047856b18ae 0x545aa80011422 0x46007801b0042 0x95c06582cb01e5)) (q (w 0x22401880650016 0x7c03e80110072 0x40078009000a 0x202004c01b089e) (w 0x113c0008a11003e 0x4600d80090e82 0x8634f8c930d41 0x84000809f0911)))))) (q (q (q (q (w 0x3c00480110046 0x2601380010036 0x2cc020804500a5 0x59c0928031024e) (w 0x4c01985350072 0x240338901009a 0x14000801b001e 0x16c18b87348013)) (q (w 0x3c01f401195a2 0x8ec00280110002 0x14004835b08ae 0x210a00dc01f0562) (w 0x1c39f839d0032 0x24008801b0002 0x1e00f8457000a 0x2144421863d10f1))) (q (q (w 0x4401282a9005a 0x1400f8001186e 0x140048a4d000e 0xec01c829a800f) (w 0x52c0aa815700a6 0x6647d87110056 0x14568801f000e 0x4bc1c1804e800f)) (q (w 0x13429c800100ba 0x140008b850022 0x24003800f0026 0x640028009149a) (w 0x1e002801f15a2 0x7c01780cd0015 0xac06a4009800e 0x2ec568801f0296)))) (q (q (q (w 0x2e0028037024a 0xaf400e818108ed 0x3e00280070002 0x14e400783830029) (w 0x104c17480e9002e 0x103c16582590412 0x10c06a8461015e 0x266c00480df0082)) (q (w 0x17c05d80230016 0x2a4092876b024e 0x1c00f8097006e 0x460008b85000a) (w 0x964174800f14e5 0x118405782090596 0x37c020804301aa 0x49c02f80030012))) (q (q (w 0x25c01b80a90016 0x340008005003e 0x2a000c011000e 0x404c806b0012) (w 0x60138005000e 0x37c636895500a9 0x107448780b100be 0x38406480a90016)) (q (w 0x45688007012e 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h125 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,(R u109 Z2307 109),Z3925⟩,⟨Z398,Z1503,Z2664,(R Z4048 u91 91)⟩,⟨(R u109 Z663 109),(R u98 Z1840 98),Z2948,Z4165⟩,⟨(R u82 Z1009 82),(R u109 Z2097 109),(R Z3201 u190 190),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),(R u109 Z2362 109),Z3950⟩,⟨Z460,(R u63 Z1562 63),(R Z2726 u181 181),Z4073⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1944 98),(R (R Z3016 u114 114) u126 126),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1107 82),Z2170,(R (R u63 Z3247 63) u191 191),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1400,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4000⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),Z4110⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2006 u111 111),(R u127 Z3055 127),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1161,(R Z2218 u111 111),Z3328,Z1161⟩⟩,⟨⟨(R u79 Z334 79),(R Z1445 u91 91),(R Z2620 u179 179),Z4028⟩,⟨Z618,Z1789,Z2892,(R Z4140 u126 126)⟩,⟨Z917,Z2046,(R Z3120 u128 128),Z917⟩,⟨Z1211,Z2256,Z3902,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3934⟩,⟨(R Z403 u80 80),Z1516,Z2680,Z4053⟩,⟨Z702,Z1855,(R Z2960 u125 125),Z702⟩,⟨Z1023,(R u109 Z2109 109),(R u63 Z3235 63),Z1023⟩⟩,⟨⟨Z172,(R u82 Z1331 82),(R Z2381 u126 126),Z3957⟩,⟨Z491,Z1606,Z2767,Z4077⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1982 u167 167),(R u63 Z3023 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R Z2193 u171 171),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1413,Z2499,Z4012⟩,⟨(R Z588 u140 140),(R u34 (R Z1729 u2 2) 34),(R u127 Z2840 127),Z4115⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3071,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1171,Z2223,Z3632,Z1171⟩⟩,⟨⟨(R u79 Z341 79),(R Z1471 u157 157),Z2630,Z4032⟩,⟨(R u79 Z647 79),(R Z1794 u97 97),(R Z2907 u128 128),(R Z4153 u117 117)⟩,⟨Z949,Z2053,(R u63 Z3125 63),Z949⟩,⟨Z1215,Z2261,Z3909,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1268,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3938⟩,⟨(R u65 Z437 65),Z1532,Z2691,(R Z4060 u117 117)⟩,⟨Z716,(R u109 Z1893 109),Z2965,Z716⟩,⟨Z1039,(R u98 Z2148 98),(R u63 Z3239 63),Z1039⟩⟩,⟨⟨Z187,Z1356,Z2435,Z3982⟩,⟨(R Z510 u66 66),(R Z1631 u160 160),Z2806,(R Z4093 u117 117)⟩,⟨Z790,Z1987,(R u63 Z3030 63),Z790⟩,⟨(R u82 Z1121 82),Z2199,(R u63 Z3270 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z287,Z1437,(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z4017 u91 91)⟩,⟨Z600,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2852 127),Z4121⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3105,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1180 u95 95),Z2230,Z3773,(R Z1180 u95 95)⟩⟩,⟨⟨Z345,Z1481,Z2641,(R Z4036 u91 91)⟩,⟨Z652,(R u98 Z1826 98),Z2912,(R Z4157 u126 126)⟩,⟨(R Z967 u91 91),Z2057,(R u63 Z3137 63),(R Z967 u91 91)⟩,⟨Z1222,Z2267,Z3915,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1285 u91 91),Z2345,(R Z3944 u91 91)⟩,⟨(R u65 Z447 65),(R Z1551 u126 126),(R Z2699 u114 114),(R Z4064 u126 126)⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),Z2994,(R Z720 u80 80)⟩,⟨(R Z1071 u117 117),(R u98 Z2157 98),(R u63 Z3243 63),(R Z1071 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1367 u155 155),(R Z2460 u176 176),Z3988⟩,⟨Z542,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2815 63),Z4103⟩,⟨Z794,Z1996,(R u63 Z3037 63),Z794⟩,⟨(R Z1154 u151 151),Z2210,(R u63 Z3274 63),(R Z1154 u151 151)⟩⟩,⟨⟨Z310,(R Z1441 u91 91),Z2594,Z4022⟩,⟨(R Z613 u80 80),Z1778,(R Z2881 u184 184),(R Z4136 u117 117)⟩,⟨(R u82 Z906 82),Z2042,Z3113,(R u82 Z906 82)⟩,⟨Z1191,Z2252,Z3896,Z1191⟩⟩,⟨⟨Z382,(R (R Z1496 u95 95) u125 125),Z2645,(R Z4044 u91 91)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1836 98),(R Z2938 u185 185),(R (R Z4161 u117 117) u126 126)⟩,⟨(R u82 Z999 82),(R u109 Z2091 109),Z3194,(R u82 Z999 82)⟩,⟨Z1226,Z2271,Z3921,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R u109 Z2309 109),Z3928⟩,⟨(R Z400 u80 80),Z1504,Z2665,(R (R Z4049 u91 91) u126 126)⟩,⟨(R u109 Z664 109),(R u98 Z1841 98),Z2954,(R Z4166 u126 126)⟩,⟨(R u82 Z1010 82),(R u109 Z2102 109),(R u63 Z3232 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),(R u109 Z2364 109),Z3952⟩,⟨Z471,(R u63 Z1566 63),Z2753,(R Z4074 u117 117)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1948 98),(R (R Z3017 u114 114) u126 126),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1108 82),Z2183,(R u127 Z3257 127),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1401,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4006⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z4111⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2008 u111 111),(R u127 Z3056 127),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1165,(R Z2219 u111 111),Z3488,Z1165⟩⟩,⟨⟨(R u79 Z335 79),Z1447,Z2623,(R Z4029 u117 117)⟩,⟨Z624,Z1790,Z2895,Z4145⟩,⟨Z922,Z2047,Z3121,Z922⟩,⟨Z1212,Z2257,Z3903,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R (R u109 Z2324 109) u111 111),(R Z3935 u117 117)⟩,⟨(R Z404 u80 80),Z1527,Z2681,Z4054⟩,⟨Z703,Z1868,(R Z2961 u125 125),Z703⟩,⟨Z1027,(R Z2114 u97 97),(R u63 Z3236 63),Z1027⟩⟩,⟨⟨Z175,(R u82 Z1332 82),(R u63 Z2388 63),Z3958⟩,⟨Z497,(R Z1628 u160 160),Z2768,(R Z4078 u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1983 u167 167),(R u63 Z3024 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R Z2195 u171 171),(R u63 Z3267 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z249,Z1432,Z2511,Z4013⟩,⟨(R Z590 u140 140),(R u98 Z1735 98),(R u127 Z2841 127),Z4118⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R Z3093 u188 188),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2224,Z3641,(R Z1176 u95 95)⟩⟩,⟨⟨Z342,(R Z1473 u157 157),Z2632,(R Z4033 u126 126)⟩,⟨(R u109 (R u79 Z648 79) 109),(R Z1795 u97 97),(R Z2909 u128 128),Z4154⟩,⟨Z950,Z2054,(R u63 Z3126 63),Z950⟩,⟨Z1216,Z2262,Z3912,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1280,Z2329,(R Z3939 u126 126)⟩,⟨(R u65 Z440 65),Z1534,(R Z2695 u114 114),Z4061⟩,⟨Z717,(R (R Z1901 u97 97) u117 117),Z2966,Z717⟩,⟨Z1051,(R u98 Z2151 98),(R u63 Z3240 63),Z1051⟩⟩,⟨⟨(R Z190 u66 66),(R Z1363 u155 155),(R Z2456 u176 176),(R Z3983 u91 91)⟩,⟨Z512,Z1643,(R u63 Z2808 63),Z4095⟩,⟨Z791,Z1988,(R u63 Z3031 63),Z791⟩,⟨Z1129,Z2200,(R u63 Z3271 63),Z1129⟩⟩,⟨⟨(R Z296 u66 66),Z1438,(R u34 (R u18 Z2551 18) 34),Z4018⟩,⟨Z605,Z1746,(R Z2855 u117 117),Z4122⟩,⟨(R u82 Z901 82),Z2039,Z3106,(R u82 Z901 82)⟩,⟨(R Z1181 u95 95),Z2233,Z3774,(R Z1181 u95 95)⟩⟩,⟨⟨(R u79 Z346 79),Z1490,Z2642,(R Z4038 u91 91)⟩,⟨(R u109 Z653 109),(R u98 Z1827 98),(R Z2933 u185 185),(R Z4158 u117 117)⟩,⟨(R Z969 u91 91),Z2059,(R u63 Z3139 63),(R Z969 u91 91)⟩,⟨Z1223,Z2268,Z3916,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1288,(R u109 Z2356 109),Z3945⟩,⟨(R u65 Z449 65),(R Z1552 u126 126),(R Z2721 u181 181),Z4067⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),Z2995,(R Z721 u80 80)⟩,⟨(R Z1072 u117 117),(R u98 Z2158 98),(R u63 Z3244 63),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2472,Z3994⟩,⟨(R u79 Z543 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2817 63),Z4105⟩,⟨Z795,Z1997,(R u127 Z3045 127),Z795⟩,⟨(R Z1155 u151 151),Z2211,Z3317,(R Z1155 u151 151)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1442 u91 91),(R Z2615 u179 179),Z4023⟩,⟨(R Z614 u80 80),Z1779,(R Z2883 u184 184),Z4137⟩,⟨(R u82 Z907 82),Z2043,Z3117,(R u82 Z907 82)⟩,⟨Z1192,Z2253,Z3899,Z1192⟩⟩,⟨⟨Z383,(R (R Z1497 u95 95) u125 125),Z2646,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u79 Z658 79),(R u98 Z1837 98),Z2941,Z4162⟩,⟨(R u82 Z1000 82),Z2093,(R Z3198 u190 190),(R u82 Z1000 82)⟩,⟨Z1227,Z2272,Z3922,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R u109 Z2311 109),Z3929⟩,⟨(R Z401 u80 80),Z1507,Z2678,Z4050⟩,⟨(R Z694 u142 142),Z1850,Z2958,(R Z4167 u126 126)⟩,⟨(R u82 Z1011 82),(R u109 Z2103 109),(R u63 Z3233 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z146,(R u82 Z1328 82),Z2368,Z3955⟩,⟨Z472,(R u63 Z1568 63),Z2755,Z4075⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1949 98),Z3018,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2188,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1403,(R (R Z2487 u80 80) u128 128),(R Z4008 u117 117)⟩,⟨(R Z562 u91 91),(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),Z4112⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2009 u111 111),(R u127 Z3061 127),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,(R Z2221 u111 111),Z3496,Z1167⟩⟩,⟨⟨Z336,(R Z1469 u157 157),Z2628,Z4030⟩,⟨(R u79 Z645 79),Z1791,Z2904,Z4149⟩,⟨Z934,Z2051,(R Z3122 u128 128),Z934⟩,⟨Z1213,Z2258,Z3906,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1251,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3936⟩,⟨(R Z405 u80 80),Z1528,Z2682,Z4056⟩,⟨Z704,(R u109 Z1880 109),(R Z2963 u125 125),Z704⟩,⟨Z1037,Z2117,(R u63 Z3237 63),Z1037⟩⟩,⟨⟨Z184,Z1343,(R u63 Z2390 63),Z3959⟩,⟨Z498,(R Z1629 u160 160),Z2795,Z4081⟩,⟨Z788,(R Z1984 u167 167),(R u63 Z3025 63),Z788⟩,⟨(R u82 Z1119 82),(R Z2196 u171 171),(R u63 Z3268 63),(R u82 Z1119 82)⟩⟩,⟨⟨Z261,Z1433,Z2512,Z4014⟩,⟨Z594,(R u98 Z1736 98),(R u127 Z2849 127),(R Z4119 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,(R Z3094 u188 188),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1177 u95 95),Z2228,Z3756,(R Z1177 u95 95)⟩⟩,⟨⟨(R u79 Z343 79),Z1478,Z2639,(R Z4034 u91 91)⟩,⟨Z650,(R Z1796 u97 97),(R Z2910 u128 128),Z4155⟩,⟨Z962,Z2055,(R u63 Z3128 63),Z962⟩,⟨Z1217,Z2265,(R Z3913 u117 117),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1282 u91 91),Z2341,Z3942⟩,⟨(R u65 Z443 65),Z1538,(R Z2696 u114 114),Z4062⟩,⟨(R Z718 u80 80),(R u34 Z1917 34),Z2977,(R Z718 u80 80)⟩,⟨Z1052,(R u98 Z2152 98),(R u63 Z3241 63),Z1052⟩⟩,⟨⟨(R Z191 u66 66),(R Z1364 u155 155),(R Z2458 u176 176),(R Z3984 u91 91)⟩,⟨Z522,(R (R Z1653 u80 80) u95 95),(R u63 Z2811 63),Z4099⟩,⟨Z792,Z1991,(R u63 Z3035 63),Z792⟩,⟨(R Z1151 u151 151),Z2204,(R u63 Z3272 63),(R Z1151 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1439,(R u34 (R u18 Z2557 18) 34),Z4019⟩,⟨Z611,Z1763,Z2859,(R Z4123 u126 126)⟩,⟨(R u82 Z902 82),Z2040,Z3107,(R u82 Z902 82)⟩,⟨Z1182,Z2242,Z3866,Z1182⟩⟩,⟨⟨Z349,(R Z1494 u95 95),Z2643,(R Z4039 u91 91)⟩,⟨(R u109 Z654 109),(R u98 Z1828 98),(R Z2934 u185 185),(R Z4159 u117 117)⟩,⟨(R u82 Z997 82),Z2060,Z3191,(R u82 Z997 82)⟩,⟨Z1224,Z2269,(R Z3917 u126 126),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1316 82),(R u109 Z2357 109),Z3946⟩,⟨(R u65 Z450 65),(R u63 Z1557 63),(R Z2722 u181 181),Z4068⟩,⟨(R Z723 u80 80),(R u98 Z1942 98),(R (R Z3012 u114 114) u126 126),(R Z723 u80 80)⟩,⟨(R Z1074 u117 117),(R u98 Z2160 98),(R u63 Z3245 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),Z1395,(R (R Z2482 u111 111) u128 128),Z3995⟩,⟨(R u79 Z545 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2820 63),Z4108⟩,⟨Z796,Z2000,(R u127 Z3049 127),Z796⟩,⟨Z1156,Z2212,Z3325,Z1156⟩⟩,⟨⟨(R u79 Z331 79),(R Z1443 u91 91),(R Z2616 u179 179),Z4025⟩,⟨(R Z616 u80 80),Z1780,(R Z2884 u184 184),Z4138⟩,⟨(R u82 Z910 82),Z2044,(R Z3118 u128 128),(R u82 Z910 82)⟩,⟨Z1202,Z2254,Z3900,Z1202⟩⟩,⟨⟨Z385,(R (R Z1499 u95 95) u125 125),Z2647,(R Z4046 u91 91)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1838 98),Z2942,Z4163⟩,⟨(R u82 Z1007 82),Z2094,(R Z3199 u190 190),(R u82 Z1007 82)⟩,⟨Z1228,Z2273,(R Z3923 u91 91),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1239,(R u109 Z2320 109),Z3931⟩,⟨Z402,Z1510,Z2679,Z4051⟩,⟨(R Z695 u142 142),Z1852,(R Z2959 u125 125),(R Z695 u142 142)⟩,⟨(R u82 Z1012 82),Z2106,(R u63 Z3234 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z159,(R u82 Z1329 82),Z2370,(R Z3956 u117 117)⟩,⟨Z486,(R u63 Z1571 63),Z2762,Z4076⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1958,(R u63 Z3019 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R Z2191 u171 171),(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2488,Z4010⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R u127 Z2837 127),(R Z4113 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2010 u111 111),(R Z3068 u91 91),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1168,(R Z2222 u111 111),Z3613,Z1168⟩⟩,⟨⟨(R u79 Z340 79),(R Z1470 u157 157),Z2629,Z4031⟩,⟨(R u79 Z646 79),Z1792,(R Z2906 u128 128),(R Z4151 u126 126)⟩,⟨Z935,Z2052,(R Z3123 u128 128),Z935⟩,⟨Z1214,Z2259,Z3907,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1267,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3937⟩,⟨(R u65 Z434 65),Z1529,Z2690,Z4059⟩,⟨Z705,(R u109 Z1887 109),(R Z2964 u125 125),Z705⟩,⟨Z1038,(R u98 Z2145 98),(R u63 Z3238 63),Z1038⟩⟩,⟨⟨Z186,Z1355,(R u63 Z2399 63),(R Z3960 u126 126)⟩,⟨(R Z509 u66 66),(R Z1630 u160 160),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4091⟩,⟨Z789,Z1985,(R u63 Z3029 63),Z789⟩,⟨(R u82 Z1120 82),Z2198,(R u63 Z3269 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z275,Z1436,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z4016 u126 126)⟩,⟨Z595,(R u98 Z1739 98),(R u127 Z2850 127),Z4120⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R Z3096 u188 188),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1179 u95 95),Z2229,Z3765,(R Z1179 u95 95)⟩⟩,⟨⟨(R u79 Z344 79),Z1479,Z2640,(R Z4035 u91 91)⟩,⟨(R u109 Z651 109),Z1799,(R Z2911 u128 128),Z4156⟩,⟨(R Z964 u91 91),Z2056,(R u63 Z3135 63),(R Z964 u91 91)⟩,⟨Z1218,Z2266,Z3914,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1283 u91 91),Z2343,Z3943⟩,⟨(R u65 Z446 65),Z1540,(R Z2697 u114 114),Z4063⟩,⟨(R Z719 u80 80),(R u98 Z1932 98),Z2978,(R Z719 u80 80)⟩,⟨Z1063,(R u98 Z2154 98),(R u63 Z3242 63),Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R Z1366 u155 155),(R Z2459 u176 176),Z3986⟩,⟨(R u79 Z539 79),(R (R Z1654 u95 95) u128 128),(R u63 Z2814 63),(R Z4101 u126 126)⟩,⟨Z793,Z1994,(R u63 Z3036 63),Z793⟩,⟨(R Z1153 u151 151),Z2205,(R u63 Z3273 63),(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1440,(R u34 (R u18 Z2560 18) 34),Z4020⟩,⟨(R Z612 u80 80),Z1777,(R Z2880 u184 184),Z4135⟩,⟨(R u82 Z903 82),Z2041,Z3111,(R u82 Z903 82)⟩,⟨Z1190,Z2250,Z3895,Z1190⟩⟩,⟨⟨Z353,(R (R Z1495 u95 95) u125 125),Z2644,(R Z4041 u91 91)⟩,⟨(R u79 Z656 79),(R u98 Z1829 98),(R Z2935 u185 185),(R Z4160 u117 117)⟩,⟨(R u82 Z998 82),Z2064,Z3192,(R u82 Z998 82)⟩,⟨Z1225,Z2270,Z3918,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1319 82),(R u109 Z2359 109),Z3949⟩,⟨(R u65 Z452 65),(R u63 Z1560 63),(R Z2724 u181 181),Z4070⟩,⟨(R u79 Z761 79),(R u98 Z1943 98),(R (R Z3013 u114 114) u126 126),(R u79 Z761 79)⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),(R u63 Z3246 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1399,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3996⟩,⟨Z547,(R (R Z1658 u80 80) u128 128),(R u63 Z2821 63),(R Z4109 u117 117)⟩,⟨Z797,(R Z2005 u111 111),(R u127 Z3050 127),Z797⟩,⟨Z1158,(R Z2217 u111 111),Z3327,Z1158⟩⟩,⟨⟨Z332,(R Z1444 u91 91),(R Z2619 u179 179),Z4026⟩,⟨(R Z617 u80 80),Z1781,Z2891,Z4139⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2045,(R Z3119 u128 128),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1210,Z2255,(R Z3901 u91 91),Z1210⟩⟩,⟨⟨Z386,Z1500,Z2652,(R Z4047 u91 91)⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1839 98),Z2947,(R Z4164 u126 126)⟩,⟨(R u82 Z1008 82),(R u109 Z2096 109),(R Z3200 u190 190),(R u82 Z1008 82)⟩,⟨Z1229,Z2274,Z3924,Z1229⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
