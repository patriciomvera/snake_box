import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1872136 : Store4 := (node (node (node (node (node (lf 548871) (lf 8120639513) (lf 16309313715) (lf 16107651184)) (node (lf 12013707411) (lf 15638012103) (lf 3162411) (lf 15436914790)) (node (lf 1286297) (lf 1540279456911474758) (lf 3187075) (lf 1286297)) (node (lf 7315234829) (lf 860261) (lf 1523747) (lf 7315234829))) (node (node (lf 13355786375) (lf 12550758555) (lf 1693419988130267224) (lf 15436636262)) (node (lf 100615582834835) (lf 8634058123378647646346) (lf 3490127) (lf 138554169589866)) (node (lf 10773348927599370633250) (lf 66526963769369) (lf 13087408144) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 1908841) (lf 15704342563) (lf 96218677297294))) (node (node (lf 13624254603) (lf 811075) (lf 1990843) (lf 128656685744206)) (node (lf 10330573028832560988180) (lf 7583948873) (lf 3408225) (lf 10330573028832560988180)) (node (lf 127005338427527) (lf 1810525) (lf 10201096216) (lf 127005338427527)) (node (lf 1466419) (lf 1925227) (lf 1876142) (lf 1466419))) (node (node (lf 96216999387275) (lf 47834058006599) (lf 3260675) (lf 14630559834)) (node (lf 14698111123) (lf 8929206034056162730178) (lf 3539307) (lf 14698111123)) (node (lf 1400875) (lf 139103322218701) (lf 13087506460) (lf 1400875)) (node (lf 12685090997) (lf 132507057873069) (lf 15436529766) (lf 12685090997)))) (node (node (node (lf 1138823) (lf 136901614297257) (lf 66528306159669) (lf 13825065027)) (node (lf 12013756563) (lf 1663051) (lf 3277107) (lf 16241279077)) (node (lf 1843353) (lf 119311441748119) (lf 3416479) (lf 1843353)) (node (lf 15906218155) (lf 1908965) (lf 1597603) (lf 15906218155))) (node (node (lf 11208417415) (lf 68723570810909) (lf 136905641238713) (lf 16107724912)) (node (lf 100615582834823) (lf 15906480331) (lf 3424599) (lf 136355683172466)) (node (lf 1417385) (lf 123709622509721) (lf 15369109520) (lf 1417385)) (node (lf 7583703057) (lf 66528037642313) (lf 16241680498) (lf 7583703057))) (node (node (lf 11476885643) (lf 1859779) (lf 1135040162709586106) (lf 138552290541646)) (node (lf 14564139161) (lf 7583948817) (lf 3359079) (lf 14564139161)) (node (lf 3825541159) (lf 53332555816989) (lf 119856968712216) (lf 3825541159)) (node (lf 133602945179827) (lf 1630361895557480490) (lf 16241770610) (lf 133602945179827))) (node (node (lf 11745222795) (lf 118211393167559) (lf 3482023) (lf 131956025983066)) (node (lf 8043618171440365453450) (lf 1744981) (lf 3359091) (lf 8043618171440365453450)) (node (lf 129204361732267) (lf 1843297) (lf 123155772080156) (lf 129204361732267)) (node (lf 101717107957927) (lf 9298240007368016167116) (lf 16644489336) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 1116994424628740248) (lf 139104933028083) (lf 14630469699)) (node (lf 15944596496403) (lf 129206509478091) (lf 3522881) (lf 128658296356966)) (node (lf 319523) (lf 118761685827734) (lf 3383707) (lf 319523)) (node (lf 8707709976289488486540) (lf 1612345848116297798) (lf 14362632278) (lf 8707709976289488486540))) (node (node (lf 40133852274697) (lf 139100906021021) (lf 136905573990584) (lf 16912449603)) (node (lf 118209782145171) (lf 13893189830) (lf 3359067) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 9150593986187708924056) (lf 133050571571216) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 132506789404873) (lf 1523886) (lf 132503030849705))) (node (node (lf 15944059559947) (lf 1745091) (lf 1711436585662906428) (lf 15369683030)) (node (lf 50029725442059) (lf 63227623530515) (lf 3506535) (lf 50029725442059)) (node (lf 12416524455) (lf 51133398229021) (lf 133051108442136) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 68727060930667) (lf 1491011) (lf 8929043885775664726162))) (node (node (lf 13892706439) (lf 118211393151111) (lf 3244315) (lf 15369764960)) (node (lf 14832345243) (lf 16443416787) (lf 3506547) (lf 14832345243)) (node (lf 129204361715851) (lf 1859683) (lf 128653330300956) (lf 129204361715851)) (node (lf 828762948696850582) (lf 16175169768) (lf 13825949774) (lf 828762948696850582)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 136905641074869) (lf 827459)) (node (lf 1237015) (lf 120410416439435) (lf 3342661) (lf 138553901154406)) (node (lf 1368227) (lf 66526963769431) (lf 11678122000) (lf 1368227)) (node (lf 792729753094504590) (lf 128108608413863) (lf 1335397) (lf 792729753094504590))) (node (node (lf 2885804043) (lf 1597507) (lf 2072795) (lf 123159127523406)) (node (lf 118209782145159) (lf 6510207053) (lf 3490139) (lf 118209782145159)) (node (lf 127005338443943) (lf 1558296054712582170) (lf 10939990040) (lf 127005338443943)) (node (lf 797232803100295312) (lf 136905372803241) (lf 14362722390) (lf 797232803100295312))) (node (node (lf 1171471) (lf 1745101) (lf 1139544861982818492) (lf 133055269191766)) (node (lf 12550643867) (lf 118211795902611) (lf 3359083) (lf 12550643867)) (node (lf 15637815465) (lf 123709890977997) (lf 11678220316) (lf 15637815465)) (node (lf 7852171285) (lf 68727060930605) (lf 14631223386) (lf 7852171285))) (node (node (lf 1187857) (lf 8486430125394151096454) (lf 3309861) (lf 133055940280416)) (node (lf 1269903) (lf 14564368533) (lf 3375481) (lf 1269903)) (node (lf 8633913990596238000266) (lf 8634112179769926238370) (lf 138548935098396) (lf 8633913990596238000266)) (node (lf 100617260679318) (lf 1990771) (lf 1523813) (lf 100617260679318))))) (node (node (node (node (lf 548875) (lf 101717107974297) (lf 1099011914909499570) (lf 16241868914)) (node (lf 10403111059) (lf 13490512009) (lf 3309867) (lf 15704342629)) (node (lf 1286289) (lf 1540279456911474710) (lf 3219847) (lf 1286289)) (node (lf 11879686315) (lf 893029) (lf 1523875) (lf 11879686315))) (node (node (lf 10134610055) (lf 846779546229620890) (lf 1693419988130267192) (lf 15704342595)) (node (lf 10268893319) (lf 8634058124478159274122) (lf 3539279) (lf 133057014022256)) (node (lf 1384611) (lf 123709622509781) (lf 113259361976336) (lf 1384611)) (node (lf 1450033) (lf 66528037642343) (lf 15704809578) (lf 1450033))) (node (node (lf 10403045515) (lf 1630403) (lf 1925339) (lf 131955220676686)) (node (lf 10330573028832560988168) (lf 5302198289) (lf 3440993) (lf 10330573028832560988168)) (node (lf 127005875298439) (lf 53332555817045) (lf 13087473688) (lf 127005875298439)) (node (lf 1378130076700524562) (lf 59930565173323) (lf 15436464230) (lf 1378130076700524562))) (node (node (lf 9731956871) (lf 56630687948871) (lf 3293443) (lf 15369715802)) (node (lf 12550627467) (lf 8043744303020015894674) (lf 3309933) (lf 12550627467)) (node (lf 1342096881098178570) (lf 9298167940976811344028) (lf 113260167282716) (lf 1342096881098178570)) (node (lf 12416622741) (lf 139104396091597) (lf 15704965226) (lf 12416622741)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 68727329415253) (lf 13826023502)) (node (lf 14161240211) (lf 50033081294923) (lf 3350935) (lf 16242221170)) (node (lf 1843345) (lf 119311441649815) (lf 3441021) (lf 1843345)) (node (lf 12685025453) (lf 1941733) (lf 13825064995) (lf 12685025453))) (node (node (lf 13355901063) (lf 68723570745373) (lf 136904835801273) (lf 16241942642)) (node (lf 118209782161559) (lf 1062970472097464460) (lf 3473751) (lf 138554706460786)) (node (lf 1482921) (lf 136904298930389) (lf 126453501706256) (lf 1482921)) (node (lf 97318524526737) (lf 66528037642281) (lf 16644333688) (lf 97318524526737))) (node (node (lf 13624369291) (lf 598083) (lf 2072701) (lf 119861129461846)) (node (lf 7969822186296669536392) (lf 7584096273) (lf 3408231) (lf 7969822186296669536392)) (node (lf 7046766631) (lf 68725718605909) (lf 123155503644696) (lf 7046766631)) (node (lf 102816619585683) (lf 15772442795) (lf 16644423800) (lf 102816619585683))) (node (node (lf 13892706443) (lf 127007486189767) (lf 3547567) (lf 133055537627226)) (node (lf 1286173) (lf 7852433429) (lf 3391859) (lf 1286173)) (node (lf 102815948431499) (lf 193520556802136) (lf 10469810204) (lf 102815948431499)) (node (lf 101717107957911) (lf 9298226494919463764140) (lf 16912924796) (lf 101717107957911)))) (node (node (node (lf 1335435) (lf 1116994424628641944) (lf 136905641320629) (lf 14631329882)) (node (lf 29139004497941) (lf 113813212455051) (lf 3547567) (lf 131956831289446)) (node (lf 352291) (lf 118211594469526) (lf 83572547584016) (lf 352291)) (node (lf 97318524510375) (lf 1612345848116297766) (lf 14630469667) (lf 97318524510375))) (node (node (lf 900812294115631238) (lf 1135011022027194524) (lf 136904768684216) (lf 16913031292)) (node (lf 12282159239) (lf 13893189774) (lf 3391835) (lf 12282159239)) (node (lf 1368103) (lf 1794139) (lf 136349106503696) (lf 1368103)) (node (lf 132503030849681) (lf 136904835915977) (lf 1425475) (lf 132503030849681))) (node (node (lf 24740957921293) (lf 1679561) (lf 1711436585126035516) (lf 126458199326806)) (node (lf 1270030489893355530) (lf 63228026216531) (lf 3539303) (lf 1270030489893355530)) (node (lf 11342766217) (lf 68725718605853) (lf 136349643374616) (lf 11342766217)) (node (lf 8929061900174174208146) (lf 68726792478797) (lf 1597622) (lf 8929061900174174208146))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 3326235) (lf 126458870415456)) (node (lf 12684861581) (lf 14295916693) (lf 3539315) (lf 12684861581)) (node (lf 129205167022219) (lf 63229100089443) (lf 131951865233436) (lf 129205167022219)) (node (lf 101167352135846) (lf 132506990739632) (lf 14362820694) (lf 101167352135846)))) (node (node (node (lf 873787397950750854) (lf 102816351084699) (lf 9298262528114529304756) (lf 1597541)) (node (lf 47830433718291) (lf 129206509461643) (lf 3408207) (lf 131957099724906)) (node (lf 1400995) (lf 53332287348761) (lf 12214992912) (lf 1400995)) (node (lf 96768768688294) (lf 127558852821190) (lf 1876131) (lf 96768768688294))) (node (node (lf 2885902347) (lf 581699) (lf 2072763) (lf 13825253454)) (node (lf 7896026202252887867526) (lf 7583948877) (lf 3539291) (lf 7896026202252887867526)) (node (lf 127005875314855) (lf 1558295504352788506) (lf 11678187544) (lf 127005875314855)) (node (lf 1080961229026328720) (lf 8855486620552901755048) (lf 14631157850) (lf 1080961229026328720))) (node (node (lf 43431850270731) (lf 1876173) (lf 3162371) (lf 136353804124246)) (node (lf 102814874558611) (lf 133605361377491) (lf 3391851) (lf 102814874558611)) (node (lf 12416524425) (lf 139103322218715) (lf 12215091228) (lf 12416524425)) (node (lf 12416622771) (lf 110016382146554406048989228) (lf 15033876576) (lf 12416622771))) (node (node (lf 9731956877) (lf 8486466154191170060422) (lf 3326245) (lf 136354475212896)) (node (lf 1237135) (lf 16443482325) (lf 3408249) (lf 1237135)) (node (lf 1417261) (lf 8929260084949279064226) (lf 1425443) (lf 1417261)) (node (lf 1515577) (lf 1666395641519816786) (lf 1876154) (lf 1515577))))) (node (node (node (node (lf 548883) (lf 136901614297269) (lf 2007157) (lf 16644522104)) (node (lf 12013723795) (lf 15638143177) (lf 3162419) (lf 15705350250)) (node (lf 1843357) (lf 1540279456911376406) (lf 3375485) (lf 1843357)) (node (lf 12684992683) (lf 958565) (lf 1597475) (lf 12684992683))) (node (node (lf 11208351879) (lf 1548349) (lf 1693419988130136120) (lf 15705071722)) (node (lf 12282175639) (lf 7315496973) (lf 3359063) (lf 136355548954736)) (node (lf 1417379) (lf 123709622509769) (lf 117657408552976) (lf 1417379)) (node (lf 3288702993) (lf 66527500755017) (lf 16107462768) (lf 3288702993))) (node (node (lf 11476787339) (lf 1663171) (lf 1925307) (lf 133054732320846)) (node (lf 12416393367) (lf 7584096335) (lf 3514795) (lf 12416393367)) (node (lf 8486285992611741450374) (lf 53332555817037) (lf 113259898847256) (lf 8486285992611741450374)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 15704899690) (lf 102816619602099))) (node (node (lf 11745239183) (lf 47834057990151) (lf 3350935) (lf 126458467762266)) (node (lf 14698111115) (lf 8929188018558074372242) (lf 3285391) (lf 14698111115)) (node (lf 102816082665643) (lf 9298167940976811278492) (lf 117658213859356) (lf 102816082665643)) (node (lf 16443187381) (lf 139104396091565) (lf 16107618416) (lf 16443187381)))) (node (node (node (lf 1335431) (lf 136901614280857) (lf 68727329415221) (lf 14362001475)) (node (lf 14161436819) (lf 58829979639883) (lf 3408193) (lf 16644874360)) (node (lf 123155772539024) (lf 118761685926086) (lf 3473789) (lf 123155772539024)) (node (lf 15906250925) (lf 2007269) (lf 13825761358) (lf 15906250925))) (node (node (lf 13356032135) (lf 103916399665309) (lf 136905574121688) (lf 16643981379)) (node (lf 12282159251) (lf 1695823) (lf 3490135) (lf 138555109113976)) (node (lf 1482925) (lf 136904298930377) (lf 128652524994576) (lf 1482925)) (node (lf 132503030849709) (lf 108807751488355205353373736) (lf 16912769148) (lf 132503030849709))) (node (node (lf 13624500363) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 123159664394326)) (node (lf 1269787) (lf 1728595) (lf 3424615) (lf 1269787)) (node (lf 7046897705) (lf 51133398294557) (lf 126454038577176) (lf 7046897705)) (node (lf 133603213631667) (lf 1062978719843958954) (lf 16912859260) (lf 133603213631667))) (node (node (lf 113811198697611) (lf 127008023060679) (lf 3383707) (lf 136354072559706)) (node (lf 10478164998020038606868) (lf 14564368595) (lf 3424627) (lf 10478164998020038606868)) (node (lf 102816082649227) (lf 15101305049) (lf 15369207836) (lf 102816082649227)) (node (lf 101717107859607) (lf 7584194665) (lf 1523779) (lf 101717107859607)))) (node (node (node (lf 1597579) (lf 1116994424494424216) (lf 139104933028053) (lf 15033172035)) (node (lf 46731190542357) (lf 120410282221707) (lf 3178821) (lf 133056342933606)) (node (lf 417827) (lf 1777753) (lf 9663963152) (lf 417827)) (node (lf 97318524477583) (lf 1612345848116068390) (lf 14631067738) (lf 97318524477583))) (node (node (lf 900812294652502150) (lf 499769) (lf 2072819) (lf 117661569302606)) (node (lf 14429642887) (lf 13893157006) (lf 3440987) (lf 14429642887)) (node (lf 1324080283297005574) (lf 1558296054712647754) (lf 138548129792016) (lf 1324080283297005574)) (node (lf 132503030833297) (lf 136904835915945) (lf 1597614) (lf 132503030833297))) (node (node (lf 95117487743115) (lf 1745097) (lf 16980549869) (lf 128657222615126)) (node (lf 10537361555) (lf 50033618214931) (lf 3309929) (lf 10537361555)) (node (lf 15637749927) (lf 68725987057693) (lf 138548666662936) (lf 15637749927)) (node (lf 1482805) (lf 68726792478765) (lf 13825917006) (lf 1482805))) (node (node (lf 13892968591) (lf 127008023044231) (lf 3522845) (lf 128657893703776)) (node (lf 8117414155484147122316) (lf 14832836821) (lf 3309941) (lf 8117414155484147122316)) (node (lf 8633913991695816810658) (lf 106993846205060452603936802) (lf 133051376877596) (lf 8633913991695816810658)) (node (lf 101167352135830) (lf 16175169712) (lf 14631256154) (lf 101167352135830)))) (node (node (node (lf 1105927) (lf 12550824107) (lf 9298276040562678857908) (lf 1876163)) (node (lf 47830433718279) (lf 8634058124478226456770) (lf 3440975) (lf 133056611369066)) (node (lf 1466531) (lf 48934106505241) (lf 12483428368) (lf 1466531)) (node (lf 96768768688270) (lf 127558852821158) (lf 15435874339) (lf 96768768688270))) (node (node (lf 9597722763) (lf 614467) (lf 1990891) (lf 15369617486)) (node (lf 1253401) (lf 5302231057) (lf 3318163) (lf 1253401)) (node (lf 100617059360903) (lf 121510733373595) (lf 12215058456) (lf 100617059360903)) (node (lf 1080961229026295952) (lf 9150634525732254580904) (lf 15033811040) (lf 1080961229026295952))) (node (node (lf 43431850270727) (lf 1026937276964864194) (lf 3187075) (lf 138552827412566)) (node (lf 102814874558603) (lf 120410953375891) (lf 3457387) (lf 102814874558603)) (node (lf 15637881001) (lf 139103322218709) (lf 12483526684) (lf 15637881001)) (node (lf 12685058227) (lf 139104396091627) (lf 1491045) (lf 12685058227))) (node (node (lf 792713258540826760) (lf 860233) (lf 3211559) (lf 138553498501216)) (node (lf 10403111055) (lf 16443416725) (lf 3424633) (lf 10403111055)) (node (lf 4094009387) (lf 8929278099347788546210) (lf 1425571) (lf 4094009387)) (node (lf 3825639449) (lf 1666395641519816754) (lf 15436562534) (lf 3825639449))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107875993) (lf 68727597867123) (lf 16912957564)) (node (lf 14161207443) (lf 15638012041) (lf 3195187) (lf 16108003440)) (node (lf 1253521) (lf 1540278906820018198) (lf 3391869) (lf 1253521)) (node (lf 11611234445) (lf 1876195) (lf 1335363) (lf 11611234445))) (node (node (lf 13355835527) (lf 8389107741) (lf 1693419987324829752) (lf 16107044931)) (node (lf 14429659287) (lf 14832738507) (lf 3408215) (lf 138554572243056)) (node (lf 1482915) (lf 136904298930391) (lf 119856431841296) (lf 1482915)) (node (lf 3288670225) (lf 66527500754985) (lf 16241279011) (lf 3288670225))) (node (node (lf 13624270987) (lf 1728707) (lf 1794235) (lf 136353267253326)) (node (lf 14563877015) (lf 6510206993) (lf 3342691) (lf 14563877015)) (node (lf 8486322021408760414342) (lf 68725987057755) (lf 117657945423896) (lf 8486322021408760414342)) (node (lf 100617462112403) (lf 1630362445917470762) (lf 16107552880) (lf 100617462112403))) (node (node (lf 13892722831) (lf 56630151012359) (lf 3449251) (lf 128657491050586)) (node (lf 14698373275) (lf 8929206032956583854226) (lf 3482023) (lf 14698373275)) (node (lf 96218878664843) (lf 9298154428528259072156) (lf 119857237147676) (lf 96218878664843)) (node (lf 16443220149) (lf 132507057627309) (lf 16241836146) (lf 16443220149)))) (node (node (node (lf 1597575) (lf 833265998702641304) (lf 112434528969722038816768052) (lf 14362894422)) (node (lf 7748434236364146507923) (lf 50033081278475) (lf 3473729) (lf 16913309820)) (node (lf 1335331) (lf 118761685926038) (lf 3539325) (lf 1335331)) (node (lf 15906349229) (lf 1892455) (lf 14362001443) (lf 15906349229))) (node (node (lf 13745036271623) (lf 103916399599773) (lf 136905574121656) (lf 16644595832)) (node (lf 14429642899) (lf 1504245711217672206) (lf 3539287) (lf 14429642899)) (node (lf 1876141) (lf 8265118743802991411352) (lf 131951059927056) (lf 1876141)) (node (lf 97318524493969) (lf 136905372803303) (lf 1491118) (lf 97318524493969))) (node (node (lf 7453250302387237781643) (lf 1646787) (lf 1711436585663037500) (lf 14362124374)) (node (lf 50029725442067) (lf 50033618231379) (lf 3457383) (lf 50029725442067)) (node (lf 11879653543) (lf 68725718605901) (lf 128653061865496) (lf 11879653543)) (node (lf 133602945163411) (lf 1941613) (lf 1523894) (lf 133602945163411))) (node (node (lf 11745222791) (lf 127008023109831) (lf 3522841) (lf 138553095848026)) (node (lf 10478164998020038606860) (lf 14832804051) (lf 3473779) (lf 10478164998020038606860)) (node (lf 129205167055019) (lf 15101296856) (lf 126454307012636) (lf 129205167055019)) (node (lf 100617327796375) (lf 132507057856689) (lf 1597626) (lf 100617327796375)))) (node (node (node (lf 1335443) (lf 12685107379) (lf 139104933028021) (lf 15033983072)) (node (lf 954862087519273109) (lf 129207314800843) (lf 3293509) (lf 136354877866086)) (node (lf 811043) (lf 48934106603545) (lf 10939924496) (lf 811043)) (node (lf 96218744414351) (lf 1612345298024710182) (lf 15033720928) (lf 96218744414351))) (node (node (lf 1138699) (lf 175925887434800) (lf 2072811) (lf 119860592590926)) (node (lf 14429905047) (lf 113813011087502) (lf 3473755) (lf 14429905047)) (node (lf 100617059377319) (lf 1558296054712647706) (lf 85772107743256) (lf 100617059377319)) (node (lf 132503030800529) (lf 136905372803273) (lf 13825851470) (lf 132503030800529))) (node (node (lf 95118293049483) (lf 1876169) (lf 16980549853) (lf 131955757547606)) (node (lf 10537361547) (lf 63228026183699) (lf 3342697) (lf 10537361547)) (node (lf 12416589993) (lf 123709890978005) (lf 10940022812) (lf 12416589993)) (node (lf 7852171315) (lf 68727060930637) (lf 14362787926) (lf 7852171315))) (node (node (lf 7600842263877932630150) (lf 7896134315035445444742) (lf 3178789) (lf 131956428636256)) (node (lf 1269911) (lf 16443449557) (lf 3252619) (lf 1269911)) (node (lf 8633859947400709554314) (lf 133606435250403) (lf 136349911810076) (lf 8633859947400709554314)) (node (lf 101167352037526) (lf 16175136944) (lf 15033909344) (lf 101167352037526)))) (node (node (node (lf 1543626759) (lf 12550824091) (lf 2039929) (lf 15435874371)) (node (lf 10268893331) (lf 8634004080183119200394) (lf 3457359) (lf 136355146301546)) (node (lf 1859747) (lf 66526426882073) (lf 9664225296) (lf 1859747)) (node (lf 96768768655502) (lf 127008761233574) (lf 15436374118) (lf 96768768655502))) (node (node (lf 10403029131) (lf 680003) (lf 1990875) (lf 126457662455886)) (node (lf 48929945346069) (lf 6510207049) (lf 3375457) (lf 48929945346069)) (node (lf 127005875364007) (lf 990912328639266970) (lf 12483493912) (lf 127005875364007)) (node (lf 1080961228892078224) (lf 9150666052578913616040) (lf 1425509) (lf 1080961228892078224))) (node (node (lf 9731956875) (lf 1630279) (lf 3227907) (lf 123159932829786)) (node (lf 12550627475) (lf 133605092909203) (lf 3506539) (lf 12550627475)) (node (lf 15637749897) (lf 123709890928797) (lf 10469531676) (lf 15637749897)) (node (lf 16443154611) (lf 132507057873101) (lf 1876150) (lf 16443154611))) (node (node (lf 1204243) (lf 14564270279) (lf 3326247) (lf 15435874405)) (node (lf 10335993998) (lf 1761367) (lf 3449251) (lf 10335993998)) (node (lf 7315234859) (lf 827491) (lf 1491107) (lf 7315234859)) (node (lf 3825541145) (lf 1666395090623021106) (lf 15704997994) (lf 3825541145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42357c1a90a31 0x1322358c23b0482 0x11415944c98a22 0x19cc1d1867a8d67) (w 0x11ae23584908d6b 0xad2248c4ff09f9 0x13fc26146b78046 0x108235dc4fd0d73)) (q (w 0x132427c46bd8746 0x125c25e84788d7f 0x133a23cc24d0242 0x133e1cb846988d2) (w 0xefa360c15103e9 0x10c15946c382aa 0x1b1e0b781a08d8b 0x3fa242c5010909))) (q (q (w 0x79420e46c9816e 0x1b2e1ee83f0883b 0x1302366c13f0739 0x6a367c5070a12) (w 0x1752368c60f0b22 0x6a369c5af00ea 0x174c2bf86d580d2 0x1b542e646d78b5e)) (q (w 0x141236ac5ad0c66 0x139c24f46d988da 0x128626284a0893f 0x12fc36dc5110961) (w 0x184c2ca801a8dbb 0x16b4319801a8b2b 0x165c30b801a8c67 0x17bc2c1801a8b2f)))) (q (q (q (w 0xd841ae825c8b07 0x18e403a85bc8c2f 0x9742cd801a8dbf 0x1b8627f84a88b37) (w 0x13e4252c5110949 0x174c2bf801a8dc7 0x1b96370849c8aff 0x17a2373c13f03f1)) (q (w 0x1ba62ed85d70632 0x141a375c4a5097d 0x1d407f46ed8a12 0x19442c881308ddf) (w 0x194624a824c8b23 0x16b634785ad0261 0x1196090846508f5 0xc3a23dc0e701fd))) (q (q (w 0x1a42db46f185ba 0x4740fc46f380d6 0x37c2ca46f58232 0x3fa37bc0e701c6) (w 0x1bee07186f980d2 0x1bf612182470625 0x129c259c5090965 0x10b2380c3370dff)) (q (w 0x11a425544118822 0x1c1618283950e07 0xaca383c24304f5 0x4fc0d047098526) (w 0xacc13d804d0e17 0x1992386c06d056a 0x682387c69505a6 0x89c2e6471182da))))) (q (q (q (q (w 0x9241cf47138ab2 0x16d400d47158486 0x1bd400d457d8afa 0x6a38bc6fd0deb) (w 0x19d22c6c60b0b1a 0x5b40ce471986e6 0x51238ec06d0e37 0xe3421741458232)) (q (w 0x72c0fa471f8712 0x172a391c0a10e43 0x197a392c5b90632 0x15a62b4867d06a6) (w 0xfda26cc51109b1 0x4ac108467d8742 0x13fc27642118426 0x13b628884e88427))) (q (q (w 0xfda288c3cf07e5 0x9c415a472782ba 0x90c12282b08e53 0x13a636c84e88e57) (w 0x13f422884670a15 0xfae1c583ea88cf 0x13ea27ec02b0569 0x140422d46d98dda)) (q (w 0x48400384770e5b 0x1cc628484ea8e5f 0x132a399c3cf07e1 0xe5c275c4eb0a12) (w 0x116c003473587fe 0xa64159445b88ba 0x1cde01682b488bb 0x114239cc18302f1)))) (q (q (q (w 0x26407f473b880e 0x1cfe03a82b28e7b 0xdea3a0c0710565 0xaca1bdc11f070e) (w 0xb2433b4743852e 0x1d1e16586428e8b 0x6723a4c4e709b9 0x6720c2c1850316)) (q (w 0x142426d474b829e 0x1d3617882e489b7 0x19223a7c4050849 0x1d42be4751880e) (w 0x3842c1475380e2 0x1d5e1e884528eab 0x23c0f182f9012d 0x9a4191825c83c7))) (q (q (w 0xdba134c313061e 0x13323acc2ed05de 0x1b040a244cd89fe 0x1b061ac825c89ff) (w 0x1d6e014802d0625 0xfc41fa81590779 0xc8c192825c8ebb 0x1d7e196825c864b)) (q (w 0x106a3b0c1290429 0x1d8e216843303ca 0x1092360c3570d81 0x1d9e2038765863e) (w 0x6ee0de81290375 0xada0dec1710341 0x5440a2476980ea 0x1db627f81f88ed7)))))) (q (q (q (q (q (w 0x14e62a185390035 0x11b6236850508a5 0x934003872d0929 0x244018802f092b) (w 0xbe06080c3012a 0x19a2018c1230035 0x7e204ac5270592 0xe8421740c1839a)) (q (w 0x48e1c383788187 0xd921bcc27f04ed 0x10c21b1c36304b2 0x7d21b2c42d02ba) (w 0xa3c24a4543838e 0x11b4258472d8516 0xf441e2446d866a 0x8414180348963))) (q (q (w 0xebc1fb402182b6 0xb54167849482b7 0x12560d1867c8507 0x12da33ec32b0ebd) (w 0xf2419a84dd09ce 0xb9a273c28d09bb 0xc4a3afc443087a 0x1d2c0d0476f84de)) (q (w 0x1b1602586c48e97 0x1dc619b86dd06d5 0x12e41fd84c509e1 0x1dd616385188ee7) (w 0x12a625486b906d5 0x156235cc14f0289 0xd1c1a485cd0462 0x126624c824c8463)))) (q (q (q (w 0x141c28484c106d5 0x142603580fe8a0f 0x14ea256c4c50959 0x9ea3bbc31f0212) (w 0xe4213dc2b10e82 0x55c0fb47418746 0x130c37083028ef3 0x1df604381f48ef7)) (q (w 0xed41ce81510865 0x1e0609d839c8eff 0xb413b43b5876a 0xe7a3c1c39b073a) (w 0x10b2361c39b0d86 0x5541dd4785875e 0xc4c05583308f0f 0x125c1264331861a))) (q (q (w 0xe5c0a583ac849b 0x131425c44978722 0x131605b85ae8973 0x1d062e187410b8d) (w 0xc323c4c0e70b61 0xebc1f8478b84de 0x1e3e09983928f1b 0x48a1bdc24906f5)) (q (w 0x4740e94123823e 0xb8e12382e283a7 0xdf220dc38d0835 0x90c13b437d823e) (w 0x74608e81d084ef 0x5d2173c24705cd 0x46c0bc41758236 0x5de08d817682f3))))) (q (q (q (q (w 0xb92170c24705c1 0x4640a342e5848e 0x9e61218278828f 0xa8220ec38d0839) (w 0x91414f42a1848a 0xa76122829c853f 0xeea151c2450545 0xe241df43bb8712)) (q (w 0xfa61c583e8877f 0x1d4a1dec3890779 0x91c3a6475380d6 0x1ce608d87388e9b) (w 0x1d7a1bcc24306f1 0xe041d6475f848e 0x103e1c2840e875b 0x4d208ac1150385))) (q (q (w 0xe0c1ed41118222 0x58e0898162826b 0x6f208bc11706e9 0x5438641bd80d2) (w 0x9a637e82688387 0xa0a1bac23d0e59 0x118c0034283847e 0x117e22f800687b7)) (q (w 0x482003c461000d 0x124c237412188ee 0x118e249847488c3 0x121a237c5010901) (w 0x13dc22f44758a06 0x1e272800688bf 0x9321edc4bd07b5 0x122c239424d897a)))) (q (q (q (w 0x11de245847e88e7 0x6a08cc1190035 0x47c00d4127824e 0x43e087801a823f) (w 0x6a08dc11b0035 0x49400d411d823a 0x11fe2c3801a824b 0x6a240c5990035)) (q (w 0x16a400d44878b3e 0x124e2d2801a8917 0x6a25ec5570035 0x168c00d44e58b56) (w 0x6e28b801a89ef 0x4c2006c00d0261 0x5c09840138026 0x4c62c48130802f))) (q (q (w 0x45e1bf8241022d 0xdf2091c2490245 0x92408f437d870e 0x43e2c2810e823f) (w 0x12021bfc23908fd 0x1874098447f8c36 0x120631084868263 0x124a243c62b0915)) (q (w 0x158425e448b8c52 0x12f631784e48927 0x6a272c62509ed 0x240e1401b8a42) (w 0x13de259849a8387 0x63409483bd07ed 0x16c2280c75d07d6 0x3408e45038882))))))) (q (q (q (q (q (q (w 0xe9c23c45178026 0x2cc35c43a5874a 0x1db2290c1f503e6 0xaba2abc00b010e) (w 0x1bfc19d45618dca 0xac402382a08b0b 0x6341f542b1856a 0x11b22c3c3f107ee)) (q (w 0xa24159458986a6 0x2cc056811e8b33 0xb8e04382e28b3f 0x4c00b800d0af9) (w 0x169616485b68b47 0xc4a2d4c00b01d1 0x13a4226427584ea 0x101c1b983d107f6))) (q (q (w 0x16ae057811a89d3 0xcd230dc2130939 0x1bb426544f789ee 0xf443a0844d0c3b) (w 0xa34236462f86e6 0x12e426846e587a2 0xa341318391066a 0x171422285b08e1b)) (q (w 0x18ba274c4e90e5b 0x1cb42e185c7080e 0xb4c2dc830d04be 0x13a62e385c309d2) (w 0x141425287770601 0xf44361844d04be 0x16c422285c506fa 0x101c2e085b505a6)))) (q (q (q (w 0x171c28185c90b96 0x1b0e262830e8c5f 0x172c274862f0b72 0xbd41a085030b92) (w 0x17341ab85bb05de 0x16d42e0825d06ba 0xfec1e1844c89d3 0x13b41e1c6ed066a)) (q (w 0x101c27c84fb0db6 0x18bc3bb84208c5f 0x11142e285870742 0xd042dc82d30b62) (w 0x172c20383570b76 0xd742e685030b92 0x13a42da85c104ba 0x18be24f82ae89d3))) (q (q (w 0xbbc17a86c309d1 0x13a62da85c104ba 0x1cb6287846b046d 0x1c4c08584530d5e) (w 0x17141e881fb0b9a 0xd042e385b1088a 0x1c1c15a46af8b9a 0xa84023c0470012)) (q (w 0x1c342db874184f6 0x16c422285c506e6 0xb4c35787850b86 0xd7c1ae83410b72) (w 0x140c2e483570b76 0x13a421683a10862 0x170412e82f505f6 0xbd417786c30b6a))))) (q (q (q (q (w 0xdbc2da85c104ba 0x2cc056857c86bf 0x1abe012811889d3 0x89c233c4670849) (w 0x1564361c40706a6 0x14ec18f8201020a 0x93427147778212 0x1d242554135826a)) (q (w 0x98c1b98301078a 0x1732271c2d3051a 0x1dde2d887770876 0x11e23c8c4070b99) (w 0x16ea1ebc3d907ae 0x16c43bb83d9888e 0x9741af83230b72 0x17242e585b50b82))) (q (q (w 0xcac1af43238a06 0xc8c2da85c104ba 0xd7e04685568647 0xc4a23cc7730669) (w 0x17042d14773804e 0x1dde053830e8b47 0xb9a3c9c3d10899 0x1e56188830d010e)) (q (w 0x1e5e16381070a31 0x9d2136c26d0735 0x141c22840b98172 0x1e6601b845a84eb) (w 0xe723c9c4070f25 0xdaa3cdc39f0502 0xa14365477b8ef6 0x1e7604481f48d97)))) (q (q (q (w 0x14423cfc2630601 0xec42c345118742 0x10ec2d843b184a6 0x1e8e0e681f28f43) (w 0x7e40fb81db03a5 0x1e9e05981430f4b 0x9723d4c3150861 0xecc1cd47ab876e)) (q (w 0x9b61d9826c8f5b 0x1d8a3d7c2fb0ec5 0x19423d8c255076e 0x11bc0b146518f32) (w 0x72c0fc446f8242 0x1ece10284308f33 0xee41f981570865 0x60c0dc47b587ba))) (q (q (w 0x1ede1a0836e8373 0x1ee612a82590645 0x1eee1b586dd0671 0x1eca3cfc2d30f3d) (w 0x9bc1cd47b38826 0x9c435b83108f7b 0x1aee35d836a8d6f 0x103e12684f5081d)) (q (w 0xc3a14dc29b0565 0xaa41f844f58162 0x2940fa47bf8b0e 0x1f0e1ee83f48f83) (w 0x171a244c4890229 0xbb417347c58596 0xc44043878a8f8f 0x12b4278478b84de)))))) (q (q (q (q (q (w 0x9ae13587ac8f93 0xc023d6c2d30605 0x1bfc18347cb85a6 0xc7c2e546ff866a) (w 0x9fc36582b08f9b 0x105c21846cb84a6 0x1f4625084de8f9f 0x1d8a3e9c3af0735)) (q (w 0xbdc20d47d5887e 0x1f660f3842e8faf 0x7cc0fb80ad03a5 0x9d61aa82748fb7) (w 0xfec1fe82d10229 0x4842638485022e 0x119a08bc3d708ca 0xea408b42d1880e))) (q (q (w 0x1af411582290756 0x11443c9844d0842 0x1bb425f84ed080e 0x45e26184910982) (w 0x462114c31b0b71 0xc42043c029010e 0xb242f2422b84e2 0x1754164851a84e3)) (q (w 0xeae16385da8753 0x146a1ebc2cb0bc9 0x16bc3698065058e 0x113610085e88843) (w 0x177c00b80130afd 0x131e1a4877088cb 0x672232c00d08c9 0x2bc2bf46bd835a)))) (q (q (q (w 0xada3eec0b50f27 0x51c0d042b780da 0xb4c38041478e96 0x1ce40d047018f96) (w 0x1d415a4739833e 0xeae1d5851a8fbf 0xcd2171c2ed05c5 0x1e7a36ec36b0dba)) (q (w 0x1e7a2b0c2630ac2 0x15fa2c2c2d30b0a 0x11923f0c0e301be 0x1afc1ca44658bbe) (w 0x177e10083a3084e 0xfea35fc7af0859 0x77c0e847af89d6 0xc34043831083a3))) (q (q (w 0x1f8e0d683f4810f 0xc42275c4eb07f9 0x21408e47e58f8e 0x1fa6026873e8fcf) (w 0xc3c3f5c27f04f1 0xa7c19f47ed8626 0x1fc609f81f68fdf 0x1fce08d81190341)) (q (w 0x91612182450ed1 0x432394c0750e51 0x1340a347698192 0x1fd615a82b304de) (w 0x1fde3ae82a90565 0x7d23fcc25f072d 0x514095815103a6 0x1f9418947fb8f4a))))) (q (q (q (q (w 0x1ffe1d083928ffb 0x200614282810621 0xe5c1e484db0995 0xc3c01387ea9007) (w 0x1ffc21747eb8626 0x94013839e8fff 0x201e1fa8600900b 0x1b42404c1570e4d)) (q (w 0x2ea405c0b3015a 0x3fa05dc0090022 0x2cc3f3480d9016 0x113a407c1f703e6) (w 0xa0415a46d98db2 0xdcc1e345878b0e 0x204e15382a09023 0x19f240ac2810e0d))) (q (q (w 0x9fc38348178e12 0xcb41b3836e9033 0x206e10d81f8865b 0x14c397481d8342) (w 0x244076405180a2 0xb2428e4053819e 0xd9a40fc5f10e5f 0x120a078c36f01e2)) (q (w 0x121a1edc16307b6 0x20863458013001a 0x17ec009800d0b05 0x209616486009047) (w 0x66a403c2c9100d 0x4c006811b0232 0xc643b848278262 0x66c02186ae9053)))) (q (q (q (w 0xb4c3b846af833a 0x20b6163851c9057 0x20c6032882f8be2 0x20ce2f888070a39) (w 0x209a41ac0171045 0x1cb43ab4827802e 0x108a41bc22706a6 0x6b435746d98db2)) (q (w 0x4f405481f89073 0xf441d186d88153 0x27c06f80fe8db3 0x20f611081a09077) (w 0x46a41fc08903f1 0x66c0cf816700de 0x3243bb4841835a 0x211635d84249087))) (q (q (w 0x211e01280750289 0x9da424c2c70da5 0x5440cd42778f36 0xb4c414484b82ae) (w 0x213626784b69053 0x14742fb82c70be1 0x3fc083810900ea 0x5a439c484f8b62)) (q (w 0x72c42748518342 0x1e2c392485383f2 0x172403b840704ea 0x110407f85cd0e26) (w 0x16c4008800b0876 0x32408385590b96 0x51408485bd0202 0x214c00582070416)))))))) (q (q (q (q (q (q (q (w 0x6a4163864290ab 0x1144287846b046e 0xd541a3856690af 0x192242bc40710ae) (w 0xb1c3224859858e 0xb24352485790ae 0x215e42c88570c8e 0x14ac29684070db1)) (q (w 0x14d429885330a5e 0x215c3a286de8db3 0x8cc0c787e30db2 0x65c03a8223044a) (w 0x110407f8101020e 0x42421d8445088e 0x1b7e1f287e28db3 0x1d16083882d0bed))) (q (q (w 0x213a416c2c70bed 0x7a442a813f0db2 0x82c10181fb10a6 0x213e03780fe8db3) (w 0x6c08482c70b2d 0x1a403287530b1a 0x214e36c80ff00de 0x42428c82c70b79)) (q (w 0x1d4c2db8855820e 0x16da36cc8530db2 0x1b6407f47758eea 0x1b6421080fe8db3) (w 0x108408485da8843 0x173a062c0c50db2 0x175a210c0c50442 0x179c01680871052)))) (q (q (q (w 0x8342f484410342 0x1bc07185d3019a 0x4242ed83490192 0x3642ad87e10b5e) (w 0x3142e780e70bb2 0x5440cc420d8842 0x20e41eb46d982ae 0x108410686d908ca)) (q (w 0x41c084851b0bb6 0x174c3f080df00de 0x83606285af0b9e 0x15e21ebc2c70e8d) (w 0x17da210c3470692 0x1804232c51d0596 0x1d1e09e81a08af3 0x38c4174839841a))) (q (q (w 0x20be06f882e90a7 0x20bc00d82c70b19 0x37c2cb482f90a6 0x1472429c5f701c6) (w 0x216e30088578596 0x914417485d81be 0x217442d80e30fe6 0x6b40d5810910a6)) (q (w 0x3e40628839033a 0x2e43f54839818a 0xb4c22085c88173 0x16ec16688430b72) (w 0x217606285b10f12 0xc54392822b0b6d 0xd2442e87710f2e 0x15f42ac81090b7a))))) (q (q (q (q (w 0x16ec07180df01b2 0x33441c87890b62 0x834052820b018a 0x38c3a387168457) (w 0x80c421808b1046 0x5a3c4c0a5040e 0x1c5a3cbc0df0bf6 0x38c052878900de)) (q (w 0x80c10387971046 0x1a2c1a488288f13 0x1a342b686710cc6 0x4f400680c10212) (w 0x1bd42b6c5a3014a 0x39c06c87890b22 0x168c3cb882301c6 0x314066822b0262))) (q (q (w 0x294103820b0406 0x3642b6422b841a 0x164408d882301ce 0x12406681310f2e) (w 0xd2439287708adb 0x334084885d0b7a 0x3642ac80e70b76 0x81c115856d02ca)) (q (w 0x31410682030416 0x1e2608388568deb 0x42441cc6010bee 0x1bd42d8813d1082) (w 0x81c2b6800b001e 0x31410682030416 0x1d3c20146f58456 0x48c26186030922)))) (q (q (q (w 0xd2409f836b1052 0x42442988510632 0x17cc30280cd03f6 0x81c2b685b102d2) (w 0x22410682030416 0x17d406a855d0116 0x12437a858301c2 0x20ca3a7c0c50456)) (q (w 0x16c43a7806500ea 0x81c2b681890306 0x31410682030416 0x5942be474f8456) (w 0x15b437a874f01be 0x834103820b0406 0x81e062822b0092 0x7e401680c9010d))) (q (q (w 0x12406f821b0236 0x3a2043c0a50dfa 0x74c080884305b6 0x2a6101800b0152) (w 0x2a438b808b1085 0x12410380870b62 0x31410680a50456 0x4341938214810f)) (q (w 0x2dc0fc81510153 0x840c3807d025a 0x31605b81f90326 0x181c361843d0c05) (w 0x5e41028605086e 0x15742fa80c5002e 0x7ec07c85b10bf6 0x54407080d5010e)))))) (q (q (q (q (q (w 0xc3c18a808903f2 0x2dc38b808b0626 0x1da43fb8268818b 0x18142ef86010366) (w 0x14fc2fe8797040a 0x4cc06a80870bf6 0x9e412f831502a2 0x9fc04481f9027e)) (q (w 0x2dc0458313061e 0x4b40d580a88407 0x354043819d0406 0xc3c04481f902a2) (w 0x2dc06287170116 0x4fc03b40c58b62 0x1dbc42342038fd6 0x31607c80c4840f))) (q (q (w 0x208a106c43501e1 0x1f430281ab040a 0xda4263810d0642 0x8ae2ae80870a7e) (w 0xb9c115820d10a5 0x8413c825304aa 0x4406680870622 0x544021803f01ae)) (q (w 0x16c409f87ed059a 0x31407285f5016e 0xa3411385888043 0x1d7c21a85ff0c0e) (w 0xdb419282ab079e 0xbb426382e710a6 0x17d42f88021062a 0x1fb416685fb0aba)))) (q (q (q (w 0x12c00880cd0dfa 0x314072803f01ae 0x1b142d8813f016e 0x6842d84021818a) (w 0x31402180490042 0x10b422b87628043 0xc4413c880106de 0xfe10a810d0152)) (q (w 0xb7c03280870bf6 0x2340fc815105b2 0x1a438b80750fd6 0x31601086c9016e) (w 0x2092106c8010779 0x314102820d07ee 0x544032851d0be2 0x1fac04681f9032a))) (q (q (w 0x2dc034871700ea 0x1cea062c0210d92 0x202410a420d8e5a 0x8ac40f86008457) (w 0xc3c16385f7064e 0x4fc0fc81db011a 0x1d42f880b7010e 0x8ae36480650a3a)) (q (w 0x314134c1051059 0x1942f8851d0456 0x1b24034871700ea 0x862d880b70042) (w 0x85409e81db03f1 0x67a062c0870b62 0x55c0a885b100de 0x14643e285bc8457))))) (q (q (q (q (w 0x8ac05b80c485b7 0x214441140c58042 0x8142d8813d00de 0x24005822b018a) (w 0xd242ae40218042 0xf741f940c58bee 0x8601085ce8457 0x1bc03280690035)) (q (w 0x76c0f082228037 0x5b4192c6d9041e 0x2d405b80f70afe 0xdb600d8021010e) (w 0xf763ad802d0fc9 0x3fc07384410342 0x38c2bf82210adb 0x8400d836d01fe))) (q (q (w 0x1bd6162852e8b13 0x1c5c396c13d1039 0xdb407f80e30b12 0x5a00dc0210036) (w 0xb7c0f0803f045e 0x65c101822305b2 0x72c0fc8151027e 0xc3a01fc0110016)) (q (w 0xfc28d41e383c6 0x3fc03a80650a52 0x21c00d80df015e 0x2d4427401b8042) (w 0x21c10e81e286db 0x5b41b6811b015e 0x21c10845298042 0x21c1b4810c8b13)))) (q (q (q (w 0xd94107474f80f2 0x1d3c2ed4365864e 0x21c20d858906ca 0x9c21b2c0210876) (w 0xc4440082790f0a 0x1b4c0868327085a 0x9c60f28079010e 0xcd412f862f096d)) (q (w 0xd9413882108b13 0x1d4057801b010e 0x2bc07f819703f2 0x14a416f82d9011a) (w 0x840b6836d0236 0xd9605b871684e3 0xdb413880190ba6 0x1f82138c02102da))) (q (q (w 0x7e2294c0df0e2e 0x884138462f827a 0xb1c33842718042 0x1b243c980fe8e9f) (w 0x1d8e42485da8ebf 0x65c37e811b0f32 0x3641b6875f01f6 0x5b400d8271020a)) (q (w 0x1bc36b42718042 0x1a436483248daf 0x15b4294432581c6 0x76c0f0822301ee) (w 0xc9436b86d9041e 0x15b6043802104e2 0x2dc38b806f0e8d 0x8413883250ada))))))) (q (q (q (q (q (q (w 0x80c3cc456d810e 0xc9c3b146d78016 0x1e418786d70422 0x1d413883250036) (w 0x2bc01080df01fe 0x1d3a108c0870ada 0x4bc31e8233020a 0x784425820f007e)) (q (w 0x84404682230876 0x37c05780ff00ea 0x6c03c82710ada 0x1ef200dc021010e) (w 0x97201fc78b0856 0x63c15581e305b2 0x1ec1198363025e 0x1dc15181030216))) (q (q (w 0x3fc111826d007e 0x2c00880df028a 0x11141be84470876 0x54410a86fd0882) (w 0xc441cc842c80f3 0x1ee17382f105da 0x1ec02f80a9061d 0x3fc01281450232)) (q (w 0x111c37e8219045e 0x1ee0a882150882 0x38c108c3dd0e2d 0x1e42d1807b0446) (w 0x7a40a880b7010e 0x1104223801b0b5e 0x37c10840798042 0x1e40f0822301c6)))) (q (q (q (w 0x2dc01084470882 0x1e600d85af03d2 0x2dc02f80630e2d 0x7e410b802080c7) (w 0x1ee00d85af016e 0x1fac054815d0739 0x1d6417340a9861e 0x2e2054c06b0152)) (q (w 0x1c5c03880270fca 0x1114223837d0152 0x76c06086fd020a 0x1e43cc806303f2) (w 0x16bc0108087016e 0x87c36440a98036 0x7e401080a90173 0x1e400d85af016e))) (q (q (w 0x7e405c80208153 0x6c2d780b700f2 0xf407a810c8173 0xc44013871701c6) (w 0x2dc17682f305de 0x85201ec2e700c6 0xdf41ce815d0856 0x1c5c03587eb088a)) (q (w 0xf41878313004e 0x1ec05480b9088e 0x3040fc879903b6 0x21c37e802100f2) (w 0xf600d85af016e 0x1e602280270e2d 0x86c38b875b03f1 0xc4c03c86c901c6))))) (q (q (q (q (w 0x40c1014079816e 0x78c07f8151040e 0x4406f81cb0f32 0x1e605b80790016) (w 0x40c08583630555 0x61c01f80770546 0x62410a826d04ba 0xdf40bb812d025e)) (q (w 0x3fc0a8843b088a 0xb7416c82df0aae 0x4406f81cb0f32 0x1e405b86fd0016) (w 0x8400d85af007a 0x8740fc403f810e 0x11438b802500ef 0x16bc01e80b701fe))) (q (q (w 0x88401f80210036 0xaba00dc021007a 0xb1c293402189ee 0xfe22085e6807b) (w 0x19ba03cc2c70a65 0x1ee210856706aa 0x14c2054c7510c89 0x1ff205cc535080e)) (q (w 0x12a43d641778882 0x78e1b985e0830f 0x18da101c5a50a31 0x1bd429142078592) (w 0x9541b3421187ae 0x1ec2b4421984a6 0x8c014819e8443 0x10c4142878684db)))) (q (q (q (w 0x1e1c2194271885e 0x9c420d82f704aa 0x67c02281788547 0x55c0a881291096) (w 0xb661d783f28557 0xe4216ec28d0671 0x121409042df8f5e 0x1c1c15382b085e7)) (q (w 0xb4c37f42f784f6 0xd8e39285bc864b 0xd9e302831f0a7d 0xf5e2f4831f0a79) (w 0x108629c831f0979 0x152a215c119101d 0x19ea242c319063e 0x121624285530636))) (q (q (w 0x12a632683210a8d 0x46227bc08d03a5 0x196a2a5c0e101ca 0x7ca242c4850952) (w 0x1c5c36841df83be 0xd6414a833e8953 0xd6630e8392852b 0x154e33a831b0a9d)) (q (w 0x155e2a8831b0cf1 0x1fd2022c0450335 0x1140cf456980da 0x15b63818392808b) (w 0xb4c3d687c907fd 0x38c06f84a88b4b 0xad230ec0b70d92 0x94c2c3467b902a)))))) (q (q (q (q (q (w 0x94c15082b28b0f 0x1b6605687208daf 0xcea37ac0690e35 0x1c6e1468373109a) (w 0x98c38d84450c49 0x4fc315848105a6 0x91430587e10882 0x37c29481190da2)) (q (w 0x4cc06680e30dee 0x1632390c0ff0a53 0x15fa392c119048a 0xdf204fc09f0146) (w 0xc24171437d8492 0xc2605b880a85c7 0x145a04fc0a5013d 0x95c3d84517802e))) (q (q (w 0x1d3e364880c84af 0x103a3a8c00b0f4d 0x242b44385870a 0xf6e08983da881f) (w 0xe92138c71f04e1 0x4c428b43818702 0x5de2238176874b 0x20da28bc4390fa9)) (q (w 0xcf415041a98352 0x17ec41a42a18096 0x15a60118772867b 0x131a3acc13d0f49) (w 0x9bc0a344c785a6 0x1cf602c873c84df 0x16a23adc73b0bd1 0x6240bc45a98012)))) (q (q (q (w 0xfaa3afc19b008a 0x2b42a143eb84a6 0x1d8e14685608a87 0x1fb23b4c3471051) (w 0x6c0fa8717011a 0x192413186988e2f 0x9e613c83108edf 0x7da3b9c75f07e9)) (q (w 0xfac1de47878046 0x9c609f8270877b 0xfae05681cf03f1 0x1b5e3ef86d70e0d) (w 0xdf2357c0490d5d 0x1e6c1df43cb8796 0x2b408d43bf873a 0x150e2a180168f17))) (q (q (w 0x10ba3c9c40704e9 0x4f408c4797875e 0xd243dd479b901e 0x2b405987f28f4f) (w 0x13f603984fc8f5f 0x1ec634a83a30d51 0x7c23ddc0170fe5 0x12f20f8c13d0166)) (q (w 0x1a340068013002e 0x1ef641f80fe8d1b 0x1e7213bc277073d 0x1e6c3d786ef015a) (w 0x6fa3cec24500ea 0xc2437e47c9876a 0x19723eac00f0da2 0xf223fac659080e))))) (q (q (q (q (w 0x1ccc1e347f7851a 0x4cc1d081a102c2 0x11a43a483970722 0x95412c8500878f) (w 0x1cce00d81f48a03 0x21123fec4050805 0x1aec21348018642 0x20261f283f48d77)) (q (w 0x18ca01ac2870069 0x113a3b4c4870ed2 0xd661e8837306b2 0xf4629882c90c89) (w 0x340098017023d 0x7141d24387870e 0x202e00b8118889f 0x1a8a406c2f10835))) (q (q (w 0x11ba40ec6a7080e 0x101c2f4417d82fa 0x24c028481f8bce 0x14607780ed0122) (w 0x88a048c1b30339 0xdaa049c22d038a 0x36c1114825822e 0x20a601581f681b7)) (q (w 0x7343d1802903e9 0x20ce222837c8053 0x1eb215dc2bb0931 0x943c34499863e) (w 0x7340e2841a804b 0x37606e80928837 0x72c111808303e9 0x101c1d183588f0f)))) (q (q (q (w 0x1c36169870c86b3 0x7d21dec3bd07ed 0x1b3c39d48358162 0x1f5c21946cf86d6) (w 0x2dc3f84837885e 0x81410483869087 0x5c006811a908f 0x4c006858c9093)) (q (w 0x1c32426c63d002e 0xe2c1f8470d86e6 0x213e009838b8712 0x17f42fa87630be5) (w 0x197a3b1c5ff0c06 0x165242bc639051a 0x217624985970692 0x4c00b800d0b2d))) (q (q (w 0x34240485f8ce2 0x1a063408013002e 0x682410c0171041 0x2b43cd486180de) (w 0xe341c4842c90c7 0x1bd436c879a90cb 0x21a6032809090cf 0x4523b0c12d0ec1)) (q (w 0x5a442342f385e6 0x1f0604387c0908f 0x1d3e3a7819703f1 0x21ae0d881ad0b21) (w 0x195a1f0c3e10fc5 0x33437747e3858a 0x33407f486d8132 0x21c61db83f690df))))))))) (q (q (q (q (q (q (q (q (w 0x8ae0ae822b0555 0x1eaa155c34708a1 0xf9e1fa83f707ce 0x7cc022826d0fcd) (w 0x8aa3d5c13f0fe2 0xdcc1ff422b8362 0x28605086d090e7 0x7ca0aec15d0f01)) (q (w 0x1e3a3c0c1dd03c2 0x4dc3ed478f8742 0x8ec11f830690eb 0x21e6036874a90ef) (w 0x1e5a43dc0730341 0xebc2f2487d880a 0xb1c298487f8bc2 0xbec20d48818c8a))) (q (q (w 0xbd4142832e85f7 0x61a17ac431085e 0x6ac0ce442f868e 0x14f2441c165033b) (w 0x4dc0cf444d889a 0x4c42441af835e 0x6dc1d248498262 0x1a2c41041b5836a)) (q (w 0x17243cf85c2836f 0x19a2345c5bb0b6e 0x149a410c6a7068e 0x1f6a29ac535068e) (w 0xebc219413b8276 0x924121839a910b 0x222620d8430910f 0x117e22f847101a5)))) (q (q (q (w 0x11c62b1822d1099 0x4c00680170915 0x20260c588089117 0x1cd613183730e69) (w 0x1652446c1831091 0x223e00b8013001a 0x223a445c6871115 0xc84302488f8cc6)) (q (w 0x1f3e10287ce9123 0x2082448c8910a7d 0x1532410c5350596 0x45c33548938636) (w 0x159c33785930cd2 0x114208bc6110cda 0x159e32e865b0fea 0x1a9c334842f0d45))) (q (q (w 0xc4c01687ec8b27 0x15403e431383ee 0x2256144833e8cdf 0x202a09dc12b0275) (w 0x202e0098131001a 0xde2062c0c50be9 0x1952185c02b0616 0xc6c2f943798aa6)) (q (w 0x61c2ca45538a7e 0x2b404c84870612 0xa8615382a0912f 0x1cca01ac15f0069) (w 0x219428b415f816e 0x145e00a87d4854f 0x1c5a30ec2ff0c39 0x44c2374717816e))))) (q (q (q (q (w 0x44e089817c88df 0xf9a09ac3830269 0x1c7c151417d825e 0x45e33081168547) (w 0x18ca00cc0190a2d 0x121c24984bd0f26 0x2e416380a88707 0x164c32b43e7908a)) (q (w 0x164e059878a8a2f 0x3e407383dd0c39 0x9c3f243dd816e 0x62442445698ad2) (w 0x1b4441584868313 0x3341b486f710ba 0x13dc189466181c6 0x215c2b044f783ea))) (q (q (w 0xf0a31cc6390cbe 0x17c21e1c4b30e62 0xbec1b7473384c6 0x1f561b985a48f17) (w 0x17ca3f2c1c10445 0xd4c2ae436786ce 0x21dc306482b8bea 0x2e4165881c90af)) (q (w 0x17da05cc821108a 0x122240ec5f30632 0xc7c2a64007800e 0x1e4c2ac44898ca6) (w 0x20862e485cd0b7a 0xa6a1dec3bd07e9 0x1aec2fb406d80da 0x1a430e46bb8c0a)))) (q (q (q (w 0x72c0fb879b027a 0x6405b815f0036 0x944198401985fe 0x4ac43a42518486) (w 0x217616688948663 0x181243ac13d0a95 0x72c41a481d903a 0x20961aa882490ef)) (q (w 0x94244ac1651091 0x112128c24f048e 0x2c43784899826e 0x226e10085388de3) (w 0x208216dc36905b5 0xda416d81030e26 0x22761b484851043 0x88a44fc0ad0f31))) (q (q (w 0x6840df81ef045e 0x1a40b686f50e96 0x38c07f810d01c6 0x121405c889b00d2) (w 0x2e6223889d06d2 0x8d42aa873b0aa1 0x1eb43d845558402 0x155421284270fea)) (q (w 0x45c25286ed0922 0xdac25f84c10986 0x3fc04c81030442 0x198208bc369090a) (w 0x26428b44c381b2 0x121426180ff022e 0x2e4032844706d2 0x19410840b9913a)))))) (q (q (q (q (q (w 0x2b406f80ff0dde 0x157205cc89d0172 0x15e408bc8250206 0x17e42f685810c06) (w 0xda424286070c02 0x13fc06040b98172 0x110405c4211839a 0xd1c21f85f48a2f)) (q (w 0x14fc10083a30d76 0xda430386010bfa 0xda424285170af3 0xc8441040b98172) (w 0x2e605c80190a76 0x2c60e580b10ed9 0x119205cc4410171 0x16043018891022e))) (q (q (w 0x181c30085f90bda 0x22442bc411786d2 0xb6a05cc0b9022e 0x4042494117820e) (w 0x43c1bf8633104a 0x1b6437d848708fe 0xb6e08b8087014a 0xdfe36c86fb0915)) (q (w 0x45c16d8087014a 0x1bec25442db8172 0xc6408b80a50db2 0x45e05c808705b6) (w 0x45a16dc0ab0951 0x1e2430041178882 0xd1c28382aa88cb 0x7e404687a48557)))) (q (q (q (w 0x45c23280b888ff 0x72c27f87988173 0x12a621d80b8822f 0x4321a4c349030d) (w 0x1bec36844ff80ca 0x121404380a50db2 0x141e00c83690632 0x1bbc3a180d50189)) (q (w 0x13408d859302f2 0x4cc0cf81a10356 0x1f7c39f825f0bbe 0x1aec03282c50be2) (w 0xda429f820110b6 0x20e42fe83a30bde 0x145e25485b106d2 0x12a428b84651121))) (q (q (w 0x119421d860088cb 0x2ac05040b98172 0x37c06c84928143 0x37c24540ab81c6) (w 0xc3c2f9446581c6 0x14e2254c3150632 0x14e2050c0830142 0x2f410a42db85b6)) (q (w 0xb6c2158031024e 0x172a018c2ff04a2 0x110435442158172 0x26405284850692) (w 0xda400c86fb0cb6 0x1a32128c2150172 0x14cc030874b1106 0x15dc06e816d0596))))) (q (q (q (q (w 0x5b405c86a504a2 0x111c3364251842a 0x1e2128c0b904a2 0x3fc03cc64700ca) (w 0x94425e80ad0dde 0x2e430282150172 0xb2e03486c8842b 0x181216dc0ad0ddd)) (q (w 0x12f2128c0b904a2 0x85405c825101be 0x16e205cc0b90c0a 0xad4252825f060a) (w 0x294242836b097e 0xda403580ff0132 0xdac375868a842b 0x8541b483630b72))) (q (q (w 0x946052810c842b 0xd8e0b686fb10d2 0x110410a843b00f5 0x1f9203dc36906c6) (w 0xdcc0c385a50462 0x170c2e485c50b72 0x1340808099090a 0xda403582b301fe)) (q (w 0xbf617e80f4842b 0x61c1a3843b0b59 0x26406e8591036e 0x3fc0268879035a) (w 0x1ac15982150dea 0x110403d8101090a 0x213a10ac3690172 0x1bd406e874b035a)))) (q (q (q (w 0x8543ba816d00d2 0x85605c807b0206 0x8521b1c2630c89 0x6b44474215888a) (w 0x1a437a874b01ba 0x1ec10a85bb02da 0xbb413c407b8172 0x1fac10ac2e704aa)) (q (w 0xb2c05b806b0422 0x1ee03d80110d92 0x133a13cc04d0d65 0x184048442b8266) (w 0x15f40568116899f 0x15de16988728a2f 0xe0a28bc07b0a2d 0x1b643198493044e))) (q (q (w 0x3fc032810d010e 0xe0e1b48221112e 0x1bb4032855507cd 0x225c26080ff0dde) (w 0x216429a43e786d6 0xd1c319810305b6 0x141c1c1810107ce 0x110428b807b0876)) (q (w 0x3fc032803c8707 0x16ec16d80ad0c6e 0xf61c1807b0b2a 0x17fc1e781131021) (w 0x69421b83f1046e 0x10241d083a70702 0x181c21284270a3a 0x11ac3a484f90206))))))) (q (q (q (q (q (q (w 0x3141a283470402 0x12bc25584a50686 0x294181877b0a7e 0x207407f82d30132) (w 0x180c16580690be6 0x17e42f685810bfa 0x1ee01b83690b62 0x1eb418283630d29)) (q (w 0x4405b87fa8227 0x85610a87ec8607 0x1ee05c803d00f5 0x21221a1c03d0b61) (w 0x6840cf88410362 0x101420181c903de 0x1dec1008801059a 0x17cc40e80990a7e))) (q (q (w 0xb2c03486f9014a 0x17ec008801506d2 0x10d40918607068e 0x1ec01e80b90686) (w 0x226203dc07b087a 0x8d442243458362 0x101c1a382ab046b 0x1d72155c6030c0e)) (q (w 0x94e129825b0552 0xb6c056883101fd 0xf403d83430b06 0x6c409b819a80f7) (w 0xf403d85f48553 0x1eba03dc447007b 0xb2c018434381f6 0x1ec2d843638de2)))) (q (q (q (w 0x101c11a86ce8707 0xe443ef8732846b 0x1efc2f983a1102a 0xb340e0833f02be) (w 0x132427683fb07fa 0x14fc100842509f2 0xd041aa855d0202 0x17fc203823506e6)) (q (w 0x110c2fe86030c0e 0xd56046877c846b 0xf403d82350705 0xd8c2f942358172) (w 0x8d418a807b0632 0x1ee01e838306d2 0x10fc03d84390079 0x1ee071803d807a))) (q (q (w 0x37c2ca87690da1 0x37c0184235819a 0xf41b4807b046a 0x8d615585f480f7) (w 0x85203dc07b0891 0x3943aa42ab816e 0xf403d80e706c7 0x8d41c1c44500f7)) (q (w 0xaae03682aa846b 0x8d418c83030be5 0xc642f982ab0706 0xe0c03d8011046a) (w 0x12a404580308557 0xc6419085f30142 0xf41b482ab046a 0x1ee03d84430706))))) (q (q (q (q (w 0xda407180310985 0x28601e80df007a 0x38c018c0310da1 0x28418c803d06d2) (w 0xf4073803d01be 0xadc26487f88143 0xdac4178133097e 0x31426781a106e6)) (q (w 0x16c42fe86030bfe 0x124021804b06d2 0xaae3628214846b 0x2e401e823501d1) (w 0x35c2c142358142 0x8d6050803d046a 0xda405b82ab0061 0xf411a83190be6))) (q (q (w 0x131c2ae40318142 0x8d62f986030bea 0x3240bc80910219 0x1db418786df00ea) (w 0x22400888350fda 0x8d406a808b0106 0x33405c836901aa 0x20c04584a900f6)) (q (w 0x10dc050803d0062 0xc603d843900f6 0x1b14417407b8882 0x1262c18049099e) (w 0x7d41c685010839 0x224041808b0806 0x2e42d884350092 0x1ec0918031007a)))) (q (q (q (w 0x172c018c031087a 0x1ab421d8604807b 0x1812024c187068e 0x121402486a90882) (w 0x1be432d8099014a 0xda425e803d0596 0x1e2024c0310cda 0x2b407f803d05b6)) (q (w 0x181201ec0310092 0xf601e8031088e 0x110c3d280230e71 0x2c004843f088e) (w 0x87c39b81f88093 0x6840ab889480f3 0xdf41cf407b833e 0x22e00585688107))) (q (q (w 0x24612382430619 0x17ca050c06b08b9 0x115c21640b98876 0x8d610086c28193) (w 0x4ea121c06b0535 0xea42f2413b82ba 0xa6e3c885c8848f 0x51a155c2270ead)) (q (w 0x40c28e42b782da 0xb6e16285f68597 0x67a181c28d0961 0xb342c443198366) (w 0x3fa187c30f0622 0xb8c0fa431189fe 0x2a6054864685c7 0xa0a190c0230e8d)))))) (q (q (q (q (q (w 0xabc15e805b00ba 0x100a141c263051a 0xb441442bd85c6 0x9ec004881285c7) (w 0x8c045427b85ee 0xbde44086788117 0x1f220f2c1e5041d 0x10c21c1c1830796)) (q (w 0x9da0efc20503be 0x1f6c0c183211066 0x60e09f87f10f56 0x50c13984450105) (w 0xe0c38540838ea2 0x36a139c13f008a 0x10ec3df40db8396 0xe9e20a87848707))) (q (q (w 0x6363c6818d02b5 0x1aba1d4c0690d79 0x1bec3cd43e78022 0xff604380a50e46) (w 0x46220ec02907b9 0x7dc0fa813d0396 0x36e11780da884b 0x126420386e30ec9)) (q (w 0x115e08581be884f 0x117625384b30669 0xffc1fd81d705e5 0x12a610481f485e7) (w 0x1c82258c13f073d 0x20f407f44bd8282 0x20f225ec4bd0983 0x25c04744c38e6e)))) (q (q (q (w 0x4f4390408f85c2 0xb861468020812f 0x7da141c2c30505 0x75c237441d883a) (w 0x37c20e44c782fe 0xb4c19d40b5816a 0x4c00687ba883b 0x5d43f48178899f)) (q (w 0xf8c1db874082eb 0x1f0c1fa815b07ee 0x10dc13d415b8e56 0xebc1f7842908b2) (w 0x56e0ad872b076e 0x44a13dc2d70675 0x4cc04c83930e06 0x44e0ee878103ea))) (q (q (w 0x15842c2805910dd 0x10a604e837483bb 0x1e0a048c0910c1d 0x1ed41be44ff910e) (w 0x10461dc84110efe 0x105c208818d1099 0x9ac2cd45018f0a 0x5c009800d07c6)) (q (w 0x14040c6878d070e 0x221c208838d082e 0x363c283a7075e 0x6361f884550859) (w 0xf941f788270b45 0xe1e0c683b90716 0xe2c00b843b1045 0x1dda1c6c18d0772))))) (q (q (q (q (w 0x10c422c820f05de 0xa4c364825d082a 0x1ac36282b3008e 0xee41db838b024a) (w 0xe1c1c68809031a 0xd7c27a815a824b 0x10d421d84390fb6 0x4942d783f50d72)) (q (w 0xe34404818d035a 0x16ba092c38707ea 0xe1c1c683f5035a 0x10e40ad8520841f) (w 0xfd435b81ad1012 0x56c21d81d282b7 0x10d4092800b041e 0x4960c68387071a))) (q (q (w 0x105c21882050b9d 0x17d2092c43b024a 0xc1a0adc603064a 0x34092418d85a6) (w 0x2cc3d2400d8e56 0x10ec2f841258016 0x5a40ce400d801a 0x1ce03984c282d3)) (q (w 0x10ca0cec1e10fb1 0x22120f2c42d03ca 0x1e4a107c7970fae 0x17ac2f485db0dd2) (w 0x209a177c55b0bce 0xaea116c22f045a 0x7fc02842bb8582 0xb061a98227046e)))) (q (q (q (w 0x4dc44581e106fd 0x4f4232435f827a 0xd4c16982e0870f 0x111c321866904c6) (w 0x3fc377865700b2 0x1a8c222869b0032 0x8bc2b983870882 0x1a9c09f869306be)) (q (w 0x7a41bf42e18876 0xb8409e81650446 0x88c0cb80fe86bf 0x4dc343835f089e) (w 0xb8609e846505c2 0x66c425818b1115 0xa340ee435f83c2 0xdfe037807a83bb))) (q (q (w 0xe1e37d86290849 0xe1c0e282e106fd 0x1bec0e5848b0d0e 0xe1e402870a86ff) (w 0xb86170837f03f1 0x2b405986f50915 0x222c0ab837f85c2 0x68403081be82af)) (q (w 0xb82030c16d008a 0x10c111438b815a 0x8c1c5812702da 0x78417081eb0c52) (w 0x10e09580608047 0x8c02185930341 0xb840f6862902ae 0xd7c07e82228047)))))))) (q (q (q (q (q (q (q (w 0x7ac0f6868700f6 0x8c0b2812d05c2 0x7bc23282228047 0x1a417083210342) (w 0xc8401187870916 0x62c22b404385c2 0x4dc018867706fe 0x10c10b81f3027e)) (q (w 0x1a9401182e10642 0x10c0b685928087 0x218a021c2e10c52 0x18601182e10c52) (w 0x10ec15181e704e1 0x8c17081ef0446 0x2423284410086 0x1840b680690e16))) (q (q (w 0x1840b680690342 0x1f2c169845c8047 0x9041e286228087 0xa144444061847a) (w 0x73441b83bb04aa 0x6b41d2407b838a 0x714154819b01fb 0x4b63c58430824f)) (q (w 0xe9403d8183064e 0x49c00a81c5039a 0x7bc0b681eb0e3e 0x55e10e81a080f7) (w 0x55a0b2c1cb0af9 0x55e07d816503de 0xbd20b2c7190ce5 0x169432f418385f6)))) (q (q (q (w 0x10c20c5c6790c9a 0x85e40682e505da 0x55a0c6c2630319 0x5b409341578166) (w 0xbec17e841a824f 0x60c17c80f484e3 0x8bc02b8105065e 0x55c07180a5016e)) (q (w 0x20dc1dc83a5076e 0x7140f5871f039a 0x4340da807c81eb 0xcac05281c501f6) (w 0x55c00480a5006a 0x7ac0e2871f106e 0x16ea0c1c0f5039a 0x16e42e285c30faa))) (q (q (w 0xcbc14a82858b92 0xa8e18a801504ba 0x60c02ac0550219 0x70407a82a30656) (w 0x85c07180a50132 0x7bc09383b70396 0xe940ab8445016e 0x83c38f88370772)) (q (w 0x3d60e681eb038a 0x49e29d82290b79 0x60e117805704e1 0xd40da805f0cdd) (w 0x7141d28009014a 0x17c1b7825080bf 0x3d421882fb0306 0x73441b83b9074a))))) (q (q (q (q (w 0x38c0f5871f038a 0xad202fc43b02ae 0x5940c540f580d6 0x206407a41658cf2) (w 0x3d605b81570012 0x10ca0c1c06b0e21 0x240f582b5102a 0x55c05b80f500d6)) (q (w 0x205c0f5812c81eb 0xe2421d806b002a 0x3d40e6837d073a 0x16ea096c15703de) (w 0x49c2e485b90086 0x62e0dd81030442 0x10414983e90322 0x152020c16b0512))) (q (q (w 0x62c03e405580ae 0xa240048035021a 0x10201ac0e3009e 0x154027843b045e) (w 0xd40b5806b01c6 0xe940b5812d00aa 0xed412f83890876 0x60c07a839f073a)) (q (w 0x17c0f781c500d6 0xdf40ab80a5016e 0x49c1424035839a 0x2404c837d04ee) (w 0x55c01a80a5016e 0x1060e081cd03de 0x1560b680690341 0x1060ab81ef0082)))) (q (q (q (w 0x1ea02bc43b106d 0x5b40cc81590876 0x3ec101815703de 0xd402080570216) (w 0xd60e681c503d6 0x17c01a80230b8d 0x49c1188186806b 0xd2020c5b90b7a)) (q (w 0xb9a01ac447088a 0xc9c218405785e2 0x1f1c02b843080bf 0x104c15e87b280af) (w 0x2142035c2050392 0x4fc13b8009100a 0x5b413780ba80f7 0x9b4392407d8056))) (q (q (w 0x2ee03a819f0e3a 0x3d606f80730fe5 0x13a42be875300f1 0x16bc2d880e301be) (w 0x1c408b875280f3 0xd642e5407181fe 0xfdc41b82250b8e 0x7bc09581550446)) (q (w 0x4cc35c81450ed6 0x171422085c90b9a 0x4ae2e185b1088a 0xc8c082832d0b95) (w 0x7ec02084270f72 0x17242e6822303e6 0x26422385bb0882 0xa4c052853b0b72)))))) (q (q (q (q (q (w 0x2dc159804d0256 0x2cc27480ad0ea6 0x1692020c5b100e2 0x1040e080350f9a) (w 0x2dc05285b90a76 0x170c1b980710132 0x11142e284410b92 0x1062d884470b76)) (q (w 0x14ec2e58201084d 0x26405280350b72 0x4743a985090d92 0x1c62da85b10396) (w 0x47608283470b79 0x1b0c27d85590786 0xb4c18f82010eca 0x4ae2e485cd0536))) (q (q (w 0x4b604787b90219 0x6e40c482d90f89 0x4b408280db0b7a 0x4ac2e58205002e) (w 0x16e42dd85c10b62 0x54428c853b02be 0x7d40fc857d00ce 0x11142e2850901fe)) (q (w 0x10404180710f82 0x11042e484470b76 0xc8a00bc5cd0b62 0x49c21740678e12) (w 0x172c13580670b7a 0x2b427487530256 0x1f0429d80170132 0x20c038815f0b72)))) (q (q (q (w 0x17141be85bb0082 0x110422284470b92 0x1e8403c85cd0b62 0x1dc200bc5af0b6e) (w 0xc6c169818710da 0x2bc207857e8083 0x175c39487e10dde 0xd1c22085e70082)) (q (w 0x111c2ec843b0bd6 0x1062e785d5002e 0x29c39487210981 0x1bbc03987e080cf) (w 0x88c0c281be80e3 0x1d2c0e8888500e7 0x2ec0b68431028e 0xbbc04f80a3018e))) (q (q (w 0x20ec2ad822700ce 0x14f404381070202 0x110436983690082 0x1c407b843b0bd6) (w 0x10600b85cf0baa 0xc942bf80af0bad 0x13f4144825f00fa 0x156c1a9873f0fbe)) (q (w 0x1042ed8109020a 0x17ac2ec80710132 0x110421d84470bce 0x5c2e785d50da6) (w 0x86413f836e8083 0x2dc3d781c300cf 0xccc3ef8075048a 0x4fc0af881880e3))))) (q (q (q (q (w 0x16a439c808906de 0xa8407a807501d2 0xccc03886ef0d8a 0x3ac2258075048a) (w 0x1e61e0873f0fbe 0x1bdc09e881b10f5 0x21d42fa407d8dde 0x1bbc362807d0e72)) (q (w 0x19a03ec075048a 0x2dc3d781c30142 0x9141e0807900fa 0x1f7c075844b00ea) (w 0x199c05087ae80cf 0x1e603a824500fa 0x1bbc363813d0ded 0x90c3a187af0bea))) (q (q (w 0x1e603a824500f2 0x3c204bc0970d8d 0x1b9c40c870704aa 0x3a42d4808902be) (w 0xa443d786ef012e 0x112c03a82450486 0xccc39f87df01d6 0x1440d382c0813f)) (q (w 0x74235846300a3 0x153c19c87f30976 0x1bbc08480cd01be 0x168431180710df6) (w 0x91404f85ff0d06 0x89c075844b00ea 0x19c03c873f0512 0x90c3d7809680e3)))) (q (q (q (w 0x19c038852d0a3a 0x1eba033c075048a 0x1b603a824500da 0x20c37380890235) (w 0x1bbc03a82450e16 0x2240af86d680e3 0x1ebc37787f301c2 0x1ca041c075048a)) (q (w 0x5b40c1874b03de 0x1ce37d80bb01c6 0x19e00b80670081 0x46008807500e5) (w 0x2dc385881906dd 0x243ef807d04f2 0xd0400b80750082 0x1cc3d7807c80e7))) (q (q (w 0x5c03a82450082 0x1cc1e0807880e7 0x5c020806706a6 0x1cfc2c3804680cf) (w 0x15740b680110e16 0x2dc3d7806d020a 0x19c2258075048a 0x20f2023c0170082)) (q (w 0x1bec06f8493027a 0x11c37781050aba 0x5c020807500ce 0x1bbc12280f4808f) (w 0x1242d4406780ea 0x12608286ef027a 0x1c402484370105 0x1b140338607086a))))))) (q (q (q (q (q (q (w 0x9cc1df40498dde 0x1262033c13f0276 0x10ca038c3a30ada 0x7b403886050cfa) (w 0x68433d85f50266 0xdcc02682990526 0x180403385fd0566 0x9143d780b30132)) (q (w 0x29429f85fb00ea 0x180c2ff80b70be6 0x56a033c06d06fa 0xa2412f86cb0f6e) (w 0x1cfc3ef80a10386 0x181c2f9843500ce 0x1243d780b70132 0xaca033c075048a))) (q (q (w 0x44385867b0706 0x1ebc036806702da 0x11c02480b3016e 0x5c03a82450082) (w 0x20dc01e885e808f 0x7b408680dd0876 0x1d2c38584410cf6 0x5b40c18011035a)) (q (w 0x2cc02380e30dea 0x1043d780a5016e 0x4600b8075048a 0xf421988190569) (w 0x684385867b03da 0x2dc059804b009a 0x1cfc03a82450f5e 0x5c02080110bee)))) (q (q (q (w 0x1b143ce4011808e 0x1e92024c6ef010e 0x1fcc09e8739087a 0x12408680d701aa) (w 0x12603a86ef048a 0x21ec043821b03e1 0x3643f9810d027a 0x1bbc02486fb01be)) (q (w 0x1d412280410022 0x1c2a008c047002e 0x1ad4382404784f2 0xf432686730cee) (w 0x97c40c8433090a 0x21a409981ed0fbe 0xacc02681a10cf6 0x1ebc362810b008e))) (q (q (w 0x26405980b7014a 0x154a023c075048a 0x17d404487a702be 0x4642a588530aba) (w 0x126066813d0e42 0x3a2025c83f0fe5 0x68440d8175052e 0xa24024804b0016)) (q (w 0x1cfc12280750dde 0x40c083810b0356 0x12e02386ef0d8a 0x12c0cf85990091) (w 0x42c08381030d8a 0x1d400880470dde 0x460208017048a 0x182c06f872d0fe5))))) (q (q (q (q (w 0x4400b80410be2 0x69c179404781fe 0x132c2358731046e 0xfcc1d0839309a6) (w 0x63c0d482d30c86 0x2134324863702f6 0x10ec22383730ac6 0x1914112822d03c2)) (q (w 0x6540cb84410446 0x18f431d8133026e 0x10400c86350b16 0x19040fd80650a46) (w 0x442f88017088a 0x1b64373863f03f2 0x163403f80df0396 0x442f8804700de))) (q (q (w 0x5c37d8041002e 0x17c2023c0110be2 0x2b42c686f30e22 0x5c02080470166) (w 0x10c432340498022 0x2a2025c315063e 0x129c1d083c3033a 0xd4c02587ad0226)) (q (w 0x213423882d303ce 0x111c0c283730c6e 0x111411186490c82 0x4dc0f781ed0876) (w 0x1c2c322863f0092 0x1bcc071816d0882 0x2b4052858d0a8a 0x18d402380990166)))) (q (q (q (w 0x10400885f10032 0xd40fb4011802e 0x2cc07f401783e6 0x11e073804180de) (w 0xf9a024c00b0161 0x59c1d44015802a 0x13616380108097 0x45a010c0210021)) (q (w 0x219435f40678016 0x1c6164801080db 0x42039c131099d 0x107c01840758e36) (w 0x1e606f83dc8063 0x1f61a8834d0499 0x20e29f82010c09 0xaba044c14f0ef1))) (q (q (w 0x181a04fc7f70fa2 0x3f2050c55d044e 0x70437340a38362 0xfe41b8837b07fe) (w 0x2c614380ca8153 0x17ba014c0290421 0xd84097825d0876 0x2ee1d9836f06ba)) (q (w 0x18841dd870d0019 0x184c31586250122 0x14aa006c3a1049e 0x1c3434982c90216) (w 0x185c1db83a10022 0xd041ad80bb001a 0x10d4097836f0252 0x24421d85fe8123)))))) (q (q (q (q (w 0x6ec3ef82068123 0x19a4140810b0a4e 0x10d40068617076e 0x2ec09781290682) (w 0x2461b7835b0122 0x1a8c156810b07a1 0x31c1588644818f 0x10d41b7835b06c2)) (q (w 0x185c14083b70122 0xd6c21a80bb001a 0x4bc1b781290682 0x2443ca80b88123) (w 0x2ec00686170502 0xd741a0812f0252 0x10dc1b7835b086a 0xe7a006c36f0192))) (q (q (w 0xfe412b40918796 0x2ee22085308173 0x1e341d0870d0a55 0x141439d853307e2) (w 0xcd423686db079e 0xa34220853105a6 0xb4c05d40c78a4a 0x1494063852f0dca)) (q (w 0x146c28e85190032 0xe4a05dc22706a6 0x17f2063c14d0292 0x178a064c5ff06e6) (w 0x135c1d640d583c6 0x1b0c21d869881af 0x15bc08480190912 0x1a5436c81fb020a)))) (q (q (w 0x17f42f085c30882 0x6a41fa869281bb 0x10ec1118699031e 0x1e643408195032e) (w 0x37434b8209040a 0x4142b7810b0a56 0x3fc36c81fb0396 0x170c06f84450d22)) (q (w 0x199206ec5fd0bc2 0x1bec24080dd088e 0x17f206ec5fd0b86 0x89c02840e18876) (w 0x5186a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,9335174021313803460781),(8,78),(9,1026919682631073931),(10,96768768565387),(11,1121499123901980838),(12,118210050842799),(13,1761465),(16,3394610782213591580686),(17,1080966727188471920),(18,101167351849095),(20,73450729886136926427529366),(23,3122240455364105195389349438561857214248787978),(24,1035928528602734689),(26,1121499123834839191),(30,9150620989089882620001),(31,12550848626),(32,100617059254407),(33,34760011924706101771714630),(34,96768768655499),(35,986391135013691527),(36,8486470650642897944723),(37,132502896615563),(38,794641),(40,3568505813304937789164920678814227481449603078),(41,85837127803408787347546131),(42,102816082608267),(43,9187568539678109270162),(47,1121530462735098040),(48,199027308986435),(49,968374534997680271),(51,8486344547653704138899),(53,9187573047676252905653),(54,9298280542513307295960),(56,925713),(57,8412526041763293757582),(58,284758551601751306392154980378),(59,842273747109200022),(60,8929192508411927126171),(61,571996610354788220889556443309),(62,122407429003680743806222365),(65,136351925338169),(67,1515673),(68,100617193595030),(69,1089990971020664967),(71,329429556983314167756427346892381201023123),(72,1089998116705624230),(73,6899906541816393212058),(74,1080983767000760399),(75,8670811988390866763918),(79,264948790447315183715521740814),(80,138550948626493),(81,8892357563211104788655),(84,111834013960417611940257874),(85,102814740168732),(88,70427898891316682393043092),(90,7932942225992777425031),(92,9298280541962477576307),(93,43525941674080270886871056),(96,1094477526070509718),(97,136905573728361),(98,1008926175781945437),(99,1612345298024603689),(100,1053968769125081187),(106,1053968768856645731),(107,15053083657681976754216),(109,6899906537418346700947),(110,1035951619420766310),(112,16980426854),(135,80273610948643),(136,161630893957126),(138,168228769128466),(140,873790146729820294),(142,783712655214616667),(143,124804368777350),(144,14315123789751604543522),(145,15705358563),(146,1089973376687325319),(147,1008923975953350745),(154,277331515939597768003812868140),(173,599228872333896224760591335446),(174,1040455771153162409),(175,14429905074),(177,163830185680906),(178,40213893525861085607136952157747953686),(180,1058442131310518414),(187,968382784086392978),(188,1053944578930204810),(190,9187564032778806100141),(194,103915594293390),(195,34760196396652087829258262),(198,103367400792108542871592982),(206,136904768463029),(215,824254950418817166),(219,1089970077414260850),(222,129204361674891),(233,1089973376486105234),(238,371416772350995155627658633295),(239,1121515066753458342),(242,9187523502580377649304),(262,37783396492987538130534448),(265,3449203),(266,599232500292500697545736077446),(272,1135030266030686301),(277,9335137971074227364009),(278,68915745429563624255717533),(282,37783396492986990253547545),(291,131955221250192),(294,14942313105852063088706),(297,1117025214175748299),(308,102265118122001),(314,4612208489316382900253),(315,8523413693231168536710),(317,12765664862996902658067),(321,55497439296893703018447289698933293073),(330,8302021236950171861131),(334,1053962173398221003),(335,1053955576194228362),(339,1121523865262686420),(340,1085468127255675049),(341,14020088508102268911645),(347,69520134529876093897367686),(349,15053052125886106165314),(357,12483534864),(360,37783396492987540009615416),(365,123157785485391),(366,12765628834750780792858),(367,35063091988392191936053318),(369,109413756493959),(377,7504776309786915115847247598993426),(379,1089994268951576690),(385,109412398870107956041179215),(388,100615448510550),(389,119310837670039),(391,534855082268526168386226962446),(392,8264929560728911937686),(393,69521167673662056447795350),(396,1085463728604979342),(402,34760011924705551143452694),(408,8929061902373466005673),(414,102266662387880),(417,873798944769106058),(418,1085468127255666827),(420,34760196392146838866862102),(426,116010826260627),(433,120409006760070),(434,968374534997622918),(435,1117010367815549017),(438,118209245298823),(442,2028466290842674116885172300431366),(444,8634085150470546735193),(445,16242229475),(446,16242262243),(448,2454431560583041301546289728946210),(450,297140974714950986839901093940),(451,8523413676186657964167),(469,123157517303887),(472,1135039612953878729),(478,623996742093032377854448730280),(483,1052321877630205010848246415430),(485,16242204843),(491,1116992773347287127),(492,12550783066),(493,2435168399753973153798),(496,132506923163821),(501,133602945056915),(510,873801144329429145),(526,12765664862997775466522),(528,74959009283906837427200087),(530,58639802162356030840946826),(532,136128068501605072126751667825461067702290),(533,1914121657766395974),(550,136351656902713),(557,14351864145614343323654),(559,19948530528354027813552134),(560,3547417),(561,3547421),(563,37783396497491139636985912),(564,3481959),(565,3547457),(566,37782916774058281973399612),(567,3689583026114675408906),(569,3350811),(570,3219763),(571,3350823),(572,35063091961364546388115530),(573,120409073827982),(575,8929174493463661822102),(576,1035908187906162790),(578,1117015867252736089),(579,1089951383434608754),(584,3449209),(585,702641815480746012),(586,16174096433),(587,7302553858654636807934968194465862),(591,3481935),(592,3514703),(594,3383639),(596,1121496924475957398),(598,3514711),(600,1040455772025577647),(601,3416411),(604,3514715),(606,1040434330005061774),(608,842269348727013518),(610,14429831319),(611,35365102064323975211974666),(612,3383655),(614,3449191),(620,3383659),(621,3416427),(622,32342381650910976496189482),(625,284758853980834210783664201807),(626,1053922586415644778),(627,32342381650910976496230442),(628,100616992120970),(629,1616856045618741298),(630,3383667),(635,4908912641489139218137072927146134),(639,8560329705974331457736),(641,1990830),(648,132502963200105),(660,6899870505321786163334),(668,684627416971264024),(673,8412544060559849750675),(681,963872585040011353),(683,8929233021562488823895),(691,940910601334199779885021052988),(699,111829881547431942942285874),(702,95667310641286),(703,100065357152390),(705,102264380407942),(710,927821796849270862),(713,873798944500670602),(714,981864992377716826),(715,1008886590141939808),(719,124806851911818),(722,34760233285634986286137366),(725,7932973744041195815046),(781,3039567),(782,968376736503939206),(791,824256600088952967),(793,1134987379708313724),(796,37222805957337297256416767353769615374),(808,2819502548305685706285523610517510),(830,9187505493132019597506),(837,846824135369770964982606528599),(856,196819561537603),(864,8412728729038447247554),(865,37783396492986990253768733),(867,1058448728514674830),(868,118209782169742),(870,1044962122311065775),(874,1134987380043858044),(876,102816686727315),(877,3383643),(878,3579082731499056414794),(880,3449175),(882,309519165923766794971811274812),(883,1040432131183337622),(886,3416445),(890,102816149790859),(891,102814740168794),(892,96217603424395),(893,102816082477195),(894,14430003350),(895,27808651550416138681237526),(896,34760011924706101771681818),(897,2941271),(901,1040432130981970062),(903,8929260079443331440723),(905,138550143320125),(906,15503745190),(907,8486470661088258113670),(912,6899870505321450553478),(915,132503567728809),(919,102264245985359),(920,3416435),(922,284758551601733291994249576486),(924,8633913992245169733770),(925,14020088512500852293692),(926,10334953487),(930,123157785813071),(932,3481963),(933,96218677321870),(934,1103514963975757970),(935,453139858034552657618440110166),(936,1089998115900416135),(937,13892731023),(940,73146875099735434166681735),(941,114857103268174190911127612),(943,8744810635517526139046),(944,136351858401432),(945,4908922549543368172693783256358926),(946,13872496542762007986201),(947,113643639274792352479641625),(951,9298194954321929101383),(952,3579082731499056414746),(953,8892384588107202551974),(960,103916131229862),(967,1612416770911297634),(968,1135002771730112627),(972,842273746773524627),(973,7158165463547801387146),(975,103367400792108542938767439),(977,1094477526137757862),(978,8929061901822569136274),(979,3579078226249221644314),(980,136905573728345),(990,824250001341440142),(992,12282380441),(997,12618090910408166268998),(999,1139547609419407541),(1001,1121528813870399686),(1006,118209715036298),(1008,102816552280198),(1009,1080981564823355471),(1011,873796744135131270),(1013,8486470663288824971407),(1015,579422437386256546727319519370),(1019,13355924648408021327914),(1022,1094498968359288949),(1023,108208048433037489554079782),(1025,32342566145363964701524006),(1027,1062951778452627473),(1029,1026919682631073959),(1031,873799495061913738),(1038,1117015867253014617),(1039,1117025760709681269),(1045,981886983818158173),(1046,123157785206801),(1047,927826745054249057),(1049,16242204859),(1057,1040449723772100783),(1059,75264303263144142135746731),(1060,1026919682631098536),(1066,11678195791),(1067,188030850195478),(1070,990912324880195659),(1072,96218677297287),(1075,7158178974896976429231),(1076,132502896590993),(1077,8892294512816187367510),(1079,10067492891),(1080,136905372541104),(1083,968376736571383955),(1086,1121528813870055541),(1087,1121524412534620262),(1089,842269349196734606),(1094,1026919682966642856),(1097,8486186877131357364311),(1103,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872136,get4 s1872136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x118c02880e10d31 0xa3419d84bb08d6 0x19943878691019a 0x11c060809701fe) (w 0x37400e813d00de 0x42c29581050ade 0x442ce861f0cfe 0x4242a680190ca6)) (q (w 0x762f085fd0b86 0x11e34c82270add 0x1d62028c2ad0021 0x110405040c18016) (w 0x2b4059849281bb 0xac03b87a481c3 0xf2c04882770016 0x246449867280ef))) (q (q (w 0xf5c074c44d0d85 0x156c12383af0bd2 0x172a078c011055a 0x3d62ac853b046a) (w 0xebc282873b0b95 0x1b9419a85c70db6 0x1564389828d06a6 0x1d4207ec44b0b8a)) (q (w 0x9dc013802b0982 0x3c4086c13f0962 0xfe4169837d01fa 0x3c617f8011055a) (w 0x180201fc03f0b9d 0x11440fd808310fa 0x11ac28282370556 0x20ac3fb84e109b2)))) (q (q (q (w 0x5840b685ff0aba 0x1a406e81a30e16 0x2cc052811f008a 0xfac1b880110666) (w 0x116225813f06fa 0xdf402284010dcd 0xddc2228602808b 0x1722022c03f008a)) (q (w 0x11602280dd8a06 0x57442481c90dcd 0x1ec17183870056 0x4fc00882ad04ee) (w 0x1ee36683890962 0x2232089c01b1085 0x67c373811783b6 0xe1c013802b02ba))) (q (q (w 0xe24089827705c6 0x37409f84b10d9a 0x44156803f008a 0xab4089810c804f) (w 0xec42e3403f8022 0x171407e86e509fe 0xd4c2dc82d3055a 0x111422587130ab2)) (q (w 0x9c1fc803f0b62 0xca407a40458022 0xc3c2de8315064e 0xd4c008828d009a) (w 0x11142e240f58ab2 0x18c28c80f501fb 0x7dc0a1861d00b2 0x11400d80b710ee))))) (q (q (q (q (w 0x9c1fc803f0b62 0x11441985b0808b 0x66a031c02707f2 0x1d9c0d18605108e) (w 0x13b423584f9046e 0x14fc16980a909e6 0x21c0fd80a10be6 0xfe41be81bd0b3e)) (q (w 0x1bc08f40f58896 0x167c07a86c70f32 0x4fc08981bd101e 0x114124837d00c6) (w 0x13fa022c02707f2 0xdf415685d701e2 0xec4084802707f2 0xb242f2804d0bb6))) (q (q (w 0x16bc22280650a36 0x114008844b0b9e 0xc9c07485e880c7 0x424031830f062a) (w 0x19428d804d0bb6 0x156c1a9802700b2 0x16bc22285e3051a 0x12f400880450b9e)) (q (w 0x18e02285cf0b5e 0xac0b685ab04ed 0x832015c39f0342 0x792074c5e9089a) (w 0x176a078c39b0616 0x21fc18682c5064e 0x3a402b80f10732 0x29c2bf86f50346)))) (q (q (q (w 0xe3c199801b015e 0x5042ad822706a6 0x18c07d802b0272 0x9c1fc844506fa) (w 0x4415685cf0ba6 0x1d6a015c0450b5e 0x179436d87d30a0a 0x1bfc372833504be)) (q (w 0x26401585d705a6 0x178c1be828d00c6 0x156c1a98227088a 0x9c1fc80450b9e) (w 0x40c1d540278022 0x9c015c011020a 0x18e1be803e808b 0x1ce2053c4450882))) (q (q (w 0x1472057c11f00de 0xaec02e86010632 0x117c2398265055e 0x128425c82dd01a6) (w 0x1fdc16782d509be 0x1a4385816109ce 0x1ec1b880af006e 0x17fc031828d07d6)) (q (w 0x17e42c0813f0022 0x2be08985f30bda 0xc1a03dc37700f5 0xa3c22f8265013a) (w 0x12b425c8335066e 0x47c054807f09e2 0xfc3a882d30b3e 0x21c29f807b0c06)))))) (q (q (q (q (q (w 0x17cc05781bd101e 0x1c5405385810bda 0x3ac008813f0226 0x274147845e807f) (w 0x61c36e87710136 0x13428c407b85a6 0xfc08281030b7a 0x16f4093807a807f)) (q (w 0x4422085c9020a 0x14ec2bd85b301d6 0x2a62dc85b10202 0xfe022803f004d) (w 0x17da057c1050b79 0xd1c05780a7020a 0x9e0138045007e 0x1e6c0fc8089022d))) (q (q (w 0x40c134851c807f 0xf40b240458022 0x70401a8445090a 0x96c14e40358132) (w 0x6843a5804f1016 0x1114111822f01e6 0x110408086f9006a 0x1a40b681050126)) (q (w 0x36400882ad0012 0x4142cb40358032 0xb4c14686ff068e 0xc2424384e504c6) (w 0x4404c80ad0166 0x65c06d880a807b 0x1e6424284a9040a 0x19c431c81cb0db2)))) (q (q (q (w 0x165c33a864d0cf2 0x1ea027c06f00b2 0x145428f807b8636 0x4402685310a26) (w 0x1342924089868e 0x3fc082804f0112 0x1104222803d0206 0x3ac00882ad0666)) (q (w 0xd406c81010032 0xd61998027008a 0xd1c03d84410d29 0x4042a681050ce6) (w 0xd4329861f0b3a 0x3ac022802b0032 0x1b72015c0270022 0x99432840358636))) (q (q (w 0x2cc192848104c2 0x19cc00e8099015a 0x14c228840b006a 0x12ec36d84630a0a) (w 0x1534236833507a6 0x1c3c1fe8353051a 0x11c2b786950d22 0x187c33f859d0c42)) (q (w 0x9c00883330ca6 0x110422580190056 0x1cf437f4035888a 0x14441ca403d8042) (w 0x1334099819508a6 0x12743cc80230dda 0xabc24382c90936 0x42c02c806f0a62))))) (q (q (q (q (w 0x89c00886fb01fe 0xf4c18e8384808b 0x114c22883050402 0x11ac37686e1046e) (w 0xa0c251849b093a 0x88c0c2823303aa 0x6840d1853103de 0x1a40b686f50216)) (q (w 0x26405680b3090e 0xb3c34485a7008a 0xa3401e823f05a6 0xd4c220802b0896) (w 0x4401a8263044e 0x1a7c0618394808b 0x1cec09981ed080a 0x11a437681a108a2))) (q (q (w 0x12ac253806902da 0x2b4059830709ca 0x11e00882630132 0xb24229831d0269) (w 0x129c23086ed005e 0xbe0088307095e 0xbc04e82c306e9 0x23c40582e902f6)) (q (w 0x4dc0cb822303c2 0x139403f81cb0f32 0x1094037852d03f6 0x11c37d80ff0216) (w 0xb4c01e828b051e 0x188c34186850d3a 0x98c02286250b42 0x6401580110666)))) (q (q (q (w 0xd4c01a84450882 0x8da017c0bd044e 0x14c17980c7034e 0x118c23482130176) (w 0x12dc25a886908d6 0x8c0b0817f0976 0x1b9426e833508da 0xa341b9822706a6)) (q (w 0x1e3c1f940458022 0x4cc3ff404f8336 0x1e040f081e70ace 0x71424682230dda) (w 0x13c0d1886b046e 0x11a43a483c5079e 0x13e00c865906e6 0x4cc22d82671005))) (q (q (w 0x10340cd812108de 0x11440d181a701a2 0x12dc286823705ba 0x193c113804f091e) (w 0x19641b9858f0c1a 0x8c14680350882 0x6432a83530592 0x1ee00884450896)) (q (w 0x5b410e85930e9d 0x123c0d2823680ff 0xd4220804f00f6 0x183c03f828d044e) (w 0x19541a982c90046 0x44222844b0032 0xf141ea846e809f 0xe4c26584db0fee))))))) (q (q (q (q (q (q (w 0x4cc111819d0742 0x21ac00b8037038a 0x1b64433865b0f36 0x7ec10081fd03fe) (w 0xdcc1648023009e 0x11416b8011051a 0x193c2c784450caa 0x1fc2208659006a)) (q (w 0xff42a380190c1e 0xde00c860f0a4a 0x116169828d0079 0x13e00885510a9e) (w 0x13e02783530a6d 0x136c2668303092d 0x93424d849d09aa 0x16418e831f055e))) (q (q (w 0xd3c1b980ff03ba 0x98c169803d0696 0x12aa03dc011051a 0xc1c0b681a10856) (w 0x1ec04c80e101f6 0x157c2ba82d306e6 0x13c01785710ad6 0x1104015801104c6)) (q (w 0xbe0848035088a 0x42c01780370ac9 0x1f8a017c0190056 0x193401b807f10d2) (w 0x6400885650c1e 0xe1201bc02b005e 0xc413a81d50572 0x19e42ab81b7057e)))) (q (q (q (w 0xf4192823f059e 0x89c0138011051a 0x1a741bc83488063 0x26405980310cea) (w 0x3fc44181af020e 0x1114220801900ca 0xac225802f0442 0xd401b82630666)) (q (w 0x11c18840318022 0x189434e83fd05a6 0x88401a84450882 0xccc015844b005e) (w 0xb4c17b4047806e 0xc4023828d007a 0x88422082ad044e 0xccc015844b005e))) (q (q (w 0x4401a803704c6 0x15c402285748063 0x88401b82630062 0x112c0088333005e) (w 0xd422284410056 0x2ac070862e805f 0x4f4294403181c6 0x98c192403783f2)) (q (w 0x121c1468309008b 0xdc04c80b309ca 0x38c10f803106a6 0x111401a802f01be) (w 0xbe01580110882 0xe5c0bb82630bad 0x11a42608133005a 0x178c06a82dd096e))))) (q (q (q (q (w 0x178400885e7088a 0xac2ad8353004e 0x3e43f080df019a 0x11e2016c441005e) (w 0xc3c1668327103e 0x14f403d85d70fd6 0x146c02685db0212 0xa3407f805900ca)) (q (w 0x179c22285e301aa 0x44156802d0882 0x9c2f085d10bba 0xac017855b06a6) (w 0x3ec00482b6805b 0x1143ee85d68063 0x178c14684410bce 0xb404c8031088a))) (q (q (w 0xbc2f0855b06a6 0xb601580270022 0x20c201840508cd 0x72416683670c0a) (w 0x1cc01e815b00d6 0x17cc1a2804b04c6 0x29407b80fb0686 0x441998099016e)) (q (w 0xbe2f785fb0b9e 0x424041806b0891 0x20bc23585f7046e 0xb740d181b30976) (w 0x1cc37c80cd002a 0x2403483450096 0x173c00882ad0666 0x261e080a10bf6)))) (q (q (q (w 0x9f41b983810709 0xbac0ec82a50302 0xe5c1ca845308a2 0x11a428280ed01de) (w 0x12ec25b86db08c6 0x21bc008826305ba 0x4cc09e87170be6 0x16042fe82ad0e72)) (q (w 0x561e080110bda 0x180c22881cf0ff9 0x126c16682d30dda 0x17cc13182af0042) (w 0x16403787170b06 0xab40178009002a 0x20ac2ae85cf0bfa 0x112c01680a10666))) (q (q (w 0x48c008828d0056 0xb6a004c0270782 0x56164851d0216 0x4400480218c02) (w 0x42c3974009805a 0xb400a8010805f 0xb341b88402802b 0x1f2c18083970c06)) (q (w 0xdac25f84a50992 0x17cc2a981c704c6 0x4cc09e87170b06 0x6bc2fb833d02e2) (w 0x5a44348319020e 0x4415680650216 0x6c02f40318bfa 0x164c0c9803e806b)))))) (q (q (q (q (q (w 0x6b41e6854302e2 0x10c1ef83f50512 0xcc421883150cfa 0xf8419e403f887a) (w 0x98c01f82050412 0x101c30280350be6 0x4421e860306f6 0x17ec2e780270bfa)) (q (w 0xccc015882b0bde 0x5430080090bfe 0x14744168405005a 0x9c00884050062) (w 0xccc015882b0b9e 0x5430080090bfe 0x4241b34031805a 0xfe0848744806b))) (q (q (w 0x20c11b84950845 0x10e22580a10c0a 0x57c189808d00ad 0x44156801b016e) (w 0xc1c2148334808b 0x1e7c1698317063a 0x180c02285f304c6 0x17f40088333087a)) (q (w 0x10c2fc85810b9e 0x124401f853f00a6 0x11ac23184a50db6 0x114428785050a16) (w 0x17fc00a86010062 0x157401380110012 0xb405083331056 0xc1a004c02b0896)))) (q (q (q (w 0x118c37080ed017e 0x1c0419b84bb096a 0x13428e401585a6 0xb4c18985b88057) (w 0xb600882ad059a 0xc600488550021 0x8542dc873501f9 0x19c01281c10266)) (q (w 0x3fc01681f503ee 0x16bc00882ad0666 0x961fc85b10b86 0xb4c01e828d01f9) (w 0x4426285b904c6 0x15641a985b10b86 0x3f2016c0270012 0x9400d85b900f6))) (q (q (w 0x16c401385c3005a 0xc429d85b30b7e 0x9600480dd0012 0x52016c00901b9) (w 0x2d200ac01104c6 0xb400a85b90036 0x33406f80e30afa 0xd4c018853b004a)) (q (w 0x16bc22585590e26 0x242d880270b86 0x85404586c8802b 0xab42dc80b70092) (w 0xfe42d885af0022 0x2408e402581ba 0x9417f80a9002a 0x242d8801501b2))))) (q (q (q (q (w 0x2182004c333004e 0x2435540158282 0x180c223843b0cd6 0x9a016c43f004f) (w 0x10d401340318882 0x152418f866c807f 0x10e182830705a6 0x181a022c06501fd)) (q (w 0xfe40e940478012 0x1361fc837c8093 0x1d32027c1cd004d 0xfe43d2405387f2) (w 0x17e1fc806c80af 0x1d8a033c7a3004d 0xfe4345406b87f2 0x1ee1fc84f680db))) (q (q (w 0x11fa03cc3f900f1 0xfe410a407f87f2 0x22e1fc81248113 0x18a013c029004d) (w 0xfe4060402987f2 0x2361fc810c80c7 0xca03bc3f900ed 0x2c0658153020e)) (q (w 0x2e0f480850102 0x12400580810161 0x2e10587cf0866 0x17aa019c0ad0f79) (w 0x1a82024c5d90012 0x18ca040c6670012 0x21637b80090876 0x122047c3650afd)))) (q (q (q (w 0x24e21d8049888e 0x1be408c409d8032 0x16ea053c36d0dfa 0x111c054c5cd0012) (w 0x17d2057c43b0157 0xb401f8047808e 0x173a05ac0310163 0x75c00340bb8126)) (q (w 0x2f6067827a800f 0x2fe373821b0e15 0x9da060c6c70099 0x1b1c00a8753023e) (w 0xa342c6401582de 0x37c37b841d09ca 0x111402640c3819a 0x136037805104ee))) (q (q (w 0x10ec026813f0091 0x4fc060808c8093 0x2ac02880490126 0x111c2fd404d8876) (w 0x2421d868e8127 0x24e2fd80930cc6 0x24c00940ab84ba 0x30604986c08027)) (q (w 0x8b2039c09300e5 0x24c40540c78126 0x24e04980a28197 0x17b2051c7270779) (w 0x2431840cf888a 0x34601f802d0c22 0x8e418d83fd0a81 0x34e2e885b30bda)))))))) (q (q (q (q (q (q (q (w 0x5840b783c90c45 0x189c28f874910d2 0xc0416282c70956 0x16cc00c860d01a6) (w 0x8f411d80110bda 0x18542e8823f0482 0x11d408a40d38212 0x52c088840908fa)) (q (w 0xe5c35883fb07fe 0x12ac25384690e62 0x34c2a0831f0602 0x187c2f680190c1a) (w 0x1400082410476 0x18b42d985d1047e 0x33c014400581a2 0x33e2e885b301a2))) (q (q (w 0x52c0884005800a 0x90411d83970d62 0xfb406b40018002 0x4030814b08ee) (w 0x13bc2348749072e 0x90411d82df07f6 0x6068824b047e 0xf241ff814b098d)) (q (w 0x1cc41cb86b100c2 0x12ac25384690e92 0x1864120823d0476 0x188c068823f0006) (w 0x16401b80fe8007 0x12841ff82af0382 0xe4423484d109de 0x26418a842d0742)))) (q (q (q (w 0x101400188570602 0x187c30684450002 0x8f411d80cf0032 0x16cc068823f0482) (w 0x142f685d1083e 0x1802000c0510c12 0xa2001c5c70046 0x16c42e7803f086e)) (q (w 0x660108010800b 0x1fdc05e817f07b5 0x17402d828d09c6 0x14742ff80c900d6) (w 0x41408584370aba 0x1d24199804705fe 0x1e7c25384b30956 0x8600085fd0022))) (q (q (w 0xdac16382cb0189 0x129425f80210bee 0x17f400883330f3e 0xe5c22180c88043) (w 0x147403283190266 0x442558469058e 0xd8a011c5b10bfa 0x19418c8045027a)) (q (w 0x26401585b10b9e 0x98c2fb8023060a 0xb42011c0110bfa 0xd8a015c6070142) (w 0x17d42e780ff00c6 0x3241e3403f8b62 0xc1422184ab0bfe 0x17f4131803f0132))))) (q (q (q (q (w 0xfe2fa85b10022 0x12b4157885d0601 0x21c426880c10942 0x17bc0998195072e) (w 0x1642d8801104c6 0x814049877280a3 0x32402881f703f2 0x16c42fe85cf0886)) (q (w 0x16e129829e80a3 0xaa02ec07f067d 0x28a015c34106b6 0x10e41aa81950ec2) (w 0xab402d833f00ba 0x1a42c185cf0022 0xac22185b100de 0x3ec02886050106))) (q (q (w 0x414084803f01f2 0x42011c5f50046 0x840118003005e 0x8c00182db0b9e) (w 0x862e780110042 0x23c04480e5014d 0x18c03d81c703ee 0xab405b815f0036)) (q (w 0x8e2d885cf0022 0xe5a015c0351039 0x4cc0e0840509d6 0xbe0fb81f50862) (w 0x18041b7835702f9 0x17bc2d881950592 0x1d7c40340358022 0x134c23582370346)))) (q (q (q (w 0x1fba01fc5b10022 0xe84153805f04b2 0x10e4050803f0722 0x81419e803500fe) (w 0x110c064802f03f6 0x17f413182ad020a 0x147437c83150022 0x18c1b180ff008a)) (q (w 0x8c2f980210056 0x147441685cf0b62 0x440318363008a 0xcf2017c5cf0b62) (w 0x2e402580ab0832 0xa5416486010872 0x16c40f6843100a6 0x160c07b80110bde))) (q (q (w 0x14742e780b3015a 0x1c400140358216 0xd40ef833d0096 0x154c2fb810b0a3a) (w 0x2b405980a50b06 0xac18a85b1005e 0x173c01185f30042 0x160c0b381988007)) (q (w 0x16c42e780ad01f6 0x15dc30d82ae805f 0x7e401981c100b2 0x98c045802f00ae) (w 0xbe008828d0b9e 0x58c01e807d0905 0x1d440180cd0076 0x14fc18e802f0266)))))) (q (q (q (q (q (w 0x414084800d0aba 0xb4c18a82630bf2 0x4008828d02f6 0x29400581f6801b) (w 0x17dc2a987c10416 0x10dc2ff80c9001a 0x17d402387cf067a 0x8418a802b0006)) (q (w 0x17f42e780230be6 0x1402340038162 0x11a005c003005a 0xa4002800d8886) (w 0x16c42e780030016 0xd1409b880e8007 0x173c00185b10032 0x8ac00640058bde))) (q (q (w 0xaa41a28179000a 0x4a42d885cf0032 0x1605780038006 0x4fc01481bd0029) (w 0xc400180050db2 0x111c001400b8006 0x2c04e80ae801b 0x111c012400b8006)) (q (w 0x2740fb802700f2 0x2c00182ff016e 0x6621d8002802b 0x2a2010c47b0005) (w 0x1d243fb40238876 0x184a012c4ab0b76 0x1394223873505a6 0x111409981c1009e)))) (q (q (q (w 0x7d4007860f0c42 0x4437d842503ee 0x1436c80150016 0x1c0c0c6400f8006) (w 0xdcc3098027872e 0x1394018844704c6 0x4418484810f36 0x4cc05980990db2)) (q (w 0x3c0018005088a 0xdcc01340298016 0x2432e876f0d32 0x10a013c011055a) (w 0x134425683050f52 0x192c1b98263072e 0x1cc0f380270cca 0xc41118081030a))) (q (q (w 0x5b4034843b088e 0xc00884450052 0x29404c80150016 0x7bc00281370266) (w 0x1d43124015801e 0x1114018826305a6 0x1bdc18484810f36 0x4cc00a80cd01c6)) (q (w 0x1436c800b0022 0x5600780b30006 0x111c1b985a50c25 0x120422284210c4a) (w 0x26436c87e70612 0x5c00780a50166 0x704005800300ce 0x5402a801503e6))))) (q (q (q (q (w 0x212005c0050006 0xc06f80e30166 0xe404d8006801f 0xc1c2bb83fb003e) (w 0x1b8410982af0fee 0x12dc25a849f0e92 0x30c169828d06e6 0x1bdc087853909ca)) (q (w 0xc06f80e3055a 0x6000801104c6 0xc09e806f0981 0x2c04384450002) (w 0xda000c00f0006 0xc0078001009e 0x401180028003 0x8a000c00301ce))) (q (q (w 0x19ca003c00301ce 0x15bc00e828d0f4e 0x25c05f86910cca 0x33400880b300de) (w 0x3e00180d901ce 0xab408f808d0901 0x38c005801b0022 0x24200ac00301be)) (q (w 0x1bc00780bf003a 0xc00380150166 0xc4000800b010e 0x6432e40018006) (w 0x39c000864b0012 0x6005801b0006 0x2432e40078082 0xc223864b0876)))) (q (q (q (w 0x27a007c00b0036 0x111c2ca8015851a 0x1394240837304c6 0x58400780030022) (w 0x5600a8010802f 0x164024889f002d 0x5b4003800b0036 0x5e05a800302de)) (q (w 0x18cc004c0090b29 0x3fc21d8447015a 0x5b400b80010006 0xc200bc003000e) (w 0xc005801b009a 0x1b41b980248033 0x4415680310042 0x7e2e1800f0006))) (q (q (w 0x1d94018843b0f21 0x26418284a509f2 0x642e18263003e 0x3c0fd8011063e) (w 0x2c043853b02c2 0x5c00181730b8a 0x82410280128033 0xc0b580190b96)) (q (w 0x3fa009c0170016 0x5c000801309d2 0xdcc00a83d88027 0xc402c81610b8a) (w 0x98c00180170026 0x1da009c011001e 0x2c00d8011055a 0x4a00ac0030062))))))) (q (q (w 0x5c00a85c3088a 0x2436a40138006 0x10ec0d08069113e 0x4c0028007001a) (w 0xfd404a40098006 0x134425082af051a 0x741318373072e 0x2040658311031e)) (q (w 0x88c21d81e1018e 0x1940cb8195088e 0x4fc390844500b2 0x3c0438011000e) (w 0xc40f481510266 0xc005800903da 0x5d80050002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872136 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1413 32),(R u125 Z2956 125),(R Z4061 u29 29)⟩,⟨(R u65 Z440 65),(R u98 Z1828 98),Z3517,Z4142⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2191 u47 47) u59 59),Z3866,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u18 Z1095 18),(R u34 (R u18 Z2557 18) 34),(R Z3985 u29 29),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z118 65),(R u125 Z1493 125),(R (R Z3092 u59 59) u64 64),Z4092⟩,⟨Z541,Z1903,Z3686,Z4161⟩,⟨(R u18 (R Z900 u2 2) 18),Z2242,Z3905,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,Z4007,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3163 125) 127),Z4109⟩,⟨(R Z588 u16 16),(R u40 Z2017 40),Z3759,(R Z588 u16 16)⟩,⟨Z962,Z2329,Z3926,Z962⟩,⟨Z1235,Z2700,(R Z4027 u23 23),Z1235⟩⟩,⟨⟨Z329,Z1751,Z3323,Z4125⟩,⟨(R u79 Z657 79),Z2111,Z3809,(R u79 Z657 79)⟩,⟨Z1023,Z2369,Z3948,Z1023⟩,⟨(R u82 Z1325 82),Z2783,(R Z4044 u27 27),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1429,Z2969,Z4079⟩,⟨(R u65 Z449 65),Z1852,Z3559,Z4147⟩,⟨(R u80 (R u79 Z810 79) 80),Z2200,Z3875,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),Z3992,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1519,Z3112,Z4096⟩,⟨Z546,(R u98 Z1937 98),Z3719,Z4165⟩,⟨(R u82 Z906 82),Z2256,Z3911,(R u82 Z906 82)⟩,⟨(R u32 Z1202 32),Z2664,Z4012,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1695 65) 98),(R u125 Z3175 125),Z4113⟩,⟨(R u80 Z610 80),(R u40 Z2021 40),Z3784,(R u80 Z610 80)⟩,⟨(R u18 Z972 18),Z2333,Z3930,(R u18 Z972 18)⟩,⟨Z1265,(R (R Z2726 u55 55) u61 61),(R Z4031 u23 23),Z1265⟩⟩,⟨⟨(R u79 Z340 79),Z1777,Z3335,Z4129⟩,⟨Z669,Z2117,Z3833,Z669⟩,⟨Z1053,Z2435,Z3952,Z1053⟩,⟨Z1369,Z2800,(R Z4048 u27 27),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1443 u96 96),Z2992,Z4083⟩,⟨Z460,Z1881,Z3619,Z4153⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2221 u111 111) u123 123),Z3881,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1126,(R (R Z2615 u55 55) u59 59),Z3996,Z1126⟩⟩,⟨⟨Z159,Z1536,(R (R Z3120 u123 123) u128 128),Z4101⟩,⟨Z554,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3733,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),Z2275,Z3915,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,Z2679,(R (R Z4018 u23 23) u29 29),Z1215⟩⟩,⟨⟨Z249,(R u98 Z1732 98),(R (R Z3200 u61 61) u64 64),Z4117⟩,⟨Z627,Z2074,Z3791,Z627⟩,⟨(R u82 Z998 82),Z2338,Z3937,(R u82 Z998 82)⟩,⟨Z1285,Z2755,(R Z4036 u27 27),Z1285⟩⟩,⟨⟨(R u79 Z344 79),Z1790,Z3445,Z4134⟩,⟨(R u80 Z701 80),(R u98 Z2151 98),Z3840,(R u80 Z701 80)⟩,⟨Z1065,Z2488,Z3956,Z1065⟩,⟨(R Z1388 u95 95),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4053 u29 29),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u125 Z1483 125),Z3007,Z4087⟩,⟨Z512,Z1893,Z3641,Z4157⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,(R Z3900 u23 23),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2630,Z4003,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1659,(R u127 (R u125 Z3153 125) 127),Z4105⟩,⟨Z558,(R u40 Z2013 40),Z3739,Z558⟩,⟨Z950,(R (R Z2300 u47 47) u61 61),Z3921,Z950⟩,⟨(R Z1229 u96 96),Z2691,(R Z4023 u23 23),(R Z1229 u96 96)⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R Z3229 u128 128),Z4121⟩,⟨(R u79 Z647 79),Z2094,Z3801,(R u79 Z647 79)⟩,⟨(R u82 Z1009 82),Z2357,(R Z3943 u23 23),(R u82 Z1009 82)⟩,⟨(R u18 Z1308 18),Z2768,(R Z4040 u27 27),(R u18 Z1308 18)⟩⟩,⟨⟨Z353,Z1795,Z3495,Z4138⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2158 98),Z3858,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1074,Z2537,Z3960,Z1074⟩,⟨(R (R Z1393 u95 95) u123 123),Z2912,(R Z4057 u29 29),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1423,(R Z2962 u123 123),(R Z4062 u29 29)⟩,⟨(R u65 Z443 65),(R u98 Z1829 98),Z3524,Z4143⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z2193 u47 47) u59 59),Z3868,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2560 18) 34),(R Z3986 u29 29),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1494 u95 95),(R (R Z3093 u59 59) u64 64),Z4093⟩,⟨(R u79 Z543 79),Z1904,Z3688,Z4162⟩,⟨(R u82 Z901 82),Z2250,Z3906,(R u82 Z901 82)⟩,⟨Z1182,Z2652,Z4008,Z1182⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1689 65) 98),(R u127 (R u125 Z3164 125) 127),Z4110⟩,⟨(R Z590 u16 16),(R u40 Z2018 40),Z3760,(R Z590 u16 16)⟩,⟨Z963,Z2330,Z3927,Z963⟩,⟨(R (R Z1256 u27 27) u29 29),Z2706,(R Z4028 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u79 Z331 79),Z1763,Z3325,Z4126⟩,⟨(R u79 Z658 79),Z2112,Z3816,(R u79 Z658 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2378,Z3949,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u82 Z1328 82),Z2793,(R Z4045 u27 27),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,Z2971,Z4080⟩,⟨(R u65 Z450 65),Z1854,Z3613,Z4148⟩,⟨(R u80 (R u79 Z812 79) 80),Z2205,Z3876,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),Z3993,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1520,Z3117,Z4098⟩,⟨Z548,(R Z1955 u104 104),Z3721,Z4166⟩,⟨(R u82 Z907 82),Z2261,Z3912,(R u82 Z907 82)⟩,⟨Z1211,Z2665,Z4014,Z1211⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1714 34),Z3177,Z4114⟩,⟨Z615,(R u40 Z2031 40),Z3786,Z615⟩,⟨(R u18 Z974 18),Z2335,Z3931,(R u18 Z974 18)⟩,⟨Z1273,(R u125 Z2744 125),(R Z4032 u23 23),Z1273⟩⟩,⟨⟨(R u79 Z341 79),Z1778,Z3339,Z4130⟩,⟨Z671,(R u34 Z2137 34),Z3835,Z671⟩,⟨Z1057,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3953,Z1057⟩,⟨Z1370,Z2804,(R Z4049 u27 27),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1445 u96 96),Z2995,Z4084⟩,⟨Z471,Z1882,Z3620,Z4154⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2222 u111 111) u123 123),Z3895,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1156,(R (R Z2616 u55 55) u59 59),Z3997,Z1156⟩⟩,⟨⟨(R Z190 u66 66),(R Z1552 u96 96),(R (R Z3122 u123 123) u128 128),Z4102⟩,⟨(R u79 Z555 79),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3735,(R u79 Z555 79)⟩,⟨Z917,Z2276,Z3916,Z917⟩,⟨Z1218,Z2681,(R Z4020 u23 23),Z1218⟩⟩,⟨⟨Z261,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z4118⟩,⟨(R (R Z639 u15 15) u29 29),Z2076,Z3792,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z999 82),Z2339,Z3938,(R u82 Z999 82)⟩,⟨Z1286,Z2761,(R Z4037 u27 27),Z1286⟩⟩,⟨⟨Z345,Z1791,Z3449,Z4135⟩,⟨(R u80 Z711 80),(R u98 Z2152 98),Z3841,(R u80 Z711 80)⟩,⟨Z1069,Z2499,Z3957,Z1069⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),(R Z4054 u29 29),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1490,Z3016,Z4089⟩,⟨Z516,Z1894,Z3682,Z4158⟩,⟨(R u82 (R u65 Z862 65) 82),Z2230,(R Z3901 u27 27),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4004,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3154 125) 127),Z4106⟩,⟨Z562,(R u40 Z2014 40),Z3741,Z562⟩,⟨Z952,(R (R Z2302 u47 47) u61 61),(R Z3922 u23 23),Z952⟩,⟨(R Z1232 u96 96),Z2696,(R Z4024 u23 23),(R Z1232 u96 96)⟩⟩,⟨⟨Z304,(R u98 Z1740 98),Z3317,Z4122⟩,⟨Z650,Z2102,Z3803,Z650⟩,⟨(R u82 Z1010 82),Z2358,(R Z3944 u27 27),(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),Z2776,(R Z4041 u27 27),(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 Z381 80),Z1796,Z3496,Z4139⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2160 98),Z3859,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1076,Z2538,(R Z3981 u23 23),Z1076⟩,⟨Z1394,(R (R Z2933 u59 59) u61 61),(R Z4058 u29 29),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1424,Z2965,(R Z4063 u29 29)⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),Z3553,Z4144⟩,⟨(R u80 (R u79 Z807 79) 80),(R (R Z2195 u47 47) u59 59),Z3873,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2561 18) 34),Z3990,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R (R Z3094 u59 59) u64 64),Z4094⟩,⟨(R u79 Z544 79),(R u34 Z1924 34),Z3716,Z4163⟩,⟨(R u82 Z902 82),Z2254,Z3907,(R u82 Z902 82)⟩,⟨(R u32 Z1196 32),Z2655,Z4010,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1692 65) 98),(R u127 (R u125 Z3165 125) 127),Z4111⟩,⟨(R u80 Z597 80),(R u40 Z2019 40),Z3763,(R u80 Z597 80)⟩,⟨Z966,Z2331,Z3928,Z966⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),(R Z4029 u23 23),Z1262⟩⟩,⟨⟨(R u79 Z334 79),Z1764,Z3328,Z4127⟩,⟨(R u79 Z659 79),Z2114,Z3823,(R u79 Z659 79)⟩,⟨Z1051,Z2379,Z3950,Z1051⟩,⟨(R u82 Z1329 82),Z2794,(R Z4046 u27 27),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1436,Z2972,Z4081⟩,⟨(R u65 Z452 65),Z1866,Z3615,Z4150⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z2217 u111 111) u123 123),Z3877,(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2587 82) 98),Z3994,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R (R Z3118 u123 123) u128 128),Z4099⟩,⟨(R u79 Z550 79),Z1958,Z3722,Z4167⟩,⟨(R u82 Z910 82),Z2266,Z3913,(R u82 Z910 82)⟩,⟨Z1212,Z2673,Z4016,Z1212⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4115⟩,⟨Z618,Z2064,Z3787,Z618⟩,⟨(R u18 Z985 18),Z2336,Z3934,(R u18 Z985 18)⟩,⟨Z1274,(R Z2749 u119 119),(R Z4033 u23 23),Z1274⟩⟩,⟨⟨Z342,Z1780,Z3341,Z4131⟩,⟨(R Z694 u16 16),(R u98 Z2145 98),Z3837,(R Z694 u16 16)⟩,⟨Z1063,(R u80 Z2474 80),Z3954,Z1063⟩,⟨Z1375,(R u40 Z2871 40),(R Z4051 u29 29),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1446 u96 96),Z3003,Z4085⟩,⟨Z472,Z1887,Z3632,Z4155⟩,⟨(R u18 (R u1 Z838 1) 18),Z2223,Z3898,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1161,(R (R Z2619 u55 55) u59 59),Z3998,Z1161⟩⟩,⟨⟨(R Z191 u66 66),(R u32 (R u31 Z1607 31) 32),(R u127 (R u125 Z3151 125) 127),Z4103⟩,⟨(R u79 Z556 79),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3737,(R u79 Z556 79)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2297 u47 47) u61 61),Z3917,(R (R Z938 u23 23) u27 27)⟩,⟨Z1224,Z2682,(R Z4021 u23 23),Z1224⟩⟩,⟨⟨Z276,(R u98 Z1736 98),(R u125 Z3208 125),Z4119⟩,⟨(R u79 Z645 79),Z2077,Z3799,(R u79 Z645 79)⟩,⟨(R u82 Z1000 82),Z2345,Z3939,(R u82 Z1000 82)⟩,⟨Z1288,Z2762,(R Z4038 u27 27),Z1288⟩⟩,⟨⟨(R u79 Z346 79),Z1792,Z3458,Z4136⟩,⟨Z722,(R u98 Z2154 98),Z3848,Z722⟩,⟨Z1071,Z2511,Z3958,Z1071⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4055 u29 29),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u125 Z1491 125),Z3017,Z4090⟩,⟨Z521,Z1899,Z3683,Z4159⟩,⟨(R u82 (R u65 Z864 65) 82),Z2232,(R Z3902 u29 29),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4005,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3161 125) 127),Z4107⟩,⟨Z565,(R u40 Z2015 40),Z3756,Z565⟩,⟨Z960,Z2311,(R Z3923 u27 27),Z960⟩,⟨(R Z1233 u96 96),Z2697,(R Z4025 u23 23),(R Z1233 u96 96)⟩⟩,⟨⟨Z307,(R u98 (R Z1745 u66 66) 98),Z3318,Z4123⟩,⟨Z652,Z2103,Z3806,Z652⟩,⟨(R u82 Z1011 82),Z2367,(R Z3945 u29 29),(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),Z2781,(R Z4042 u27 27),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z402 u104 104),(R u40 (R u34 Z1811 34) 40),Z3500,Z4140⟩,⟨(R u79 Z761 79),(R u98 Z2163 98),Z3860,(R u79 Z761 79)⟩,⟨(R u18 Z1081 18),Z2539,(R Z3982 u23 23),(R u18 Z1081 18)⟩,⟨(R u32 Z1406 32),(R (R Z2934 u59 59) u61 61),(R Z4059 u29 29),(R u32 Z1406 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1428,Z2966,(R Z4064 u29 29)⟩,⟨(R u65 Z447 65),(R u98 Z1841 98),Z3555,Z4146⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z2196 u47 47) u59 59),Z3874,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2577 82) 98),Z3991,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1516 32),(R (R Z3096 u59 59) u64 64),Z4095⟩,⟨(R u79 Z545 79),(R u98 Z1936 98),Z3718,Z4164⟩,⟨(R u82 Z903 82),Z2255,Z3908,(R u82 Z903 82)⟩,⟨(R u32 Z1199 32),Z2656,Z4011,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3166 125) 127),Z4112⟩,⟨(R u80 Z598 80),(R u40 Z2020 40),Z3774,(R u80 Z598 80)⟩,⟨Z967,Z2332,Z3929,Z967⟩,⟨Z1264,(R (R Z2722 u55 55) u61 61),(R Z4030 u23 23),Z1264⟩⟩,⟨⟨(R u79 Z335 79),Z1765,Z3333,Z4128⟩,⟨(R u79 Z660 79),Z2115,Z3830,(R u79 Z660 79)⟩,⟨Z1052,Z2380,Z3951,Z1052⟩,⟨(R u82 Z1332 82),Z2795,(R Z4047 u27 27),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1441 u96 96),Z2989,Z4082⟩,⟨Z455,Z1867,Z3617,Z4152⟩,⟨Z830,(R (R Z2219 u111 111) u123 123),Z3879,Z830⟩,⟨(R u82 Z1120 82),Z2594,Z3995,(R u82 Z1120 82)⟩⟩,⟨⟨Z146,Z1534,(R (R Z3119 u123 123) u128 128),Z4100⟩,⟨(R u79 Z551 79),(R (R Z1984 u47 47) u55 55),Z3724,(R u79 Z551 79)⟩,⟨(R u82 Z912 82),Z2271,Z3914,(R u82 Z912 82)⟩,⟨Z1214,Z2678,(R (R Z4017 u23 23) u27 27),Z1214⟩⟩,⟨⟨Z244,(R u98 Z1730 98),(R (R Z3199 u61 61) u64 64),Z4116⟩,⟨Z625,Z2065,Z3789,Z625⟩,⟨(R u82 Z997 82),Z2337,Z3935,(R u82 Z997 82)⟩,⟨Z1277,Z2753,(R (R Z4034 u27 27) u29 29),Z1277⟩⟩,⟨⟨(R u79 Z343 79),Z1789,Z3439,Z4132⟩,⟨(R Z695 u16 16),(R u98 Z2148 98),Z3839,(R Z695 u16 16)⟩,⟨Z1064,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3955,Z1064⟩,⟨Z1381,Z2898,(R Z4052 u29 29),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u125 Z1480 125),Z3004,Z4086⟩,⟨(R Z511 u66 66),Z1892,Z3639,Z4156⟩,⟨(R u18 (R u1 Z840 1) 18),Z2227,Z3899,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,(R (R Z2620 u55 55) u59 59),Z4000,Z1167⟩⟩,⟨⟨Z194,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u127 (R u125 Z3152 125) 127),Z4104⟩,⟨(R u79 Z557 79),(R (R Z2010 u111 111) u119 119),Z3738,(R u79 Z557 79)⟩,⟨Z948,(R (R Z2299 u47 47) u61 61),Z3918,Z948⟩,⟨Z1227,Z2690,(R Z4022 u23 23),Z1227⟩⟩,⟨⟨Z281,(R u98 Z1737 98),(R u125 Z3209 125),Z4120⟩,⟨(R u79 Z646 79),Z2083,Z3800,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),Z2356,Z3942,(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),Z2767,(R Z4039 u27 27),(R u18 Z1297 18)⟩⟩,⟨⟨Z349,Z1794,Z3488,Z4137⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2157 98),Z3854,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1072,Z2525,Z3959,Z1072⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4056 u29 29),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u125 Z1492 125),Z3071,Z4091⟩,⟨(R u79 Z539 79),Z1901,Z3684,Z4160⟩,⟨(R u82 (R u65 Z866 65) 82),Z2233,Z3904,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),Z4006,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3162 125) 127),Z4108⟩,⟨Z569,(R u40 Z2016 40),Z3758,Z569⟩,⟨Z961,(R Z2324 u111 111),(R Z3924 u29 29),Z961⟩,⟨(R Z1234 u96 96),Z2699,(R Z4026 u23 23),(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z328 79),Z1746,Z3321,Z4124⟩,⟨(R u79 Z656 79),Z2106,Z3808,(R u79 Z656 79)⟩,⟨(R u82 Z1012 82),Z2368,Z3947,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),Z2782,(R Z4043 u27 27),(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R u98 Z1827 98),Z3506,Z4141⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2170,Z3861,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2551 18) 34),(R Z3984 u27 27),(R u18 Z1083 18)⟩,⟨(R u32 Z1411 32),(R (R Z2938 u59 59) u61 61),(R Z4060 u29 29),(R u32 Z1411 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
