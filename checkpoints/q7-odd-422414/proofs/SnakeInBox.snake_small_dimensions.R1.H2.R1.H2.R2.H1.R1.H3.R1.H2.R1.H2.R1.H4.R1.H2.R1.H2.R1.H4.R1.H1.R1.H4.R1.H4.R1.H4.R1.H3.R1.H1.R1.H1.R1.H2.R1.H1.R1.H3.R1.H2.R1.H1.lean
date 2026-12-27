import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745419407) (lf 136904298930389) (lf 3473719)) (node (lf 113809185431687) (lf 136901614297269) (lf 194620672491619) (lf 3457393)) (node (lf 12416393353) (lf 14027399305) (lf 13429734148749316948012) (lf 119858981978166)) (node (lf 127005875314855) (lf 62128917192721) (lf 1711438234930479196) (lf 127005875314855))) (node (node (lf 13355786375) (lf 63225878454323) (lf 121510733439131) (lf 3162443)) (node (lf 44533509398543) (lf 846779546229620890) (lf 128108608413863) (lf 3416479)) (node (lf 120407060603019) (lf 129206509461643) (lf 132506990739664) (lf 1835104)) (node (lf 11879653543) (lf 8855446076609772716176) (lf 3260675) (lf 11879653543))) (node (node (lf 2885804043) (lf 3825639475) (lf 6510321693) (lf 3539287)) (node (lf 5570256915) (lf 1679561) (lf 132506789404873) (lf 126453501706256)) (node (lf 10551960965571011592206) (lf 14832771277) (lf 134156727894226) (lf 133055940280416)) (node (lf 129205167055019) (lf 6241820755) (lf 3522833) (lf 129205167055019))) (node (node (lf 25839664226311) (lf 1396146674501730326) (lf 778331) (lf 3309923)) (node (lf 3691175955) (lf 113263121064070) (lf 1630361895557480490) (lf 100066161770526)) (node (lf 86871888822416) (lf 936862535504150670) (lf 136355885252788) (lf 86871888822416)) (node (lf 15906218125) (lf 5973270551) (lf 3326245) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 62125695688749) (lf 123709622395033) (lf 3359035)) (node (lf 96217938911371) (lf 833265998702641304) (lf 15705358563) (lf 3391859)) (node (lf 32437673631771) (lf 50033081294923) (lf 130307833036972) (lf 131953610063926)) (node (lf 127005875298439) (lf 123709085573321) (lf 1056863) (lf 127005875298439))) (node (node (lf 13356032135) (lf 63225878437907) (lf 120960977617050) (lf 3440975)) (node (lf 10035389090457605750792) (lf 33539064438813) (lf 127558852591782) (lf 3441023)) (node (lf 120409073868947) (lf 1053962173263995018) (lf 1990771) (lf 1982578)) (node (lf 15637815465) (lf 5704933395) (lf 3350935) (lf 15637815465))) (node (node (lf 5033517067) (lf 7852204085) (lf 123709890977997) (lf 3490139)) (node (lf 14161436819) (lf 1630279) (lf 128108608430249) (lf 100065759117336)) (node (lf 1302683) (lf 8707854109071898132620) (lf 2007157) (lf 136355548954736)) (node (lf 1053944578930204810) (lf 102762974726248130400632852) (lf 3522845) (lf 1053944578930204810))) (node (node (lf 25840603750411) (lf 12416639143) (lf 778271) (lf 3506535)) (node (lf 3691175943) (lf 5973286983) (lf 129758144512202) (lf 119857371365406)) (node (lf 1482921) (lf 1712209) (lf 13872528070710125199416) (lf 1482921)) (node (lf 1360113478899417126) (lf 1540282755110715414) (lf 3309867) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 132503030849705) (lf 1117012018828214424) (lf 3350935)) (node (lf 113810124955783) (lf 32439015923739) (lf 57731273482311) (lf 3309941)) (node (lf 50031738724379) (lf 12175328513094859710474) (lf 62129722695729) (lf 119859250413626)) (node (lf 1384489) (lf 123709085573265) (lf 1056865) (lf 1384489))) (node (node (lf 9740205152083657170950) (lf 133602945179827) (lf 53332555817045) (lf 3162451)) (node (lf 14027202705) (lf 1532087) (lf 62129454243913) (lf 85771570872336)) (node (lf 10478164998020038606868) (lf 6241787981) (lf 1666395641519816786) (lf 126457662455886)) (node (lf 58827026571307) (lf 12470512453668838203410) (lf 3547567) (lf 58827026571307))) (node (node (lf 13624270987) (lf 12148170901) (lf 123709890928797) (lf 3375457)) (node (lf 954862087519248530) (lf 5302181895) (lf 1080992019110232232) (lf 100066027552796)) (node (lf 10671595665) (lf 44535523106831) (lf 8121131093) (lf 10671595665)) (node (lf 4094042157) (lf 14295916693) (lf 3473695) (lf 4094042157))) (node (node (lf 43432789794823) (lf 1515577) (lf 12987084341976450695248) (lf 3359083)) (node (lf 48929945346069) (lf 7047159881) (lf 1941613) (lf 131951999451166)) (node (lf 30239724216359) (lf 44535523123217) (lf 136905574121688) (lf 30239724216359)) (node (lf 97318524510375) (lf 8120967257) (lf 3457327) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 797232803100295312) (lf 12765570287955625000986) (lf 3293509)) (node (lf 7600842263877932630150) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3187075)) (node (lf 50029859659787) (lf 129207314784459) (lf 13577380161132188794928) (lf 131953878499386)) (node (lf 7046766631) (lf 132506252353737) (lf 3162371) (lf 7046766631))) (node (node (lf 1138699) (lf 133603213598867) (lf 6241869909) (lf 3408215)) (node (lf 1812127763) (lf 1499295) (lf 66528037642281) (lf 1179664)) (node (lf 121508719730837) (lf 14027432139) (lf 134706483716307) (lf 131956025983066)) (node (lf 58827026554891) (lf 119860996235410) (lf 3244301) (lf 58827026554891))) (node (node (lf 9887797121271134789642) (lf 12685058197) (lf 6510338139) (lf 3514795)) (node (lf 2080579607) (lf 113812943986823) (lf 59930564976683) (lf 119857237147676)) (node (lf 10537345169) (lf 12322848423038629232654) (lf 136905641320629) (lf 10537345169)) (node (lf 12685025453) (lf 14832803989) (lf 3195173) (lf 12685025453))) (node (node (lf 87420906365067) (lf 66524279136281) (lf 15101272273) (lf 3539307)) (node (lf 10330573011789929414664) (lf 15638012103) (lf 7315742797) (lf 123156980039726)) (node (lf 56628003266567) (lf 62128917192781) (lf 136904768684216) (lf 56628003266567)) (node (lf 97318524477583) (lf 66526963769429) (lf 3277107) (lf 97318524477583))))) (node (node (node (node (lf 141838208024582) (lf 792729753094504590) (lf 123709622493337) (lf 3506487)) (node (lf 96217938927759) (lf 136901614297257) (lf 194621209362531) (lf 3482023)) (node (lf 14564139161) (lf 15638143177) (lf 132507057873101) (lf 123157516910646)) (node (lf 127004935774343) (lf 123709085573325) (lf 1711438234930479164) (lf 127004935774343))) (node (node (lf 11208351879) (lf 32439284424723) (lf 120410684874907) (lf 3244363)) (node (lf 10035244958226898321416) (lf 1548349) (lf 127008828350631) (lf 3359103)) (node (lf 120409073885339) (lf 129207314768011) (lf 132506990739632) (lf 1884262)) (node (lf 12416524455) (lf 1728595) (lf 3285391) (lf 12416524455))) (node (node (lf 5033287691) (lf 4094074931) (lf 6241820701) (lf 3391835)) (node (lf 5570453523) (lf 1745097) (lf 132506789404841) (lf 128652524994576)) (node (lf 1288081172555055126) (lf 15906513101) (lf 134156727894194) (lf 136354475212896)) (node (lf 129204361715851) (lf 6241853525) (lf 3375385) (lf 129204361715851))) (node (node (lf 25840603766799) (lf 1396146124410372118) (lf 6376087631) (lf 3342691)) (node (lf 30238650327047) (lf 126457260597382) (lf 130307900334283) (lf 102265185058846)) (node (lf 123155906789520) (lf 114363102478478) (lf 2039929) (lf 123155906789520)) (node (lf 1433647) (lf 1540282755513466950) (lf 3211559) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 62125695688745) (lf 136904298930329) (lf 3391803)) (node (lf 113810124955787) (lf 1531963) (lf 16242229475) (lf 3424627)) (node (lf 50029859676187) (lf 58829979639883) (lf 131957301805228) (lf 136351656640566)) (node (lf 819750800968704134) (lf 132505178595529) (lf 25636634718) (lf 819750800968704134))) (node (node (lf 7305658333200028598407) (lf 11289668611578937106450) (lf 120960977551514) (lf 3457359)) (node (lf 9731956873) (lf 4094124077) (lf 127008761233574) (lf 3473791)) (node (lf 120409073868939) (lf 1679437) (lf 64329148555315) (lf 2031736)) (node (lf 15637881001) (lf 7718264915) (lf 3449251) (lf 15637881001))) (node (node (lf 10403029131) (lf 7852236853) (lf 123709890977949) (lf 3539291)) (node (lf 15944596496403) (lf 5302198343) (lf 136905372803273) (lf 102264782405656)) (node (lf 1302671) (lf 1695823) (lf 8121131123) (lf 1302671)) (node (lf 1417261) (lf 14564368595) (lf 3359007) (lf 1417261))) (node (node (lf 43432789794827) (lf 12282388647) (lf 6375989279) (lf 3539303)) (node (lf 100615582834823) (lf 7047028807) (lf 129758144512170) (lf 123155906297886)) (node (lf 1482925) (lf 53331750412365) (lf 13872528070710125068344) (lf 1482925)) (node (lf 1360113478899417102) (lf 1777753) (lf 3359023) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 1794139) (lf 3547567)) (node (lf 113811198697607) (lf 1414163272303001642) (lf 57731273482279) (lf 3252619)) (node (lf 32437673615379) (lf 12175328519691929477130) (lf 62129454063665) (lf 123157785346106)) (node (lf 3288670247) (lf 132505178595473) (lf 8658034801) (lf 3288670247))) (node (node (lf 84122371432583) (lf 133603213615283) (lf 53332555817037) (lf 3342675)) (node (lf 7674638247921714299016) (lf 1532079) (lf 62129454243881) (lf 86871082516496)) (node (lf 10478164998020038606860) (lf 7315529805) (lf 1666395641519816754) (lf 128656685744206)) (node (lf 58827831877675) (lf 133605361361107) (lf 3383707) (lf 58827831877675))) (node (node (lf 11476885643) (lf 16443154611) (lf 123709890863261) (lf 3408225)) (node (lf 17044108140563) (lf 56630151012359) (lf 1117020816129196200) (lf 102265050841116)) (node (lf 15100797085) (lf 12322848423588720623686) (lf 8121131061) (lf 15100797085)) (node (lf 7315365933) (lf 14832836821) (lf 3490079) (lf 7315365933))) (node (node (lf 43433863536647) (lf 31339772813337) (lf 12987084341976450662480) (lf 3391851)) (node (lf 48929945346057) (lf 5973286921) (lf 7584194667) (lf 136350046027806)) (node (lf 56628540153895) (lf 62128917192783) (lf 136905574121656) (lf 56628540153895)) (node (lf 11879702699) (lf 6510288921) (lf 3506479) (lf 11879702699)))) (node (node (node (lf 79187223900077411688054791) (lf 1466419) (lf 12765570287955624935450) (lf 3342661)) (node (lf 7600842271574581174410) (lf 12550824107) (lf 1612345848116068390) (lf 3219847)) (node (lf 50031738740763) (lf 120410282221707) (lf 13577380161131920359472) (lf 136351925076026)) (node (lf 3825606697) (lf 132505178546321) (lf 3187075) (lf 3825606697))) (node (node (lf 1006739467) (lf 837769598330101906) (lf 6241869853) (lf 3424599)) (node (lf 3422740499) (lf 1433759) (lf 13282160193960348811304) (lf 113259361976336)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 134706483716275) (lf 136354072559706)) (node (lf 10994736881380184383498) (lf 133055135768722) (lf 3326221) (lf 10994736881380184383498))) (node (node (lf 774704907479523466) (lf 1499191) (lf 794719) (lf 3539297)) (node (lf 3691192343) (lf 127007083520135) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 15100780697) (lf 114912858300615) (lf 134706483601589) (lf 15100780697)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 3227941) (lf 11879686285))) (node (node (lf 113809185431691) (lf 66524279119897) (lf 123709823844560) (lf 3309933)) (node (lf 10330573028832560988180) (lf 13490512009) (lf 7315742765) (lf 102266795671606)) (node (lf 10847144907794660253702) (lf 53331750395921) (lf 7852630109) (lf 10847144907794660253702)) (node (lf 11879702671) (lf 66526426865689) (lf 3309875) (lf 11879702671))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 136903762026649) (lf 3522871)) (node (lf 113810124972175) (lf 136901614297241) (lf 194621209395299) (lf 3506545)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 132507057873069) (lf 126456051843126)) (node (lf 127005875364007) (lf 132505178595533) (lf 1711438234930348092) (lf 127005875364007))) (node (node (lf 13355835527) (lf 63225878470707) (lf 120960977617098) (lf 3342667)) (node (lf 10035389073414974177288) (lf 33539064504349) (lf 127558852821190) (lf 3383707)) (node (lf 120407194820755) (lf 981897982156300426) (lf 132506990543024) (lf 1917034)) (node (lf 15637749927) (lf 6107603027) (lf 3293443) (lf 15637749927))) (node (node (lf 2885902347) (lf 3557187605) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 12013756563) (lf 1745101) (lf 136904835915977) (lf 131951059927056)) (node (lf 1288081172555055118) (lf 15906611405) (lf 134156727763122) (lf 131956831289446)) (node (lf 129205167022219) (lf 7852466261) (lf 3522841) (lf 129205167022219))) (node (node (lf 43432789811215) (lf 12416639155) (lf 6376087583) (lf 3424615)) (node (lf 2080563207) (lf 1646665) (lf 130307900137643) (lf 1294366)) (node (lf 160532187676712) (lf 114363102445710) (lf 66527500640313) (lf 160532187676712)) (node (lf 26941189349391) (lf 1540282755513466902) (lf 3309863) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 136903761928345) (lf 3506491)) (node (lf 113811198697611) (lf 33539064487963) (lf 16242262243) (lf 3506547)) (node (lf 32437539397651) (lf 50033081278475) (lf 1974385) (lf 1523770)) (node (lf 1035927981531660455) (lf 114912858284177) (lf 1056889) (lf 1035927981531660455))) (node (node (lf 13745036271623) (lf 11289920813158069854226) (lf 120410617757850) (lf 3490127)) (node (lf 11879456911) (lf 4094124061) (lf 1908841) (lf 3506559)) (node (lf 6862900449933387776138) (lf 5436448843) (lf 64329148424243) (lf 119860592590926)) (node (lf 1400875) (lf 6107586579) (lf 3482023) (lf 1400875))) (node (node (lf 10403045515) (lf 12416622771) (lf 121510733455517) (lf 3244381)) (node (lf 117108525703317) (lf 56630151028807) (lf 136905372803241) (lf 1245208)) (node (lf 10671579279) (lf 44535523139655) (lf 66528306159701) (lf 10671579279)) (node (lf 3288703019) (lf 14832804051) (lf 3408159) (lf 3288703019))) (node (node (lf 43433863536651) (lf 12282388631) (lf 1843297) (lf 3309929)) (node (lf 711652314142883974) (lf 5973352521) (lf 129758144315562) (lf 126454441230366)) (node (lf 12081004712) (lf 44535523155985) (lf 13872528070709319761976) (lf 12081004712)) (node (lf 1360113478899384334) (lf 6510288981) (lf 3408175) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 51133398278171) (lf 3178821)) (node (lf 113811198828687) (lf 1414163272303001626) (lf 57731273252903) (lf 3375481)) (node (lf 50029859659795) (lf 120410416455883) (lf 13577380161132188991568) (lf 126456320278586)) (node (lf 3825541159) (lf 132506252353741) (lf 8658034785) (lf 3825541159))) (node (node (lf 756688309946753158) (lf 133603213631667) (lf 6510321755) (lf 3391829)) (node (lf 1543675923) (lf 1532063) (lf 66527500755017) (lf 100065222246416)) (node (lf 10537361549) (lf 5436448781) (lf 1666395641519685682) (lf 136353267253326)) (node (lf 32438747488267) (lf 133604958691475) (lf 3522823) (lf 32438747488267))) (node (node (lf 13624369291) (lf 12416622741) (lf 995415378645057692) (lf 3440993)) (node (lf 17044108140551) (lf 12027736546106405347334) (lf 1117024664621220008) (lf 1277980)) (node (lf 15100797081) (lf 12322848423588720623630) (lf 13724918087124272185396) (lf 15100797081)) (node (lf 11879686315) (lf 16443449557) (lf 3522847) (lf 11879686315))) (node (node (lf 43433863667727) (lf 66524279136309) (lf 15101305049) (lf 3457387)) (node (lf 48932092846103) (lf 14027399367) (lf 62129722712141) (lf 100067235512366)) (node (lf 30239724199943) (lf 53331750412305) (lf 136905573990584) (lf 30239724199943)) (node (lf 97318524510351) (lf 5973286937) (lf 3522863) (lf 97318524510351)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 12765570287405265141786) (lf 3162439)) (node (lf 7600842271574581174406) (lf 12550824091) (lf 1612345298024710182) (lf 3375485)) (node (lf 120407194837147) (lf 129207314800843) (lf 132507057856721) (lf 1687630)) (node (lf 7046832169) (lf 132506252353681) (lf 3195139) (lf 7046832169))) (node (node (lf 1812045835) (lf 1089971177462849682) (lf 6510321749) (lf 3473751)) (node (lf 5570224147) (lf 102266796621982) (lf 13282196226605859799080) (lf 119856431841296)) (node (lf 1302559) (lf 15906480331) (lf 134706483585203) (lf 126458870415456)) (node (lf 129204361732267) (lf 1744981) (lf 3244303) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 1396146674501828646) (lf 6510338127) (lf 3162467)) (node (lf 30238650327059) (lf 127007486173319) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 15100780689) (lf 114912858267791) (lf 136905641074869) (lf 15100780689)) (node (lf 15906250925) (lf 5973368903) (lf 3260709) (lf 15906250925))) (node (node (lf 87420906365063) (lf 66524279021593) (lf 1859683) (lf 3285391)) (node (lf 10330573028832560988168) (lf 14564335817) (lf 7584194637) (lf 1490998)) (node (lf 10847144912192706764806) (lf 62127843418129) (lf 7852630077) (lf 10847144912192706764806)) (node (lf 11745452199) (lf 66526963769417) (lf 3359031) (lf 11745452199))))) (node (node (node (node (lf 1204359) (lf 26941189365777) (lf 136904298930377) (lf 3211577)) (node (lf 113811198713999) (lf 136901614280857) (lf 133606435250403) (lf 3539313)) (node (lf 1269787) (lf 1663051) (lf 132507057627309) (lf 128655075131446)) (node (lf 127005338427527) (lf 114912858316945) (lf 1711438234393477180) (lf 127005338427527))) (node (node (lf 13355901063) (lf 63225610002451) (lf 990912328639266970) (lf 3359055)) (node (lf 10035389090457605750796) (lf 4094124085) (lf 127558852821158) (lf 3408255)) (node (lf 120407194820747) (lf 1053955576194228362) (lf 132506722107568) (lf 1966192)) (node (lf 12416589993) (lf 7718215763) (lf 3326211) (lf 12416589993))) (node (node (lf 5033385995) (lf 4094107701) (lf 123709890978005) (lf 3473755)) (node (lf 14161240211) (lf 14228750536) (lf 136904835915945) (lf 86871619387416)) (node (lf 1288081172555022350) (lf 15906480269) (lf 133605831098546) (lf 131957099724906)) (node (lf 837765199746654346) (lf 7852433429) (lf 3490077) (lf 837765199746654346))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 778319) (lf 3457383)) (node (lf 3691241495) (lf 5436416071) (lf 129207851638955) (lf 113260301500446)) (node (lf 1417385) (lf 113813011087502) (lf 13872528070710125199448) (lf 1417385)) (node (lf 25841409253391) (lf 1540282755513368598) (lf 3326247) (lf 25841409253391)))) (node (node (node (lf 2617319431) (lf 132503030849709) (lf 1008925627771322520) (lf 3522875)) (node (lf 96217938911367) (lf 33539064422427) (lf 1892455) (lf 3277173)) (node (lf 32437539397643) (lf 12175256455500821782538) (lf 62129722695761) (lf 113262180548666)) (node (lf 1035927981128999046) (lf 132506252353743) (lf 1056881) (lf 1035927981128999046))) (node (node (lf 40133852274697) (lf 11289920815357093109778) (lf 1810525) (lf 3539279)) (node (lf 11879456909) (lf 4094074909) (lf 66528037642343) (lf 3539327)) (node (lf 51129237069837) (lf 6241755211) (lf 63228563054643) (lf 123159127523406)) (node (lf 32438747504683) (lf 7718199315) (lf 3514795) (lf 32438747504683))) (node (node (lf 11476787339) (lf 12685058227) (lf 121510733389981) (lf 3318163)) (node (lf 954862087250813074) (lf 6912860231) (lf 132506789159081) (lf 86871887822876)) (node (lf 10671595673) (lf 44535523139599) (lf 7852679221) (lf 10671595673)) (node (lf 4094009387) (lf 16443416787) (lf 3440927) (lf 4094009387))) (node (node (lf 25840603750407) (lf 828762948696850582) (lf 12987084341976450695256) (lf 3342697)) (node (lf 819742003734659206) (lf 7047094345) (lf 129207784521898) (lf 128653464518686)) (node (lf 1368103) (lf 53331750412361) (lf 136905641238745) (lf 1368103)) (node (lf 1360112928808026126) (lf 6510288969) (lf 3440943) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 12765570287955625001034) (lf 3227973)) (node (lf 6420178585566483398790) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3449251)) (node (lf 32437673615371) (lf 129206509478091) (lf 13577380161132188991536) (lf 128655343566906)) (node (lf 2751782921) (lf 132505178579089) (lf 8657969249) (lf 2751782921))) (node (node (lf 900812294652559497) (lf 133602945163411) (lf 53332555816989) (lf 3359063)) (node (lf 3422724115) (lf 1499311) (lf 66527500754985) (lf 102264245534736)) (node (lf 14832345243) (lf 7315628109) (lf 1666395090623021106) (lf 123159932829786)) (node (lf 58827831894059) (lf 133605361344659) (lf 3211529) (lf 58827831894059))) (node (node (lf 13624500363) (lf 16443187381) (lf 1008927826794610844) (lf 3490145)) (node (lf 30238650343447) (lf 127007486189767) (lf 1925227) (lf 113260167282716)) (node (lf 15100797073) (lf 12322848423588720590862) (lf 136905641320661) (lf 15100797073)) (node (lf 15906218155) (lf 16443482325) (lf 3178789) (lf 15906218155))) (node (node (lf 81605370723237347941498886) (lf 66524279136297) (lf 15101305041) (lf 3506539)) (node (lf 31337759285257) (lf 14564270279) (lf 62129722712109) (lf 1425454)) (node (lf 56628540203047) (lf 62127843434513) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 11879702695) (lf 8120901657) (lf 3162419) (lf 11879702695)))) (node (node (node (lf 11208302727) (lf 63225610018867) (lf 121510733439179) (lf 3342663)) (node (lf 26939175854089) (lf 12550758555) (lf 128108608643271) (lf 3391869)) (node (lf 120407060603027) (lf 120410416439435) (lf 132507057660081) (lf 1785946)) (node (lf 7046897705) (lf 8265082710607389065360) (lf 3227907) (lf 7046897705))) (node (node (lf 1812062219) (lf 1482805) (lf 6510321741) (lf 3490135)) (node (lf 3422773267) (lf 178126521466952) (lf 136905372803303) (lf 123154966773776)) (node (lf 17044242358287) (lf 13758980237) (lf 133605898215603) (lf 131956428636256)) (node (lf 129205167038635) (lf 5973385299) (lf 3490065) (lf 129205167038635))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 6510338079) (lf 3260771)) (node (lf 2080563219) (lf 126457663258823) (lf 1630362445917274154) (lf 131951865233436)) (node (lf 15100747921) (lf 114363102478534) (lf 134706416484532) (lf 15100747921)) (node (lf 15906349229) (lf 5973368855) (lf 3309861) (lf 15906349229))) (node (node (lf 96216999387271) (lf 11511025036863824265240) (lf 63229100089443) (lf 3375473)) (node (lf 12416393365) (lf 15638077641) (lf 7584194605) (lf 113261912113206)) (node (lf 127005338443943) (lf 62128917192777) (lf 7315628093) (lf 127005338443943)) (node (lf 96218744414351) (lf 66526426767385) (lf 3424567) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be635f820d0df1 0x1d2e35c820d0ded 0x1d361b9845d06a5 0xd8a3a7c2fd058d) (w 0x125a3a8c36705ea 0x18c0f547538592 0x172e35285ca8eab 0x50a3abc6970bdd)) (q (w 0xe1c1b147598236 0x1d7608d87128eb7 0x17aa3afc4870949 0x1a5c32a45eb8d4a) (w 0x1d8e22f84728ec3 0x19423b2c4af0acd 0x1ab42c547678b96 0x1dae2e985af0ed3))) (q (q (w 0x1a8c2c5476d828e 0x1dc634a876f8b66 0x1a8a3b1c7670ec5 0x1a8e2c586510d4a) (w 0x1a94304477388e6 0x1bc41c086b28c13 0x186432785de8eeb 0x15aa3bbc2bf02ca)) (q (w 0x16b433347798ee2 0x50a3bec49d0ef7 0x1dc43b247638ec6 0x1e0618e84248eff) (w 0x1d3a3c1c1a509a9 0x1a9433f47858672 0xe1c1c682c68f0f 0xe362d885d4870f)))) (q (q (q (w 0x162c357811b028a 0x16fe32c85be8bab 0x5dc0f447898d0a 0x17c434185d08f17) (w 0x1e3e16483648f1b 0x5123c8c38108e5 0x6dc0f547938236 0x8e611c800a8f2b)) (q (w 0x17da3cbc39106c9 0x59411685d70d32 0x154c15385828bef 0x12e428b45538b1a) (w 0x1e340a244b98416 0x1e6e126823a8f33 0x7b23cec15b0e41 0x51c2e885ad0be2))) (q (q (w 0x193434986168f3f 0x194a222c445057e 0x1936238869f0d42 0x18aa329c6590cad) (w 0x1964316462b8d06 0x1e862d585fe8c5b 0x1ba23d1c76708e1 0x16bc30647a588c2)) (q (w 0x1ea6350860a8f4f 0x1e9c32447ab8b9a 0x11241c482c68f4f 0x1aa6354858a8f5b) (w 0x1c823d7c5ad0be1 0xe0c16347b188b6 0x1b9a3dac71d0f67 0x11a437247b788d2))))) (q (q (q (q (w 0x1ede23387b68f73 0xa523ddc6a50bf9 0x16bc30147bd8436 0x1efe34b863a8c07) (w 0x1f0e1f387c18b9e 0x173a31bc6a50c6d 0x180c13147c58f42 0x1a0c35546038ba6)) (q (w 0x7b42f8c58b0be2 0x17d62d885f48f8f 0x18a23e4c64103da 0xfc438547cb8f7e) (w 0x18dc32847cd8e06 0x1f3e350869e8c6f 0x17e22d7c5af0ba5 0x168e2ee822f0b46))) (q (q (w 0x17822e9c615057d 0x10aa2d4c1650b52 0x1a8c23845e1863e 0x7b42f586508fa3) (w 0x1c74045800a8bd7 0x1f5624384ea8fa7 0x189a3ebc45b08e1 0x1a8432146a58d4a)) (q (w 0x10643edc6390fb3 0x1f7e2c6872a8fbb 0xd5c3f0c62b0ba1 0x164c2cb87428fc7) (w 0x1f963bd863c8e87 0x3423abc7570bfd 0x34612c83d90272 0xd941af8051012d)))) (q (q (q (w 0x9663e181468273 0x1e923f3c6970c51 0xc7c21247a588d2 0x1fae23f86ee8fd3) (w 0x149a3f6c5070a41 0x1ab23f7c1a1034a 0x16543a446ad8cb2 0x149a3a1c7430e7e)) (q (w 0x1a023f8c2fd0606 0xb741b247f38b5a 0xab40db82968feb 0x1a2e34b868a8fef) (w 0x862338c7870ce1 0x19c426f47f9834e 0xda41b246718a32 0x1eee3dd869c8ff7))) (q (q (w 0x175c3fec6990b31 0x6e43ffc1650006 0x152c37948018362 0x1a2635086889007) (w 0xa402c1b703dd 0xb8a2ccc59b0b32 0x152c29a459b85ea 0x3f404f81ee900f)) (q (w 0x16cc2d585c30bde 0xfdc13085fd0bfe 0xd8a04fc0db04f2 0x17b22cdc3670b36) (w 0xe2c16345ab8d42 0x16c62d8860e8b67 0x12722e1c54b0b09 0x16b430045ed82ee)))))) (q (q (q (q (q (w 0x17f618e83668b5b 0x17fe027805109dd 0x10a2307c7870c4d 0x1a0c33a46278252) (w 0x16b62d686668ceb 0x19ca333c2250529 0xecc21247878d42 0x202e2d882929013)) (q (w 0x18c22d5c5ab0ce5 0x1882318c6150d32 0x111c3d646218d32 0x1eb61c7847a8ce7) (w 0x161a406c31d0859 0x52c3dc480f89e6 0x204e13c872a9023 0x199240ac4f30a31))) (q (q (w 0xe243da46978d2e 0x112421547b58e3a 0x20660268362902f 0x109240dc449058d) (w 0xab436a481d8892 0x208604a8362903f 0x1f4e38e80910fa5 0x15242a585710e55)) (q (w 0x209619d84289047 0x1c9c3a584f30ce1 0x16241b28369071e 0x1c3439286f7036e) (w 0x14940d484d28ce3 0x5243dc48278a42 0x20ae230871e9053 0x27c130875703d1)))) (q (q (q (w 0x161204fc0db04f2 0x9c42a482610f76 0x27c39585790ae2 0xb5c17c872302ee) (w 0x11dc16382ad06ca 0x1624217844708ea 0x101c163409f81b6 0xc1c1ad86708b13)) (q (w 0xad415d8157063a 0x1ee4233871d0f62 0xf2c17b82c68ce3 0x10a4338836508f6) (w 0x1ae436681b7013e 0x1c3437b86fd0daa 0xae40a9815702aa 0x1ec43dc82b50576))) (q (q (w 0x20a418e83150e4a 0x27e41584670e3a 0x27a338c14b0dc9 0x524215409f9022) (w 0x1eee0db870c8eaf 0x157a408c3cd058d 0x20a62b8857904ae 0x1bf240dc4471035)) (q (w 0x52c1b1482b8572 0x27c3dc84670e3a 0x11843ab871e905b 0x20b423b87b9013e) (w 0x11fc392409f8f62 0x16b413047578e46 0x93414445ad8936 0x15d40d584d08f63))))) (q (q (q (q (w 0xaec37b47b98ae2 0x1ece1c487b2905b 0x1852417c38f06bd 0x1ff615f80030ffa) (w 0x20c610e82230ffd 0x1092419c399058d 0x196434248358796 0x20de1eb85408d0b)) (q (w 0xd7a41cc3b30852 0x6ac2ba483b863a 0x18c35a41ab8ae2 0x168c0b2483d8dea) (w 0x2096412842c8b47 0x20fe23480d90285 0x1732251c4a30915 0x152c3bc48418d42))) (q (q (w 0x1a8e351846e8ef3 0x105c421c7d90d4d 0xc343fe48458b16 0xbd425443098612) (w 0x121c2a0430d85fe 0x21263d58296908f 0x10a42128055064d 0x97c3e28146864f)) (q (w 0x21361a285089097 0x149a427c4f309b5 0x18dc2394851897e 0x2104321485387ce) (w 0x46c20d87590c87 0x1aae355858a9083 0x100c16346838d06 0x10042c444038812)))) (q (q (q (w 0x16261ca88328813 0x20ce185810b0835 0x149c29081dd1099 0x21162c78844909b) (w 0x1f0a42ac1090285 0x215e41f80d907e6 0x206242cc4350835 0x1a1432b481980aa)) (q (w 0x12c41bf85148caf 0x1a163b581428963 0x5b23b5c0650ed9 0x1d84237485b8a0a) (w 0x1f040a3463b8c76 0x1f0c0a1476187ca 0x129a42ec0e70f87 0x21860c0885f8986))) (q (q (w 0x1a8a431c36f08e5 0x46c3424865886a 0x162c356863e90cf 0x1a9c2c546ad87ce) (w 0x1a7c35086a690d3 0x1a9e2c0869f8b16 0x217a30dc61b057d 0x217e0b6850b0306)) (q (w 0x51a435c79b0ae9 0x1a0c340486d81ce 0x196431f46818a2a 0x1a0e07386ac8c7f) (w 0x1aba356c009038d 0x21be2c582990b62 0x1812438c6a110d1 0x97c35786058c26))))))) (q (q (q (q (q (q (w 0x36c13c88738b16 0x21de0af809690eb 0x21e6164836906bd 0x21ee1b1802506bd) (w 0xa5243ec2850ae9 0xe3c43d487f855a 0x1d3430785149103 0x1814131460f86e6)) (q (w 0x22161b984709107 0x221e1af887b05c5 0x161a444c11b10dd 0x39c0a1464d8c9a) (w 0xd141a1847a9117 0x197434c8614911b 0x1efc1f24615857e 0x68c2bc46558caa))) (q (q (w 0x150a447c4c7094e 0x604253489184ca 0x8c42a14893898e 0x3241dc48958ab2) (w 0xafa44cc543112f 0xa417046178c2e 0x2276252889b894e 0x12aa44fc2dd0955)) (q (w 0x182a3c1c4a50f06 0x21c614b860b90e2 0x2192450c4bf0ae1 0x46c14c486588b2) (w 0x228e18b88868533 0x2072452c2c70f66 0x46c20d481d8632 0x186630c82be914f)))) (q (q (q (w 0x15042a382530ac1 0x15b63b8856c9153 0xe961d683a50611 0x192215fc631057d) (w 0x39c12f46318cb2 0x33606683da8c93 0xc92305c60b0529 0x1dc627584e900ae)) (q (w 0x13a2332c7e70cc9 0x10bc3e847e7860e 0x162c42184189157 0x22b622387809087) (w 0x512457c4bf0a41 0x1f8c0a248b180ca 0x164c3b247e380ca 0x1d6623287588ecb))) (q (q (w 0x1e4242cc45910b1 0x164c25c47918b2e 0x183e2cb860e8973 0x215a22dc45b10a5) (w 0x117c3b1485388be 0x1f8e23587e28ec7 0xa2d2c5a50005 0x167400145a78b4e)) (q (w 0x167e2cf80028b3b 0x6a001c5a10005 0x175c0b2401b8b6a 0x16d62ec81648b43) (w 0x5922ebc5db02c9 0x177c0b245d98bba 0xf2631a83c882cb 0xf222c5c6af0b15))))) (q (q (q (q (w 0x19642e343c98d42 0x170630985c08b8f 0x17222e2c6130b89 0x184c00d45c98c26) (w 0x176e34c865c8037 0x16722eec6990c39 0x1a6c2da459d8d36 0x167e349859e8b6b)) (q (w 0x185a2ebc6930bad 0x19f432f45df8d26 0xe33e80028c27 0x16922ecc67d0bb1) (w 0x193c30c45a58c9e 0x16ee30885ba8c2f 0x169a2f3c6110bcd 0x11a444545a78c22))) (q (q (w 0x186623288408c23 0x1a0a30ec59110c9 0x1f9424b463588d2 0x196627985148c9f) (w 0x7740b384d30a4d 0x44443f44d38a12 0x197e1a285248cbb 0x19f625a84b70eed)) (q (w 0xa52341c5a50bf5 0xc5444346938212 0x1a6e302825e8d33 0x1842350c7cb06b1) (w 0xf3441b46af8216 0x150c1e785468fcb 0xd643f08144906f 0xd7c02883289083)))) (q (q (q (w 0x774284485786ca 0x169a432c5210a4e 0x222e072887f81be 0x155c45048b3828e) (w 0xb4416587fc916b 0xb462d386628597 0x1512319c5a70c65 0x5bc25448b78746)) (q (w 0x22ee085883e9173 0x10a245ec4bf1099 0x100445a48bf8746 0x105c31886689183) (w 0x230e18582cf092e 0x14400282e306c9 0x19742968418918b 0x75c285452d8b0a))) (q (q (w 0x13a4464c4ef118f 0x2336011800a9197 0x74c28086170cf5 0x140616485fc83a7) (w 0x108c40c887b0015 0x49c092800a8cf7 0x169c30f82d4919f 0x234608384288c3f)) (q (w 0x232a469c1070855 0x44429648d5863a 0x10ec20c452d8876 0x12b429048d78216) (w 0x236e19d84e891b3 0x148225dc19f0975 0x22a246ec2f905ea 0x121c27448a9890e)))))) (q (q (q (q (q (w 0xcc4197835291bf 0xf9c05e83b091c3 0x12ec2b548e387c6 0x47c00544bb8ace) (w 0x23961b987728ad7 0x239e281831909d1 0xd5c1a980430625 0x23ae1b9847291d3)) (q (w 0x10aa476c5a90cdd 0xbe425348ef8646 0x195423748f18956 0x23ce220846e8cab) (w 0x121c46f833b0ee1 0x1e8e3d1814291eb 0x23de21580c70775 0xb142248319103a))) (q (q (w 0x151408387bc903b 0xb3c1f147bd8852 0xb04260886491f3 0x113c22682c691f7) (w 0x13bc1a288c691fb 0x18842e948c789d2 0xab432648ff91d2 0xa40c5464d8882)) (q (w 0x20a2480c4a7094a 0x240e25f88a1079e 0x223c2bc82691201 0x140c2744905894e) (w 0x242626582c6920f 0x2272485c4c50949 0xb1a486c4a505ee 0x20a2487c40d080a)))) (q (q (q (w 0x12fc450891187ae 0xf4c1a0874e9227 0xb0c26588288e9f 0x245e2818520922b) (w 0x109248cc1a702d9 0x3cc0a348f791ee 0x47c21440f38152 0x247625f890c9237)) (q (w 0x20a22f2c5a50bc9 0xa2248fc2c305fe 0x1a2c29849218346 0x12b424d49238d52) (w 0x249e1408574924b 0x862494c2830af1 0xda4293492b83aa 0x23e61d588f8925b))) (q (q (w 0x249a48bc589122d 0x223c48049278ab2 0x24c61db8546925f 0x8ea499c2fd11f5) (w 0x9340628265053a 0x50a49bc545126b 0xcf4212493981ae 0x194c33b493b868a)) (q (w 0x24fe1a082c6927b 0x150232cc3730cb1 0x121c48248999132 0x14b6156852c920b) (w 0x221a4a0c503058d 0x1e024a1c35f05ee 0xc5447b49458796 0x25260eb81c6928f))))) (q (q (q (q (w 0xb1a4a5c47f092d 0x1ec005494d879e 0x1884188494f8102 0xf3c3c043118ba6) (w 0x84082495187ae 0x10aa013c2e3004e 0x87c299495391fa 0x6416a49558a9e)) (q (w 0xd8a16ac3e507c6 0xc842778957809e 0x25161e9894492b3 0x241a4adc2d706bd) (w 0x31c33d4907862e 0x19ee18e87810856 0x5ce25b81730931 0x62a4aec30706c5))) (q (q (w 0x1a442aa495f8046 0x12b425446918c2e 0x258e1bc869092c3 0x1a424b2c05f06c5) (w 0x1502125c24b078a 0x92c2c046918aae 0x4a4216424b8b0e 0xc5c3ad4967876e)) (q (w 0x25a619e85208eb7 0x21922d9c3850b65 0x25ae163838b0996 0x228a4b6c4bf1209) (w 0x69c29348a38582 0x25c6073875892df 0x2192269c33d09a5 0x134c413496992d2)))) (q (q (q (w 0x204619d881089a7 0x2192115c5f90455 0xc5424b85f9895a 0x209e1b283630592) (w 0xd9a4b9c2c90ff5 0x62444f497585ba 0x25e61db891a92ef 0x25ee0c482dd0951)) (q (w 0x62a485c2d71215 0xd0c163497d8342 0x131c141857292ff 0xb6616c83649303) (w 0xf8a4c1c3ab07c9 0xeac3b049858756 0x1f6c1f4476181b2 0x1e9c14b47db882e))) (q (q (w 0x26260d08218930f 0x24524a3c449128d 0x112447b498b8a52 0xf5c163498d8812) (w 0xb1c1a28520931f 0x264e1ea855e9323 0x10624cac485092d 0x121c3c149978222)) (q (w 0x266624384ee8f07 0x169a4cdc2ad0b0d 0x16924cec113022e 0xb1a4cfc1150232) (w 0x11ec228c45308a2 0x8c0fc897c88a7 0xf541e5854083f3 0xd9a4d0c48712fb)))))))) (q (q (q (q (q (q (q (w 0xd0c27649a3811a 0x26141d587dc934b 0x128e29484a28fbb 0x269e21580c70849) (w 0x102212cc0d904b1 0x129a4d4c401122e 0x1a8447c417f82fe 0xcf419246a1859e)) (q (w 0x63a4d5c4ef09d6 0x121c464418f834a 0xc0c16348c991be 0x121c4d0890d135b) (w 0x8cc2ac8542935f 0x1fde08887f69363 0x26ce08584650289 0x12624dac2d7058d))) (q (q (w 0x24442b849b78d2e 0x26e61c5835e9223 0x10b421583cd127d 0x8ea4ddc2f5127f) (w 0x26f62a3854104a6 0x62a4dfc4fb0b05 0x270625284ab034a 0x13a24e1c3930d7d)) (q (w 0x12724a4c4ef1292 0x26ec1b149c58592 0x5bc18649bb86ce 0x27261d18536938f) (w 0x14d24e5c20d0d6d 0x13c42764535844a 0xe861a083a0939b 0x9724e7c5f503d1)))) (q (q (q (w 0x9425549d1844a 0x6b44e649d38046 0x25761b4895c939b 0x1cf24eac3cd0775) (w 0xbe41b2473d82ee 0x129a4ebc38b10ca 0xa9c14949d9897e 0x2443fa42a7843a)) (q (w 0x1fc63f8894093b7 0x14824a0c2f905c5 0x26b42b949dd8996 0x149c28549ad8f36) (w 0x15cc1448167034e 0x243c16387850606 0xa6c4d884eb09de 0x150c2a080c9135a))) (q (q (w 0xcf4277478592fa 0xddc3f149ad89d6 0x1f8e38786b70dc6 0x1c9c3f1858f10dd) (w 0x26c617089c08fc7 0x277e00281c312b2 0xb240d6821b0fc5 0x84059887b0f6e)) (q (w 0x10ac08389d303e6 0x2c0c384ab112e 0x8ec0b581c70576 0x13444ef80c90536) (w 0xd0c19e83470a06 0x8ec0b482c1068a 0x134606489ad0536 0x134427483191131))))) (q (q (q (q (w 0x26b414d879b0ae6 0x150c2a080c90f0a 0x1d435944d192fa 0x18c35d478580ce) (w 0xd5a35dc7850dce 0xddc28d4785859e 0x1f8e2f881ee8f6f 0x1f1a44bc0750ed9)) (q (w 0x187438f47c782ee 0x1cf639e870293bf 0x205a4f0c0e707c9 0x165c47548178632) (w 0x1b9c08486d691d7 0x141427546d78e1e 0x1c2430886f08e1f 0x278c3e2825c93c7))) (q (q (w 0x163c28a47c58e12 0x180612e86010fe6 0x1c04368843b1089 0x1f143d286018c02) (w 0xd94255836902de 0xc8400589d305ba 0x1f1618384ad0436 0x211619280051361)) (q (w 0x1ce4378810b0dbd 0x12b410d87c50c02 0xd941b487a5060e 0xb74255816f13a6) (w 0x4ec42283210016 0xf4415a82b3053a 0x1ee416387e50766 0x26b438782710746)))) (q (q (q (w 0x7840ef84f109de 0x5b43cd81bf09d6 0x15c40d58575049a 0x150c2a080c909a2) (w 0x1806167860e87a3 0x1c82307c0e71095 0x1c9c391871d0c02 0x226446a841f08f6)) (q (w 0xbfc27883070a82 0x13ac1e882c3098a 0x1c3c25689ad09de 0x9340b6879b037e) (w 0x13442b881ab0aea 0x9362a185410192 0x1c721e8c37306a9 0x145628a84d186e6))) (q (q (w 0x1b92300c80b0b15 0x17a236fc71d00ea 0x23c00547398b4a 0x149c1a185088f4b) (w 0x2243d245098a46 0x1e9616e802a8113 0x12aa3e2c8f105c1 0xb3c391480b890e)) (q (w 0x212e24384a6908b 0x149a4d8c3cd0771 0x198c24149e38b12 0x18ec4c149e58b52) (w 0x279e23f87048c77 0x22da0e0c1c11355 0xb0c22a48b78a92 0x75c0b649ab8582)))))) (q (q (q (q (q (w 0x844107816c93d3 0x6f60de870e93d7 0x27b619181210855 0x3e179800f0061) (w 0x11ea018c2c5073d 0x145a4f7c97d0fca 0xbd43f749f1895e 0x133e26784a7094a)) (q (w 0x23ee161858911f5 0x4b24f9c4bf0a45 0x13344b749f580aa 0x27de2c4847a92df) (w 0x125a4fcc39b058d 0x13cc34046658cca 0x224412646818b1e 0x6dc26e4891890e))) (q (q (w 0x27f621a86e893f7 0xc0e18182f70ebd 0x27fe17080070771 0x2806192800505c1) (w 0x280e2a182310499 0xd8a497c2b3125d 0x16443904a05863a 0x11fc3be86aa940f)) (q (w 0x1f6e1d587da8efb 0x282638d83f70d95 0x1aea505c2ff09a9 0x1fc2506c38f073a) (w 0x15e4284857307aa 0x275e16089d68fe3 0x1bfa507c4cd0a11 0x65c0074a1180ea)))) (q (q (q (w 0x65e23288a6801f 0x277240ac58f1029 0x16342e148a78716 0x203e2c7880e8b87) (w 0x260a4f0c46913c1 0x118c419498388c2 0x235e23288d69067 0x1e4a458c46b1161)) (q (w 0x118c47c479388ca 0x21b6234886c91f3 0x1962442c5971109 0x59c50746598b2e) (w 0x1dfe2c9877e941f 0x1a623bcc58d0ef1 0x11943b046998582 0x14562cb85148ec3))) (q (q (w 0x22ca12cc46904b1 0x10044c648b388d2 0x230e23388c2931b 0x272475c45d11d5) (w 0x12c204dc09b000a 0x11844c2409d8b2e 0xf4622e83d08963 0x1932442c45d1109)) (q (w 0x11843ee464d8b22 0x1a8623386a08fbb 0x150a230c4610fb5 0x4b23edc8370ac2) (w 0x10a24c2c005000e 0x121c44d4a13885e 0x11fc24c489b8ebe 0x285e18e89ba942b))))) (q (q (q (q (w 0x63e01484a1031d 0x1b52250c2cf0935 0x23c426a4a1982a6 0x181c13f4a1b894e) (w 0x15c0e3427f8b6a 0x142a303c4eb09d2 0x12aa50ec4eb135a 0x14fc21647c58f8a)) (q (w 0x260c39b4a1f891a 0xd1c02e47418e82 0x9f613e877680bb 0x1c2a1a3c7890151) (w 0x11e44a147778a96 0x1e26257856888f3 0x1aca4bac09312e9 0xe8c5094a21841a))) (q (q (w 0x163434f85c29427 0x106445b85848d3f 0x1da43b786310d3a 0x288e16786e6916f) (w 0x97a4c9c9930af1 0xa0c0b64a25844a 0x1942ea4a278502 0x28a608486d88bab)) (q (w 0x2402515c1450f26 0x46c5144a2d897e 0x16b60bb85ac9453 0x28be37d81b70e0d) (w 0x1dca518c5950fa1 0x46c3674a338b2a 0x42c3694a358222 0x1b2c06c86e2946f)))) (q (q (q (w 0x39c06c86c89473 0x28ee0bb879e8d93 0x1e4a4e7c9cf0b15 0xe4c2934a3d80c6) (w 0x21062358840947f 0x982520c58f0d55 0x42449c4a4381ce 0x29160d681e89273)) (q (w 0x592523c22304c5 0x51a524c1950492 0xeac29a4a4b80ea 0x29363a587268a6b) (w 0x106a527c4f313f5 0x10f430b4987930e 0x72e0e58a1c94a3 0x287621f843d0c35))) (q (q (w 0x218a529c32309dd 0x10fc528486387fa 0x2956330848294a3 0x5ea44fc187113d) (w 0x6bc2d44a57802e 0x9dc13a85a894b3 0x297602f836494b7 0x1fd2313c3b70c4d)) (q (w 0x19d426e4a5f8102 0x298e21a847094c3 0x21ea532c31d134d 0xc7c1b14a67863a) (w 0x45c2cc4a6980f6 0x29b625f857294d7 0x29be2798a611481 0x29c6281831709d9))))))) (q (q (q (q (q (q (w 0x29ce2a388370771 0x13662c384d90835 0x251a53ac8c10b11 0xe045314947858a) (w 0x38c2cc4a638b1e 0x4417687fc94ef 0xcd401d83c7016a 0x50c23784710b0a)) (q (w 0x1a740998131028a 0x18242e385af0ca6 0x42422082950c1a 0xee2c8845f055a) (w 0x117c08d84350f45 0x1ecc23d40b58b22 0xcd626589e28267 0x16821e3c2250c15))) (q (q (w 0xe841b142a98552 0x164c3c443a18ea2 0x15241f588a088e3 0x182616489248b8f) (w 0x126424e82eb0979 0x29e61a282c68f13 0x29ee13b817104b9 0x29f60f7813f04c5)) (q (w 0x1684535c11314d5 0xaac0ba817114ff 0x21bc14982a714fa 0x162c2d886050bea) (w 0x2a0e13b87fe9503 0x180253bc0dd14ed 0x176c2404601836e 0x1a42d24a858b42)))) (q (q (q (w 0x55c15e4a8780de 0x2a2e1c785269513 0x13bc2ff80531375 0x2a3e1098524951b) (w 0x2a460ea81dd09d9 0x149429385071211 0x24241cb89f89213 0x24260db8292872f)) (q (w 0xc4c166836f06a5 0x14da166c6250c36 0x81449649f988fe 0x13041cd8526925b) (w 0x2a4e17b84a88737 0x11fc434878709c1 0x2a5e3378788952b 0x148a498c2371261))) (q (q (w 0x1a0c11747f18fe2 0x1a0e2d78610845f 0x1e360a3878d03dd 0x17b2117c0bf045d) (w 0x14fc1264a99859e 0x1b7c3b6453d8a7a 0x149a54dc6e50dee 0x2a761c984cd042e)) (q (w 0x1b32508ca110dc1 0x36c36348139026 0x6fc38746c78d92 0x2a7e06c8a4a837f) (w 0x2a8631883df0831 0x2a8e10a821702d9 0x1a8c3b48aa10d09 0x18fc20a83e49543))))) (q (q (q (q (w 0x10563b486a30d0a 0x2a9638e80670d71 0x2a8235ec4350d79 0x86c3054aa18236) (w 0x2a9e25f85788c17 0x74a554c0e70e01 0x74e2c085850666 0x1f443ec832d0835)) (q (w 0x1e92199c43310d2 0xcc07580810312 0x3ae129816c8067 0x15d23d2c11b0df5) (w 0x1282555c2870ab2 0x140c45744a182ee 0x8941d58536955b 0x1c340db8888955f))) (q (q (w 0xa6211ac21b046a 0x10dc36a4299836e 0x243c2d98aac886f 0xa1425f8579080a) (w 0x6a40ea816c9113 0x28560bb8a1483ab 0x1d1a510ca210de1 0x1c623a3c719036e)) (q (w 0x42435849cb9396 0x36420a4aad8d6e 0x1704079441587e6 0x54435c40f3871a) (w 0x26640eb88de9563 0x2ad618e89489567 0x13ba55bc121084d 0x1d6436c41c5838a)))) (q (q (q (w 0x13cc35346d990aa 0x6040d484a69573 0x1e663cc81ea8353 0xb1418c88c711ed) (w 0x1b2e1f986ca9577 0x293202ec1e100b9 0x96c36341e183c6 0x1e1623387848d8f)) (q (w 0x218a526c45f10a9 0x164c4f8486388ba 0x27c622c8a628b27 0xcd2307c4690c1d) (w 0x119c54f43358586 0x11a6234885c88cf 0x225a22fc45f0f45 0x116431d446b88d6))) (q (q (w 0x18ee502882688b3 0x247a3d1c59510c5 0x8541cb482785fa 0x21764738aba872f) (w 0xb32231c4630ba9 0x119411a42cd88ba 0xc61618030846b 0x28e051892d0149)) (q (w 0x1e12052ca230dd9 0x834361445d8c56 0x2792232c1b70e8e 0x13cc52784b90aa6) (w 0x17561bb87848973 0x8aa3a3c3f10e25 0x110c2c040038006 0x7d41b1422b8aa2)))))) (q (q (q (q (q (w 0xab4349455189da 0x178c000817c8b03 0x90c0c985b50bee 0xa6414b81ef03a2) (w 0x1ebc000c1b70f2a 0x46c2e685d10f52 0x1d241f8873e83a3 0x16d63a3871a8533)) (q (w 0x17de51a8a290dd1 0x254a349c3d70a89 0x10bc32a47478242 0x1956216842b0746) (w 0x1c7a3a4c1c314a5 0x10c1884437886e 0x15e02b89568623 0x1c92431c3ab13f1))) (q (q (w 0x225e39187290efa 0x1c7c48fc3f10c39 0x248c24883e2925b 0x159c21784290746) (w 0x1dbc34a854b0d46 0x1ca41f887690c7e 0x412248c92d0e46 0x2a17dc2f705f6)) (q (w 0xf8c422871d063e 0x255e1f887690c7e 0x255a4f2c8450e39 0x10a421583a3076e) (w 0x1a8a248c92d0922 0x1246248842f07e2 0x1b524abc5b306bd 0x288e35189f98882)))) (q (q (q (w 0x47c5114a298242 0x24b41f88a290016 0x1342cd44918922 0x31c2a3405580aa) (w 0xe4c53440c7818a 0x28a618a84089447 0x17f44a482dd0915 0x109251ac005063a)) (q (w 0xcf447b4a538636 0x57409c4a63858a 0x2a7e09d816094d3 0x206618f88190855) (w 0x62a529ca53064d 0xc143f781f7003e 0x7e26085270952 0xc9a025c04b00b5))) (q (q (w 0x23ba02dc2c50766 0x52c5024327824e 0x129c0d08a0e91df 0x16a507ca2d097e) (w 0x22fc403405b9036 0x22fe1a184e8900f 0x1bf2409c8130df9 0x1b9436f87231476)) (q (w 0x1943584a3b813e 0x27c08d84188d63 0x1da220cc7590c86 0xab44c34769813e) (w 0x261e185809f0222 0x22da351c09f0d45 0x182e088809f0c16 0x1b3245bc5591141))))) (q (q (q (q (w 0x5dc3f14abb829e 0xd0432f47e3813e 0x24a626689288cbf 0x1c9a305c2ad0c15) (w 0x127c2a04abd8b1e 0x27c4554abf8ae2 0x1f4604f87d09157 0x1dba560c5910d45)) (q (w 0x21cc37e476f813e 0xe6a561c09f1026 0x27c237439b8426 0xc2c033835888df) (w 0x27c38e87250d72 0x1b7c0858798958b 0x2b1e04f86d50dca 0x1a4a564c7e30df9))) (q (q (w 0x27c2f84693879a 0x13b41028a448be3 0x291619d83450cbe 0x1d163a281770e11) (w 0x17bc23e84ad136d 0xd0452284e90a42 0x1ada2f7c33b068a 0x27c51849b780ca)) (q (w 0x1aa604f86a89463 0x50a421c09f1085 0x27c0a34143813e 0xf8e04f83e2828f) (w 0x512239c09f08e5 0x27c0a04145813e 0x1e4604f87908283 0x105a20dc09f0835)))) (q (q (q (w 0x27c1f34417813e 0xfa604f83e887cf 0x10721f2c09f07c9 0x27c1aa441d813e) (w 0xd5e04f835686ab 0xd621a9c09f06a5 0x27c3b64359813e 0x1e7e04f879e8edb)) (q (w 0x21523bcc09f0ef1 0x27c4394855813e 0x21d604f887490e7 0x21a22c5c09f0b15) (w 0x27c3554869813e 0x23a604f88e88d57 0x238a437c09f10dd 0x27c34248e3813e))) (q (q (w 0x14b604f852c8d0b 0x1932470c09f11c1 0x27c47f464d813e 0xb5604f82d491ff) (w 0x265a3b9c09f0ee5 0x27c3404997813e 0x1df604f877c8d03 0x1dfa491c09f1245)) (q (w 0x27c353477f813e 0x28ae04f8a2a8d4f 0x24e234fc09f0d3d 0x27c5194939813e) (w 0x290604f8a409467 0x1362522c09f14dd 0x27c30044d9813e 0x29be04f8a808c03))))))))) (q (q (q (q (q (q (q (q (w 0x273a540c09f1529 0x27c55049cf813e 0x1f1e04f87c6952b 0xcca54dc09f1535) (w 0x27c4384333813e 0x1dae04f876a90e3 0x1052079c09f01e5 0x27c1e34415813e)) (q (w 0x1e6604f8798878f 0x1e32550c09f1571 0x27c36c478d813e 0x23ce04f88f28db3) (w 0x12422b6c09f0ad9 0x27c44b4491813e 0x239604f88e4912f 0x219a3e1c09f0f85))) (q (q (w 0x27c5254867813e 0x27e04f86549497 0x195653684bf1325 0x149c51381a70f61) (w 0x140c24484bf14da 0x220c33549938a0e 0x1c8c24b817701b6 0x2ae64f286cd0dfa)) (q (w 0x1b34565c2590dc9 0x2ae415c86bb13ca 0x5b4551820f0dee 0x11f410d840b07d6) (w 0x2ae631f83e68d77 0x1c8c24b80db0cd2 0x8c44f286cd0dfa 0x11f420583eb0d76)))) (q (q (q (w 0x122425684cd114a 0x264c29288af0a42 0x15142a085890812 0x1b8235dc40b080e) (w 0xf8a364c6c90d8e 0x12b44f287230c9e 0xfac24489a9114a 0x1b92327c47d080e)) (q (w 0x10ac0838149107e 0x19d426d830b0e3e 0xf94320863d071a 0x1c9438e86fd01b6) (w 0x7ec3fc49938d9a 0x289c4c98363015a 0x13c4283833d0a4e 0x22bc25f8a6d090e))) (q (q (w 0x11f42c484090c9e 0x1aec1d1840b07d6 0x206416e800a83f7 0x12fc48e84a5071e) (w 0xe3c5148942894b 0x7dc135818c8c9f 0x8641198a88831b 0xad40b0481982da)) (q (w 0x85411d80cf0276 0x2a7a067c16b03b2 0x93c12882130576 0x33e067816d1032) (w 0x2a8c04d80370055 0x8c415c82b704da 0x1334005818d019e 0x25a4211831b0a4a))))) (q (q (q (q (w 0x324205833d067e 0x1024203864f05be 0x76c09a804a8057 0xde2928349015e) (w 0x1b92025c2650f35 0x19041c6809b8286 0x5b411886c907ca 0x141c0258573099a)) (q (w 0x41c14e8149006e 0x1024473802b0856 0x12941d1840b07d6 0x226435d85430192) (w 0x2b12015c58903f6 0x17d4316879512ca 0x24ec33c86770e3e 0x11f429c82c909ba))) (q (q (w 0x1bdc25384a9036e 0x5b410887ef042e 0x142410287250e1a 0x162429084f112d2) (w 0xac2b784090ab2 0x91405b8800806f 0x3f407d825f005a 0xd2c21c830e8097)) (q (w 0x185c1d489930792 0xb407b802f0b4a 0x98c0f380a2805b 0xbe06580b700b2) (w 0x200403081750035 0x16e401680f9005e 0x16842eb81650c42 0x18e44b4804b04e6)))) (q (q (q (w 0x190430285c50b82 0x13740d881b909b6 0x36c1f3863d0cea 0x1bf42c4852109e2) (w 0x1c9435c847d0592 0x129c25482b10d9a 0x8440d082170dee 0xcac01b816d0322)) (q (w 0x152420583eb0812 0xac2b785090ab2 0x15bc2c484090fda 0x1f241f3401b8056) (w 0x2b2a016c0db02ee 0x19c01686fd0572 0x1c8c4f2871d0d72 0x84410b86f70d9a))) (q (q (w 0x141c4a1816d040a 0x10244f189690a42 0x6c20583eb0b12 0x26a4015856f0ab2) (w 0x5b200dc02b0ade 0x27da015c8990ab2 0x156448c401b8036 0x132c0ee85710af2)) (q (w 0xd62016c33513ba 0x1492017c2cf0cca 0x1b3201bc5051522 0x39c06c86fd050a) (w 0x6c200847a8097 0x51c35786b080cf 0xe8c1f48641071a 0x28e0b080ff07b6)))))) (q (q (q (q (q (w 0x19240358071045d 0x18140a387590286 0xe8c1f48641071a 0xa2411f825507b6) (w 0x9c437e80a302b6 0x26da051c6e5059e 0xc22057c1470eb2 0xd4c1d683f50026)) (q (w 0xfa41f3849b0f0a 0x17443df86970c56 0xac436680af0b9e 0x1b9402580a3050a) (w 0x12b42ba81ab077a 0x100416785570ae2 0x36c2d6882c8147 0x55436682b90dfa))) (q (q (w 0x15d413884ad0146 0xb3c2b8839d06d2 0x19c38e88c10e46 0x6c20087ad0aae) (w 0x24dc21440678e52 0x15d4033871f0766 0x1ca400d84010aae 0x1c9441986d48037)) (q (w 0x1bda033c6e50e3a 0xe5c107862b158a 0x1224033802b0c8e 0x1c7439182cf0e3e) (w 0x14842ab8a7880cf 0x1a6c37e40a38ae2 0x12c10d82650cd6 0x15d42a2849704e2)))) (q (q (q (w 0x1f942ab83cd08fa 0x7cc56386f6815f 0x81403384ed035a 0xb1c446833b0cbe) (w 0x10bc38e82cf015e 0x1ca400d84510e3e 0x183a033c6e50e46 0x9941b286fd00be)) (q (w 0x151416482710436 0x11542ab80af0aea 0x19c443833b1022 0x133425684510dca) (w 0x6c05184bf0e46 0x1ec42a240678e52 0x2be2ab83cd0aea 0x1284334862d1589))) (q (q (w 0x17bc443871d059e 0x5dc05782c70676 0xae415d86fd0dee 0x1c8c033815702aa) (w 0x28c25684cd097e 0x19e38f801b0e52 0x1b5438682ad1211 0xb403340a38e4a)) (q (w 0x11dc00d84750e52 0x1f041f4402d8036 0x69c0ee816c80cf 0x15641cc833513ba) (w 0x101c26585710af2 0x6c394802d1036 0xb640d847a8037 0x2be1ca851d0ee1))))) (q (q (q (q (w 0x28da05bc7a7132d 0x51a064c1430eb2 0x95c14440cb80ca 0x3de15b86f6819f) (w 0x253207cc07b06c9 0x3ee2bc85750996 0x51207ec07506ad 0x2407640ff8212)) (q (w 0x3043fe40ed800a 0x77442841358782 0x14144f9413b915e 0x64625684a0831b) (w 0x5040d3c38d0b15 0x7663e788688357 0x290a0edc1b710dd 0x20ea0eec5cf0f42))) (q (q (w 0x10520f9c2fd05ee 0x8343aa41fb8b2e 0x9160aa86cc842f 0xd62127c9830e3d) (w 0x19435c42518f96 0x9961c7863a84ab 0x2862136c4910e55 0x9ce21a87210876)) (q (w 0x210a16fc38f0275 0x19c0a042f78756 0xc260ae86b885fb 0x1b32187c3ab0839) (w 0x84437b431b8f3a 0xcfe321841c8657 0x22821a4c47f1185 0x9621cbc4bf1352)))) (q (q (q (w 0x20bc1b182c900be 0x57412a86e48733 0x105c21d86d502a6 0x18e43ec83ab0d42) (w 0x1004452871d11f2 0x12fc39183eb080e 0x14a440e871f1352 0x1f7c2048abd0036)) (q (w 0x12fc24587e7140e 0x6c29489a90a06 0x281c55e87df0812 0x21444c484a684ab) (w 0x11e441084bf05be 0x55c183830b0e3a 0xea606d882a8617 0x102c36683eb1306))) (q (q (w 0x281c3ef8abd0036 0x1f641858416875b 0xe5413983ad0c72 0x95424687250812) (w 0x2af400d83ab0a52 0x1c8a139ca070fbe 0xb2425684bf1296 0x1c741b1836512d2)) (q (w 0x1ae43b080cb00be 0x1dec45d86d502ba 0x260c320863d071a 0x6c13986e501b2) (w 0xe5420586cd07d6 0x281c55e87df0812 0xe62139c2550e4a 0x1ae2185c395062a))))))) (q (q (q (q (q (q (w 0x1d403286f7151e 0x1c7445789e504b2 0x9cc38f83950616 0x1f7c204840b0d9a) (w 0x9665038abd07d6 0x962185c3090da9 0x206c00d852914c6 0x102420382730e3e)) (q (w 0x9665038abd0fbe 0x55c1cccaa51059 0x96650382590dca 0xc1c19e88d9005d) (w 0x1c8c23f8259131a 0x954392801b0a52 0x10241ca82730e3e 0x1c745038abd0fbe))) (q (q (w 0x14a412a848d123a 0x281c3ef8abd0036 0x1024139871f128e 0x1f7c55e801b0a52) (w 0x7d4495402f940e 0xc7450284ef015a 0xbc48887ac83eb 0x1f7c55e801b0a52)) (q (w 0x3642304255940e 0x1b941b286cd0592 0x6c0ab80ad02be 0x206c38f842f071e) (w 0x1eb43ef82550996 0x9660178abd140e 0x1b940b0804b004d 0xcec16383d908a6)))) (q (q (q (w 0x206c38f82c908c2 0x132c4438307085e 0x1eb4489838f04aa 0xbc503801b0a52) (w 0x1b32013cabd0fbe 0x118401381550752 0xc1c38f842f0592 0x1eb448988871036)) (q (w 0xe3c017801b0a52 0x1f7c12a84cb140e 0x24ac3874027957a 0x244c24580950432) (w 0x6c294802f0f5a 0x25650387df157a 0x26cc37e82b10da5 0x1b94139c86d1456))) (q (q (w 0x9c1b2805f012a 0xca422984cd04b2 0x192c1c6833b118a 0xe3c4438307082e) (w 0xeac21785291226 0x132c40d871f0036 0x281c3d687df04aa 0x1c7a04ac02f157a)) (q (w 0x114c02f867104e6 0x954265881b071e 0x2af450387ad0fbe 0x840594259805e) (w 0x9641b28941004e 0xe3404a852500ba 0x23141d584170c96 0x206c443871f060e))))) (q (q (q (q (w 0x244c12a84cb08a6 0x14a41c787ad085e 0x281c3ef8abd0036 0xcec1924021805e) (w 0x1760aa86e4804f 0x281c06d80e70d9a 0x122c44684e8812b 0x14a4017847b1226)) (q (w 0x281c3ef8abd0036 0x1bf443e86cc8167 0x4c433383e901e2 0x19142e485b10f7e) (w 0x265c15687dd0c96 0xeac01786d50222 0x281c3ef8abd0036 0x2a940f740f18e3e))) (q (q (w 0x1b9432081570bea 0x5dc04a86af07d2 0x11ec4898723059e 0x8438e802f0a52) (w 0x1f7c55e801b0756 0x19041c686d5140e 0xac437e809507d2 0x70427786f7035a)) (q (w 0xb1c1eb80f10e1a 0x122c21780270166 0x14a44898723059e 0x11ec4d580210e3a) (w 0x6c38f83ab005e 0x9e50387df157a 0x1c3407885490a69 0xc1c31c8689038a)))) (q (q (q (w 0xeac04a846107d2 0x1f7c55e801b0e3e 0x223446d40b3940e 0x1c3407883d7058e) (w 0x9c05986fd0562 0xb3c245842f1356 0x14a423d89130e46 0x2af40178a070036)) (q (w 0x9e010871d0fbe 0x11ec01389151035 0xbc503801b0a52 0x1142013c7df157a) (w 0x14a423d8027122a 0x2af40178a070036 0xd2439240278fbe 0x132c40d871f0756))) (q (q (w 0x8438e884d095a 0x11ec4898723085e 0xbc503801b0a52 0x9e01387df157a) (w 0x1bda059c477140d 0x2cc01340f183da 0x3f43f08a4a8167 0x1bf437b86e5012a)) (q (w 0x1c7415882b3056a 0x3f601383690042 0x10a408381490135 0xfa41d183ab0e3e) (w 0x281c3ef8abd0036 0x18a43df862f071a 0x1c7c07d88d08037 0x2a943c9804b028a)))))) (q (q (q (q (q (w 0xadc15c86f70dca 0xe3400d80950dfa 0xe7401087df0c5e 0xbc55e8027072a) (w 0xd5c07e870d140e 0x9c1b480210e3a 0x77437e401b8166 0x12c0b782690196)) (q (w 0x12fc55384a904e2 0x6c164802f0fbe 0x9c1ce86b900ca 0x8438e8a07157a) (w 0x19400d82cf0e46 0xe7435c80210e3a 0x12e5038abd004e 0x2a9c254855d1241))) (q (q (w 0xb3c39184bf1142 0x1c7401787df0592 0x2af401385890042 0xe6400d402f940e) (w 0x1b940aa82b9005e 0x9c1ce80210096 0x228a00dca07157a 0x229c2d982c7115e)) (q (w 0x9e183830e8043 0xbe085833f0d5d 0xaf2025c96f0af1 0x36c37e409584de) (w 0x57c35c409b8d9a 0x3ee11282628167 0x26207ec1550135 0x12fc44e40998576)))) (q (q (q (w 0x70608381448263 0x95608d833f0f25 0x32636c80c90e21 0x1dc212cc3f30ee5) (w 0x1aa2134c4e90672 0x1aaa137c5330d16 0x3641f242738fe6 0x18fc3b442bb87ee)) (q (w 0xcfe21d860a8677 0xfa21a4c33b07d1 0x7642c143958c7e 0x1da42d7814483b3) (w 0x18ac355439980ea 0xeb61c985248753 0x11ba1dec2b30ded 0x130c29343c9886a))) (q (q (w 0x15c4067857887b3 0xf6e33a86aa819f 0x766279858f03b1 0xd8c1b283151369) (w 0xe043eb43f5870e 0x105e08388388803 0xd92211c52f0839 0x271c0f64085810a)) (q (w 0x8343eb865b0bea 0x10bc38487030b2e 0x24fc215838b0712 0x1ec02686f50d6a) (w 0x17c1af8369011a 0xedc466443986ce 0x118649f842d061a 0x25c2a283d7070d))))) (q (q (q (q (w 0x10840058125018a 0x3161af836708c2 0x26141eb829d0a89 0x8c18688fd058e) (w 0x118421080c50122 0x3161af834106ce 0x784363879f0dc9 0x41615080d1020a)) (q (w 0x7b40f784651395 0x15dc3a181050be2 0xc340b7818b0346 0x3bc1c5830105fe) (w 0x10b450f85390dee 0x1d3c3398999127e 0x1ec02684391382 0x14004804f0116))) (q (q (w 0xd9c02f835f018a 0xefc02187fc818b 0xccc4cb8197017a 0x16bc0a280110c62) (w 0xbb408486850ed2 0xa5a082c7d10d46 0x65e156899b139a 0x7be1f683ef0c35)) (q (w 0xc062c884410fa1 0xb3c186cab90ed1 0x10862a586a686bf 0x10e621289f50851) (w 0x2ac00e81010069 0xc1425483650346 0x101c26282d70af2 0x2ae00d8868806b)))) (q (q (q (w 0x1ba2080c3db09c1 0x68e25883e71552 0x21ba1edc8830b15 0x1eac2c04407844a) (w 0x11962c7876888c3 0x15c0eb84e50391 0x140c01041c98406 0xd940c781c88043)) (q (w 0x21c51f83ad06c6 0x63e1c982b70426 0x13ba0e4c1a70f25 0x2a320e1c3210386) (w 0x35c43343ad863a 0x11de03a835888eb 0x21b223cc0630f3d 0x9ba252c0e700ce))) (q (q (w 0x284c1f2426f88fe 0x141e35487bf0d46 0x146a28ec3391349 0x6c3b4427384e6) (w 0x1f444fe86ea8a6b 0x69e0d380fe8abb 0x10661d584350831 0x5122c4c4351529)) (q (w 0x4ea0e8c11b03a2 0xddc1ab45ad94ea 0x1716183884e8b73 0xa06140855914d9) (w 0x1726142840b0af1 0x1522ebc0db07cd 0x1e7c3754055800a 0x21522f7c73f0df2)))))))) (q (q (q (q (q (q (q (w 0xe4435c446188c2 0x1ca4431871e8be3 0x1ca2305c7250e46 0x6c392872304de) (w 0x183e1f8876484df 0x12920c3c18711e1 0xfc423746178746 0x18a626685268c43)) (q (w 0x245a07cc0f90271 0xe2401a4139858a 0xe262c888f2806b 0xf22200c5970801) (w 0x163411543c98b22 0x12462ca84908457 0x261a2c8c7e914a5 0x6c13646398876))) (q (q (w 0x3e600280f884db 0x2b0a2c7c58f1541 0x6c44b463d8036 0x19160b586548c87) (w 0x2392210c58d0841 0xe3c057458d8b2e 0x165e00d8a9a815f 0x211ac01b0469)) (q (w 0xce423d40018236 0x1d444bf83628673 0x192e15589be8c8f 0x195607f81091091) (w 0x1aaa326c4f30c99 0x11cc3a0445d88ba 0x2afa32dc63f0ca6 0x16bc29a465f8aae)))) (q (q (q (w 0x5fe261817e8ccb 0x9a429281d50a41 0x1baa0eac9ad0a06 0x118c38644c38aba) (w 0x6c38f871d0d72 0x6b43cc44638dca 0xb3c1f1452189da 0x10ac4ea842c8abb)) (q (w 0x19de3ce86d48ce3 0xc743d986731011 0x27a427746799076 0x9ec13e468989d2) (w 0x1d1a13dc3fb07fe 0xb2424d427d863e 0x5dc02f851306c2 0xfee1b487e30f16))) (q (q (w 0x26a401a898f08f5 0x12fc1c78139072e 0xf4c3a789908273 0xffe2688726872f) (w 0xf8a268c4090af1 0x84431445138c6e 0x18a62ac8a028af3 0xd4e1a9832f11fd)) (q (w 0x287231bc6290d11 0x1a6e237847306de 0xb2222c3370889 0xe5c489402d8c9e) (w 0x18ac1ac46a1897e 0x102c55346a78d56 0x1aee0db88708d63 0x1b32363c7a50e01))))) (q (q (q (q (w 0x2792233c71d08ce 0x1d7a36cc2c90f06 0x132616489e50992 0x1b60da806d0fc5) (w 0x1262070c0e1148d 0x82374c19f032a 0x24d42ba4021858a 0x155c1d989450a8a)) (q (w 0xc741c585b3127e 0xbcc1a3851a8deb 0x121c06342f385e2 0x75647381d4818f) (w 0xd1e38b847f0e29 0x1e2a28dc9e70e0d 0x7cc16346f9836e 0x6c2c541f3928a))) (q (q (w 0x1c5600d83a88e03 0x81434b81910a4d 0x1c9c1b487c70d52 0x6c38a85b906ae) (w 0x4944064191859e 0x49638e87d3076e 0x1cfe00d88450d4d 0x257c16384c90d4d)) (q (w 0x121c3e288391262 0x209421683070e7e 0x20c00588cf076e 0x17c00d807d00f2) (w 0x274c04c40798696 0xd2c02f80790e7e 0x2b22041c307024a 0x13bc4a481ad0562)))) (q (q (q (w 0x22437b805f0036 0x8c01284ab0e46 0x20c21683b70016 0x1a5c54c882a8107) (w 0x11f424387230d52 0x1f4c00d80050106 0x22604786f7000e 0x20e24385ff0105)) (q (w 0x1b542ef822b0495 0x13b4225862309e2 0xe402787210626 0x2c1ba836d06e2) (w 0xedc21783570aba 0x1a74316863f0746 0x1dbc3b4842d0856 0x1c8c422873f060e))) (q (q (w 0x17c0a680890106 0x104c00d84d70a52 0x1e609280790d72 0x1bdc41581910d71) (w 0x17c047807d0fa6 0x944058723000e 0xe941a4407d8046 0x6ea041c35906e2)) (q (w 0x267c08d80898bd2 0x1f1c0d581cd0232 0xac4386408f8fc6 0x23c0a086fd0236) (w 0x23e00d858b071a 0x1bf415881c90e19 0x17c37b808f01ce 0x1b94006801b09ae)))))) (q (q (q (q (q (w 0x202c391871f00fa 0x1e12047c023004a 0x1bf407383a90106 0x1ae438e89e5056e) (w 0x17c047807f0126 0x202c391800d0036 0x1f43728023004a 0x22ac215407f8e3e)) (q (w 0x1c8441d8369063a 0x512041c01b0cf2 0x20c083808f8cca 0x9403e86e500be) (w 0x17c047409980fe 0x1572092c07d0dca 0x18940f7831304a2 0x5041b5845c8283))) (q (q (w 0xac4386899d022e 0x50600d84a50dfa 0x19440a383df08dd 0xd6431786a5071a) (w 0x10b42148307085e 0x49408381410746 0x3400d84d700be 0x1c8c209807d0dca)) (q (w 0x202c03f89e50e3a 0x49604c8023004a 0x10b40a0c3070e7d 0xcec2ae414d80be) (w 0x112c4c241918036 0xc1c37e84250562 0x534083884108d2 0x1c8c02f81910746)))) (q (q (q (w 0x26520c8c7210dca 0xc142e984ad0bb6 0xda419682ed1036 0x18ac1838785084a) (w 0x173c2e888410d2e 0xefc0a68147020e 0x14a402f83a307be 0x1c8c372801d09ae)) (q (w 0x4940c883eb0e42 0x1fc04c871d13ca 0x8c012880b00fa 0x1b340ad8984803b) (w 0xbf418380d90856 0x10aa0a6c6e51082 0x5360a681070282 0x53422581a70da9))) (q (q (w 0x129437e82b10e1a 0x27940928721003a 0x6c02f80990e3a 0x202c03f807d0dca) (w 0x15aa00ec023004a 0x17c39f4023809a 0x10b4183880d0e3a 0x129203ec01d0046)) (q (w 0x22cc0f7407f80be 0x18fc3c2855d06d6 0x162c3b4838d0c5a 0x1b9400d805f0e3a) (w 0x92a04cc7210072 0x1f44351869d06f6 0x13b427884910ede 0x1c8404c807b0d72))))) (q (q (q (q (w 0x254c217844b05ca 0x2c027805113da 0x8c03e83a3076e 0x1e400e801b0a52) (w 0x69c3864023891e 0xb2425286fd0562 0x1b9400d805f0106 0xe8c01186d500f2)) (q (w 0x1e1203ec051085a 0x1744189862b065a 0x189408480ff1082 0xbf406f80e50b4e) (w 0x1b5437284130212 0x26625286fc8107 0x2794041870d0562 0x10b41d1807d0e3a))) (q (q (w 0x135c02f803900a2 0x8c24780790dca 0x10b40a0871c80a3 0x14400583b7101a) (w 0x146247801d00be 0x1c3403ec01b034d 0x4a436a86e500be 0x8c028804d0016)) (q (w 0xf6a011c079003a 0x1f1410d80e702de 0x24c440685470dfa 0x17fc00583b7018e) (w 0x6c0118723090e 0x8e03c86e5003a 0x1464d08303058d 0x28ca03cc91b13f1)))) (q (q (q (w 0x2674308408387e2 0x15d41428a1d0dfa 0x24f423940e58aae 0x6dc39084e107e6) (w 0x1bdc1b48391060e 0xadc52f83670e1a 0x12ac23e801b0562 0x1b3404082dd0312)) (q (w 0x6c12c40338066 0x4a60ae86d4824b 0x29ca0a0c8fd0f01 0x1c94244871f046a) (w 0x21ec1638317062a 0x2041c382d90fea 0xadc37b82b90dca 0x76c20b871e829b))) (q (q (w 0x122441b821b046a 0x1b9400d87250066 0x1bdc158870d0572 0x5044c24191856e) (w 0x5061618a170766 0x36442989730ec5 0x1b9400d86cd07e6 0x2040ae872102b2)) (q (w 0x1b94386871f0236 0x1c8421b8104834f 0x1c7c372801b02be 0x36443341058daa) (w 0x69c082822b8d9a 0x5340c881410e3e 0xae437280810036 0x8aa0a6c2b10e1a))))))) (q (q (q (q (q (q (w 0x1c7c08286e50036 0x6dc5408722820b 0x19c439283070066 0x6c4c28105142e) (w 0x1bdc38682b90102 0xac40a68729056e 0x248c2a5872a820b 0xe8c1e783cb0f72)) (q (w 0xc1c1b184250726 0x6dc391847f1502 0x28d447e87250066 0x20400d82c3034e) (w 0xadc37b870d0572 0x414158814d0e52 0x1c940db8a808067 0xb1c3918307062e))) (q (q (w 0xe1c16c87f510f6 0x1bdc0a687290066 0x20415882b70e1a 0x1d4a019c00b0036) (w 0x148c1b38081895a 0x8140f084f1060e 0x11fc3ca89fb1502 0x1072082c01b036e)) (q (w 0x1c7c18383ab0236 0x1c9451a8949029b 0x1ae4031870d020a 0x18c4247848b0e52) (w 0x19d43bd87af0ed2 0x41637b801b0d56 0x1c344a4831d0299 0x1dcc1f0876c829b)))) (q (q (q (w 0x12b41b48721092e 0xc1c2918525105e 0x2a0410281e109e2 0x6dc23f879513f6) (w 0x414012814d0e4a 0x18c43d7877b0cea 0x1ca424587690d56 0x18c158870d0036)) (q (w 0x123c15c86e50d72 0x1caa012c2b70dee 0xfbc1f886cd01ca 0x1dcc092897d0fa2) (w 0x22041b485b30e42 0xae4372800d10f6 0x1da42d782b10e1a 0x70441c40e58036))) (q (q (w 0x14942d983850652 0x39418384df09e2 0x19d43ca820503c2 0x1da435585af0f5e) (w 0x6c3928489036e 0x1bdc03182b10e1a 0xae437286b9056e 0xc740e4871e81cb)) (q (w 0x18c158870d0036 0x39415c86e50d72 0x9424782b70dee 0x41c0f08520820b) (w 0x5044dd85b30c8e 0x41443d81c90e3e 0x123c01280e5003a 0x18c158870d0036))))) (q (q (q (q (w 0x1b9435c82b70dee 0x41c338401d8572 0x6c0e481450e3e 0x18c00d87690b5e) (w 0xae437286b90dee 0x12ac24382b70e1a 0x7439182dd0312 0x96158800b0066)) (q (w 0xc7438f83ab04a9 0x121c3948025060e 0x1bdc03182b10e1a 0xae437286b9056e) (w 0x1c8c16e81890956 0x960058033003a 0x1c7c17f81c1127d 0x1ea4183800110f6))) (q (q (w 0x21a408085af0f5e 0x6dc29487690d56 0x11f40128725091a 0x62416e897b0956) (w 0x1bdc031801d0e46 0xac415b86e50e1a 0x2c00d825b0572 0x2052000c0330d72)) (q (w 0x1da200ec72703c2 0xc5c4a440258cb6 0x1400380008067 0x41634c896a81cb) (w 0x496190805709d9 0x295203fc2c900fd 0x6dc3ca878b150e 0x2a1c3f18482829b)))) (q (q (q (w 0x82c2d081650bb6 0x6dc527814d0412 0x14942a881c6829b 0x29c418b8503006e) (w 0x13340254191870a 0x69e1188a728097 0x10020e0c3f10711 0x16da115c20d0bd6)) (q (w 0xeb455a42318b3a 0x1a1405e841c846b 0x9463b48631022a 0xc0212ac27904c1) (w 0xfdc2eb425986e6 0xb6605d8738850b 0x16341b983e106ad 0xbfe16b89b885fb))) (q (q (w 0x762181c1110da9 0x239c4d741d98a96 0x202c3944305890e 0x10c421985d28627) (w 0xcb60db8a6e8653 0x89410e82230299 0x1aac19685f50cea 0x28cc375414d8b16)) (q (w 0x1654239433b8de6 0x39c03185ee8693 0xd5e381873d0d7e 0x5c4521819b03d9) (w 0x17443d785cf0f42 0xdb603186548337 0x1ca21b8c38f06c5 0x16c39443898a8e)))))) (q (q (q (q (q (w 0xe96418829280b7 0xe8c23e852f0711 0xf3e47a87288753 0x2a4a1edc1e30c0d) (w 0x1942ea43df898a 0xf8630180ca80cb 0x39c20bc01b0ed9 0x1c940ec8726883b)) (q (w 0x4ec45b816c83b3 0xe6600d83988863 0x226a139c01b04e5 0x211a219c487015e) (w 0x1ca221bc8a90ab6 0x121c314445d8faa 0x8ce11987288993 0x1ca2266c5590e51))) (q (q (w 0x150439445218a86 0x15062a287288a47 0x157a243c4870e51 0x8e439445438a52) (w 0x1236294848c8473 0x1ca229dc53b0e51 0x14e4394453f8a7e 0x8f6294823c8a73)) (q (w 0x11ba239c01b08e5 0x6c2b3446f8036 0x151e00d85688a8b 0x1ca21d9c3b30e51) (w 0x14a41dd43b5876a 0xede1db87288777 0x161a28cc01b0a31 0x6c28b45598036)))) (q (q (q (w 0x156e00d85828a2f 0x16122afc01b0fad 0x155c39445678036 0x8de11b87288aaf) (w 0x116a245c5290915 0x14a4414445b8036 0x15ae41c87288ad3 0x21d22c1c01b10e5)) (q (w 0x6c3b145858036 0x162e00d86348b0f 0x1ca22cac8a90e51 0x230439445b7916a) (w 0x17563af87288ba7 0x12ea2ebc01b0edd 0x6c35444bb8036 0x177e00d86aa8bb7))) (q (q (w 0x1ca22f5c01b10dd 0x20dc39445ef8fca 0x180e00d86848bff 0x244a296c01b0a59) (w 0x25b439446078a52 0x18a646f87288c47 0x1ca2125c01b0495 0x14a447b462f8f7a)) (q (w 0x195648287288c6b 0x1ca232dc529104d 0x249c39446659132 0x1a164b387288cf3) (w 0x1ca2351c7830e51 0x25e439446a592fa 0x93612687288d4f 0x1ca2354c01b0ee5))))) (q (q (q (q (w 0x14a448846ab9192 0x1cf64d787288e73 0x1ca239fc01b0ef9 0x6c49147419122) (w 0x1d1e00d87b68e87 0x1ca23a9c9ef0e51 0x226c39447558fb6 0x1d7e00d87d08eb3)) (q (w 0x1ca222fc01b08bd 0x6c26c4761937a 0x180600d860089b3 0x1ca23b1c8950e51) (w 0x6c537476594e6 0x1db629489468ed3 0x1ca23b7c9990e51 0x6c4e746278c4e))) (q (q (w 0x1df600d8a948ee7 0x74a3c1c01b0f8d 0x6c23541d38036 0xcce00d833288d7) (w 0x11623c9c01b10e1 0x6c3b544598036 0x105600d84148ed7 0xf1a3cfcab30e51)) (q (w 0x6c2b643c78036 0x1e9600d899a8adb 0x190a3d3c52910b9 0x24c439446438a52) (w 0x1ec600d88668f57 0x28d204fc01b013d 0x6c3f147b78a52 0x1ca400d833e8f7b)))) (q (q (q (w 0x14f629e8728867f 0x19123e0c5291205 0x6c17b46458a52 0xae015872885ef) (w 0x11d2203c01b080d 0x212c39444758036 0xd7e00d835e8f8b 0x4020cbc01b032d)) (q (w 0x31439441018036 0x188600d8620818b 0x6aa283c01b0a0d 0x6c18641ab8036) (w 0x162600d8588861b 0x182a140c2810e51 0x14a4137460b8a52 0x16b62d6872884df))) (q (q (w 0x1ca2325c01b0c95 0x1a44394465f8cbe 0x19c629486708d23 0x76a1fdc01b07f5) (w 0x6c0e441db8036 0x1a6e00d869a8393 0x1ca2261c01b0985 0x6c17946f58dea)) (q (w 0x1b6636c872885e7 0x1b231bc6370e51 0x14a4350406d8036 0x69e0d387288d43) (w 0x1ca235dc01b0d75 0x14439440c7818e 0x8e011872880a3 0x1ca23e3ca750e51)))))))))) (q (q (q (q (q (w 0x14a401241418282 0x6c12840258036 0x14a6349872884a3 0xcb2182c3050e51) (w 0x6c0a6432d8036 0x53621887288037 0x1ca2218caab0e51 0x10dc39444338866)) (q (w 0x13262648728886f 0x1a72078c74b01e1 0x136414b46938bae 0x446088843b055a) (w 0x159a05bc0b70cb9 0x11fc53042978a92 0xfc439d44d98bbe 0x14ac2ad45678e6e))) (q (q (w 0x1c7431c86d48a57 0x17c3fd46398e4a 0x1cee2178ac08e53 0x1d2e37e822504dd) (w 0x1c8c3928a150df9 0x1f2e11281da8f93 0x18d23e8c4f10ab5 0x175c3284635906a)) (q (w 0x1f560aa88128fa7 0x152c2e184450ab5 0x260c3df85da888b 0x1f6e021830e8faf) (w 0x1d7a218c40b0861 0x15ec3af47dd886a 0x1f7e3bd85de8af7 0x59c4f9820f1459)))) (q (q (q (w 0x1f8e03187828fc3 0x1c7a3efc7df0931 0x194c2af43038606 0x1f9e328855e8fcb) (w 0x97e12f8a5704b9 0x1fa62408a490a65 0x16e424a84a90e45 0x17d431684ad01e2)) (q (w 0x784380853504e6 0x1ae41bb86f70a1a 0xdde2fc854484e7 0x16e216ac3ab05a9) (w 0x1f9434644958592 0x228412b816c8b73 0x846108820f154e 0x1caa12bc3950a69))) (q (q (w 0x24744c541d983b2 0x1a4c40741318262 0x17e627984d8872b 0x1f8a081c1030511) (w 0xe1c1b04289841a 0x234c301436180f6 0xb241d182568d1b 0x1c84041872a8d27)) (q (w 0x1f9640f870c8fc7 0x1af635f86bd0abd 0x253c37b8a210f05 0x26c235fc05f011a) (w 0x241c0ea441f883e 0x166415282a883ab 0x894087810d0c02 0xa960b881750f96))))) (q (q (q (q (w 0x291206dc0db04a9 0x18cc1d8425588fa 0xd7c12b83bf0182 0x180c01f8071059e) (w 0x4bc02c40c1882e 0x16fc2d780a7028a 0x13d430d85bb0a6a 0xbcc1e1851909ee)) (q (w 0x8c40074059841a 0x51405480170172 0x170407981ed028e 0x16434385f5071a) (w 0x1f4c10687910abe 0x17cc2df80a6801f 0x6e43cc8217007a 0xf602f800f041a))) (q (q (w 0x95a02cc28d0c91 0x241c02840a781ce 0x1c541ac40a9890e 0x3ce24382348173) (w 0xdc494867902d9 0x8c60548304825f 0x155c50542a98c46 0x141419287f50f66)) (q (w 0x5b4344845d135a 0xe243b082530536 0x142ea81a50a46 0x62424389d3000e) (w 0x2bc35142538626 0xb0c2ff87530a7a 0xa6e1dc85d5090e 0xc4c0c4800704a6)))) (q (q (q (w 0x94e1da86908313 0xd943d980af1416 0x2be0d2800b064a 0x2bc004829b0ec1) (w 0x7f4100876f135a 0x27042ea83130566 0xe22057c189090e 0x7f6189848704d6)) (q (w 0xc4c243826b0bfd 0x2bc0fe83b9015e 0x5ac3aa41fd8012 0xac400581c7046e) (w 0x2bc0c28189090e 0xce214dc1fd0626 0xe24163856f1022 0x131431b826b0a42))) (q (q (w 0xc4c14d81a5090e 0x2a135c0af0baa 0x115214dc5ff046e 0x1ecc09982b914d2) (w 0x1dbc4d6832500a2 0x6140fe829b04d6 0x121c1898189015e 0x99c2688594815f)) (q (w 0x121c4d682c711e2 0x1d844978594830b 0x243b283b9030a 0xb1c16b82f9064a) (w 0x121c4d680510ede 0x185815e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,113811735593098),(1,17531416866987303042629638),(7,2292177233700448645677644880396298),(13,4169446078257771700255),(14,13577884581332817412143),(15,72846304000435343800713398),(16,1121528814138679501),(17,129207314276466),(18,8265123192968470724630),(19,1558357079218675738),(21,75263971181233261386203250),(22,616566985831266862540575596744),(23,3357676757270204243997),(24,1008923428546789520),(25,71032730763038616022532234),(26,1121523315909451977),(27,1085496716772851885),(29,436881602803654685),(30,354085007338062996816653443089),(37,1121528812863619241),(40,1058472920589369458),(42,126457729998987),(43,114363102224523),(44,93694001788653921636704283),(45,70730462468694406227099762),(46,15100747806),(50,12322934004626024030225),(51,157785422086166),(54,3800385095994014294027),(60,8117553796209183563869),(62,32437673631758),(63,896294946431492127),(64,1612416773058781282),(65,8120967248),(66,936862535235395729),(68,14905446625006609326090),(71,2080587790),(74,56221839815635784063762582),(76,819700216856043534),(77,12215058455),(78,13577312604388663763017),(79,8080583716078418067478),(81,11585609222867453886511),(82,1035941174596657182),(83,45084674809887),(84,8892389116448593272946),(85,416),(87,8671010169867101323378),(89,15100747792),(90,3579078221850168516630),(91,3394610782212584783901),(92,43435675926542),(96,4206321569050722033686),(98,4685783854137226491796772124737650),(99,1058472916428152946),(100,10552519497145680912406),(101,1288072926217814033),(102,73752592536779443454320793),(103,9187523502580377649304),(104,121508719665298),(109,1396182408629633049),(112,1396148323769171987),(114,13893034119),(117,134702188298408),(118,86871620378763),(120,11142617126028152455182),(121,71032915284523648158122098),(123,1499182),(124,7674777888649368551563),(125,11437499272096353927190),(126,123707273240599),(127,1288061931101593614),(128,58830449360938),(129,977382836180254888),(130,616566985978863333128657305807),(136,114860719424477891580616733),(146,1062978718636040331),(148,15100682268),(151,616566986015693764833307975794),(152,9187564043226314293363),(153,1013430876934668495),(154,28110587807869520008265734),(156,9187564045425673248975),(157,1121528813870252205),(160,4766908538978287230469930816168050),(161,157232243359766),(162,157232243359758),(163,157232243326990),(166,75264524642104469267742834),(178,222104838832168),(185,13208413748962376736809),(191,1085494518957334697),(194,71032915311551294981095538),(195,1040455772226838663),(198,9187564045425672847533),(199,1085481322133446801),(200,8892389103253648261258),(203,940929339204608249663261483034),(205,10588678822130062974990),(209,103371201177208933120147526),(211,8338910206652945940594),(212,1040455771018895529),(213,17044175241230),(222,1085496717980590253),(223,1085496717980688557),(224,193522167455773),(225,1058470171138973835),(226,1058470170803527819),(228,50031738740750),(229,1080993118353178669),(232,2312459644815663473045342135771150),(233,940869492838205937824014409800),(234,1085496717980836020),(236,1117024664687632444),(237,481917599077490714),(238,1292563883072208927),(240,131951059410991),(247,224306882355276),(249,1058466323519627468),(250,71032730817083462227730600),(252,100067437764751),(253,508960090313973785),(264,9187564043225642967215),(267,11142342353119804121105),(277,34155733486820580630077454),(279,34456525915544701768908806),(280,8892389116448727572594),(281,102816485367922),(282,8670987648569691291822),(283,100617327632498),(284,842271545871089778),(286,819754100241612915),(290,15100796952),(293,940870701837821535947617566792),(294,9187577556224219463794),(295,1540350927046377494),(296,50032745373715),(297,1121520566324584562),(298,124802153930794),(299,5503500310),(300,62128917176349),(303,767611684168065468537604784168),(306,886437914210985293532225134690),(308,8707921672962785812686),(310,136354877980769),(311,1053968764427460658),(313,59848248285538505636569102),(317,4464512927989814886425),(318,986402131270672523),(319,2103172047373022330904),(320,9187564043223428407410),(322,1540297597712261145),(324,4169428061659701960721),(331,208923651702844),(332,1117024664016519257),(338,34760565182894980355907613),(339,1414162722278776874),(340,75264524660127114852679794),(349,1540297598517370905),(351,186372858675272),(357,3099408830539973672970),(358,67797402372312750923445173886997069834),(360,195164521971718),(362,846849518568709254457613467720),(364,1346604327673872390),(367,9187564043226247192749),(379,63228093358106),(381,7416487435122425118868),(382,12322934001327489081358),(383,1085494517682487497),(384,6510215197),(385,119857236893723),(388,15100780560),(389,15099723792),(390,5906153494),(391,1558308699096301594),(392,32039633624114613744893967),(393,1058472919313989746),(397,10536878104),(403,1058466873409265803),(404,1747449987975569480),(405,132503030800430),(406,3947868974391784497183),(409,53332421484570),(410,1121528813467541680),(413,9150593953743793422366),(415,62678270173213),(419,8634112156672665083962),(420,1585333595798175824),(425,6774587279018832520536411041497158),(426,1504246261309063182),(427,39881505382408466216133134021791440927),(432,7822351843439678726283),(438,18136064221712409658892305),(440,1085491219147604110),(443,931003755957250835508787839064),(451,116562259992721),(454,3547423),(458,62129588371516),(459,1085495068377948360),(460,43433863667738),(461,1085494517279613073),(464,72543814313632103021019278),(466,6368825186185023938097789209231366),(468,97863179329587),(470,1058470171944542347),(473,120410819158130),(474,117112149532786),(475,120410684416114),(477,116562393710707),(478,1531950),(483,517946946456313882),(484,193520556793944),(487,71335294367430789385797746),(488,12322934001327489499150),(492,1085494517749383337),(493,8707921672960638025775),(495,1121523315372531878),(496,23878314304437908421132305),(497,188022394601542),(498,188022394601494),(499,188022394503190),(500,188021991850006),(506,8523382166934332252302),(509,59489078611643519304379446552884011050),(511,131955220553809),(512,1585329197751697425),(513,123709622419609),(515,517946396431958042),(516,136904298930380),(522,53332421107737),(523,2080555022),(524,4243188036148790550550),(525,1558296054712582170),(526,3691241486),(527,121510196502674),(528,66528171884636),(529,104576326593708772664172570),(536,1121520014421336178),(537,4888642616122284800378125843759218),(539,9150643533480057020530),(540,66499000698567076326113426),(546,7707615265637301317279372867502108),(552,123709890822301),(553,1013428677374443677),(556,4243188036700694315030),(557,436897547735842838),(558,1062978720179241074),(559,3579082725447916797974),(560,265739867886166038),(561,981897980947972240),(562,3506289),(563,1288142753326555167),(564,396355253806817306),(565,43433863667734),(567,193520556802136),(568,13872496542763753201720),(569,193520556769360),(570,409860005374976025),(571,12322780866295170981919),(572,1771099121151404851217),(579,129208120270962),(581,15436898419),(582,15705333875),(584,126452830773345),(586,12323321319691535917070),(592,13208337187767436369967),(593,124807925784691),(594,369333656042594318),(600,1540294300586934342),(604,517290349550164463064450039035320150122540),(605,931039717331005828323848421448),(609,1008926173902274590),(612,1121525515335147634),(614,136905640812658),(615,1085494518957547689),(617,74962293200719307437859016),(620,517973337956999210),(640,1058466322848006215),(643,986372987299758102),(644,1085496168627437740),(649,194069708554310),(650,13577731441903123890273),(651,1657386792527921200),(652,1657386792527724592),(653,8634112154473641828406),(654,129206643695786),(656,134155586650226),(657,134155586912370),(660,121510330515570),(661,14020043469356679004211),(662,114860719424482289627127837),(666,428),(668,134705409843314),(669,134705409581170),(671,124808731189362),(672,134154512908402),(673,134704402956403),(674,1693419988130267224),(675,1693419988130267192),(680,71335294263840300300902575),(681,1711434386102509621),(683,136905641074802),(684,208914457788476),(685,208914994790460),(686,1540287703315791951),(687,193520556802128),(691,1117015867520663641),(692,1121523865061326963),(693,1017933926604423282),(694,66527433523256),(700,1121528812326477993),(701,64328745885776),(704,1414162721943052317),(705,30790016974870),(706,66524144877593),(707,3579064711049407315990),(708,53332421337119),(709,48383209693215),(710,62128917250127),(711,63779258589276),(712,1053963273782313099),(713,13577348635934797389872),(714,9150643533480191475826),(715,113261375897622),(716,213856219643910),(717,1035941727305842822),(718,216055242899462),(719,218254266155014),(720,213308745809960),(721,34456525915544702910005266),(722,222652312666118),(723,224851335921670),(724,224853617901608),(725,2973999),(726,9187564043226246914162),(727,3514655),(728,3547451),(729,132505379938511),(730,1117015865373171770),(731,9187564043225643262066),(732,203965917266000),(737,1711434386572542012),(738,1630414673122517090),(739,1121528813869506649),(740,1121523865665069209),(741,3383583),(745,9187564043226247241842),(746,1058473471284658290),(747,413),(748,220455571390504),(749,420),(750,3187015),(751,424),(752,990912328437547147),(754,162179173138438),(755,3350823),(757,32438948806682),(758,13208332681418425950255),(759,124259646742642),(760,123709085573136),(762,3547439),(763,981871590654828571),(764,517976086736068650),(766,1058466322848465038),(767,124259109585010),(768,481918149437308975),(769,2080587798),(770,3547447),(771,9187564043225978830963),(772,1612416773058781222),(773,13651644583316340760626),(775,13872496542763753201761),(776,157233854013466),(777,3285347),(778,195168951697480),(779,950298007973388302),(780,3394610777814538117142),(781,224306009833544),(782,6510305368),(783,30830486416546749686562822),(784,193522167455836),(785,75264524660127114651353202),(787,990912327095312498),(788,1062978720179503218),(789,3481935),(790,3514703),(791,777500097263769101223275757627),(792,3514715),(794,990912329109028979),(795,9187537018878160076914),(796,8634004053787322834986),(797,886437913989574825051809439842),(798,1116992773346967574),(799,3514711),(801,1053968764359983142),(802,9187564043223495450739),(803,1067469673812541582),(804,1396146674501828639),(805,1711431637256331309),(806,4169446099150170447901),(807,75264524637605818181296335),(809,3514721),(810,75264303285687431254622322),(811,3023201),(812,13577312603838975057999),(813,136903225057395),(814,1414180314733232157),(815,75264155639667351533183090),(818,1099002568523808882),(819,11585073225236054728730),(824,986399379404505203),(825,1013431426891784399),(826,3481963),(827,10268442652),(829,1058466873409667279),(830,36573880323514957748928556),(832,62129588469840),(833,235848935399450),(834,986399381619105906),(836,1058470170803470504),(837,3449203),(838,990912328100995094),(840,1121520566325100658),(841,14161600534),(843,3449191),(844,1035948324778795213),(845,1837662168523931727),(847,66528171753532),(848,9187564043225978699891),(850,124259378307186),(851,990912325082046578),(852,6510280784),(853,8855495628300301713522),(854,837765199746654355),(855,1288079524898267165),(856,9187564043226247004313),(861,481918149437284378),(862,12987516754064487088144),(863,4868290859810622017319693820813342),(867,8043618185727237677083),(868,100066162573335),(869,837753100084912186),(875,7600896314770914394139),(876,74962256311721564968992839),(879,113260301246479),(884,1612345298024603689),(890,75264524660120517112094834),(892,91277847448039477437923375),(896,432),(903,1085496717980573866),(916,113812741693455),(924,1121523865396904051),(925,14831853656),(926,8671010165468249555058),(927,517972787932479526),(928,9187577556224555032690),(929,63779392733266),(930,8855473083357954695207),(931,13577312602188029493265),(932,1058470171944280203),(933,8634112154473709068347),(934,12322934001327489499206),(935,14832836817),(936,113813011112078),(937,1017937225139748978),(938,1117016964482875506),(939,128658296430691),(940,8671014676764458287218),(941,1058459725644046478),(942,8264979067335235330075),(943,6510313552),(944,8338874179505261527154),(945,1121520564311597170),(946,1017933374499733618),(947,2892063),(948,2176963526168177623071),(949,43432789852177),(950,1013430326574817395),(951,1058472919582457970),(952,8707921672962785788108),(953,26391433527334),(954,8855148803293056737310),(955,1116992770998689846),(956,66528171720760),(957,3481959),(958,436899747497205791),(959,544999334170386520),(960,1058466873409683663),(961,463901001410535438),(962,1504258905759932430),(963,3416427),(964,891425031574052344718489354278),(965,11142297321521979711530),(966,1734183115005848895502),(967,114363101986887),(969,32989308600346),(970,11142315338119512449038),(971,1013423728900579470),(973,837771247731761298),(974,10537345120),(975,1058472919582482546),(976,3449143),(977,1585333595798102089),(978,1711427238203187229),(979,1058470171944525939),(980,3416379),(981,1017933924591100018),(982,1085491220020134095),(983,3481903),(984,50031738740758),(985,123709286916303),(986,123709286916174),(987,581898014790542441863391010931),(988,9187577558973267247304),(989,102261762416683),(990,463901001343385614),(991,3449175),(992,9187564043225643245683),(993,396355252196163606),(994,1058473471284396146),(995,9187564043226247209074),(996,108207494967663784778072111),(998,1117015865104736310),(999,3416445),(1000,208923115028540),(1002,1117016414861123641),(1003,63228026224662),(1004,3416411),(1005,12765664862993681342475),(1006,6510305360),(1007,57181517660198),(1008,75264524664630714949877933),(1009,16644833360),(1010,12483526717),(1011,226505905635408),(1012,67133519155187911042231414372339908647),(1013,8633787858466026315806),(1015,132505111175335),(1016,9187564043773251289260),(1017,3481969),(1018,1040445877024571527),(1019,11585037213481465929757),(1020,833263249520951440),(1022,3099395317538511470598),(1023,1918659564040838266886),(1024,32340684347767820887670790),(1025,1116979576859156510),(1026,11142315338119445266446),(1027,111833755868118619773624370),(1030,1058466323049865370),(1033,136351656902713),(1035,1058469622188712090),(1037,123709890977992),(1041,127557845295219),(1045,1302582),(1046,1302574),(1047,1085491219147604166),(1053,1058466322915647686),(1054,6715398548333900587023),(1055,157232243359769),(1062,1085496168627806416),(1063,1630365194696540234),(1064,1121528813870252208),(1066,1288061931101593622),(1067,8634058125577939419334),(1068,1558298803491651610),(1069,1085497818096238760),(1071,71637378225854510466957447),(1072,1085494518957400233),(1074,1085496168627699916),(1077,75264635254998422695338130),(1078,157233854013454),(1083,68008497531913405362946182),(1084,113813010128967),(1085,114363102478471),(1087,1841989291568349190),(1090,1585329197751697487),(1092,75264524660127114047447193),(1093,224852208443402),(1095,1121523315976634537),(1097,1121523315976364201),(1103,1040455772629491847),(1110,8670983144970466771151),(1111,1121528814205984976),(1112,1288072926217846801),(1113,1842129479837794314),(1116,127558852591655),(1118,9187564044875917402320),(1119,1058470171273437386),(1123,1080993118353596618),(1125,1080993118353457354),(1127,120407194820742),(1128,120960977616923),(1130,8855495625552529318092),(1131,1558295504352436253),(1134,132506990485703),(1136,1504253408134668358),(1137,103375628089504463544025158),(1139,1085496717980950733),(1140,827043686533867342118183862342),(1141,1585329197751664719),(1142,198465338834984),(1143,1058466322915647647),(1144,127008761258150),(1149,1085496168560730313),(1150,121510733349021),(1152,8560329705972183711912),(1155,1085496717980852429),(1156,11585037196439035723823),(1157,1121523315976560841),(1158,1044962122311344334),(1159,136903761952921),(1167,8120967259),(1170,1612416766616059942),(1174,14630723681),(1177,1085496168560664777),(1180,10551803352778528759833),(1181,130306826453197),(1183,986403230916870298),(1184,128108541304966),(1188,8670987639222433071242),(1192,1103511116020621519),(1193,986399382491603098),(1194,1666395090622799925),(1195,1085484072322023622),(1196,1058470171206344843),(1197,1040445877025063113),(1198,113808983597131),(1200,127006881923177),(1201,2434178864865948489930935166894132),(1204,1085496168627699915),(1205,9187564044874642219212),(1208,1288079525166899231),(1210,1040445326933483655),(1211,1040455772629557383),(1216,1121530463137489065),(1221,1121528812863561843),(1230,1842004685268148230),(1233,932356186829086859),(1235,120960977551507),(1237,121510666248348),(1238,129207784546474),(1242,1040448076048335047),(1245,986402131404865678),(1248,8523413684433464967302),(1249,8892339564757392293904),(1250,1612398074918617126),(1252,1666447868322136114),(1256,11437499272096421175334),(1259,1085496166949920910),(1260,1121528813870399654),(1261,1040445877024710791),(1263,14630527064),(1264,1540279456575709215),(1265,1085495068646342832),(1266,15436726343),(1268,130304208887976),(1269,132503232192687),(1272,1585329197751689233),(1273,1121528814205984944),(1275,1085491220020134100),(1276,10469777501),(1277,13355929156955920621615),(1279,8043735295270669844679),(1280,8043708269824413597895),(1282,1058466322915647630),(1284,1116994972370542650),(1285,1117024664621293736),(1286,8892344068353730928655),(1287,75264524655623515695136942),(1288,7600878300365559554063),(1290,108203104088588605979025455),(1291,1058466322848104590),(1292,15100796956),(1293,9150666051479267508390),(1294,224306882388040),(1296,8855148803289835233310),(1297,1085487920612253835),(1298,11437499272096421175318),(1300,9187491979034602627275),(1303,8633913996085943459883),(1304,66526963794000),(1305,66526963761232),(1308,837756402310529047),(1309,69520835506141542702506006),(1310,10551947470166701629457),(1311,1085495067438088337),(1312,3473521),(1313,1396146674501730335),(1314,62129588420650),(1317,1288072927291629590),(1318,10551974491763392094230),(1320,222657614946376),(1324,15089702393262884872232),(1325,1842038771873669164),(1326,114363102445583),(1330,1058466873409659027),(1331,1058466322915647623),(1333,1751932692720738310),(1334,1121530463808970936),(1339,1751930493697449994),(1341,11437526291494759424041),(1342,6288294709540321106910483858055195),(1343,17833574498879822037737478),(1345,299598718729367594470465421318),(1346,3911169165217732329512),(1347,1823983689688825871),(1349,1085495068646301872),(1352,129206173704365),(1355,1010267275345448851108805279782),(1356,13208332681419029930031),(1358,1121528812259319953),(1362,113259361722383),(1363,1121528813870317752),(1364,981884780364947479),(1366,6862891436128740794384),(1367,13651108582384392953911),(1368,10671595536),(1371,8117553796212875042955),(1373,10671595544),(1376,6510313560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1442ab87410ae9 0x6262438185135a 0xa400583210eb1 0x142c0b38a1b09aa) (w 0x1eb45004029890e 0x1dbc22e83b50052 0xb0c05789ad00a2 0x62424381850bde)) (q (w 0x1eb442f82e083fb 0x26b4028845d0e1e 0x6142f782c3015e 0x6240fe8437090e) (w 0x26b43b7845d0052 0x121c0c282c3015e 0xd6c3a940298312 0x1dbc0148009064a))) (q (q (w 0x121c0c280af135a 0x6163d982688053 0x62616b8317058d 0x148c2ca856f0eb1) (w 0x11ec057848713fe 0x1dc41e782c103fb 0x2bc24381850312 0xd6c23d41858c52)) (q (w 0xb1435285ef0ee2 0x2bc2438629030a 0x10cc2438752830b 0x1a942f786ab0f5a) (w 0x139424382c3058a 0x7f20c4c029030a 0x61416383450686 0xac435641fd8312)))) (q (q (q (w 0x7c407589010eca 0x1aac4f186650342 0x121c16088f105f2 0x6140eb84e5015e) (w 0x1e32075c1890052 0x102c0a586e50d92 0x62c0b48561111e 0x7fc37b80330562)) (q (w 0x256416e81ad02de 0x121c33282c70686 0x3ac0fe864700be 0xa40c284e5015e) (w 0x131c2b040af8312 0xac50d41a182d2 0x2bc33284a70342 0x3ac16381fd120e))) (q (q (w 0xa40c281d70312 0x1d5c0804029890e 0x6743ff402b89ae 0x135c0db8638815f) (w 0x22fc53340eb8696 0xb1a0c2c8d5063a 0x269c09641898632 0x4d41f2412d8856)) (q (w 0x75e164858a8343 0x1d520f8c307134d 0x5430f41fd890e 0x95c1f7803f022a) (w 0xeac3eb84170c06 0x125c174854483ff 0x155c2a04267896a 0x9ae1f8834884d3))))) (q (q (q (q (w 0x15b214dc3f308e5 0x1a0c29a42c192c2 0x1502179c10705c3 0x173410d87cf052e) (w 0xab4073885508c2 0xc163b38620852f 0xc9618683510d51 0x1fe50b807f1075)) (q (w 0x63a19cc17701b5 0x1bc2d3418f8566 0x1c84031800e8567 0x1ecc35c87250dca) (w 0x1dbc1b183f506d2 0x134029831f0072 0x1bdc15c83b30e4e 0xd8a007c055056e))) (q (q (w 0xc7c026800f0b66 0x6dc1b6400f8766 0x1c94372870d0daa 0xb5c13e87e50d72) (w 0x288c15c82b10ede 0xecc4ab85b300ae 0x26ec04686f7085a 0x1f436a4057863e)) (q (w 0x9f6372807d8e1a 0x15c4a080231099 0x142d989571376 0xc7c215842d0766) (w 0x1a4c008887e80af 0x7bc35c88b306c2 0x2b042d783790702 0xecc01c85350ebe)))) (q (q (q (w 0xc7c215842f085a 0x15c39382b90dca 0x65c39240398e42 0x175c1ca85b10d3a) (w 0x1b543f281090e02 0xc7c215842f0896 0xac438682b90dca 0xe601c80570e4e)) (q (w 0x3e202bc31f1375 0xc7c3a840f985ae 0x1c820cbc039009a 0xa5430686530abe) (w 0x206c21781070e1a 0x150410d83690fca 0xd8c1a082c707ae 0x10e40cb831f009a))) (q (q (w 0xae415880090242 0x2ada007c039001e 0x1a844fc83eb0f82 0x1c843f1875f08e6) (w 0xd8c1b485350ca6 0x3c18f83710ea2 0xe402686708073 0xe618f800f0012)) (q (w 0xc7c00480550ce1 0x146201cc039001e 0x3fc278836903ca 0x1c942d784ed140a) (w 0x1e4c35d85350fe6 0x1c3437286d51482 0xc7c15b86f70e4e 0x14c08387e50072)))))) (q (q (q (q (q (w 0x9f201cc127009a 0x1e4a02ac05f0116 0x15402b41978212 0x2433840398072) (w 0xe4090800f063e 0xf1c37e400f8562 0x1f9408380398e1a 0xecc3f2803880ab)) (q (w 0x1d4440d87b3084a 0xc7c046800f06c6 0xd26090812b020e 0x156095812100a9) (w 0xecc2c8874f0cbd 0x19c308405580aa 0xd4637e806781ce 0xd0421283a30dca))) (q (q (w 0xb243a88055058e 0x166c00783631346 0x41c18f8005011a 0x1f0c3754055824e) (w 0x49c511816286b3 0xd620b1c1210692 0xe54392435988b6 0x1c1a14cc3590532)) (q (w 0x1b9439380e7072a 0x193438142998532 0x29c38386fb0da2 0x10941d186e50e4e) (w 0x1f940b18299085e 0x268c164834900aa 0xc7c046836306d2 0x49c0958107001e)))) (q (q (q (w 0x2a4428540558242 0x128c1a182030a3e 0x1541d684ed0ede 0x2342cd83631346) (w 0x26ec0028053063e 0x1ad202ac31f011a 0x23638487030802 0x58e37b83570dd5)) (q (w 0x1f341f880e70de5 0x25041f183e90ae2 0x19cc07c42038592 0x1bf207cc0551036) (w 0xd2620b829981ce 0xd2437086bf0dd9 0x3c18f8009105e 0x22c2f080f900be))) (q (q (w 0x1e0c376435780ae 0x1ec1a486e11442 0x15c02f808b01f2 0x178400780550dee) (w 0xa8406882fa81f3 0x14fc0b082bd0ff2 0x219454583ad006e 0xeec1ab82f901f2)) (q (w 0x13c03d8055063e 0x111c339881b0896 0x2407785e10892 0x15c045800f000a) (w 0xf201bc31f085a 0x1ad438487070702 0x1bb40bb822a807b 0x34637086f10d66))))) (q (q (q (q (w 0xf601e805f0839 0x25ac25287cd1581 0x16cc4ab86990592 0x15c03d805f007a) (w 0xf3421783a3006e 0x3c18f842d0856 0x1c0a01ec0550dee 0x15c02f803d083a)) (q (w 0x23201ec00f006e 0x2b0432887cd115e 0xb1c1a287030bae 0xb241ae82d7094a) (w 0x17c02a803d018a 0x3c01b805700f6 0x10bc1d180090ce2 0xc7c216842b079a))) (q (q (w 0x22f446e82e2807b 0x92c379895709e2 0xfc41b4877506f6 0x2b043af869d07de) (w 0xf437586b30bae 0x15c045807b000a 0x10bc0048671006e 0xc7c216842b079a)) (q (w 0x19a431f8202807b 0x5dc4ab82c9093a 0x1b8437586ed01a2 0x144c31040c58dee) (w 0x25042b8870b0f9a 0x16cc4ab807f0592 0x14e41a281f3018a 0x13b43b783ad08fa)))) (q (q (q (w 0x10bc1e6803d009e 0x19c421683a30856 0x1ec04580370012 0x3c02a805700be) (w 0x1f9a068c005063e 0x1fc43683690b96 0x83432b851881df 0x1ad4384808d0702)) (q (w 0x13c437b80d101de 0x14e41a281f3018a 0x13b43b783ad08fa 0x10bc1e6803d009e) (w 0x19c421683a30856 0x1ec04580370012 0x3c02a805700be 0x1fa046c005063e))) (q (q (w 0x23438181630b66 0x14e41a281f3018a 0xeb4276876f08fa 0xe8c21783cd007a) (w 0xdc216842b0ce2 0x17c03d804f0116 0xc7c004800500ae 0x1b3a01bc055001e)) (q (w 0x166a01ec6eb0602 0xdc026831f000a 0x39c41e8144800b 0x49c372404f8b5e) (w 0x13c3014057806e 0x41c02a83f50a6a 0x3c01b804d000a 0xa5c36e404f80ae))))))) (q (q (q (q (q (q (w 0x1c4a03dc1db0e0e 0x15dc03d85b51582 0xf5c2a0821b0f36 0x127c217881b0e9e) (w 0x13c1d987610b22 0x41c02a86f70012 0xd9c3a8812b0242 0x15c007804d06c6)) (q (w 0xdc029831f0ede 0xab43c9404f800a 0x1bdc51786d10df6 0x484083805505c2) (w 0x3c01b80570256 0x1c4c112846080f7 0x22b4217845f0db6 0x39c03383a30f02))) (q (q (w 0xb240958121020e 0x15c1b1836906ce 0x14c2768647009e 0xdc026831f00f6) (w 0xe4441e808e809f 0x20c2b8870a80cf 0x254402780670e06 0x147424f864703e6)) (q (w 0x15c03d83ad09da 0x141b3836306d2 0xdc0838053009a 0x1618f800f00aa) (w 0x3e0028a650015 0x169a01bc4f10a31 0x4940c8404d80d6 0x4d2027c3850a06)))) (q (q (q (w 0x145a029c2e70662 0x175c3b9867f0926 0x1b9403286b880ab 0x1b3202bc7230e4e) (w 0xa52032c0d902b6 0x1c92033c293008a 0x121c3b0407b8f76 0x22e21a845880ff)) (q (w 0x2e2046c107080d 0x19143f8408f859e 0xdfc19440b9897e 0xd54197875e818b) (w 0x34629a862d06d6 0x1c32069c0d30b49 0x1bda07cc71f0236 0x6d43ff41218732))) (q (q (w 0x121c4804125835e 0x29ec54285328257 0x21e04386f68323 0x6d625785150e41) (w 0xa82101c2130ded 0x10bc310420d847a 0x8f600982628457 0x267214ac1070a0d)) (q (w 0x454301429780e2 0x4c00a873e822b 0x1140238100855b 0xbee10786f685f3) (w 0xbde07c82f70e3d 0x2a64131821b0751 0xc9420b430182ee 0xfc19881a0863f))))) (q (q (q (q (w 0x2b0431f82e7002a 0x14d41868603082e 0x963eb80250e6e 0x5456080530d51) (w 0xf943018417007e 0x14e18685350c7e 0x1c420d0c3b30d21 0x1774194408b8116)) (q (w 0x18fc25882e705aa 0xb5629a8ac10d52 0x10f41b782bf11c5 0x1aa43df862b11c2) (w 0xafe2ed85df1582 0x5ea173c5790ded 0x1d7439b430d8bca 0x1ac08b81aa864b))) (q (q (w 0x9dc0bd85e30b3a 0x18141128a2504c6 0x1efc127417b8e02 0x3ee07380fa849f) (w 0x7ba13bc3f10791 0xb540ff83331116 0x1ae424a827285ab 0x5bc29a862d0e4e)) (q (w 0x17d437b81e103da 0x1f6c0e441ed8e02 0x1c0c37d86c705aa 0xc92139c5350c62) (w 0x9cc073861103fe 0x1492139c5350b5e 0xc144b8420f841e 0x1dac35c4305886a)))) (q (q (q (w 0xca615f86fe864b 0x12120eec1dd10d9 0x132c22842d185a2 0x1d7c1a7841a865f) (w 0x48615b81208663 0xe6437b82b70531 0x1c3408d87b1068b 0x56c36a43498e3e)) (q (w 0x270c1b1434f8d9a 0x18c187830705aa 0x7243ec805f00d2 0xd5608d848f0156) (w 0x17c187830706e1 0xd661a4871c86af 0xd5438d82770e25 0x14d432982b70dee))) (q (q (w 0x72213bc3590692 0x1f64386811b06ae 0x9de1ac82770156 0x25c4369815b1411) (w 0xeac37e88d713c2 0x1f642d7863f04e6 0x123c13b80ab0a6a 0x2a1c2fd42738692)) (q (w 0x1e7c0b6422d845a 0x121c0048321034e 0xb5c26085d4834f 0x2c11b85ff058e) (w 0x21844bb8907034e 0x36436641a7890e 0x1ec41a4c15f04ef 0x18c35c85890e42)))))) (q (q (q (q (q (w 0xadc37b872503a2 0x69c12d848f0e1a 0xd920d3c27306b2 0xf620e8c3130402) (w 0xed421b816d13d6 0x6f40e882d7058e 0x227c0e1800b120e 0x5fc0b641d1890e)) (q (w 0x7442d983b5086e 0x6f40e1889f0016 0xc14390417f890e 0x215a0dec6fd0e56) (w 0x104414282c50592 0x1b540ad84530d9a 0x1f643e787bf0222 0x25c42e685cf0f52))) (q (q (w 0x23ec37e872b0e4a 0x5fc38681a7037a 0x161a0bfc27306b2 0x1cac39080e707e2) (w 0x5fc1b4838f0dfa 0x69c1ac870d0236 0x5fe0d3813d057a 0xd940b7805f1009)) (q (w 0x10bc34f41a78956 0x5fe0bf871e837b 0xb520e1ca770b41 0x72415b86f700d2) (w 0x74608d834b091e 0x18c402f802706c5 0x9e08d85350392 0x17c2100c15f0e41)))) (q (q (q (w 0x3dc0e4802700c6 0x39c3d840278e1a 0x3143be42738dfa 0x16640af87210fc6) (w 0x36406f86b90d9a 0x1ec4031806f00d2 0x1c3438f80f70392 0x1c34139817f0e4e)) (q (w 0x10fc2af40c58e3e 0x26740f780df86d6 0x175c30180710ca2 0x74a0bfc417063e) (w 0x2b0451883f90a96 0x1a7421587a3085e 0xe642eb81070ca2 0x9ce38e872b09ae))) (q (q (w 0x1bf41f880e700a5 0x314139805381ee 0x9ce28687210e56 0x12042a683a70e85) (w 0x644ce86630c36 0x194431687a308ee 0x11ac06885d70a6a 0x1c7409e86df0732)) (q (w 0x123c139830700a6 0x1c84395870d09ae 0x44c21e82ca80a7 0x34456082bf022e) (w 0x1c7409e86df0732 0x3dc14c831e84e7 0x104c02983f104e6 0x1c84395870d018a))))) (q (q (q (q (w 0xffc3f140538e3a 0x14e02982cb8e42 0x41f8873b14c9 0x14c00287210e56) (w 0x21e423442d5818a 0x39c04f81070b0e 0x1cac16a86fd07e2 0x314029831d0e42)) (q (w 0x231c20f859480a7 0x278a16ac487088e 0x111c26088f103ee 0x31c03f43059036) (w 0x1fe243856b0766 0x8c44fb83050579 0x256a063c07f090e 0x1f2118c81b0ce6))) (q (q (w 0x4f436f846b00ca 0x170a03ec71d00a6 0xc16217844b0fca 0x5ea18fc0b30d99) (w 0x180c20b811300e2 0x1f407b86fd01ce 0x1c74395870d091e 0x364084834e80fb)) (q (w 0x3dc386846b0242 0x2a0bdc71d00a6 0x165c36c8749030e 0x16541d183b704ae) (w 0x1bf403f80c701ce 0x14c03e848702f6 0x1a3203ec13d018a 0x269c00086fd01ce)))) (q (q (q (w 0x1f418e80050462 0x5fa029c0c500a6 0x17940be407d81ce 0x1a6a00bc193002e) (w 0x5ee45980c783de 0x44c3ca80171009 0x48436f846b022e 0x123c09e825b01ee)) (q (w 0x5e38085f50e3a 0x1e8c30d83f90d35 0x66412f412181be 0x179c52d854713a2) (w 0x152c325832d0242 0x1e8400b86fd044a 0x194434a869d0bb6 0x1cac392871d0bae))) (q (q (w 0x1c8424780530e1a 0xf8c1d1807882fb 0x2b0411581a70592 0x17d4328863f06d2) (w 0x175c29a808307e2 0x3dc4bb800b0e02 0x1c943868005091a 0xda40eb8a5c80f3)) (q (w 0xe343f183f110da 0x1c84395817d0e02 0x17c30b41878dfa 0x255c1b184270592) (w 0xb1418a8385089e 0x5f403c81868327 0x1c84029872b018a 0x17c2d5880480f3)))))))) (q (q (q (q (q (q (q (w 0xc1c1b2816f09c2 0x130417f838b0952 0x38c0a3417d85ae 0x137423e8520830f) (w 0x6cc32584fb0a92 0x69e14a86028333 0x7e16b838b003d 0x69a12fc3b30c5d)) (q (w 0x9ca14ac0e707e2 0x1e4062841307e2 0x3dc390872b0e1a 0xc1c11589a684e7) (w 0x11f429a81010ca6 0x9cc00280010f56 0x31403c80f7036e 0x14c392872b0e1a))) (q (q (w 0xa5c30140798e42 0x3742d3422b882e 0x484139c22b01c6 0x1c8414a872a852f) (w 0x31403c86fd052b 0x1c3400b872480f3 0x21dc1b8401780a6 0x1416283150822)) (q (w 0x78c2a5869506ee 0xfac39580f70bae 0xe3c47d881b0f5a 0x25dc03c80c5027a) (w 0xb1600b8053091a 0x6dc3f282170611 0x17d4386872503b2 0xadc39386f70e02)))) (q (q (q (w 0xb160298079058a 0x5f4080881b03e1 0x40db87ab08fa 0xadc37b870d0e4a) (w 0x5c002807900a6 0x1eaa0bec0c5058a 0x1c9c0db81f184aa 0x1c3439280f70002)) (q (w 0x5c002805302fa 0x18f200bc0c5058a 0x22c418f417d81ce 0xc9212ac1091272) (w 0x95436a815d01ce 0x1bf438e870d00f2 0x95600b85350b5e 0x18420bec17d0df9))) (q (q (w 0xb1638686d50212 0x198c21584830b89 0x8ae301822b020e 0x4b40b083150805) (w 0x24c3fa42d7800a 0x1eb416b86a70016 0x23ec15e881b031e 0x5f2049c005071e)) (q (w 0x39c23086d502b6 0x1bf43868079044a 0x11f444f417d802e 0x1a9c183800b109e) (w 0x41c16289bb0896 0x1bdc33a85af00be 0x290429a84170c06 0x39c04987270036))))) (q (q (q (q (w 0x1c3439286fd02fa 0x31409e8255000a 0x5e00b807900a6 0x1e624582b70469) (w 0x18741fc83fd03a5 0x175c34e84350fba 0x6cc27d84dc8127 0x5f604e8a1c818b)) (q (w 0x9fa0d9c44b001d 0xa3c0e786030386 0x1ba426d84d90092 0x70e12385db0d2e) (w 0x180c0b280d501a5 0x70c024828f039e 0x1a5c37484db09b2 0x17aa024c2470bb6))) (q (q (w 0x6b438f80f90846 0x13a42758307063a 0x34e29a86310e1a 0xe8c14681bd0851) (w 0x1a2c2a587430a66 0x201a06ac1070bb6 0x10842ad842f051a 0x9b20dec1070a96)) (q (w 0x1c7409085a7001a 0x3540de84f101a6 0x1c3424581170226 0x175c34e86510e56) (w 0x35600b85db0d16 0xfc438e804d0d35 0x2f411286fd00f2 0x152c38687430a66)))) (q (q (q (w 0x176c34585d70ca2 0xfc42a2404d8022 0x10fc21e82ab0cfa 0x1c34210855b0aa6) (w 0x175c34e86950a96 0x1ac11485a680f3 0x6b438e85eb0242 0x1e427884eb01a6)) (q (w 0x180c0a28011009a 0x122c049871f01aa 0x1cac2a587230e1a 0x14d42d785d70ca2) (w 0x13628684d7002e 0x56c1d182bb0d99 0x42418286d50852 0x1cac386810701f2))) (q (q (w 0x14d431f85d70d3a 0x56c41f86cc8127 0x1c3438f852d0daa 0x16c431885d70d3a) (w 0x34e29a85af0e02 0x57429287e50fa1 0x1bdc35c839d0426 0x4f438e86df1162)) (q (w 0xe3c50240d5828a 0x51402f80d301aa 0x152c02687210126 0x16bc2eb869d0e56) (w 0x1a54307404d8a6a 0x5c39187270bae 0xc6a049c72b0a96 0x6f427e84ff04f6)))))) (q (q (q (q (q (w 0x1c3407c81090daa 0x176c34585d70d3a 0x1c7c296867681a7 0x18c42eb869d0e1a) (w 0x35629a87010b62 0x1c74059c8b10165 0x23541c18a04837b 0x17c36680d5037a)) (q (w 0x34c301814501ea 0x1dfc23880930e42 0x1c8c245804d0e4e 0x175c34a872b0a96) (w 0x13600b85350b5e 0x11bc2a2843d0cf9 0x1c8c03c84f907e2 0x152c32586950ca2))) (q (q (w 0x1c3411085d70d3a 0x1a7c1e0844480f3 0x24e08d8109051a 0x1ae415b8a3d0ded) (w 0x1c7c08886d502ba 0x3da069c7250e1a 0x9940a2813d0dbe 0x1c042d8863101a6)) (q (w 0x24c0a2805f0e42 0x99c392874b00f2 0x1c8c2ed86970d2a 0x13413787570e86) (w 0x1cac2eb869d0a96 0x5c29a85af0e1a 0x11c4279804880f3 0x1c9403c872703b2)))) (q (q (q (w 0x1a543c3804d0eae 0x1c8c38685d70156 0x126395854b002e 0x157c23782ed03a5) (w 0x1e62d98364809b 0x23e047813f0181 0x9ac21783690cf5 0x342d340938c42)) (q (w 0xdc2069c4910242 0x3561c789d709a6 0x285a02cc0590c21 0x41c04f411b80be) (w 0x18c4198409f8286 0x6f638e81c90a6a 0x10d405a895d0c31 0x1c7c2c4870c8387))) (q (q (w 0x1eb4201827683a7 0xdc4183841b085e 0x72429a805f0c62 0x3e438f870d0f62) (w 0x74c3908359009e 0xff41fc831083b3 0x10d430e8859110a 0x3e439587210666)) (q (w 0x1c7c0e4872709ae 0x18c42eb86510e1a 0x1b520ecc1d90a6a 0x1c7c386833f00ca) (w 0x1c3402487b103b2 0xd2423140658e3e 0x1c3438f87b1027a 0x164c050830883b3))))) (q (q (q (q (w 0x44427986810daa 0x76406a8727095e 0x18c42d881d30e42 0x1c0402f867f0d3a) (w 0x1c940e485d70a6a 0x1cac386871f00ca 0x34a032c0170e46 0x194438681170226)) (q (w 0xa5c37e40d38bae 0x51437b806b056e 0x19442d780d30732 0x1cac38685d70a6a) (w 0x1c7439080d3802e 0xc740a0859a8223 0xe8c1a841418046 0xe8453287810002))) (q (q (w 0xb240a085b3070e 0x285c2fe8a05020e 0x8c09e8005063a 0x19400b80490222) (w 0x279406c82568223 0x56c21486cd0746 0x41c08486d50896 0xc1c04742138e1a)) (q (w 0x42436a844b0856 0x104c386808f820e 0x8841a286028443 0x5c39180490e3a) (w 0x1ed2110c11100ca 0x8c1a58a050282 0x4f408882210283 0x4460328049002e)))) (q (q (q (w 0x88637e87ab0001 0x141f881a701ce 0x19439580d30e3a 0x44400b84890092) (w 0x10a422586d481a7 0x23a114c1070212 0x36436680b30826 0x1c8c386871d0182)) (q (w 0x23e29a85af0826 0x1b541d182bb0635 0x2ce39081090452 0x1405986110441) (w 0x18fc0698721011e 0x44424485350b5e 0x124386872b00ca 0x7dc10c4017802e))) (q (q (w 0x12609d88510fde 0x1443b8888f10b5 0x196264848703aa 0x15ca047c04b0299) (w 0x252059c4cd050e 0x1f7438840958a76 0x1c6038818681a7 0x14d431682fd082d)) (q (w 0x98c0ca830c81b3 0x4261128a250226 0x75c20b87290d51 0x27e3b3809e8223) (w 0x20320a6c16f0581 0xfc404f41878746 0x4aa04fc31d0126 0x4220ebc4c1099e))))))) (q (q (q (q (q (q (w 0x185424041f7822e 0x7cc3e087808443 0xc7417f80210d42 0x2034092808c848f) (w 0x5c41d183af0492 0x3ec29b853302ea 0x176c2c187a10d16 0x2da046c0e7044a)) (q (w 0x198c3f440b78876 0x44c4ce81af0b4a 0xf1c48480670526 0x16c42ed868b044a) (w 0x75a092c1750e02 0x239c16341d7890e 0x3ea124c48700fe 0xde4125425582ee))) (q (q (w 0xc1c215842f0ebe 0x1e1c2eb869d09be 0x1da132c4f30156 0x16f450e88850802) (w 0x271203bc59f0b4e 0x8b40a2426b82ee 0x180c2d780bb0486 0x76e29a81db0d76)) (q (w 0x3ba116c3c11581 0x2002077c3a3085e 0x98c0378227043e 0x9b62ed87a1082e) (w 0x9de25985f901ce 0x98c1308241045d 0x8be01f817700de 0x1140e685a50111)))) (q (q (q (w 0x38c09f87bd0f06 0x11c1e8404581ba 0x51a023c06b028a 0xe343028143045e) (w 0x1b5c0658aac80d7 0x14d42d7813d0c06 0x14d432986208113 0x1be405087bc8197)) (q (w 0x27c438c40a1836e 0x23a09ec7110d6e 0xfac3e6814386d2 0x51e3818ac10ebe) (w 0xdcc44282cf06a5 0x19c20e6c3ef07da 0x49e00481270646 0xb44074830104ad))) (q (q (w 0xb3c54c806d01c2 0x1c0430284d702ee 0x402117c5db0d2e 0xd3416786610906) (w 0xfc431082bf14a2 0x14d432987a30106 0x13cc22087a48107 0xc74002812c84f7)) (q (w 0x11ec265884c825b 0x9fe1c7864f005a 0x4b618e82310259 0x25a0c5c1e30315) (w 0x78c0e3409783c6 0x8660f18218838f 0x188a146c1e30579 0x78c32a429783c6))))) (q (q (q (q (w 0xaee0f18900856f 0x270215ec1e31291 0x78c2cb42bf83c6 0xb462a886f68583) (w 0x1eda11ac1e30469 0x78c50742d783c6 0xbf61cd86f685db 0xca0c7c18f0ded)) (q (w 0x78c078403383c6 0x84610886f681e3 0x58a154c1e30551 0x78c0f6416383c6) (w 0x83e10786f683db 0x252095c1e30255 0x78c079409583c6 0x75e0f181d681e7))) (q (q (w 0xa4a0f1c9750ded 0x9d40c881af0556 0x1de430285b10d16 0x64611287010bb6) (w 0xaac0cc821b0c01 0x7e499801e8333 0xbfe23e8aaf090d 0x27da0a6c2c90299)) (q (w 0x5c37243058822 0x277a188c82d061b 0x175c32883f10126 0x12dc52c40938e42) (w 0xb4c008849b0f7a 0x98405d821d0b4e 0x1a5c380860504ba 0x87603681770bb6)))) (q (q (q (w 0xa4c03982230b4d 0x296c0d782ab0f7a 0x484188806d043a 0x175c38086510b62) (w 0x1c8c39080930e3a 0x982049c72b0e1a 0x1c04302825b01fa 0x96c39181770faa)) (q (w 0x24e188830d0126 0x21b4083811b01f1 0xa3208dc6e50c22 0x8bc38e412184b6) (w 0x6ea0d7c70d0e46 0x10400881cf05b2 0x1e2c4e8825d04c2 0x1f7a008c1770f06))) (q (q (w 0xe8c114404182ee 0x39c308825701f2 0x8763868701071a 0x3ec308801314fd) (w 0x894324422990da 0x1c041c6811a845f 0x10f413982cc8237 0x37c44280470fba)) (q (w 0x1b9408d871d07fe 0x135c39187210e4e 0x1c041c685d70ca2 0xa4e38685350c5a) (w 0xc740c288c7001d 0xaae55886d4830b 0x1c7c29682cd93e2 0x20b414942d98e4e)))))) (q (q (q (q (q (w 0x122c11a82d8862b 0x175c34e86510e1a 0x14d431887010b62 0x16343ee81cc85b3) (w 0x1c8c393871d07fe 0x14d431685d70ca2 0xc54390829305b2 0x57402b41cd89ae)) (q (w 0x160436a811b0e3a 0x1c3411281cd0dca 0x16c439384650c5a 0xc5641682d98e02) (w 0xc6e38f865d1431 0x1c8c0bb80fd04c5 0x96c386822505b2 0xc543808605039a))) (q (q (w 0x1c8c12a86e4839b 0x10ac02f80ee84ab 0x3be18e8a17101a 0xb6614981cd0281) (w 0xb6414c82130c05 0x84e372829304b6 0x11d419f86770d99 0xa4c16cc46d0e3e)) (q (w 0x1b94109870d039a 0x17b2149c82d0427 0x11f439180230a02 0x176c34b81cd046a) (w 0x7340d743158526 0x126a18ac3150526 0x21412582c90a1e 0x1ae41b4837f06f2)))) (q (q (q (w 0x5dc4f887dd086a 0x1c8c39389df0e3e 0x1a5c2eb869d0ca2 0x1f7438f40858bb6) (w 0xc54042824b87fe 0x24c2b182930e42 0x9aa042c213039a 0xcfc50c426b88fa)) (q (w 0x21438683150e3e 0x1b52042c1cd0426 0x14b407a81cd9576 0x277c38f89d104c6) (w 0x46c416823502ee 0x1c343918721044a 0x16c430285d70d3a 0x122c29a86310e02))) (q (q (w 0x184408380ee81eb 0x8d4135883a8427 0x2142ed86970dea 0x11f4020426b8126) (w 0x15242b8824d095a 0x10d41f583ed009a 0x1c84135871f13be 0x194428684d70e46)) (q (w 0x46c41685d70d3a 0x96c049808501ea 0xc5c16885248083 0x83a026c503070a) (w 0x106438f40f58a0a 0x83e37280e70e42 0x1b3404d83f308b1 0xcd20a7c6d5029e))))) (q (q (q (q (w 0xe3c173802d03ea 0x39c2d780c883eb 0x17dc33386e50c1a 0x262c22987e50e1a) (w 0x7d41c7804d0812 0x24c04280410916 0xcbc06740c9905a 0x3d40b6416182c2)) (q (w 0x20b40c781610862 0xb9c20487ad0192 0xe3c049825b009a 0xf1a026c0850082) (w 0x54c3f2870d0606 0x122c11a80c98236 0x21aa07ac041009a 0xb8c2ab8529000e))) (q (q (w 0x54c4d5836508aa 0xa343d688ef0296 0x13407a804f0812 0x21412d8041071e) (w 0x1f437240418126 0x1c34026c7210e3a 0x3e421a81bc80fb 0x1c3439086e50e3e)) (q (w 0x20b4020807c810b 0x3a42d380c68127 0x1b413180df01c2 0x1c8438e822502ee) (w 0x175c328870d0e46 0x24c02087010c0a 0x31c02081ae818f 0x20b437240938126)))) (q (q (q (w 0x2794049821d018f 0x3f412a40f58082 0x96c391817704c6 0x89438086050126) (w 0x3d2049c0f50e1a 0x1060208093035e 0x24e0208053018d 0x91207ac231001d)) (q (w 0x152c0c840fd8b0a 0x24c24784d707e2 0x1c84020872b0e1a 0x1b9407e872a8127) (w 0x1c34112804100a6 0x4744a940938126 0x24604882d681fb 0x3a6074817504c5))) (q (q (w 0x1c844ef80f30595 0x1b94416872107e2 0x1cac02080530126 0x277c0eb82488297) (w 0x7f20b0c72107e2 0xedc15d81690476 0x1fc12485950982 0x14c372882d090e)) (q (w 0x1b940b0882c82d3 0x104049814b00a6 0x11ea0a5c72b04b6 0xb6c0c185d51416) (w 0xc6439e82c711e2 0xb5419382bd0016 0x1fc0b48595076e 0x20b40a5802901e6))))))))) (q (q (q (q (q (q (q (q (w 0x10424380530dca 0x1f12029c09304b6 0x223a049c16f095a 0x1c7a079c4c7121a) (w 0x52e020870d05fe 0xf6c416818500f9 0x91c09841618a16 0x1e9c020805302c2)) (q (w 0x41c1d1842c8263 0x1a2c11284070a6e 0x84c37141618bb6 0x6b40b0882d0e26) (w 0x1c041c6831d09da 0x6b4273816082d3 0x71c276416188fa 0x23aa0c1c005063a))) (q (q (w 0x1c9c38e874d07ba 0x18b42eb86510e42 0x1a2c11285370a6a 0x20b403e418f8bb6) (w 0x4c4285847d02d2 0xc1c0c7870c80fb 0x60c09381c709da 0x142c23e807d051a)) (q (w 0xe7a03ec25b0262 0x22bc4f9865b0406 0x1f043038424824f 0xbf402483de82d3) (w 0x5a431a83970e9e 0x91c25f812709c6 0x196c058839e8093 0x1f412388af13e6)))) (q (q (q (w 0x19c2058c04100a6 0x115c0c58137000e 0x1d3c1e983df0fde 0x138c0b48635072e) (w 0x1f425f80490162 0x4c4020805304b6 0x13b40b0870c8093 0x1f602483190262)) (q (w 0x1a2c29b82250e19 0x1f449d83a30bb6 0x126024813108fa 0xb3203ec24b0e41) (w 0x16c4393871f0cba 0x8942eb87010ca2 0x2c6390811b0e1a 0x33a093c04900fa))) (q (q (w 0x12c553816d050e 0x1f7430e836907d6 0x96c25f87210e3e 0x49c02480530082) (w 0xec08f86d48093 0x1c84063822501de 0xc740f1800b0e1a 0x53a025c0050082)) (q (w 0x10d410783ab016e 0x1c34390871f044a 0x61a025c04b04b6 0x1b9429b8091119e) (w 0x11f42ed808d0d16 0x2c43868225046a 0x10d42dc404b8096 0x1f84390871f0296))))) (q (q (q (q (w 0x91c09d850506d2 0x104029825b0096 0xba4474404b8092 0x9ca046c6250c36) (w 0x18b4380838d008e 0xfbc11040478a6a 0x47421483a30a6e 0x10fc04680470dca)) (q (w 0xf0c316868b085e 0x14d42ed875f0daa 0x1c741ff82590b1a 0x123c26b87210e4e) (w 0x10438682250826 0x1f6025807d0096 0x15a42a1810314d9 0x4ec0c682150062))) (q (q (w 0x96c025807d097e 0x59c0b5804100a6 0xa3c09240318092 0x1da407d86490356) (w 0x89437286df01ce 0x78a024c7010c0a 0x10ac0078149051a 0xc4064831d0462)) (q (w 0x1842025c25b0082 0x1c402480e703ee 0x1b94380838d0c0a 0x104247870d0e3a) (w 0x131440d40498096 0x14cc1d188230852 0x169433084810a6e 0x41c40b840901d2)))) (q (q (q (w 0x1b5401c8067021a 0x135c12d81530fca 0x8940188041091e 0x1c042d886050e1a) (w 0xc6c02985db0d16 0x89438085b1105a 0xc602480310e1a 0x70c1c080870d71)) (q (w 0x1c84393871f016a 0x1c840bf871c8073 0x1b94073811b0e1a 0x1b541c08ab08093) (w 0x1c9c38f833f0fba 0x1c843868487030a 0x12e02480310082 0xffc12c829b0399))) (q (q (w 0x175c32887270e3a 0x126024804b0e42 0x1b940ad80e70111 0xadc067882d02be) (w 0xc6439e82c7098a 0x1fc0c280f30c6e 0x14c24380490052 0x126018825b0082)) (q (w 0x241298033058d 0xb1c17a808e8013 0x17540ea855700a2 0x12425f84c9049a) (w 0x1040298031090e 0x47c216403184b6 0xec42786d5060e 0x1c8406387250eae)))))) (q (q (q (q (q (w 0x2c39387571392 0x89400280ab0f0e 0x1682019c5db0d16 0x1924535854f032a) (w 0x1d2c062861101f6 0x96c06387250eae 0x1e1c3808605071a 0xca01dc2250156)) (q (w 0xc4386803b001a 0x11c0be8884801b 0x1c74372872509e6 0x194439187210e4e) (w 0x3438685d70cfe 0x21c4ae400d8062 0x1c4c09e80d3109e 0x19441a387170e32))) (q (q (w 0xc405587870bae 0x1a2c3054033801a 0x894018803b8bb6 0x340428033001a) (w 0xbcc213400d905a 0xc1c36a83a30896 0x1d5c42785810a6e 0x16c439380c70e4a)) (q (w 0x1e1c2ed868b0e02 0x89400680310156 0x89401d400d8e1a 0x363868031001a) (w 0x1f2437c851113f5 0x1c8c39387250eae 0x1c042fa870d04b6 0x2ac3c385db0d2e)))) (q (q (q (w 0x422006c00d0062 0x21b430881170026 0x123c37280fb01ce 0x1c04302838d001a) (w 0xa34006c82d0e1a 0xe0400e401384b6 0x544019c7270d72 0x4c2eb867f0e42)) (q (w 0x89438085b10146 0x34018870d0e4a 0x1c042d880a302a6 0x8940098031001a) (w 0xf142aa400d8e1a 0xfea009c58f1582 0x1a040da84df060e 0x1c8c39584af09e6))) (q (q (w 0x1a5c38085f50cfe 0x1c9c05587870bb6 0xc42eb8725036e 0x12e201dc3110e1a) (w 0xec247872b0332 0x1a743c387270e4a 0xc442eb80ab0cfe 0xee018870d001a)) (q (w 0xe638680e70071 0x99403b82910479 0x41c089803f07de 0x39c308886d0222) (w 0x158c386800d0072 0x1c8439287270076 0x18141c685d70ca2 0x186a01cc0310e02))))) (q (q (q (q (w 0x37c023843d05e2 0x1c742c688850cb2 0x1c94393870d0072 0x175c33f86510e42) (w 0x33201cc0c70062 0x155c22684050766 0x29443478012807f 0x82c10481650bb2)) (q (w 0x16c402a809d054e 0x175c3808a450cfe 0xec2b1800d0e46 0x6dc39384f30e42) (w 0xc4392870d0072 0x1c7c17280fc8083 0x1a3c009843514a2 0x198430986d5060e))) (q (q (w 0x120c13d82a709be 0x1a742d887870dca 0x1c04055801b148a 0x123c0db84f30bae) (w 0x158c386800d0082 0xc439287270076 0xfd2009c0390e42 0x534142401b807e)) (q (w 0x1c041c682c48073 0x11b402e879d0077 0xfac099403f8026 0xe8c02b83e50e3a) (w 0x112c2b5842902ba 0x11d4301871f020e 0x34372803b01ce 0x18fc31680130e1a)))) (q (q (q (w 0x1b3401884890a6a 0x4ca020c03f105a 0x10ac38e83b31452 0x41c225822b0852) (w 0x39c23a86030e3e 0x1c94393870d0076 0x2ac3c38013001a 0xfc06386cd0062)) (q (w 0x361888041091e 0x43c3fe403b8242 0x145c177837d00c2 0x156411184430f2a) (w 0x78400e86b90d76 0x55c3f280a30daa 0x19fc01d801302a6 0x16c42fa85d70d3a))) (q (q (w 0x1c94279870d0e02 0x36018800d0e4e 0x233c00583b70851 0x1b52009c9db000a) (w 0x18144e88153054a 0x23b425e401d8e02 0x8bc37482288077 0x1d5c372854f018a)) (q (w 0xe34392826f0e46 0x1e1c34b87010c0a 0x20b42ed82250156 0x27ea01fc0310e1a) (w 0x9bc3ab86010afa 0x89405587870e4a 0xfe018803f0e1a 0xd8c164892512d1))))))) (q (q (q (q (q (q (w 0x25aa020c5b300f2 0x41c2b586d50326 0x39c308871f149a 0x1b9400b804d0b12) (w 0xfc244800d0e42 0x1c340188701071a 0x1c3413f82d8808f 0xfc00b8031001a)) (q (w 0x104c07380c08093 0x1b94024871d03b2 0x11e023803f0e46 0x7040e64049905a) (w 0x18142eb86510672 0x1243918701008e 0xaaa025c72b0e42 0x1c7c3ee87f70142))) (q (q (w 0x128403980ae80a3 0x684020871d00da 0x1a74244819901c2 0x176c34b86050bae) (w 0x17d437c80ab0f0e 0x1c042d882a702ee 0x1c940db87bd00be 0x12401887230e1a)) (q (w 0x14401fc03f001a 0x11c2d887210096 0x12438687250e46 0x12e01887010bea) (w 0x1aea028c1571549 0x54c01f87e50606 0x17c025805101aa 0x1c9439181b70f7a)))) (q (q (q (w 0x1243868031001a 0x16cc082403f808e 0xbbc25d40478342 0x19bc1f88a330a8a) (w 0x152c53d864b0b52 0x123c006850d044a 0x175c34e8695007e 0x16c40db82a70c0a)) (q (w 0x4a024c70d0e02 0x277c519842f06d2 0x12e01f83f10196 0x24b40db84130105) (w 0x1c34024804b0e3a 0x204c0ad80a28093 0xc412d801d044a 0x7600b86e50e1a))) (q (q (w 0x1aec181881b0025 0x1c341c781530fca 0x34018803f11f6 0x16c40d83048027) (w 0x54c075404b82aa 0x4c38e804b0e3e 0x12439088fb003a 0xfc38686e50e56)) (q (w 0x1c9438085b1002e 0x4e1888031001a 0x181413c803901b5 0x5e29a863f0e02) (w 0x22bc4b486470e39 0x1aa435c836906ea 0xfac1ea820303f2 0x9c45538a6d0172))))) (q (q (q (q (w 0x12344ec816f13a2 0x1c0430284bf04b6 0x1aa42e3855a803b 0x21444f9836909e2) (w 0x103a01cc5d70d3a 0x2cc4ef839704be 0x5b41f58933099a 0xe417d832b0422)) (q (w 0x1c8438085b1097e 0x9c41f58aa68073 0x13407380590222 0x7401c882d0dca) (w 0x18141c6803f0026 0xc4006870d0e02 0x1ac404d401d8e42 0x5bc4e8826304e2))) (q (q (w 0x96c246822513b2 0xb2445c82608073 0x26c53683e704e2 0x5b41f5840b099a) (w 0x16b4284832b0422 0x12fc12d801d0072 0x1c04302803f0026 0x3438685350c7e)) (q (w 0x15fc3af401d8062 0x10c0b88175074a 0x814390879503d2 0x22bc4f983690f8e) (w 0x3144fd810109e2 0xbb40db847d091a 0x17d42d88787003a 0x1c3439287010156)))) (q (q (q (w 0xfc018800d04b6 0x4e37e800d8026 0x4a00ec1d30e41 0xed4134403181ee) (w 0x4c15c830c8073 0x1261468030807f 0x8d4025c01d0dc9 0xd8a026c0310916)) (q (w 0x47c22b83410046 0x8dc1db8039101a 0x1418e800f0016 0x134025803f01ca) (w 0x74438f40398092 0x12438686e50e42 0x20ec24f8738809b 0x2b043af83eb06d2))) (q (q (w 0x8d4007842f0e42 0xfc02480e50062 0x13401c400f8072 0xc84005400f801e) (w 0x242c3b180090d12 0xe400784871126 0xfc02480e50062 0x1f64296830a8013)) (q (w 0x2ac34e85b100c6 0x1c7c2eb87010392 0x8d438680310dca 0x3e00480310916) (w 0xe600781410011 0x72419f80630615 0x1b9438f870d0062 0x3e01c800f0012)))))) (q (q (q (q (q (w 0x12437280270e3d 0x9c0d9812c804f 0x3c004804901ca 0x39418e80f4804f) (w 0x9c01440398092 0x26004800f0072 0x1c8c392807b0bf1 0x3e39380310012)) (q (w 0x39400287ab0015 0x3e40ed40278912 0xc4006870d0e4a 0x2402480270073) (w 0x3e372800f004f 0x1b5418388fd134d 0x4279827b09be 0x1234026890b000a))) (q (q (w 0x1c9c386800f0092 0x1e1c390807b0e4a 0xc400480ab0f9e 0x7c40054001807e) (w 0x3940008039000a 0x1ec39287270092 0x637280310012 0x5743f281970da9)) (q (w 0x1c3403d82170d72 0x1c9c01887010bea 0x637280010012 0x122c01882350039) (w 0xe4c04b859a8013 0x8140f5400f81ca 0x3c31d852500be 0xac26c830709e2)))) (q (q (q (w 0x17d400287230eae 0x6dc2ed86970e02 0x4024870d0e4a 0x2600e80310012) (w 0x18c1028a3f0d71 0x1c9403d88050ee6 0x5bc38085f50062 0x12fc386848d13b2)) (q (w 0x24123800f807e 0x22a00ec03f0002 0x1363898a390d96 0x1341a583550e3d) (w 0x124018801d1112 0x3c01f80010012 0x4ba004c0010012 0xfc37a81f3063a))) (q (q (w 0x13c02580010092 0x11a007c0090002 0x2400780390912 0xa5a007c03f0002) (w 0x24ec457401d8152 0x15042ab896b0b66 0x140058237076e 0x74024803901ca)) (q (w 0xc401f8001001e 0x25a41b140098012 0x2600486e4801f 0xe3c327898b0059) (w 0xdc40568218805b 0x21444b4848d0352 0xe625f82df0272 0xbda016c38f005a))))) (q (q (q (q (w 0x8420487ad085e 0x1240008009005a 0xdc2010c031007e 0x3e4183814500be) (w 0xc4392807b0056 0x2401685350b5e 0x8401f80490002 0xc402480390062)) (q (w 0x4004838f007e 0x252013c0270043 0x6044c0809701da 0x5b405688610506) (w 0x1724204833d0c8e 0x22bc42885d30502 0x9c25f82df011e 0xc402480e50042))) (q (q (w 0x4004838f007e 0x3441540018dca 0x1b92000c0010013 0x436f871d01b2) (w 0xae401887270e42 0x1b52006c00d0dfa 0x1c3437286df01fe 0x5740f640218002)) (q (w 0x3438e86df0042 0x401885350b5e 0x1572006c0130572 0xdbc0f7861b045a) (w 0x18fc08b87851166 0xe64068838d0c56 0x1c8c38085df0a6a 0x1c3438e87210dbe)))) (q (q (q (w 0x1b7c13e40218002 0xc4010815b0002 0x16bc00084668043 0xc401080278a6a) (w 0x194c0bd40218dca 0x14d406881170b5e 0x1b7c000871d0732 0x4018870d0e42)) (q (w 0x172401380308003 0x8425f80010026 0x24372830d001a 0x2004c28b0003) (w 0x8e4000400d8466 0x8609180008027 0x6ea013c2a10001 0xac4000402b8012))) (q (q (w 0xc61de8000805b 0x201cc2b50001 0xa7c000403f853a 0x1263428000808f) (w 0x2025c6270001 0x242d1404d838a 0x1460df8000809f 0x2001c0090005)) (q (w 0x240224001841a 0x26004806a808b 0x2ec05e851b0a6d 0x1ddc298405381ba) (w 0xc3c55440558a36 0x15e29a86030c62 0x11fc007808106c9 0x16e2ab87b880b3)))))))) (q (q (q (q (q (w 0x159c3e683ab014d 0x17629a863f0346 0x18637e86af0e3d 0x19e29a8683028d) (w 0x1b7c4f280990dc9 0x105c022814480d7 0x87c53e8056808b 0x1dcc105820902ca)) (q (w 0x176c3d085df0f5e 0x72c015405782ee 0x2a1c2f48057035a 0x1c7c465830704a2) (w 0x1b7c03481850eb6 0xa2402286b900be 0x16bc26b848b0e46 0xae37286fd0a6a))) (q (q (w 0x1c943e4817704ed 0x1bf42ef877b0e46 0xc4393802b0dca 0x14d42d780448057) (w 0x1ae41f88200808b 0x39c521824f1026 0x176c3d086df142e 0x114031805f02ee)) (q (w 0x1c8c395803109ae 0x97202bc6fd0dca 0x592036c21f04ea 0x6c423f85a502e6) (w 0x11402980e30372 0x177c3bd84170f7a 0x1e840bb806d0d16 0x169c54b40718bb6)))) (q (q (q (w 0x14c071819d0372 0x1a2c20b87830f7a 0x1dec0bb84990bb6 0xe4c3c740538bbe) (w 0x1b7c35c864300e7 0x5dc038805f00c6 0x1c601887230e56 0xab427d80430ffd)) (q (w 0x10e3de84d90202 0x159429383690675 0x1b9c13082051516 0x5416980190f06) (w 0x12b411380431002 0x5cc2f6853300da 0x1bbc3f58177142a 0x1c437688030de6))) (q (q (w 0x1a2c3d085df0ef6 0x4d200ac0310bb6 0x90c34f855b066e 0x1cfa036c0c30006) (w 0xbe403681790032 0x14d42d78417028a 0x176c34585330d3a 0x1a542ef877b04ce)) (q (w 0x287434f40198bae 0xc2d387030486 0x1bc0348a1101aa 0x99c061801900be) (w 0x1c2c3bb87070a66 0x1c1437080550a36 0x1a543bd868b002a 0x15c2eb85df0bb6))))) (q (q (q (w 0x98a001c02b0062 0x176c3d0817701ce 0x67c52140198062 0x1560bb84990f12) (w 0xda450683930d79 0x17c0188a1706ca 0x95c16486df00af 0x2a1c33680550a5e)) (q (w 0x14d432985630a1a 0x89c26b804500c6 0x177c3bd80e70032 0x1b601885db0f42) (w 0x18c3988a9d0d81 0x5b420e807180ea 0xc028803100da 0x1b6372848b0056))) (w 0x14e022847f00a5 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,9150620988540395405427),(2,14698537099),(4,130870426294833415283007510),(6,12148170866),(7,8892384613398117736590),(8,51513710409124042249651836107134205999),(9,98415552807026),(10,614091105900292552234269302839),(11,1040398040282095641),(12,56628540227615),(13,5050891985803742064346595903783026),(14,75264524660127114046881839),(15,8892384612848294764726),(16,14698127515),(17,129207314276466),(18,8265123192968470323222),(19,103366039781530),(20,1058472921126355058),(21,1080990366621220979),(22,183),(23,3357676757270204243997),(24,46),(25,13577884581332817551407),(26,1121523315909451977),(27,1657454962584191024),(28,159),(29,36271907132028932963270696),(30,1008893188419223582),(31,1466523),(32,886437914542995161661605470246),(33,19109822912281025206472545021433544722),(34,3911173644627768238094),(35,1400987),(36,120410080436338),(37,120960977100914),(38,129207784521867),(39,4206091864026900660242),(40,132506923581613),(41,318542514434572906367846973927594685358094),(42,59822521680518417842741897293593960479),(43,7140004938616353288727511571759119),(44,7261699395936068790379283141714023),(45,75264487744112722557075570),(46,614085967375047193722431782943),(48,1288149352409456669),(50,75264524660127114785833074),(51,596756922666597100168614764570),(53,8486430115495794065455),(54,581901338414182148015091769399),(56,616566985831014596629206654991),(57,1085481319381712967),(73,1058472913676345383),(79,71032472508575398626582550),(82,1035941174596657182),(85,416),(108,508960089508667406),(119,71032472508593540568637471),(120,11142482000992471924750),(121,1121523315976552617),(138,50029859618835),(148,15100682268),(149,71032952232041246001872943),(161,9187564043225642451025),(177,594280740356571460154268844079),(194,1080993118353580239),(196,1058466323184050376),(201,596753295262052564210056355871),(205,10588678822130062974990),(208,1121520566727778418),(211,986341650613919766),(235,72846451641938078321229871),(238,252231818252902414),(240,131951059410991),(247,224306882355276),(253,508960090313973785),(255,34760380886610822390079510),(265,86446867058562753838374943),(296,50032745373715),(299,5503500310),(310,2332742040212813377453618920415254),(330,1117015867587485727),(332,12214067223),(340,75264524660127114852188207),(345,15089648338520537948170),(351,8523413684433464639535),(352,113260301246486),(368,3691241498),(374,75264524655623515695136815),(377,10402324511),(384,886458763679755531976452726806),(388,15100780560),(393,1058472919313989746),(404,510086306516663686339450421302),(440,1085491219147604110),(451,116562259992721),(454,3547423),(458,62129588371516),(473,120410819158130),(496,23878314304437908421132305),(500,188021991850006),(522,53332421107737),(523,2080555022),(526,3691241486),(564,396355253806817306),(565,43433863667734),(572,1771099121151404851217),(579,129208120270962),(581,15436898419),(582,15705333875),(609,1008926173902274590),(651,1657386792527921200),(661,14020043469356679004211),(666,428),(685,208914994790460),(691,1117015867520663641),(693,1017933926604423282),(701,64328745885776),(711,63779258589276),(723,224851335921670),(727,3514655),(731,9187564043225643262066),(746,1058473471284658290),(747,413),(749,420),(751,424),(758,13208332681418425950255),(767,124259109585010),(769,2080587798),(770,3547447),(772,1612416773058781222),(782,6510305368),(783,30830486416546749686562822),(795,9187537018878160076914),(809,3514721),(826,3481963),(837,3449203),(868,100066162573335),(879,113260301246479),(884,1612345298024603689),(890,75264524660120517112094834),(896,432),(929,63779392733266),(930,8855473083357954695207),(931,13577312602188029493265),(943,6510313552),(946,1017933374499733618),(950,1013430326574817395),(953,26391433527334),(957,3481959),(961,463901001410535438),(963,3416427),(971,1013423728900579470),(976,3449143),(982,1085491220020134095),(983,3481903),(985,123709286916303),(990,463901001343385614),(998,1117015865104736310),(1006,6510305360),(1013,8633787858466026315806),(1017,3481969),(1024,32340684347767820887670790),(1037,123709890977992),(1078,157233854013454),(1085,114363102478471),(1110,8670983144970466771151),(1128,120960977616923),(1139,1085496717980950733),(1149,1085496168560730313),(1155,1085496717980852429),(1159,136903761952921),(1167,8120967259),(1183,986403230916870298),(1194,1666395090622799925),(1201,2434178864865948489930935166894132),(1242,1040448076048335047),(1245,986402131404865678),(1259,1085496166949920910),(1266,15436726343),(1268,130304208887976),(1276,10469777501),(1282,1058466322915647630),(1286,8892344068353730928655),(1290,108203104088588605979025455),(1291,1058466322848104590),(1309,69520835506141542702506006),(1311,1085495067438088337),(1317,1288072927291629590),(1331,1058466322915647623),(1345,299598718729367594470465421318),(1347,1823983689688825871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x14bc361807304ad 0x2a1c336805508fe 0x14340738019044e 0x1e842ef877b0ac6) (w 0xc4031805f0bb6 0x1ba4400804280e7 0x98413180bf0482 0x1ccc23f80e70c06)) (q (w 0x14c037807500e6 0x1dec2b1850d02ee 0xc42ed87a10bbe 0x400382e28087) (w 0xd9429281df13d2 0x5b44eb8393042a 0x18c03887310d82 0x10c20e805f00ea))) (q (q (w 0x6c401d40018062 0xee3c187bd033a 0x15ec21483a30e85 0x1bac01e84db089a) (w 0xda450683070986 0x1dec020805906ce 0x1bbc01885df0cea 0x29402f86ed0fd6)) (q (w 0xb2417589550076 0x1fac0bb8a150bda 0x1a2c00086ed0dde 0x1b42ef85db0ef6) (w 0xc2b1850d0062 0xe4c02c40018056 0x600086fc8007 0x15201dc1770ee5)))) (q (q (q (w 0x169c151866f0a56 0x6410d8227004e 0xec0d684eb09e2 0x1dec2eb869d0916) (w 0x1bc2ed87a10bbe 0xc426b804500d2 0x182402b40198ac6 0xc436f86b9147e)) (q (w 0x143400c8205004f 0x14d432981770056 0x11403185df0ef6 0x6601884d70e46) (w 0x73c00882511505 0x152c50b855b0e3e 0x175c34e872b0dbe 0x176c3d085df0f5e))) (q (q (w 0x114034806f00be 0xc1c018803b09ae 0x6b427584ef09e2 0x9a008c0310076) (w 0x1dec29a865302ee 0x4410280630bbe 0x411f802b0032 0x135c39180450916)) (q (w 0x637e86e50062 0x1b7c39280030d71 0x1434029806300be 0x158c37285df0ef6) (w 0x1c8c000802b002a 0x617986fd0062 0x1b92001c30107d1 0x1c72000c6fd0002))))) (q (q (q (q (w 0x11ac018401180ea 0x4420e86e4802b 0x1c82008c6e50062 0x1840ff86d502ba) (w 0x16bc03186b90e3e 0xd2c00cc0310a6a 0xb84083813f142e 0x4420e805f091e)) (q (w 0x67c28b40278002 0x79c0f2826d04c2 0x1c9418384f309be 0x17c1a580191376) (w 0x175c33f87010c0a 0x1c9c01880ab0f0e 0x9c1708107027e 0x4008848f083a))) (q (q (w 0xba408a861e8033 0x96012805d0ace 0x1c7c390891f0e55 0xeac01781288057) (w 0xa52017c71f0d72 0xee018848d05da 0xfac1e588d108d1 0x206c16382c90f5a)) (q (w 0xe3c47d876d06ca 0x39c20b805f0076 0x39c1a580248077 0xba012c06f00d2) (w 0xec0128371060e 0x123c20b805f00c6 0x1234073801905da 0xc40008011004e)))) (q (q (q (w 0x1c82000c6fd0dca 0x1c9c38e86df01b2 0x66190804c8023 0x601c802d0001) (w 0x622012c2c10061 0x3cc0958637098a 0xbe0048700804f 0x35c00a403b81ae)) (q (w 0x1b3438e86fd0dca 0x1c8a00ac039005a 0x1b9436686fd0076 0xee000802d0062) (w 0x69a01ec4870309 0x1b94366872107e6 0x1ae2020c02d0d92 0x105c02f80630f2e))) (q (q (w 0x12c372800b05ba 0x1402080351036 0x5401686c90062 0xc2439040358002) (w 0x1840fd80630daa 0x1b34393871f082e 0xe3401680310dca 0xb436480350e02)) (q (w 0x17c506800e8083 0x1c7c20a84170e42 0x1b2401a86e50d9a 0xc4020801d097e) (w 0xec0008015005a 0x124533800a801f 0x4002831d0dea 0x1cac1fb8016802b)))))) (q (q (q (q (q (w 0x1b3401686fd001e 0x17fc4da400f8076 0xb40188013057e 0x6940b640138002) (w 0x1d942ea8313001a 0x1e009800705ba 0x1cc2006c039001d 0x4380846b0012)) (q (w 0xbc018400f8062 0xf401340138002 0xb401881a10552 0x17fa00bc001090e) (w 0x92013c56b007e 0x4372803d0532 0x239c0eb82c6804b 0x424380270062))) (q (q (w 0x960168025004f 0x1b92017c2c300b5 0x94007403581ce 0x1bf4007c0350dca) (w 0x13b43f98036806b 0x3bc10980470ba2 0x7840b186e5063a 0x94018802f070e)) (q (w 0x14005887b06d2 0xd418e80010092 0x24fc02384ec806f 0x34487840d0686) (w 0x1b1407384788077 0x78401b86f10e8a 0x9401d802f070e 0x124002800b10f6)))) (q (q (q (w 0xc401a831d0002 0x1e8400140058dfa 0x242e786410cd6 0x1c7439189e510da) (w 0x39c00080310dbe 0xb400286e5002a 0xe01686fd004a 0x1c84073809f0e55)) (q (w 0x1c141678328800b 0x3c38187cd0dfe 0xc01284130002 0x2400286e48013) (w 0xe01686fd0006 0x1639180e70025 0x46415940098dfa 0x45420b837903de))) (q (q (w 0x39c3ee861d0c06 0x1bf439087270e3e 0xc372800b8062 0x74032400f805a) (w 0x3c00480010062 0x1cd2009c6e50006 0x11ac397872d123e 0x4c001803101ce)) (q (w 0x6400340138dfa 0x121c0288013120e 0x2400780030002 0xa2001c02d0dca) (w 0xc0048001002e 0x3c40498746800f 0x401886b903c2 0x1c74006815f0e4e))))) (q (q (q (q (w 0x292c2e887f30f5e 0x1bf4073871d0dbe 0xc013803d0062 0x30c027400f8002) (w 0xf840cd8275040e 0x39c43681dd1476 0x1b7c0af806b0d72 0xc00680010e3a)) (q (w 0x1c8c0bb80070e56 0x1e01886fd001e 0x28143d983b31159 0xc0008023000e) (w 0x1c0148008800f 0xb437280030002 0xfb415789628007 0x163c1ca875f07de))) (q (q (w 0x1c9c4fc80e7034e 0xc39285630002 0xfac0a140078daa 0x27e407381a70ebe) (w 0xca003c001000e 0x105c33f805f0036 0x3400085d70022 0xc400187250e42)) (q (w 0x64c2db82c6801f 0x69c16083eb003e 0x1c01080e7001e 0xc400187210002) (w 0x5640064003800a 0xe00186fc800b 0x42c03340078016 0x1c7c21a80010daa)))) (q (q (w 0x1072000c7210006 0x14001c6b900c6 0x2400380310002 0xa54000c6e50dfa) (w 0x401540058dfa 0x601686e5000a 0x57c01880030df9 0xb43728001001a)) (w 0x72 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h43 h55 h59 h61 h62 h80 h95 h96 h97 h107 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u95 Z1172 95),Z2261,Z3577⟩,⟨Z333,Z1424,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u80 Z608 80),(R u98 Z1838 98),(R Z2776 u50 50),Z4040⟩,⟨Z952,Z2031,(R u62 (R Z3198 u61 61) 62),Z952⟩⟩,⟨⟨(R u65 Z118 65),Z1242,Z2309,Z3661⟩,⟨Z363,(R Z1498 u125 125),Z2630,Z3875⟩,⟨Z653,Z1894,(R (R Z2906 u119 119) u128 128),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u82 Z997 82),Z2063,Z3323,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),(R u62 Z2345 62),Z3724⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),Z2679,Z3912⟩,⟨(R Z746 u16 16),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z4138⟩,⟨Z1064,(R u34 Z2122 34),Z3399,Z1064⟩⟩,⟨⟨Z306,(R (R Z1366 u31 31) u59 59),(R u63 (R u43 Z2394 43) 63),Z3773⟩,⟨(R u43 Z528 43),(R (R Z1794 u97 97) u107 107),(R (R Z2726 u55 55) u61 61),Z3964⟩,⟨(R (R u80 Z824 80) u96 96),(R Z2006 u111 111),(R (R Z3017 u114 114) u126 126),(R (R u80 Z824 80) u96 96)⟩,⟨(R u82 Z1121 82),(R u43 Z2179 43),Z3496,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1186,Z2267,Z3589⟩,⟨Z340,(R Z1441 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3835⟩,⟨Z621,Z1854,(R (R Z2804 u114 114) u126 126),Z4046⟩,⟨Z963,Z2042,(R u63 Z3235 63),Z963⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨(R Z378 u16 16),Z1508,(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z663,(R Z1903 u97 97),Z2912,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),(R u43 Z2068 43),Z3328,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),Z2357,Z3739⟩,⟨(R u65 Z452 65),Z1746,Z2683,Z3923⟩,⟨(R u95 (R u80 Z753 80) 95),Z1955,Z2965,Z4163⟩,⟨(R Z1074 u81 81),Z2140,Z3458,(R Z1074 u81 81)⟩⟩,⟨⟨Z314,(R u95 Z1372 95),(R u63 (R u43 Z2401 43) 63),Z3791⟩,⟨(R u43 Z532 43),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨(R u82 Z907 82),Z2011,(R Z3093 u59 59),(R u82 Z907 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u43 Z2196 43) u59 59),Z3524,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1215,(R Z2273 u107 107),Z3613⟩,⟨Z344,Z1464,Z2597,Z3848⟩,⟨Z628,(R Z1875 u33 33),Z2872,Z4055⟩,⟨Z970,Z2046,(R u63 (R u62 Z3267 62) 63),Z970⟩⟩,⟨⟨(R Z165 u2 2),Z1265,Z2330,Z3697⟩,⟨(R u80 Z399 80),(R u127 (R u95 Z1592 95) 127),Z2653,Z3896⟩,⟨(R Z694 u16 16),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z4108⟩,⟨Z1027,(R Z2089 u33 33),Z3339,Z1027⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2368,Z3758⟩,⟨(R Z510 u66 66),(R u43 Z1764 43),(R Z2696 u114 114),Z3944⟩,⟨(R u80 Z805 80),Z1965,(R u62 Z2977 62),(R u80 Z805 80)⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3464,(R u18 Z1087 18)⟩⟩,⟨⟨Z318,Z1394,(R Z2459 u16 16),Z3801⟩,⟨Z569,(R u34 Z1813 34),Z2753,Z3977⟩,⟨Z922,Z2018,(R (R Z3118 u123 123) u128 128),Z922⟩,⟨Z1156,(R u43 Z2229 43),Z3540,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1229 u96 96),(R Z2299 u61 61),Z3639⟩,⟨Z349,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z633,Z1886,(R Z2883 u55 55),Z4061⟩,⟨(R u18 Z974 18),Z2054,Z3317,(R u18 Z974 18)⟩⟩,⟨⟨Z194,Z1280,(R u62 Z2335 62),Z3718⟩,⟨(R u1 Z417 1),(R u127 (R u95 Z1598 95) 127),Z2665,(R (R Z3903 u32 32) u96 96)⟩,⟨Z716,(R u98 Z1932 98),Z2946,Z4129⟩,⟨Z1039,(R (R Z2112 u97 97) u107 107),Z3375,Z1039⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1331 82),(R u63 Z2385 63),Z3763⟩,⟨(R u43 Z519 43),Z1779,Z2710,Z3951⟩,⟨(R u80 Z814 80),(R Z1984 u55 55),Z2995,(R u80 Z814 80)⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),Z3489,(R u82 Z1113 82)⟩⟩,⟨⟨Z328,Z1404,(R u80 Z2479 80),Z3809⟩,⟨(R Z587 u16 16),(R u98 Z1828 98),(R u62 Z2761 62),Z4025⟩,⟨Z936,Z2025,(R (R Z3122 u123 123) u128 128),Z936⟩,⟨Z1161,Z2235,Z3559,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1178 u119 119),Z2262,Z3578⟩,⟨Z334,Z1429,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨(R u80 Z610 80),(R u98 Z1839 98),Z2782,Z4041⟩,⟨Z953,Z2039,(R u62 (R Z3199 u61 61) 62),Z953⟩⟩,⟨⟨(R u65 Z126 65),Z1247,Z2320,Z3665⟩,⟨(R Z374 u16 16),Z1500,Z2636,Z3880⟩,⟨Z654,Z1898,(R (R Z2907 u119 119) u128 128),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u82 Z998 82),Z2064,Z3324,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),(R u62 Z2348 62),Z3735⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2680,Z3913⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z4139⟩,⟨Z1065,(R u34 Z2128 34),Z3432,Z1065⟩⟩,⟨⟨Z308,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3774⟩,⟨Z529,(R (R Z1796 u97 97) u107 107),Z2732,Z3965⟩,⟨(R (R u80 Z827 80) u96 96),(R (R Z2008 u111 111) u119 119),Z3071,(R (R u80 Z827 80) u96 96)⟩,⟨Z1129,(R (R u43 Z2191 43) u59 59),Z3500,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1189,Z2268,Z3591⟩,⟨Z341,Z1447,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3837⟩,⟨Z622,Z1866,(R (R Z2805 u114 114) u126 126),Z4048⟩,⟨(R Z964 u81 81),Z2043,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z964 u81 81)⟩⟩,⟨⟨Z139,(R Z1256 u17 17),(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨(R u80 Z384 80),(R u62 Z1509 62),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z664,Z1905,Z2921,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u82 Z1011 82),(R u43 Z2076 43),Z3333,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1306 18),Z2359,Z3741⟩,⟨Z460,(R u43 Z1751 43),Z2690,Z3924⟩,⟨(R u95 (R u80 Z758 80) 95),Z1958,(R u62 Z2966 62),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1076,(R u98 Z2145 98),Z3460,Z1076⟩⟩,⟨⟨Z315,(R u95 Z1378 95),(R u63 Z2402 63),Z3792⟩,⟨Z546,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3972⟩,⟨(R u82 Z910 82),Z2013,(R Z3094 u59 59),(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2223,Z3536,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,Z2276,Z3620⟩,⟨Z345,(R (R Z1469 u31 31) u61 61),Z2598,Z3854⟩,⟨Z630,(R Z1877 u33 33),Z2878,Z4056⟩,⟨(R u18 Z971 18),Z2047,(R u63 Z3269 63),(R u18 Z971 18)⟩⟩,⟨⟨Z172,Z1268,Z2331,Z3706⟩,⟨Z402,(R u127 (R u95 Z1594 95) 127),Z2654,Z3897⟩,⟨(R Z695 u16 16),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z4109⟩,⟨Z1032,Z2096,Z3341,Z1032⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2370,Z3759⟩,⟨Z513,Z1765,(R Z2697 u114 114),Z3945⟩,⟨(R u80 Z807 80),(R Z1979 u55 55),(R u62 Z2978 62),(R u80 Z807 80)⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3465,(R u18 Z1094 18)⟩⟩,⟨⟨Z319,Z1397,(R Z2460 u16 16),Z3803⟩,⟨Z574,(R u34 Z1814 34),(R u62 Z2755 62),Z3979⟩,⟨Z926,Z2019,(R (R Z3119 u123 123) u128 128),Z926⟩,⟨(R u95 Z1157 95),(R u43 Z2230 43),Z3542,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨Z113,Z1235,(R Z2300 u61 61),Z3641⟩,⟨Z350,(R u95 Z1484 95),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z634,Z1887,(R Z2884 u55 55),Z4063⟩,⟨(R u18 Z981 18),Z2056,Z3318,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1282 u81 81),(R u62 Z2339 62),Z3719⟩,⟨(R u1 Z420 1),(R u127 (R u95 Z1599 95) 127),(R Z2670 u50 50),Z3906⟩,⟨Z722,(R u98 Z1936 98),Z2947,Z4131⟩,⟨(R Z1048 u17 17),(R (R Z2114 u97 97) u107 107),Z3380,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z294 u66 66),Z1341,(R u63 (R u43 Z2388 43) 63),Z3764⟩,⟨(R u43 Z522 43),Z1782,(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨(R u80 Z816 80),Z1985,Z3001,(R u80 Z816 80)⟩,⟨(R u82 Z1114 82),Z2166,Z3491,(R u82 Z1114 82)⟩⟩,⟨⟨Z330,Z1410,(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨(R Z588 u16 16),(R u98 Z1829 98),(R u62 Z2762 62),Z4034⟩,⟨(R Z940 u17 17),Z2026,(R u62 Z3194 62),(R Z940 u17 17)⟩,⟨(R u95 Z1163 95),Z2239,Z3560,(R u95 Z1163 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2265,Z3579⟩,⟨Z335,Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3831⟩,⟨Z615,Z1850,Z2783,Z4044⟩,⟨Z961,Z2040,(R u62 (R Z3200 u61 61) 62),Z961⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨(R Z375 u16 16),Z1506,(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨Z657,(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),(R u43 Z2065 43),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1296 18),Z2351,Z3737⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2681,Z3914⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4154⟩,⟨Z1069,(R u34 Z2131 34),Z3439,Z1069⟩⟩,⟨⟨Z309,(R u95 Z1368 95),(R u63 Z2398 63),Z3787⟩,⟨(R u43 Z530 43),Z1799,Z2736,(R (R Z3966 u32 32) u96 96)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2009 u111 111) u119 119),Z3091,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,(R (R u43 Z2193 43) u59 59),Z3505,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1192,Z2269,Z3595⟩,⟨Z342,Z1453,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3840⟩,⟨Z624,Z1867,Z2859,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z965 u81 81),Z2044,(R u63 (R u62 Z3265 62) 63),(R Z965 u81 81)⟩⟩,⟨⟨Z146,(R Z1259 u17 17),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨(R u80 Z387 80),(R u62 Z1510 62),Z2647,Z3885⟩,⟨Z665,(R u34 Z1906 34),Z2922,Z4104⟩,⟨Z1023,(R u43 Z2077 43),Z3335,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2362,Z3745⟩,⟨Z498,Z1752,Z2691,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u95 Z764 95),Z1959,Z2968,(R u95 Z764 95)⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3462,(R u18 Z1077 18)⟩⟩,⟨⟨Z316,(R u95 Z1379 95),Z2435,Z3799⟩,⟨(R Z560 u107 107),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3975⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2015,(R Z3096 u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u43 Z2224 43),Z3538,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,Z2283,Z3632⟩,⟨Z346,(R (R Z1470 u31 31) u61 61),Z2604,Z3858⟩,⟨Z631,Z1880,(R Z2880 u55 55),Z4059⟩,⟨(R u18 Z972 18),Z2051,(R u63 Z3270 63),(R u18 Z972 18)⟩⟩,⟨⟨(R Z188 u66 66),Z1274,(R u62 Z2332 62),Z3708⟩,⟨(R u1 Z408 1),(R u127 (R u95 Z1595 95) 127),Z2655,Z3901⟩,⟨(R u80 Z699 80),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z4112⟩,⟨Z1037,Z2100,Z3349,Z1037⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),(R Z2380 u126 126),Z3760⟩,⟨Z517,(R Z1769 u33 33),(R Z2699 u114 114),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u80 Z810 80),(R Z1982 u55 55),(R Z2989 u50 50),(R u80 Z810 80)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3467,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,Z1398,(R u80 Z2474 80),Z3806⟩,⟨Z575,(R u98 Z1826 98),Z2756,Z4017⟩,⟨Z934,Z2020,(R (R Z3120 u123 123) u128 128),Z934⟩,⟨Z1158,(R u43 Z2232 43),Z3543,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,(R Z2302 u61 61),Z3642⟩,⟨Z351,(R u95 Z1485 95),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z648,Z1892,Z2897,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u18 Z983 18),Z2057,Z3319,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1285 u81 81),(R u62 Z2341 62),Z3721⟩,⟨(R u1 Z421 1),(R (R u95 Z1600 95) u96 96),(R Z2673 u50 50),Z3908⟩,⟨Z724,(R u98 Z1937 98),Z2948,Z4135⟩,⟨Z1053,Z2117,Z3385,Z1053⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u31 31) u59 59),(R u63 Z2390 63),Z3765⟩,⟨Z524,Z1791,(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨(R u80 Z818 80),Z1991,Z3007,(R u80 Z818 80)⟩,⟨(R u82 Z1115 82),(R u43 Z2172 43),Z3493,(R u82 Z1115 82)⟩⟩,⟨⟨Z331,Z1414,Z2488,Z3823⟩,⟨(R Z590 u16 16),(R u98 Z1836 98),(R u62 Z2767 62),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z941 u17 17),Z2027,(R u62 Z3195 62),(R Z941 u17 17)⟩,⟨(R u95 Z1166 95),Z2240,Z3572,(R u95 Z1166 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1185,Z2266,Z3582⟩,⟨Z336,Z1436,Z2525,Z3832⟩,⟨Z618,Z1852,Z2795,Z4045⟩,⟨Z962,Z2041,(R u62 (R Z3201 u61 61) 62),Z962⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R Z2324 u111 111),Z3680⟩,⟨(R Z377 u16 16),(R u62 Z1507 62),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨Z659,(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u82 Z1007 82),(R u43 Z2067 43),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1299 18),Z2356,Z3738⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3919⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨(R Z1070 u81 81),(R u34 Z2137 34),Z3456,(R Z1070 u81 81)⟩⟩,⟨⟨Z310,Z1369,(R u63 (R u43 Z2399 43) 63),Z3789⟩,⟨(R u43 Z531 43),(R u34 Z1800 34),Z2745,Z3969⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R Z3092 u59 59),(R u82 Z906 82)⟩,⟨Z1141,(R (R u43 Z2195 43) u59 59),Z3506,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1212,(R Z2271 u107 107),Z3596⟩,⟨Z343,Z1455,Z2594,Z3847⟩,⟨Z626,(R Z1874 u33 33),Z2871,Z4053⟩,⟨(R Z967 u81 81),Z2045,(R u63 (R u62 Z3266 62) 63),(R Z967 u81 81)⟩⟩,⟨⟨Z159,(R Z1260 u17 17),Z2329,Z3688⟩,⟨(R u80 Z393 80),(R u62 Z1519 62),Z2652,Z3886⟩,⟨Z680,(R u34 Z1910 34),Z2932,Z4105⟩,⟨Z1025,(R u43 Z2080 43),Z3337,Z1025⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2364,Z3756⟩,⟨(R Z509 u66 66),(R u43 Z1763 43),Z2692,Z3940⟩,⟨(R u80 Z804 80),Z1962,(R u62 Z2972 62),(R u80 Z804 80)⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3463,(R u18 Z1081 18)⟩⟩,⟨⟨Z317,(R Z1391 u123 123),(R Z2458 u16 16),Z3800⟩,⟨(R Z564 u107 107),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3976⟩,⟨Z917,Z2016,Z3111,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),(R u43 Z2228 43),Z3539,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,(R Z2297 u61 61),Z3635⟩,⟨Z347,(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z632,Z1881,(R Z2881 u55 55),Z4060⟩,⟨(R u18 Z973 18),Z2053,(R u63 Z3272 63),(R u18 Z973 18)⟩⟩,⟨⟨(R Z193 u66 66),Z1277,Z2333,Z3716⟩,⟨(R u1 Z414 1),(R u127 (R u95 Z1597 95) 127),Z2656,Z3902⟩,⟨(R u80 Z701 80),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z4124⟩,⟨Z1038,Z2109,Z3352,Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),(R Z2381 u126 126),Z3762⟩,⟨Z518,Z1778,Z2700,Z3949⟩,⟨(R u80 Z812 80),(R Z1983 u55 55),Z2994,(R u80 Z812 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3488,(R u82 Z1109 82)⟩⟩,⟨⟨Z323,Z1403,(R u80 Z2476 80),Z3808⟩,⟨Z579,(R u98 Z1827 98),Z2757,(R (R Z4019 u32 32) u96 96)⟩,⟨Z935,Z2021,(R Z3121 u123 123),Z935⟩,⟨(R u95 Z1160 95),(R u43 Z2233 43),Z3553,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1239,Z2307,Z3651⟩,⟨Z359,(R u95 Z1487 95),Z2623,Z3874⟩,⟨Z651,Z1893,Z2901,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u18 Z985 18),Z2059,Z3321,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R u62 Z2343 62),Z3722⟩,⟨(R u1 Z423 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2678,Z3909⟩,⟨Z735,(R u98 Z1938 98),Z2958,Z4137⟩,⟨Z1058,(R u34 Z2119 34),Z3397,Z1058⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R u63 Z2392 63),Z3771⟩,⟨(R u43 Z525 43),(R (R Z1793 u97 97) u107 107),(R (R Z2724 u55 55) u61 61),Z3957⟩,⟨(R u80 Z821 80),(R (R Z2005 u111 111) u119 119),(R (R Z3016 u114 114) u126 126),(R u80 Z821 80)⟩,⟨(R u82 Z1120 82),(R u43 Z2174 43),Z3495,(R u82 Z1120 82)⟩⟩,⟨⟨Z332,(R Z1415 u32 32),Z2499,Z3826⟩,⟨(R u80 Z603 80),(R u98 Z1837 98),(R u62 Z2768 62),Z4038⟩,⟨Z950,Z2028,(R u62 Z3197 62),Z950⟩,⟨Z1167,Z2243,Z3575,Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
