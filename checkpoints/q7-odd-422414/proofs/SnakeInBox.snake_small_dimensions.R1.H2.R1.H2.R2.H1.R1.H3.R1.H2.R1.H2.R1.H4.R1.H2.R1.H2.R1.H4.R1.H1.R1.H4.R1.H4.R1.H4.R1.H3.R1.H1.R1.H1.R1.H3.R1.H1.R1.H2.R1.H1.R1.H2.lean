import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 12214362166) (lf 548875) (lf 548875)) (lf 3288670247) (lf 14027432139) (lf 66527500640313)) (node (node (lf 17043571204107) (lf 16913121358) (lf 17043571204107) (lf 17043571204107)) (lf 62125695688721) (lf 16443449557) (lf 3277107)) (node (lf 47832446984211) (lf 1396146124410372118) (lf 123709890863261) (lf 3342709)) (node (lf 10671595673) (lf 1728707) (lf 136905372803241) (lf 16912711708))) (node (node (node (lf 2617368583) (lf 14362820694) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 14027448463) (lf 16980541676)) (node (node (lf 113811198697611) (lf 16108003440) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607917) (lf 14430036119) (lf 3547567)) (node (lf 6715326495144419672198) (lf 35737953443865) (lf 53332555800657) (lf 100065222246416)) (node (lf 15100747921) (lf 56630687899719) (lf 1941613) (lf 16241639454))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 62128917192721) (lf 3383707)) (node (node (lf 14027202705) (lf 16913465464) (lf 14027202705) (lf 14027202705)) (lf 133602945179827) (lf 103972048137830297449857048) (lf 3473751)) (node (lf 14564139161) (lf 106115288604825) (lf 958565) (lf 86871619387416)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 1657386792527921200) (lf 14362001443))) (node (node (node (lf 11476770955) (lf 16107044931) (lf 11476770955) (lf 11476770955)) (lf 11142049619144025096206) (lf 5839151123) (lf 3473695)) (node (lf 14161436819) (lf 4094107701) (lf 761931) (lf 3424615)) (node (lf 10537361557) (lf 35738221912093) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 100617059377319) (lf 14564270217) (lf 2007157) (lf 12483674158)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 14832771277) (lf 13872496542763149099064)) (node (node (lf 25840603750411) (lf 126458199326806) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446953) (lf 1540279456911474758) (lf 3424567)) (node (lf 100615582834835) (lf 101167352135846) (lf 1135030266232471756) (lf 3449251)) (node (lf 12953313433) (lf 1646787) (lf 8855486620552901755048) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 15436562534) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 936862535504150670) (lf 3162371)) (node (node (lf 6420178585566483398790) (lf 16644874360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030800529) (lf 48934106603545) (lf 3260741)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 193520556769360) (lf 13087408144)) (node (lf 1008911880251736216) (lf 127007486189767) (lf 16175177901) (lf 11678277678))) (node (node (node (lf 110512261177481) (lf 16913006656) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 132505178595473) (lf 3326217)) (node (lf 1812127763) (lf 102816619585683) (lf 136903762043081) (lf 3277145)) (node (lf 17044376608779) (lf 7084382990303170461848) (lf 2007269) (lf 12483493912)) (node (lf 1417385) (lf 7047094345) (lf 132506990739664) (lf 1335397))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 963886882651390098) (lf 3195173)) (node (lf 117108525703317) (lf 7852171285) (lf 679963) (lf 3211625)) (node (lf 1302559) (lf 175926223011896) (lf 66528037642343) (lf 95667980976156)) (node (lf 127005875314855) (lf 5302231115) (lf 136905641320629) (lf 113261375242286)))) (node (node (node (node (lf 1597579) (lf 131953610063926) (lf 1597579) (lf 1597579)) (lf 7046766601) (lf 15906480269) (lf 136905641107641)) (node (node (lf 43433863667727) (lf 16913186902) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849709) (lf 14564384979) (lf 3211577)) (node (lf 100615582834823) (lf 1515577) (lf 1843415) (lf 3219847)) (node (lf 15101075615) (lf 1745097) (lf 15906660523) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 2064570) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 53331750412361) (lf 3285391)) (node (node (lf 1187857) (lf 16242229350) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 66526426882121) (lf 3211591)) (node (lf 10330573028832560988180) (lf 106115288719513) (lf 1843409) (lf 9664503824)) (node (lf 319523) (lf 127007083520135) (lf 139104396091597) (lf 1523875))) (node (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 132505178546321) (lf 3522833)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 136903762026649) (lf 3440993)) (node (lf 102814874558611) (lf 9150449853405299277976) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 1876141) (lf 7047028745) (lf 134706483716307) (lf 16107462768))) (node (node (node (lf 7453250302387237781643) (lf 117661569302606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688270) (lf 6241853525) (lf 3162407)) (node (lf 1237015) (lf 16443187381) (lf 6510321749) (lf 3285391)) (node (lf 157232243359758) (lf 12953518256) (lf 108807456308923179341512744) (lf 13087506460)) (node (lf 127005338427527) (lf 13893197963) (lf 139104933028053) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 12886425664) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 1504246261309063182) (lf 136905573990584)) (node (node (lf 113809185431687) (lf 16242180192) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 14564384919) (lf 3440961)) (node (lf 118209782145171) (lf 66524816023607) (lf 1761439) (lf 86871082516496)) (node (lf 12953297041) (lf 1876181) (lf 15839543466) (lf 10604027934))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550791339) (lf 62127843434513) (lf 3449251)) (node (node (lf 10035389090457605750792) (lf 136355548954736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1466419) (lf 66526963769417) (lf 3490127)) (node (lf 14563877015) (lf 136901614297241) (lf 8929260084949279064226) (lf 16241524752)) (node (lf 1368227) (lf 8486430125394151096454) (lf 9298240007367613317292) (lf 1335363))) (node (node (node (lf 2885902347) (lf 1597541) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 8855446076609906933904) (lf 3490073)) (node (lf 12013723795) (lf 3825639475) (lf 8265118743802991411352) (lf 3539297)) (node (lf 711654513434574986) (lf 12550750362) (lf 128108608413863) (lf 15369175064)) (node (lf 30239724216359) (lf 13490512009) (lf 134156727894226) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 126457662455886) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 14832804051) (lf 3440943)) (node (lf 47830836387863) (lf 31339772698647) (lf 53332555702301) (lf 3482023)) (node (lf 1302683) (lf 680003) (lf 136904835915977) (lf 15369207836)) (node (lf 8486285992611741450374) (lf 5167996941) (lf 9150688575524852891828) (lf 136351119769646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087719478) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 14832738507) (lf 1693419988130267224)) (node (node (lf 25840603766799) (lf 123159664394326) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 16443482325) (lf 3309875)) (node (lf 30238650327047) (lf 101717107957927) (lf 139103322218653) (lf 3252619)) (node (lf 10671595665) (lf 1859779) (lf 132506789159081) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 15033909344) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 13893198023) (lf 16980541660)) (node (node (lf 96217938911367) (lf 1982565) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 972895731106496662) (lf 3178821)) (node (lf 7895918115861830975622) (lf 66524816023593) (lf 1585320401323098192) (lf 12483428368)) (node (lf 15101075609) (lf 56630687948871) (lf 1639370194458083372) (lf 136350046027806))) (node (node (node (lf 110511187370119) (lf 131954281152576) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 132505178595533) (lf 3178761)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 136903762043093) (lf 3490135)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 1876195) (lf 10939990040)) (node (lf 1384611) (lf 5973286983) (lf 1657386792527724592) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 133605092925651) (lf 3490079)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 6241738779) (lf 3457383)) (node (lf 14832345243) (lf 1423171020843745308) (lf 127558852591782) (lf 16912678936)) (node (lf 96218610196615) (lf 15638012041) (lf 1675403389523623988) (lf 105564793733166)))) (node (node (node (node (lf 1597575) (lf 12214640694) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 15906513101) (lf 1693419987324829752)) (node (node (lf 43432789794827) (lf 131955757547606) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446929) (lf 1540279456911474710) (lf 3473719)) (node (lf 118207768879251) (lf 101167352135830) (lf 1008927826794610844) (lf 3473785)) (node (lf 15100797081) (lf 1679555) (lf 9150634525732254580904) (lf 12483543070))) (node (node (node (lf 13355786375) (lf 16107651184) (lf 13355786375) (lf 13355786375)) (lf 1342096881098178570) (lf 1712209) (lf 3187075)) (node (node (lf 7600770206283894702214) (lf 2064485) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607889) (lf 53332287348809) (lf 3293509)) (node (lf 1253401) (lf 101717107974297) (lf 15101305049) (lf 113259361976336)) (node (lf 1008911880251736208) (lf 113812943986823) (lf 16980484301) (lf 12214255651))) (node (node (node (lf 900812294115631238) (lf 13825065027) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009357) (lf 132506252353741) (lf 3293453)) (node (lf 3422773267) (lf 133603213631667) (lf 119311441666201) (lf 3359067)) (node (lf 2080612379) (lf 9150449853405433594008) (lf 1892455) (lf 105563317338136)) (node (lf 1482921) (lf 5436416009) (lf 132506990739632) (lf 1876131))) (node (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 1089987672217763986) (lf 3260709)) (node (lf 117110136316053) (lf 12416622771) (lf 614427) (lf 3244397)) (node (lf 17044242358287) (lf 175926223011888) (lf 66527500755017) (lf 100066027552796)) (node (lf 127004935774343) (lf 5302214667) (lf 139104664576213) (lf 117659421818926)))) (node (node (node (node (lf 1335443) (lf 16241836086) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 1695823) (lf 136904835801273)) (node (node (lf 96216999387275) (lf 15369764960) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 119311441748167) (lf 3277117)) (node (lf 118207768879239) (lf 35737953558581) (lf 1843407) (lf 3383707)) (node (lf 10537345169) (lf 1876169) (lf 15906463915) (lf 113260301500446))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 12550774955) (lf 62127843434569) (lf 3293443)) (node (node (lf 44531361898505) (lf 136354877866086) (lf 44531361898505) (lf 44531361898505)) (lf 8855301943827497320592) (lf 66526426882073) (lf 3359055)) (node (lf 10330573028832560988168) (lf 136902151184567) (lf 1859683) (lf 15369109520)) (node (lf 352291) (lf 127007486173319) (lf 139104396091565) (lf 12885426211))) (node (node (node (lf 1812045835) (lf 15033172035) (lf 1812045835) (lf 1812045835)) (lf 11611234445) (lf 8855446076609906966728) (lf 3178773)) (node (lf 12013707411) (lf 8929043885775664726162) (lf 136904298930377) (lf 3473761)) (node (lf 102814874558603) (lf 102816351084699) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 1876149) (lf 14027399367) (lf 134706483716275) (lf 1982499))) (node (node (node (lf 9887797121271134789642) (lf 123159127523406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768655502) (lf 7852499029) (lf 3211559)) (node (lf 17044108140563) (lf 16443154581) (lf 6510321741) (lf 3375473)) (node (lf 157232243326990) (lf 1597507) (lf 136905372803303) (lf 113260167282716)) (node (lf 127005875298439) (lf 927853687049044106) (lf 139104933028021) (lf 126455514972206)))) (node (node (node (node (lf 1543577607) (lf 1523779) (lf 1543577607) (lf 1543577607)) (lf 12416589993) (lf 1504246261309030414) (lf 136904768684216)) (node (node (lf 96217938927759) (lf 136354475212896) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 14430134471) (lf 3473729)) (node (lf 100615985488007) (lf 66524279136281) (lf 1695903) (lf 9663963152)) (node (lf 15100780689) (lf 1026937276964864194) (lf 15839346858) (lf 15369224222))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 11745452171) (lf 62128917192781) (lf 3482023)) (node (node (lf 14026940559) (lf 16913399920) (lf 14026940559) (lf 14026940559)) (lf 1378130076700524562) (lf 53332287234073) (lf 3539279)) (node (lf 12416393365) (lf 106115288703129) (lf 827491) (lf 136349106503696)) (node (lf 1400995) (lf 8486466154191170060422) (lf 1974385) (lf 1597603))) (node (node (node (lf 5033385995) (lf 1876163) (lf 5033385995) (lf 5033385995)) (lf 1062946280693907596) (lf 8855446076609772716176) (lf 3522841)) (node (lf 14161207443) (lf 4094074931) (lf 9150593986187708924056) (lf 3162467)) (node (lf 837756402512576650) (lf 102816283967642) (lf 127008828350631) (lf 126454038577176)) (node (lf 30239724199943) (lf 14564335817) (lf 134156727894194) (lf 2064419))) (node (node (node (lf 918828891648401546) (lf 131955220676686) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622121) (lf 16443416787) (lf 3457327)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 139103322218709) (lf 3506545)) (node (lf 1302679) (lf 811075) (lf 136904835915945) (lf 131951865233436)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 9298262528114529304756) (lf 16912859182))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 15906480331) (lf 1693419988130267192)) (node (node (lf 43432789811215) (lf 14362124374) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 16443416725) (lf 3326259)) (node (lf 47832447049751) (lf 101717107957911) (lf 139103053717661) (lf 3375481)) (node (lf 12953313437) (lf 696397) (lf 136904835670185) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 1523813) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 13893197967) (lf 16980476124)) (node (node (lf 113811198697607) (lf 1982693) (lf 113811198697607) (lf 113811198697607)) (lf 106114751733905) (lf 1777753) (lf 3195205)) (node (lf 7896026205551489900690) (lf 66524816023577) (lf 193520556802136) (lf 105562780467216)) (node (lf 15101075601) (lf 56630687883271) (lf 16980517101) (lf 16912728094))) (node (node (node (lf 110512261111943) (lf 16241918016) (lf 110512261111943) (lf 110512261111943)) (lf 3020251149) (lf 114912858316945) (lf 3211529)) (node (lf 3422724115) (lf 133603213615283) (lf 119311441764505) (lf 3539287)) (node (lf 1269787) (lf 136902151184537) (lf 1908965) (lf 95667712540696)) (node (lf 1417379) (lf 4899528713) (lf 1657386792259289136) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 1982531) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 133604958691475) (lf 3522847)) (node (lf 10182981059645553156114) (lf 4094074901) (lf 761883) (lf 3506535)) (node (lf 14832345237) (lf 1581121) (lf 127008761233574) (lf 86871887822876)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 139104933028083) (lf 11677491246)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 15906611405) (lf 136905641238745)) (node (node (lf 25840603750407) (lf 16242098262) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783085) (lf 1540279456911376406) (lf 3506487)) (node (lf 100615985504407) (lf 101167352037526) (lf 1135030266232471708) (lf 3539321)) (node (lf 12953313425) (lf 1745091) (lf 9150666052578913616040) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 1982650) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 53331750412365) (lf 3195139)) (node (node (lf 7600842271574581174410) (lf 2064613) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7084346957107568115856) (lf 66526963769431) (lf 3342661)) (node (lf 48929945346057) (lf 136901614297269) (lf 1843421) (lf 117657408552976)) (node (lf 1008911880251703440) (lf 127008023060679) (lf 16980484269) (lf 12215148598))) (node (node (node (lf 900812294652502150) (lf 13826023502) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 132505178579089) (lf 3457297)) (node (lf 5570453523) (lf 133602945163411) (lf 136903762043033) (lf 3318163)) (node (lf 2080595979) (lf 9150418326558640242840) (lf 57731273252903) (lf 10201096216)) (node (lf 1876137) (lf 7047159881) (lf 132506990543024) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 2064451) (lf 13624369291) (lf 13624369291)) (lf 97318524477583) (lf 1744981) (lf 3309861)) (node (lf 954862087250813074) (lf 12148170901) (lf 1558296054108602394) (lf 3309933)) (node (lf 1288046537603203086) (lf 175926222979120) (lf 66528037642313) (lf 12483526684)) (node (lf 100617059360903) (lf 13893214411) (lf 139104664576181) (lf 123156980039726)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 43435743043599) (lf 136905574121688)) (node (node (lf 113809185431691) (lf 126458870415456) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 119311441748119) (lf 3350935)) (node (lf 118209782161559) (lf 35737953558569) (lf 1843359) (lf 83572547584016)) (node (lf 12953297049) (lf 1745101) (lf 15235375275) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 11611234443) (lf 62128917192783) (lf 3326211)) (node (node (lf 44533509398537) (lf 16913317990) (lf 44533509398537) (lf 44533509398537)) (lf 8855301943827497287824) (lf 66526963769429) (lf 3440975)) (node (lf 10268893333) (lf 101717107875993) (lf 1594329250314862626) (lf 126453501706256)) (node (lf 417827) (lf 127008023044231) (lf 132507057627309) (lf 12886237248))) (node (node (node (lf 1812062219) (lf 15033983072) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 8265082710607389065360) (lf 3375385)) (node (lf 14161191059) (lf 8929061900174174208146) (lf 136904298930329) (lf 3490145)) (node (lf 102815008776339) (lf 12550815914) (lf 1612345298024710182) (lf 123155503644696)) (node (lf 1026919682631073954) (lf 14564270279) (lf 134706483585203) (lf 1982627))) (node (node (node (lf 86321394720907) (lf 13825253454) (lf 86321394720907) (lf 86321394720907)) (lf 96218677297294) (lf 7852433429) (lf 3162411)) (node (lf 17044108140551) (lf 1098979476296319124) (lf 6510321693) (lf 3441009)) (node (lf 1288046537603203086) (lf 581699) (lf 132506789404873) (lf 117658213859356)) (node (lf 6715398561535624495238) (lf 1679437) (lf 139104664330421) (lf 131953073193006)))) (node (node (node (node (lf 2617319431) (lf 1597626) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 1504245711217672206) (lf 139104664527069)) (node (node (lf 113811198713999) (lf 16913268832) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 14430134423) (lf 3506497)) (node (lf 118209782210711) (lf 35737953542169) (lf 123159665295518) (lf 10939924496)) (node (lf 15101075613) (lf 1630279) (lf 129757540335786) (lf 126454441230366))) (node (node (node (lf 9740205152083120300038) (lf 12885729344) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12550758539) (lf 53331750395921) (lf 3514795)) (node (node (lf 11879456909) (lf 16644980856) (lf 11879456909) (lf 11879456909)) (lf 102816619602099) (lf 66526963769369) (lf 3359063)) (node (lf 14563877013) (lf 136902151184565) (lf 860261) (lf 16912613392)) (node (lf 1466531) (lf 8486466157489704943750) (lf 62129454063665) (lf 13825064995))) (node (node (node (lf 5033517067) (lf 15435874371) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 1728595) (lf 3359007)) (node (lf 12013756563) (lf 3557187605) (lf 761939) (lf 3309923)) (node (lf 1286173) (lf 102816283967642) (lf 127558852821190) (lf 131951596797976)) (node (lf 56628540203047) (lf 15638077641) (lf 134156727763122) (lf 2064547))) (node (node (node (lf 918828892453707914) (lf 16242032718) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 14295916693) (lf 3506479)) (node (lf 30238650327059) (lf 1396146674501828630) (lf 123709890928797) (lf 3539313)) (node (lf 1302671) (lf 1630403) (lf 128108608430249) (lf 16241623068)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 9298276040562678857908) (lf 12483739702))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 13758980237) (lf 1693419988130136120)) (node (node (lf 43433863553039) (lf 15369683030) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 1761367) (lf 3359031)) (node (lf 47832446984199) (lf 100617327796375) (lf 139103053652125) (lf 3424633)) (node (lf 10671562897) (lf 11953940565911115726914) (lf 9150666052579048063144) (lf 95668115193886))) (node (node (node (lf 10134560903) (lf 1876154) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 13893165199) (lf 139104597410012)) (node (node (lf 113811198828687) (lf 16643981413) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607913) (lf 53332287348821) (lf 3227973)) (node (lf 7896026205551489900678) (lf 94300641405253634983526424) (lf 193520556802128) (lf 9664225296)) (node (lf 1008893188419813520) (lf 98531217785703672605851654) (lf 16175177933) (lf 11677319203))) (node (node (node (lf 92919001391241) (lf 136352327729216) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 132505178595529) (lf 3260681)) (node (lf 5570207763) (lf 133602810945683) (lf 136904298930391) (lf 3211609)) (node (lf 17044376608787) (lf 136901614182553) (lf 1941733) (lf 100065759117336)) (node (lf 1482915) (lf 5973352521) (lf 132507057856689) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 1982659) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 133605092909203) (lf 3178789)) (node (lf 86321931657363) (lf 7852236853) (lf 680011) (lf 3539303)) (node (lf 990878240020267148) (lf 35738222010417) (lf 1908841) (lf 10940022812)) (node (lf 100616656707719) (lf 1663051) (lf 136905641320661) (lf 13087653934)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14832738445) (lf 136905641238713)) (node (node (lf 43432789794823) (lf 136353804124246) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 1540278906820018198) (lf 3522871)) (node (lf 118208171548823) (lf 100617260679318) (lf 1135030266232406172) (lf 3187075)) (node (lf 15100797073) (lf 1679561) (lf 15906660555) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 16644522104) (lf 11208351879) (lf 11208351879)) (lf 11745468587) (lf 62127843434573) (lf 3260675)) (node (node (lf 7600842271574581174406) (lf 131956831289446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8855301943827497320616) (lf 53332287348761) (lf 3162439)) (node (lf 48932092846089) (lf 106115288719529) (lf 1843417) (lf 123154966773776)) (node (lf 1008911880117485712) (lf 118210990497927) (lf 15906480301) (lf 1523747))) (node (node (node (lf 900812294652559497) (lf 14362001475) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315234829) (lf 132506252353737) (lf 3490065)) (node (lf 10134659219) (lf 133603213598867) (lf 136904298930389) (lf 3375457)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 1612345848116297798) (lf 13087473688)) (node (lf 1482925) (lf 5973286921) (lf 132506722107568) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 2064579) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 5704933397) (lf 3326245)) (node (lf 954862087519248530) (lf 16443154611) (lf 1810525) (lf 3342701)) (node (lf 157232243359766) (lf 12953526449) (lf 66528037642281) (lf 105563585773596)) (node (lf 127005875364007) (lf 13758980235) (lf 134706483601589) (lf 11677769774)))) (node (node (node (node (lf 873787397950750854) (lf 16912924726) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 1504246261309063238) (lf 136905574121656)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 14564384967) (lf 3375425)) (node (lf 100615985488019) (lf 35737953558553) (lf 1761487) (lf 85771570872336)) (node (lf 15100780697) (lf 1876173) (lf 15839543498) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 113262583201856) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 53331750412305) (lf 3350935)) (node (node (lf 10035389090457605750796) (lf 16242311280) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3457359)) (node (lf 12416393367) (lf 136901614297257) (lf 16309346531) (lf 131951059927056)) (node (lf 811043) (lf 7896134315035445444742) (lf 139104127393965) (lf 548899))) (node (node (node (lf 2885804043) (lf 827459) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 8855446076609906966672) (lf 3424537)) (node (lf 10403111059) (lf 1482805) (lf 136903761928345) (lf 3514795)) (node (lf 102815008776331) (lf 12550815898) (lf 128108608643271) (lf 10201374744)) (node (lf 1368103) (lf 15638012103) (lf 133605898215603) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 15369617486) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14564368595) (lf 3359023)) (node (lf 30238650343447) (lf 1499191) (lf 53332555767837) (lf 3457393)) (node (lf 10671579279) (lf 614467) (lf 132506789404841) (lf 123155772080156)) (node (lf 8486322024707362447522) (lf 6241755211) (lf 9298276040563618513076) (lf 16241770542)))) (node (node (node (node (lf 4764803079) (lf 13825949774) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 14027448523) (lf 139104597410012)) (node (node (lf 96217938911371) (lf 16107044965) (lf 96217938911371) (lf 96217938911371)) (lf 106114751766673) (lf 118211661586583) (lf 3522881)) (node (lf 118209782145159) (lf 66524816023605) (lf 1843297) (lf 95667175669776)) (node (lf 12953264273) (lf 47834058006599) (lf 15168258218) (lf 131951999451166))) (node (node (node (lf 9740205152083657170950) (lf 15369502784) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 6862972516324592599178) (lf 53331750363153) (lf 3547567)) (node (node (lf 14026940557) (lf 2064626) (lf 14026940557) (lf 14026940557)) (lf 100617462112403) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 12416393353) (lf 136901614280857) (lf 893029) (lf 85772107743256)) (node (lf 1859747) (lf 1646665) (lf 1657386792527921232) (lf 13825761358))) (node (node (node (lf 10403029131) (lf 15436636262) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 5839167571) (lf 3440927)) (node (lf 14161240211) (lf 7852171315) (lf 6241804315) (lf 3359079)) (node (lf 51131384569883) (lf 35738221977629) (lf 127558852821158) (lf 16241590296)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 133605831098546) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 14832836821) (lf 3522863)) (node (lf 47830836371475) (lf 1396146674501730326) (lf 139103322218701) (lf 3309941)) (node (lf 10671579279) (lf 1663171) (lf 136905372803273) (lf 136349911810076)) (node (lf 1384489) (lf 6241755149) (lf 2039929) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e39782810fd9 0x1f8a29fc53f0b45 0x1c92462c2810516 0x2316462871f04fe) (w 0xe6a463c435082d 0x20c13248c987b6 0x233638986de9197 0x1a5c467c7130cb9)) (q (w 0x234e1b6816f11a3 0x226a46ac7090cf1 0x1d6a46bc8950ad2 0x236e2b488d9897a) (w 0x1d7246ec7130d2d 0x237e45c8897097a 0xd5a054c0670151 0x18fc34f48e181ae))) (q (q (w 0x22cc46c889491c7 0xdb431e869c91b3 0x5141ab48e58cc6 0x23a6384870691cf) (w 0xdb430288eb8d32 0x1c1c38486f491db 0xdb2478c5c511df 0x136a479c72f0516)) (q (w 0x14dc2ae48f587b6 0x23e6265839a91ef 0x1c1247dc7130ced 0x1c2436848fd919e) (w 0x240629488ff8e0e 0x15a430149038c0e 0x241e46786ce920b 0x242e294890982e6)))) (q (q (q (w 0x1b3a486c7130e09 0x241c294490f8e26 0x244e46687049223 0x70435586cd0cd9) (w 0x18ec3714915870e 0x246610a830a922f 0x24440b7491b861e 0x237646e8676923b)) (q (w 0x5ba486c90d0d0d 0xe0c2cb48fd91fa 0x8642c6491f86fe 0x248e20088c89243) (w 0x14a2492c7130de5 0x24a632089278d9e 0x5c4495c63f0cc9 0x1a9c38186ea925b))) (q (q (w 0x193a2d1c3870b46 0x8e413a464f8dae 0x1bae0ee82628d4f 0x514381c22906b1) (w 0x24c60b88265125f 0x19de320865d0cee 0xa2c22088f11209 0xb2c18548f18ad2)) (q (w 0x4440f6830c9267 0x24de2e88596926b 0xd6249cc8fb0de5 0xb2c1aa493b828a) (w 0x24fe13f836c927b 0x19824a0c4f50ef5 0x5c24a1c67b0df2 0x1104294494589ca))))) (q (q (q (q (w 0x13d40c08774928f 0x149c25684bd0ea6 0x18042e249498a52 0x1b3c379836d0a52) (w 0xb3c00b46018d2e 0xc6417d494b837a 0x253e17885fc929b 0x254601b83ad03f1)) (q (w 0x16fc4a9c9250dbd 0x182c47785c092ab 0xee4221839a92af 0x1a42cd495987a6) (w 0xa442d4895b84e2 0x250c0b8495d845e 0x1984473817092bf 0x5ca4b0c67b0c76))) (q (q (w 0xbac168496381ee 0x259e12a862092cb 0x17224b4c67904cd 0x19ec133496b8b4a) (w 0x5cc330896d8c76 0x25c6266861a92df 0x5ca4b9c5e50bb9 0x752468c36b11a2)) (q (w 0x1f0c00b49758676 0x1b5c36a497790a2 0x149c4bdc69d12f3 0x25fe37c86b692fb) (w 0x19f44c0c6d70d71 0x18e631c86889307 0x5b44c2c9070a4d 0x1b2e38986ca930f)))) (q (q (q (w 0x26263ee886f002d 0x1ed641a87b5002d 0x1f1e3e38855002d 0x1ec640e87b1002d) (w 0x262e27f84fb0735 0x23e24bac34112e9 0x18ec33d48f9898a 0x25b64b6869a8cf7)) (q (w 0x5a4c6c31105fd 0x1a1a3e5c39b0f96 0x264634b898f8e26 0x18f4346499385fe) (w 0x265e33182ff132b 0x26662a385490c3d 0x197c4cdc7090d7d 0x1af24cfc48d133b))) (q (q (w 0x268e38289a18e26 0x1bf24d2c6390cbd 0x1a7c4d3c5c50c7e 0x198c4ca83008d3f) (w 0x26ae06b81289353 0x1eb640187ad002d 0x1ad231fc63f0cfd 0xc6444749ad9336)) (q (w 0xc3a4d7c839100e 0x12b440a49b183de 0x1b3a4d9c809100e 0x149c24689b59342) (w 0x26e631e8662936f 0x226a4ddc21903a9 0x26f6404883b0632 0x70434887110cd1)))))) (q (q (q (q (q (w 0x18f436a85268d23 0x26fe05382708c7b 0x1a024e0c99f02d9 0x18c633582bb0c62) (w 0x1a0644387c303a9 0x1f0e0dd81bd06a9 0x151c4e1c5490c41 0x1f0e3e18975138b)) (q (w 0x22b43eec7dd03a9 0xcec1a087c312eb 0x70431b866e938f 0x19be03282748c6f) (w 0xd5406e8303002e 0x106a4e4c22d06b2 0x179430c49cb8d66 0xdc41288354939b))) (q (q (w 0x15242f489ba939f 0x26ee0dc86190c36 0x27462a185490bb5 0x274e1ab806b06a9) (w 0x99c4eac8fb0d9d 0x9ba4ecc52713af 0x19044e549db8472 0x272e11c859a8c83)) (q (w 0x190629386410d9d 0x176a4eec29b06e1 0xae41ab49df8bca 0x278e29b859893c3) (w 0x1aca4f2c96d06d5 0x27a636789e78e26 0x27ae45a85731175 0x19824f6c5e50c29)))) (q (q (q (w 0x15cc44449ef92fe 0x15dc2b149f19116 0x245c36049f383ca 0x1a2646a868893eb) (w 0x1fac46ac99f02e5 0x7bc13a49f78f0e 0xdf41c1856493f3 0x27f6472817293f7)) (q (w 0xd62193c691064d 0x5a337c2370cde 0x5a348c7a90fce 0x3ba3dfc84d0f7e) (w 0x52c3bb42ed85da 0x150c2a485d893ff 0x25664ac85ce9403 0x173a0fcc1b903f1))) (q (q (w 0xf742c54a038432 0x9ca502c5cd0b96 0xd52503c1e10526 0x152430b4a09857a) (w 0xb241854a0b8a8a 0xf7c2e74a0d8212 0x18ec37b4a0f87b6 0x284e036859a9423)) (q (w 0x28563f584ad0ff1 0x102e2a3840b0b71 0x285e1c8839508b5 0xd2e1a781cb0695) (w 0xd3e0e481cf0699 0x170250cc27d06d9 0x86c1564a1b9272 0x287e15c8354943b))))) (q (q (q (q (w 0xbac1ab4a218452 0x289611682709447 0x18a2344c68904d1 0xc3338a278e1e) (w 0x159c3024a298382 0x28b625e86069457 0x18a631586290005 0x18ae17f890d0c15)) (q (w 0x28be18b83190ec1 0xdc20fbc1b903ed 0xc643f14a31854e 0x111c1cd4a338fbe) (w 0x28de18d8606946b 0x1552516c31b1459 0x150c29c4a3983ba 0x18ec3454539837e))) (q (q (w 0x1ac036859e9477 0x17341ee8454947b 0x1a42cf4a3f8b96 0x26444a6406980ce) (w 0xc641b64a4186da 0x110414085c49487 0x291e2d28598948b 0x1a6a492c9250d65)) (q (w 0x120c285463b8c76 0x292e11c82709493 0xdb431dc63b0ded 0x293e2f08622949b) (w 0x1e32528c5a50c3d 0x1fc1324a538632 0x20d418c886a94ab 0x286e50d826494af)))) (q (q (q (w 0xbf252cc4810bf1 0xbbc31149919322 0x29762778a4e94b7 0x1b8a52fc21304e1) (w 0x178431046e39476 0xdc2530c5a11477 0x16843124a63865e 0x24e649c826494cb)) (q (w 0x1d52533c4830c49 0x173c4214a6981f6 0x1fd413e873694d7 0x29be12e827f14db) (w 0x211a536c8c514d9 0xea42ae4a718636 0x1b8638486e094e7 0x162a53ac47f0735))) (q (q (w 0x29de2e485cd043e 0xd4253cc4d30735 0x12cc3034a7b8392 0xad40e482b294fb) (w 0x154c37182fe8567 0x18641118588856b 0x178430245538c2a 0x24e649c85c294ff)) (q (w 0x7e233fc9a70cfd 0xc3c4d3c30b042a 0x1d3c3a180169503 0x2a0e37a85c48e87) (w 0xe1c0018a270d45 0x70e0e18016944f 0x176a542c44f0735 0xb2c1874a878a66))))))) (q (q (q (q (q (q (w 0x2a2e165835c9513 0xe6a546c4810c3d 0xeda024c1cd0092 0xe542874a8f87aa) (w 0x55c3f0450d8a1a 0x2a4636b86fa8a1f 0x1762549c2cb06ad 0x12bc2924a958906)) (q (w 0x16142648614952f 0x185411186189533 0x1f7c04187209537 0x2a7e31187fa953b) (w 0x18c616f86310381 0x103e204840f0185 0x2a860b7899d0915 0x1492127c24f1229))) (q (q (w 0x2a960b78aa3920e 0x177a553c0f902dd 0xafc1854aa98596 0xfa41f58a269557) (w 0x2abe29b85d8955b 0xbf4558c9a502e5 0xbbc2ea85f89567 0x159c2f08602956b)) (q (w 0x2ae62ae85d9156f 0x173a55dc2a70b95 0x26d42944abd8ae6 0x117c51349b5891a) (w 0x133c53c4abf88c2 0x112e2258a8494f3 0x5c2542c2ef06a9 0x21421b89119222)))) (q (q (q (w 0x12f4480860a9583 0x297c13a49018ad2 0x2b0e54886d494bf 0xb42562c2cb0bb5) (w 0x17f2563c2ef06b2 0xc0c0ea861b0b5a 0x177c1778ac703d2 0xf5c234855f0bb2)) (q (w 0x16641db8a8f0722 0x16a42c64ac78a6e 0x2b262f785e703aa 0x7d4565ca930fc1) (w 0x1ea42ae85650432 0x17ac3fd4acd8a6e 0xeb42ec839b159f 0x1b45668ac70936))) (q (q (w 0x1ea42cf83f107de 0x3429b87e70fe2 0x8f42f782d0958f 0x14dc56385d90bbe) (w 0x1d12566c00d0f52 0x3c407b84a3098a 0x2b4615c85dc898b 0x2b4e29489e9082d)) (q (w 0x2b4c21b81870e3d 0x26564ca86c295ab 0x1d429284f50ed1 0x1c4c038871f0d9e) (w 0x2acc343807f010a 0x17742c882b905fa 0x1fb425284810bb2 0x2b5e07b85110946))))) (q (q (q (q (w 0x2b4617e85e115a1 0x1b5c382868d0c0e 0x123435e86c30e26 0x2b5c3f583a30966) (w 0x343c3812101ee 0x1d1418d8acd0fe6 0x2f40384ad78fbe 0x176438f85cf0b22)) (q (w 0x1fc21584370fea 0x105c46385e10ace 0x1ad4516860b083a 0x1afc38987090e0a) (w 0x12cc07d848d0d7a 0x14543f587ed0746 0x1d1418d8ad70a32 0x2f63ef8acd0fe6))) (q (q (w 0xae435fc3570fc1 0x198c36b868d05fa 0x28cc3b4814b02de 0x2b663ef819f0326) (w 0x10dc20c89ef02e5 0x1fb456c871f010a 0x1f7c3f48511098a 0x5cc4f7841c95b7)) (q (w 0xe8c0d0871f010a 0x2b6c3f5851d020a 0x2f43f987df0f0e 0x1fa43f38acd0772) (w 0x145456a87ec95b7 0x1fac3f683a3142a 0x2f456d85190a2a 0x2b343f987e70772)))) (q (q (q (w 0x28b205ec5ff0fd2 0x1b5c382868d15a2 0x123435e86c30e26 0x1fb41d184b301f6) (w 0xc6c28c85150fd6 0x2b343f9874515ae 0x13844c34ad18fbe 0x1c7c042843709d6)) (q (w 0x1e1c3f684c515b2 0x2f43ef85190a22 0x1f9c56683b915a2 0x269417e49878fd2) (w 0x1fea56ac16f134b 0x27f45368ad78b4a 0x1c7c3f18a33010a 0x147408281a10346))) (q (q (w 0xee456887df0f0e 0x1fa44c387eb0fce 0x24a436f4ad9959a 0x1b3436e85350a9e) (w 0xc55686330ad6 0x10dc1d18101020e 0x61c38f8437136a 0x2b6428a87ed142a)) (q (w 0x2b444c387eb0746 0x1e9c3f285ff017a 0x1f7c028846d0fde 0x2b341dc87e90fe6) (w 0x16a40ea40bd8fce 0x186454d855305d6 0x185c18882fc8203 0x1a34372854f0ace)))))) (q (q (q (q (q (w 0x41e24686c30dae 0x1d12494c2b90fbe 0xe8c49484d101f6 0x40425284c30fd6) (w 0x179c2ec85dd0a66 0x1fcc3ef87f10f52 0x261e56b87f49253 0x1fa449480bd0ff1)) (q (w 0x1fc21440bd959a 0x146c4da89f70856 0x144c3f685170fd6 0x1b644958aa69253) (w 0x10ac3b485290296 0x254038842900ea 0x144c3f685170fd6 0x122a4fbc51b0f0e))) (q (q (w 0x199435e816f09d2 0x1b6436786a10e26 0x261a568c1050ccb 0x27dc38f8ad1128e) (w 0x40425284d10e8a 0x179c2ec85dd0b22 0x144c3f687f10f52 0x145c3f5851b0f0e)) (q (w 0x15a454885be93ef 0x112429487f50daa 0x1fcc04a84290856 0x5ca548c5130fda) (w 0x1fc56bc48b133a 0x10ac21e8429157e 0x2b6e568852895b3 0xe94548871f15b2)))) (q (q (q (w 0x1e9c3f289290742 0x1fcc02885a10fde 0x1e1c08285130fda 0x285428b87eb0a36) (w 0x1fb428b89f70ff2 0x2f428b83bb0a26 0x2f656687df0fce 0x177408084a515b5)) (q (w 0xe863f887a90bce 0x1fb41d08a151239 0x146c3c381050a26 0x10a421585170fd6) (w 0x1f7c3f385170776 0x2f40328145159a 0x130c08085dc8743 0x10d42df43a58bce))) (q (q (w 0x16943fa85691253 0x197438986f30ff6 0xe943fc816f0b42 0x14443c387ed098a) (w 0x1fcc3f887a90a32 0x3ec08343a58fd2 0x40425284d10e8a 0x1ea42f385dd0572)) (q (w 0x41e3ef87f30fe2 0x1316082899f02dd 0x28540a2850f0f0e 0x15a44c3450f8fd6) (w 0x5ba32ec6e50a9e 0x41432e86d70cc6 0x143c3f685150f0e 0x1fac1d181070ff2))))) (q (q (q (q (w 0x14cc0a287df074a 0xee405e806b0b3e 0x1fcc1d087e90fce 0x8f454540bd959a) (w 0xe8656580bc820f 0x7a41d2c5770abd 0x198e21885288a1f 0x1f824c3c21303f1)) (q (w 0x2f41d0806b127a 0xe8656785d8817b 0xd7205ec0bd0b1e 0x1f844a585df0b22) (w 0x2b3c2ee499f8fce 0x5c4cf80dd13ef 0x2f63d487e7017a 0x1774080847f153d))) (q (q (w 0x4063f887a90bce 0xb2c4cfc59106a9 0xcd41864a919552 0x2a443f04acb83ce) (w 0x2b662778a9e959b 0x2b3c56c8ad10a49 0x1fb450a8acd0fbe 0x146c28987eb0f0e)) (q (w 0x2b0c2df4ad18a2e 0x15a421a8adb8a4a 0x16942f587f515b2 0x1f256ec5a10ff6) (w 0x75415480c30326 0x10dc3fa871f0b52 0xb14293842b086a 0x2b7e3f887a915b2)))) (q (q (q (w 0xb444b280eb0285 0x197436b86d515be 0x2b3c2ec85dd0a66 0x128c1ce802b0062) (w 0x129425e87450226 0x14443f68acd15ba 0x1c00283950f52 0xe1a075c7e9017a)) (q (w 0x2b3621686ad8d5a 0x149256ecadd0fd1 0x285456e4adf89de 0xb2c4fb4add8ff2) (w 0x14cc1d049f78fc2 0x68438f465d8cba 0x1d14556841d010a 0x123c25884b308c2))) (q (q (w 0x1b5c35c86c3091a 0x27dc3ef81050cba 0x2b743f685150f0e 0x1fa407587eb0746) (w 0x1f9408087f915a2 0x6423687ef0f4e 0xe92075c7f3017a 0x4060ea85b903d6)) (q (w 0x15741d2c0370abd 0x17ac08081c91592 0xe5429b85d90bde 0x1fc43d480bd01d6) (w 0x3ae08a8744817b 0x12c6292890f0d0d 0x153a32ec1950a19 0x4140b9468792aa)))))))) (q (q (q (q (q (q (q (w 0x243e07d89b48d73 0x25562b484350d0d 0x252a361c6d70d85 0x23bc2df49f7847a) (w 0x1fd42b489051593 0x10d45694ad18fe6 0x1a3e350868e95bb 0x2b463fa843515a1)) (q (w 0x149a1d0c5370741 0x12942924ae1886a 0x2b9621a85c295c7 0xeee28b83bb0851) (w 0xe6c573c5ab0ff5 0x2f63f887e7017a 0xc2c574c03303f1 0xb2c3ef4aeb8612))) (q (q (w 0xc2c0e58ae895db 0x11042934ae98612 0x1be4369852695df 0x14a2578c5bf0dee) (w 0x1bde37b86f90da6 0x4140b74af38b7e 0x1b6c38786a295eb 0x1b3437f46a3870e)) (q (w 0x1b6e1c385e30d56 0xe6c23d8479153d 0x2f43f387f115ce 0x2a7e2b4854e817b) (w 0x122a573c21b0619 0xc2257bc6d11336 0x36c1854af9865e 0x157c10a861a95f7)))) (q (q (q (w 0x7a42af4afd8af6 0x17a416085da95ff 0x157c01b83b69603 0xecc2b24b038aba) (w 0x15744908564960b 0x2c1e2b986149243 0x166a584c5e50c3d 0x1622585c22907ce)) (q (w 0xb042ee4b0d8432 0x17943104b0f8bd2 0x2c4e05e87fb1623 0x176258ac6ab070d) (w 0x17f258bc5e10a66 0x2c662ec85df05de 0x168a541c2491505 0x12e425a85a38492))) (q (q (w 0x1bcc49385bf0b8a 0x249e2b487ef0fca 0x148c58dc8ff0c05 0x189431084ef0bc2) (w 0x1fcc21a87fb0ad2 0x8f42cd4b1d8fea 0x44c085801707de 0x14d42a7839d0946)) (q (w 0xe1c35586cd0dba 0x12f425c84b50e8a 0x1f943f08b1d094a 0x1f9c3f787a90f4e) (w 0x249c38986df0ad2 0x1fcc1fa87f5086a 0x144428b87ed0fd2 0x2b7c31243ef8ff2))))) (q (q (q (q (w 0x180c38387090da2 0x1fec2b486210bc2 0x1fe43fa87f3142a 0x262c31243ef87de) (w 0x2c4c1f787ed0ff6 0x2f43f887e70736 0x1aae22685cc87df 0x21420c89e90a4d)) (q (w 0xce449946df886e 0x1ea629786188e0f 0x149c56fc4e10831 0x2c7e31287fa963b) (w 0x8c230845f1559 0x155420b84890ad6 0x1b9435986bd0a9e 0x1b5436786d70e26))) (q (q (w 0x1ace1d18523136e 0x2c4c53b8409163d 0x1fc43f3839b017a 0x19840b843ef87de) (w 0x106c35bc6b70df2 0x13bc29346bd810a 0x1c4e31087fa8dab 0x2402556c10505f9)) (q (w 0x1bc1f94b13864a 0x1fd2590c5990b2e 0x3aa591c7f3153e 0x3ae3f18a33064a) (w 0x1acc277861f0ff5 0x28ce3f787a70fca 0x2f41f78acf0e25 0x1c4e4c0841a87df)))) (q (q (q (w 0x231a567c98b0c3d 0xe841f74b258746 0xe6c2018b1e8743 0x165c3f887e70742) (w 0xe861f780bd0a6e 0x1fea1f7c5730b91 0x75c2a84b1f959e 0x2ca60428170964f)) (q (w 0xc22595c31706d9 0x1862596c30b0066 0xe0c29c4b2f8666 0xbb606982ec8a73) (w 0x7d216ac1bd05a9 0x6e40fe41f58372 0x11a61c0846883fb 0x17ea2fcc5490bf1))) (q (q (w 0xdf41de45fb8a92 0xede1be83b6877b 0x11aa169c1bd05a5 0x6ec11f446b8702) (w 0xfce1bf83f2847f 0xee20fdc1b903f5 0x15242fb43b986fa 0xb460de82d08bef)) (q (w 0x17f24a7c549129d 0xdfc49145fd8a92 0x161e2a285869247 0x16322c4c5450b11) (w 0x151c2dc458d8a8a 0x162e2a2858a8b73 0x29b24b2c1bd12c9 0x152452c4a6d86ca)))))) (q (q (q (q (q (w 0x2a3e1be8a8e94b3 0x254255ac5491569 0x14f42b849518372 0x178e2a085e28ae3) (w 0xaea115c1b30455 0x6c40ef42bb836a 0xe9e1ba83a683bf 0x2b2a0dbc1b70a69)) (q (w 0x150431845358222 0x2afe1bc8abe8c63 0x25624e4c1c51391 0x12bc487495986fa) (w 0x4060048100921f 0xa359c4ad0d65 0x18d400146338c66 0x18b631680028c6b))) (q (q (w 0x702001c62f0005 0x19a40e0462f8cce 0x19a633581c08ccf 0xe1a0e0c66d0381) (w 0x1aa41c3466b8d4a 0x195e3848656870f 0x1962326c6f90c99 0x1a8432846598dae)) (q (w 0x196e350865a8ca3 0x19c2336c70f0d5d 0x1c3c33a46718e1e 0x18b6388862c8ceb) (w 0x19aa333c7110ccd 0x1bc4323466b8e22 0xe37880028c8f 0xe1a334c6f10cd1)))) (q (q (q (w 0x1b3432543878de2 0x18ce36686328c97 0x1922350c6cd1629 0x1a5434246498d2a) (w 0x18d634a86348d0b 0x5a0dcc1b9002d 0x6fc00b41c7838e 0x6ee0dd8016837f)) (q (w 0x5a0dec1bd002d 0x1ee400b41c5838a 0x1a963e480168d2b 0x5a354c785002d) (w 0x1f5400b46af8f9a 0x1b5e3e880168d9b 0x5a378c767002d 0x1c7400b46f98fb2))) (q (q (w 0x2600481d4802f 0x752007c00f03a9 0x1eec0ea40138026 0x14ec1bd81b683ab) (w 0x14ee23d8ab4836f 0x1a520dfc383037d 0x2164352469586e6 0x75642d81d48d4b)) (q (w 0x1aba354c7910d51 0x219c36646af90be 0x1b5e43186d68d9b 0x1be2378c7710de1) (w 0x1ca400b46f990d6 0x18c60da8630802f 0x402384c06b1425 0x11ec58f41018a8e))))) (q (q (q (q (w 0x2f43f887e70736 0x37c35f470f8742 0x1c3c1ca846901c2 0x11a235fc5110742) (w 0x1c3e07081bd076a 0x6f2388c0310771 0x176a38ec00f0012 0x1732394c46901c2)) (q (w 0xc941b64767881a 0x1a0e31986828ee3 0x1e1630389a30915 0x2bd23dcc8e90c15) (w 0x11e454a47bb8296 0x176c23d85de8f93 0x1f462f38b068f9b 0x1f5608d8117037d))) (q (q (w 0x11a23ecca110b85 0x23ac305485981b6 0x9dc2b3885b86da 0x1a42431c5cd0b92) (w 0x23ae00780130012 0x10624d1c2291509 0x21421c86b78d6e 0x2ad60a58aa6952b)) (q (w 0xc2a543c2b9150d 0x27f2565c2cd022e 0x11742454b15820a 0x2cc61da8690963f) (w 0x2a82599c2130611 0x133c3e84b3581f2 0x2cde35f87f68fa3 0x105a3c2c0fb0f09)))) (q (q (q (w 0x1732492c5bf124a 0x16842cb4b398b52 0x2cf60b787869677 0x2cfe2cf82550b71) (w 0xdc25a0c9210fe5 0x1da25a1c2770622 0x3ec2454b458296 0x2d2601781b8968f)) (q (w 0x2b5a3c2c31b0f09 0x181a56bc4b301f2 0x26843828b4b949e 0x199c3748570969b) (w 0xe8c04289c08ae3 0xe741d18b408ccf 0x7a402546e98fe2 0x1a7c1b649c18286))) (q (q (w 0x23143b887448d3f 0x66c0ce81970fc6 0x2d060a289e08ee3 0x28ca5a7c4030b2d) (w 0x17443f98a770856 0x1fe43f885330a6e 0x14a2519c3a1017a 0x2d4e34e8b5192f2)) (q (w 0x2942475c7f111d5 0x14dc2e88a770812 0x2d5e277862496ab 0xe8c3f985370dd1) (w 0x2d661d0845d0912 0x14dc11e8b311241 0x119c05e87f113c6 0x17b44754b318742))))))) (q (q (q (q (q (q (w 0x29dc2e48a510aee 0x166420084030466 0x1fc43f38b210b2e 0x75c2af4b5b817a) (w 0x141c1cd4b5d8ace 0x1da431285058a0a 0x2d7e3f887e70296 0x1572546c47f1519)) (q (w 0xd5a5b0c3ad0aea 0xe3c5904b6385de 0x2d8629b8b6096cb 0x2d9e1eb83d30b91) (w 0x2da62e683dd0b95 0x2c625b5c2ab0b9d 0x14dc2cb4b6d8a6e 0x182c17185e296df))) (q (q (w 0x17ac23185d896e3 0x2dc65b8860296e7 0x176a5bac3ad0ac5 0x10d42944b778bda) (w 0x3c40878b3c96f3 0x17141fe85a2821f 0x10622d1c5690b7e 0x159c47b4b3d87ce)) (q (w 0x15941eb855e96f7 0x2bde57b852496fb 0x1fd45bfc5a50c49 0x253c5744b81886a) (w 0x24dc5284ae98bfa 0x1acc3f949378b4a 0x28ce5198b5a9707 0x1b4420b84e10a45)))) (q (q (q (w 0x1224360899b12fe 0x14cc29b8b82970b 0x1fbc3f38b2116ae 0x2e0e20987a70fca) (w 0x7ac34889f7158d 0x2df416282cf11d6 0xe843f385370bbe 0x15a458b8686958f)) (q (w 0x2b1c3f98ad10746 0x16842d285ad0fea 0xe841c78b811706 0x17445b28b5a8d0f) (w 0x2b1e3f385a514a2 0x16b40708b770025 0xe3c1c88b2108d2 0x14dc47b86e90afa))) (q (q (w 0x2e141ce83a30fe6 0x117456387f5086a 0x104c3f887e70d0e 0x1f8450a87eb0ff2) (w 0x2c82343c7fb0fee 0x1ba629b8b6f0806 0x53c1ab85d30c41 0xe3c1c8850b1642)) (q (w 0x1f9c2d28a33158f 0x1572519c51f0826 0x27dc2c887f30762 0xd641ab85670ad2) (w 0x142c2d0814f15b6 0x2d641c78391158e 0x10d429186cf1342 0x13bc28e8a330fea))))) (q (q (q (q (w 0x1f843fb87fb0d0e 0x104c3f387eb142a 0x2dc2343c51f0ff2 0x1bbc380853f070a) (w 0x92410382e30c6e 0x23a42e289050c16 0x2b6c36986d11422 0x5ba103c5690a46)) (q (w 0xf7c4b54249930a 0xc6c17e42e387b6 0x1e9c3f78206870b 0x148e3fa87f3086a) (w 0x1bd437f88e916e1 0x13cc27885a30d42 0x1a8a2d1c569040e 0x255449281b707d2))) (q (q (w 0x2a0a351c4350ad2 0x14fe591853f0dc2 0x1bbe2f682c50bb5 0x2c842be85ad11d6) (w 0x1f9c29b83ad11ee 0x13940874925871e 0x1bec49589790a4e 0x18942d085bf0dfa)) (q (w 0x1fec05e8624821f 0x1d1408787fa92ab 0x2c9c01c410f897a 0x106436e807f036e) (w 0x279c27984e10d42 0x1fbc0218527119a 0xd52021c3bf0fca 0x8f42938ad90baa)))) (q (q (q (w 0x1bec4bc80430d22 0x1f842d085bf0de6 0x2c82519c4350fee 0x119c519861f0ba2) (w 0x1fcc1c787e70946 0x1f843fb87fb124a 0x8544754a338826 0x1a8a541ca890616)) (q (w 0x43c519839d14ca 0x129425a84bd0e8a 0x24943f985690b46 0x1fd421a8955077e) (w 0x1e9c3f287ef16fe 0x1fec3f087f90826 0xe6a087c6870fee 0xe845ad846316aa))) (q (q (w 0x168e2d287f10fce 0xd624aac5d10c41 0x2b1e11e8a3382a6 0x1b7437681b70a7d) (w 0x12d41fa86a30d42 0x148c1cd85690972 0xe8459884630fe6 0x1f943f787f10fce)) (q (w 0x10d43fb87e10ff2 0x105427645238fea 0x249c46786cb02e2 0xe6c3f9843507ea) (w 0x117423186e90fea 0x2f42d1852316be 0x104c3f887e70742 0x1fec3fb87e10ff2)))))) (q (q (q (q (q (w 0x14643c3810f09de 0x1a5c1b645238d0e 0x2aec46787e301d6 0x514475816f0b06) (w 0x3c42cd83570466 0x9dc1f985ed0ba6 0x2c8456386210946 0x16945b382e316d2)) (q (w 0x3ae1c787f90fce 0x14fe089810b0d21 0x252c0a880e701c5 0x14fc25183af0d22) (w 0x81c25284bd0e8a 0x1f9c07587f5086a 0x13bc3fc87a70fde 0x24943f985190f0e))) (q (q (w 0x2b1c20986870fee 0x147c1c7850b0ff6 0x1f8408785230722 0x3ae4aa8b2081c7) (w 0x1bec3a289790085 0x16fc25a84bd0de6 0x1fd421a8569040e 0x1a4407585a10b4a)) (q (w 0x38c233849b093a 0x249428587f3158e 0x13bc291838f0722 0x1f843fb87fb021e) (w 0x1fbc3f3851f0d0e 0x10e3fc84130f4e 0x38e1f9800d08d1 0x16e2075c3a30911)))) (q (q (q (w 0x43e2cf85970466 0x1892103c23306b1 0xb2c18445238b62 0x168e18889328a7f) (w 0x1712343cb7f0ff5 0xe8c50887f316f6 0x2ca435e8661073a 0x1da438f814b0872)) (q (w 0x68c0cb81a1118a 0x1a8e3fb80430fda 0x197c29b88e91571 0xe741d18aa70fe6) (w 0x122c246845d09d2 0x3e43fc84b30fee 0x1dc45a2816e8ddb 0x1bb436288e31256))) (q (q (w 0x1e1c351874501f2 0x10c3f687f90a2a 0x1faa343c6870fea 0x10c3f686870a22) (w 0x10e02187ed0a5a 0x7d2343c33306e1 0x1a8e2af855d006e 0xe6a376c5a70b2d)) (q (w 0x130c1cd47698afe 0x15e42ae47718992 0x15741ea8b028f4f 0x135c268839a8fdf) (w 0x11fc20488c8924b 0x249e2d385c89193 0xe6a499c5ad0c49 0xd1430d49558b56))))) (q (q (q (q (w 0x17cc19686169573 0x2c5e2f9862295a3 0xd541ac80dd05a5 0x2c8e1f38b3a9643) (w 0x2af2598c2c9061d 0x15642514b3b8856 0x186c30c830d08f6 0x18625a2c339022a)) (q (w 0xaf41ab4b55865a 0x2d6e19b861a96b3 0x86c30d4b5f8af6 0x2dee2d285810b96) (w 0x1f7a5c0c391166d 0x16144754b8381f6 0x24ca59bc5ad166e 0x25ac3fa4b8789de))) (q (q (w 0x2a3a5c4c42b086a 0x125c2ae4a8f806a 0x249e22589269717 0xf543f784930741) (w 0x2e363f388f70a6e 0x2d525c7c42b0b99 0x8cc1aa4b558bd2 0x2c225c9c2cb1723)) (q (w 0x1f9c2bc80bd0dd2 0x2e562778622817b 0x17725cbc0f702dd 0x18825ccc5e9058a) (w 0x1f9c3b88b9b8b56 0x1fec02185e50fe2 0x245c2a747e78fee 0x12242ed86c10a66)))) (q (q (q (w 0x11dc23483a301c2 0x2f41d087f308ba 0x1294209856707be 0x2e0a05ec7eb0bca) (w 0x177426b87450596 0x13744db845d0742 0xe8c2528b850fc2 0x2f45c68b890fe6)) (q (w 0x10c2f287ed0826 0x1f9c3f587f70ff6 0x2c442d08af0817b 0x179430a85670fda) (w 0x1fdc05e87ed086a 0x188205ec0430ff6 0x169431043a18b66 0x1fdc3f8c5e50fcf))) (q (q (w 0x2f43fa80430ff6 0x1fdc3fd85e5172a 0x1ca42ec40bd8086 0x1fce1658aea8e53) (w 0x16443fac2eb06a9 0x1ca43f08621166e 0x185430c8b810a22 0x1afc26987fb0bca)) (q (w 0x10e02187f7017a 0xe6a05ec21f0b11 0xfb41cd44d38b4e 0x2bc612a823e8d7f) (w 0x173259bc5ad0c41 0x26325c0c5a90546 0x12bc5a3498d820a 0x2e0e56185c2968f))))))))) (q (q (q (q (q (q (q (q (w 0x16ac3124b858a4e 0x1bb61f686ec9713 0x1ac247fc8ff0a49 0xe4428546b18cd6) (w 0xa141448636971b 0x2e7e0a28170973b 0x2c7a53ac40314e9 0x179c2ec4b1f81e2)) (q (w 0x28d25d1c4631743 0x2a341cd44438886 0x173a171c5a505c6 0x2a3630b8a358436) (w 0x29ca5d2c2a10b99 0xb3c1ae4a738aea 0x2ea6563894a974f 0x182a5d5c2c70bb9))) (q (q (w 0x1c1c3a24bad91fe 0x1a8437f47078fbe 0x177457a8aec8dff 0x2bb63f0845d09d2) (w 0x3c408280f90e0d 0x17943f08aed0916 0x1b3c4d086d91256 0x168c30347078a4a)) (q (w 0x5bc2f087df01e2 0x1fac2748aed15ea 0x1f8428d87870a2e 0x23aa2d1c0430fd2) (w 0xc2c10a832b1722 0x1f7c3a282cb1512 0x122c078810501f2 0x1c1c3fc87e10b46)))) (q (q (q (w 0x1b4449589a111d2 0x1fac29286d90d9e 0x145c3fb851b0f0e 0x23aa2d1c0430fd2) (w 0x186454d833f166e 0x285425785e50e8a 0x145c3f585a3094a 0x1fec3fb80430fd2)) (q (w 0x12b429445a38fda 0x7cc1d985628e0f 0x1fe658d85288e8b 0x2bb62bd83470c35) (w 0x2a0a3d3c3a90f4d 0x2b643ef85ed0596 0x2a843f080f1020a 0x1fac3c384dd09ca))) (q (q (w 0x1fdc5c385170a36 0x10c3f485a30ff6 0x2a0e2f28b948fc3 0x1fdc54185171429) (w 0x1fb43f085a30ff6 0x17122d1c0430fd2 0x11044a387e19586 0x2b664a58356942b)) (q (w 0x1fa258dc0fb05fd 0x10e2d180430a26 0x2aca2d1c5f30c31 0x17b43114b9581ee) (w 0x2ec62f68620975f 0x17ea5d9c3430c35 0x2ede30b8bb58902 0x2e0e2208b83128d))))) (q (q (q (q (w 0x16725dcc5670b89 0x14dc4904bbb8ba6 0xcc06d81b8977b 0x18bc33a822a977f) (w 0x19d611e83588457 0x20525e0c23b0b35 0x1b642934bc3864a 0x2f1e11c835c978b)) (q (w 0x1f7a5e4c5370b3d 0x25e44a347df9496 0x2f3611e835c9797 0x245246ec8dd04c9) (w 0x2745254bcf896a 0x140427e839a97a3 0x9e413d81c089fb 0x4c00787ac8a03))) (q (q (w 0xc8c31b4bd3901a 0x2f4e0048bd297ab 0x2f5e24084770bb1 0xd625ecc09704e5) (w 0x14dc5eb4bdb8472 0x2f7e148827097bb 0x9d25f0c47708d1 0x23525f1ca5f03f6)) (q (w 0x249c53c48d581f2 0x7942af44cf899e 0x2f9623b8858924f 0xfca5f3c2c506a9) (w 0x2fa62cf8599080a 0x2dc25f5c9e90831 0x20345e946ff8dfe 0x2f4e167835696e3)))) (q (q (q (w 0x216e13f856910b5 0x7ea5f6c2570c49 0x14dc59f4bef8432 0x17a42ed4b3f96de) (w 0x7941374bf1858a 0xd6406e835497e7 0x2fde0a5817097eb 0x18fc5fcc1d704cd)) (q (w 0x2ff62d085c297f7 0x18aa5ffc9530aa1 0x15742b2856703ae 0x7241488a049803) (w 0x301631f82649807 0x19fc1334c078452 0x302620084548cff 0x6f24c9c99306d9))) (q (q (w 0xbbc1684c0b81b2 0x1812606c5df0bb2 0x90c5144c0f91d2 0x30460f7830c9453) (w 0x304e0dd81b904e9 0x264a60ac2550b95 0x8640fa4993862e 0x1cba60bc55d0aca)) (q (w 0x9fc13e88970892 0x306e1d68c169833 0x165a60ec3b50ac9 0x1552578c59f15e2) (w 0x10342854c1f873a 0x308e31186211843 0x22a2612c2810e45 0x18fc1314c279416)))))) (q (q (q (q (q (w 0x2cae13f8b2a9853 0x1592615c2a106e1 0x1702616c02f0062 0x45c4bb4c2f8ace) (w 0xd42b24c318236 0xc2408d8c0a9867 0x77444a4c35861a 0x30e62ee8898986f)) (q (w 0x189261dc5730abd 0x283c2694c3d8b6e 0x18b433981de89a7 0x30fe2f28ac48ce7) (w 0x1ca2620c57f0b91 0x17645cd83810ee2 0x18825cdcbd70bca 0x2e6e2f28b9b0a8e))) (q (q (w 0xbac2a28b370e39 0x2e6c30c8a9b0c2a 0x176c2ec838101c2 0x10142cf4b9b8bca) (w 0x10e435e44058b32 0x311624887289887 0x1c6250dc27f1435 0x1caa623c0870122)) (q (w 0x311e62387930106 0x31162ec8bd71889 0x1712624c3a30835 0x10d45794c4b8872) (w 0x30de61b880895e7 0x2fae21a8beb0a51 0x122a626c3a311a9 0x7744c94c4f820a)))) (q (q (q (w 0x314e2d4859898a3 0x20444f88af50f3d 0x1a6c4678a110b82 0x159c536836d0d2e) (w 0x2cd24f8c3111092 0x22443b187a5095e 0x30c4f88345113a 0x146c13885650052)) (q (w 0x30b4289841f0766 0x51403681bd07e6 0x167c22e8b9b06b2 0x166412b82590b42) (w 0x2e8c62985530a96 0x1c7411984050736 0x18644b28a9b05d6 0x15141c085db01c2))) (q (q (w 0x27c62ec8c450c2a 0xfcc00283b7182d 0x315e0828ab298ab 0xd6428b806d07e5) (w 0x167c4f883910e52 0x1c744b28233080a 0x151454d861905d6 0xe040708c450c2a)) (q (w 0x10624b2c5db0bb2 0x9fc41b49f1886a 0x31162df85c1086a 0x316603f80c3188d) (w 0x316e41b80910f19 0x317639c82991089 0x229400780090d99 0xa4c146800898bf))))) (q (q (q (q (w 0xa4c1468c5e98c3 0x3c00487b098c7 0x6e41374c65904e 0x75400780090376) (w 0x9bc0328b4898cf 0x4c6324b4984e2 0x31a60ab835898cb 0x319a635cbf51691)) (q (w 0x31ac1ac4c678026 0x319c636c22d18d7 0x1aa2637c7910f36 0x4c3cd8009001e) (w 0x120c2fc4c718f36 0x31d63128c738c42 0x2400780130f69 0x4441874c77907e))) (q (q (w 0x1f344a74c7983da 0x23fc3034c7b8bb6 0x31f65be83b691ff 0x20e263fc5370ac9) (w 0x157a640c8410746 0x8541374c838a6e 0x31cc4994c858436 0x23342a84c738b5a)) (q (w 0x322623c8468990f 0x322e28c86230bba 0x954533ca670bf1 0x16cc6014c8d92ce) (w 0x32462d68598991f 0x8b41ac4c93845e 0x17de53385f6992b 0x299e21b844110f5)))) (q (q (q (w 0x281264bc4f50f01 0x1cfa64cc1d10b52 0x173a64dc77f097a 0x11044804c9d8896) (w 0x208c27a876c993f 0x328e4f384189943 0x5a652c5a50b95 0x26e051809b013e)) (q (w 0x2afa653c23106b1 0x2fa21f4c3eb07d2 0x8e42cf43eb8472 0x32ae25789b69953) (w 0x3212656cc971139 0x37c2ee4caf8472 0x14442344bd397a6 0x32ce25e8b829963))) (q (q (w 0x30b465ac1f104e5 0x2f660f18bd8996f 0x21c13282290b35 0xcc1394cb98f0e) (w 0x32f66058cbb805a 0x142a65fc30d0612 0x120c28284091316 0x95431289671983)) (q (w 0x33161178c529987 0x185c30c83df1619 0xf3c00e803e961b 0x115c1c78458803b) (w 0x11661ca845488af 0xbbc542806b06ad 0x95412b826e998f 0x332e2b485c09993))))))) (q (q (q (q (q (q (w 0xaa46384ccd84fe 0x174c29c4ccf8546 0x12244d6841699a3 0x299653285c2935b) (w 0x334e29486d31422 0x106c1e7801f007d 0x335621b80b90a52 0x189266bc4090a15)) (q (w 0x172a660c6211982 0x2cf465c4cd98ae6 0x1b64367863f13ce 0xa443c38c470a4e) (w 0x113c3cb842b04ee 0x114438c84470f26 0x16cc31284ef16d2 0x16cc3cd87911982))) (q (q (w 0x2cf62f98620889f 0x23244b54cb98b4a 0x16043cd879116f6 0x33761a1837099b7) (w 0xc3266dccdb16fd 0x336c6384cdf8932 0x11441cd4cb99972 0xf7c1ea88f699b7)) (q (w 0x2dbc2d587a499c3 0x15ec2af4ce387da 0x167c4fb878a99cb 0x1e4423286a907e2) (w 0x2bc2673c5370f9a 0x7a40f282d1001a 0x27dc63885770abe 0x2dbc2cf8b3f04aa)))) (q (q (q (w 0x1e92674c5370f22 0xe6c67385d90bd6 0x1e441d983a919c6 0x2c62671c5370f36) (w 0xfcc1ca870f0c4a 0x14dc3cd87910dd2 0x339e037859319c6 0x33ae1db800708d1)) (q (w 0x33b61da84670d51 0x1f346768b6519d5 0x164c0378ce70bbe 0x2d9667185370f22) (w 0xb42673c98304cd 0x340368cef86b2 0x16b463881e907e6 0x17642ef8b1905de))) (q (q (w 0xe441d68b7d01c6 0x10142cc8ce30f36 0x1e92071c53716ca 0xfcc00283b716e6) (w 0x2d9420280e30736 0x338c29b879b0f22 0x17642f78ce881c7 0xe543e6846316e6)) (q (w 0x31ec1854b658a6e 0x72c2c686a30582 0x157c111830c99d3 0x31c42ed82d103d2) (w 0x2c6424f8ce90bfa 0x2d941cd85a70b56 0x3411d823d076e 0x338c3cd8791000a))))) (q (q (q (q (w 0x38c2cf8b6f04aa 0x255458c449f8a6e 0x1e441da8ced16ca 0x38c5b785370f36) (w 0x33ac2d58b1896cb 0x1bfa674c5370736 0x1c142df8433085e 0x122436089a11422)) (q (w 0x11f40a187410966 0x16342ec822308ba 0x1e942d285eb0f3e 0xd4674846d17ba) (w 0x2c0c1db85670056 0x1e4424f8b650f2a 0x14dc3cc878f0f36 0x1e8c6718793073a))) (q (q (w 0x11b60718b6f0b42 0x38c2cf823d0f15 0x12cc3c2449f8a6e 0x3540a187410b7f) (w 0xb3c2ef845d177e 0x7a40f2878915e2 0x1e442f68c71042a 0x14dc2cf8b6f04aa)) (q (w 0xc2c3c44b658bc2 0x50c3a084b30f0a 0x11740708bbf01aa 0x17845b28b19129e) (w 0x1e5424f86a90e52 0xeb41d883d916fa 0x38c236839107aa 0x14dc3cd87910f46)))) (q (q (q (w 0xec629b8b9a81c7 0xe6a071c0e30f4a 0x2cfa1ecc5a70aea 0x17b41ec858d071e) (w 0xb042ed87cd0bd2 0x8d45b78c1718e2 0x1e44002806f0476 0x14dc2b282190f36)) (q (w 0x8fa236c0e311ee 0x38416286a903e2 0x1e9224fc5d90bb6 0x11b40e7849f0bda) (w 0x11b629b80e30aca 0x11b463882330f15 0x23dc29b85650432 0x113c2e6446d81c6))) (q (q (w 0x176c162878a889f 0x8642d68c710bda 0x166407188f70aca 0x38e3d2853708da) (w 0x1e8a236c5790735 0x127e25284ad0c36 0x15d641784b30e91 0x1e163a184b30df1)) (q (w 0x309a4a7c3330c35 0x1d525b2c893095a 0x226a5dfc4ad0966 0x338e5df8761095e) (w 0x33a644184bd0ea5 0xbbc2ea80e105a9 0x338c674888e99db 0x1d7c257889899c7)))))) (q (q (q (q (q (w 0x33c6146837099d3 0xb52679c06704dd 0x33d6186830901b2 0x9ca4adc23b12b5) (w 0x104403d4cf399e6 0x994585841899ef 0x1c643c98c47086e 0xa8463847878f0e)) (q (w 0x38c3d04b0b854e 0x12042694cf98f3a 0x9ca269c61b0c2e 0xd5a67dc21f0432) (w 0x136430a42c38586 0xe4c2a483990a8a 0x33fe11c8a8499fb 0x2dc2680c4ef14c9))) (q (q (w 0x1362681c2a70542 0x2f92682c38f072a 0x4746184495892a 0x29d61bf8a74823b) (w 0x1c7200ec2050039 0x744647471d8026 0x1c3e1c0870e97cb 0xf62618c1cf18e5)) (q (w 0x280458c43d98a8e 0x2c365058b0c9633 0x2ba5a2c4c31689 0x49a056c0ad000a) (w 0xfca057c125000e 0x4962cb859900de 0x2f4a093c1d50e39 0x744601471d859e)))) (q (q (q (w 0x10dc043841a97a7 0x209c6324c038746 0x1f342fe85da98e7 0x341e2d28810991f) (w 0x23dc29b83a5076d 0x34261a78370874b 0x342e01b855917dd 0x343644084370e79)) (q (w 0x343e38b84370ee5 0x319c688c32906e1 0x345608b8aaa9a27 0x49268bc40107e5) (w 0x346e1cb8d198a8e 0xca44754d1d8a86 0x1c0fc48eb865e 0x151c2e542d585aa))) (q (q (w 0xe8c45a4d1f8a8a 0xb41864d219102 0x34960f78b0c9a47 0x349e08b82cd061d) (w 0x1632692cd250619 0x1c62694c55f16fa 0x10d421c8797034a 0x22d42b488c09a57)) (q (w 0x34be3e487289a5b 0x16642cb806f047d 0x1bc128823e9a63 0x3b2699c9e316de) (w 0x2c9c1864d35890a 0x1cbc21c8872964f 0x29405086a89a6f 0x166420285b89a73))))) (q (q (q (q (w 0x22c42b488bc9a77 0x304e0098c129a7b 0xa4c0ea8c61001e 0x4c37c4c61851a) (w 0x34fe4548009001e 0x166263ecc7d0ac9 0x16cc2274d418a72 0x350e06b8158889f)) (q (w 0x1f2026c3e30099 0xa9c5314d458822 0x352608a830a9a8f 0x335a6a5c5910b95) (w 0x280a66bc5cd0bd6 0xb2c63d4a038a62 0x35362d9862498f7 0x353e2d985f70741))) (q (q (w 0xac26a8c25506a9 0x84c29f4d53834a 0x22943ee47f38fe6 0x3c00981be8fbb) (w 0x49a6aac5430012 0x4c0dc4d57857a 0x1ce421c887c9ab3 0x19a633486929ab7)) (q (w 0xd0c349c29306e1 0xd6403681589abb 0x15a43024d5f97ea 0x358e11c8c6a9ac3) (w 0xe0c1bf838b021d 0x5240a38634821f 0x35964fc8538828f 0x355a6b3c09704e9)))) (q (q (q (w 0xd726b4c29f054a 0xd41864d6b81ae 0x14fc019830a9adb 0x355c1854d6f8596) (w 0x1ab26b8c03303ce 0x14943cb4b9d973a 0x8cc49e8c309ae7 0x2c00886a89aeb)) (q (w 0x348e0178d229aef 0xf761ee83db0c35 0x17ea1d5c3ab0851 0xc2a6bcc2cb057a) (w 0x95c2cc4d7b81ae 0x1c626bfcd3b1afb 0x4641854d818502 0x36160f783089b07))) (q (q (w 0xc2c18681e91aad 0x36260f48c7c9b0f 0xc325dbcbb7129d 0xa4c5f94d8b823e) (w 0x2b8e571861a9b1b 0x2ed630b8bb50c35 0x18aa6c6c2391b19 0x18ae18d84b301f6)) (q (w 0x363e3fa8c851aa9 0x364619683371aa9 0x1d0a6c9c3490c31 0x243ac800f0026) (w 0x129c48a4d958eb2 0xffc125820d079e 0xdac1b685290a4e 0x1a5c36780b70172)))))))) (q (q (q (q (q (q (q (w 0xf3e33088cf0c9a 0xffe19a81e10619 0x6ea48ac22d17e9 0x323a6cbc0130012) (w 0x3666199832f1aaa 0x4c00780090f7d 0x16c422a4d9b90ee 0x20126cec5cb0b9e)) (q (w 0x185a6cfc87903ba 0x36861b886210b8e 0x246d1c1bb148d 0x35540ea8013001e) (w 0x36842a485f31b4b 0x36861b882a11462 0x368a6d3c5e50c2d 0xcf41a181d51aaa))) (q (q (w 0x270c0044da39b42 0x36841a1833d1b46 0x270c0074da38b4a 0xcf41a185a51b46) (w 0x270c0094da39b42 0xd0c19e85a51b46 0x21c43e49c39b42 0x41407b87529b47)) (q (w 0x18843078ca49b53 0x16944e182a11b42 0xad60ee82b49387 0x36ae37884f50f8d) (w 0x36b600780130012 0x3c00980090f8d 0x36c60a5876c9b5f 0x1d243c580f91041)))) (q (q (q (w 0x1d1c07c88069b67 0x3c00b4da99b52 0x36be4498dae9b6b 0x317a4eac9d504c9) (w 0x7744b74c5f8026 0x1e2c07b80831b6f 0x36e63a487231052 0x260e13289830831)) (q (w 0x36ee40a81dd1165 0x24226dec4490b9d 0x36fe57089098122 0xbfa6e0c0910839) (w 0x15c5144dc3820a 0x333202bc26704c6 0x2a1a526c27f149a 0x18144a685510bc2))) (q (q (w 0x2a1e47486390dc2 0x32426e2c32510b5 0x1b8c2a84c918466 0x371e13f836a8dc7) (w 0x16e26e4c31706d1 0xccc1844dcb8822 0x22742f688989b9b 0x331c47081b89b9f)) (q (w 0xbc4184830b0066 0x2444394dd185de 0x3756048896e9ba7 0x27f26ebc09102e5) (w 0xd5a6ecc27d0106 0x1a143804ddb82f2 0x15242a286148d0b 0x29bc46288428e03))))) (q (q (q (q (w 0x29be10d82ae918b 0x9ba6eec00d05a1 0x2c626efc3550606 0x37861c18381071a) (w 0x2caa6f1c2cb0bb9 0x20ba4c8c3171322 0x73c53d4de58472 0x169415585cc94f7)) (q (w 0x37a6467816e9bcf 0x9ca664c1ef1991 0x20c0b84deb83c6 0x37be04187949bdb) (w 0x37c6140818d0e59 0x37ce14782950d01 0x2c12331c4b90cc5 0x840ef4b0583e2))) (q (q (w 0x34a20efc26304ca 0x25da6fac55f19f6 0x2df41cd4df782a2 0x18bc33881de9bf3) (w 0x19c60ee855083bf 0x9c26fdc0f102dd 0x6643ba4dfd8476 0x38066168c7c9bff)) (q (w 0x2c8e4948b2313e1 0x9ca701c09102e1 0x220a702c0a503da 0x15cc30b4e07832e) (w 0x382e26a86189c13 0x339629b81e519c9 0x1a02706c3d90b99 0x166a707c2970522)))) (q (q (q (w 0x312a708c5a707da 0x1f342344e138516 0x84c0fd4e158bbe 0x38660d188829c2f) (w 0x2b8270dc07f04e5 0x186270ec8cf0d9e 0xeda70fc5e9067a 0x40c3144e2187a6)) (q (w 0x389617589dc9c47 0x16cc3128b690a09 0x9cc21385649c4f 0x149c2d08b569c53) (w 0x1a7450889790b86 0x17845154b578d36 0x38ae29b8b7c9457 0x2fba716c4b50d59))) (q (q (w 0x1a5c6e44e2f805e 0x32726e4cb97119e 0x17943114e318afe 0x38d621a89009c67) (w 0x36f271bc51b10e1 0x10341cd4e398ace 0x5ca71dc5cd141e 0xaac6de4e3d85f2)) (q (w 0x9a40b583009b7b 0x388e07e8e2282d7 0x38fe36e81b70aa1 0x390604680890c65) (w 0x10a2721c0e105a1 0x19e11f80670aae 0x37e22abc5a50b99 0x1e526fcc5370bd6)))))) (q (q (q (q (q (w 0x2ec43404e459b52 0x38ee23f8e3a9c8f 0x31f2724c94304c9 0xcdc3404c7d8a6e) (w 0x1b1c25f4e4b865a 0x95c2cd466b8cd6 0x16d43b446c784a2 0x336a2dac5cd0b9e)) (q (w 0x336e2da8769889a 0xc2a5fccbf90619 0xa8c3404e4d8582 0x33cc65e4e4f8552) (w 0x30460f78c110612 0x216265ec2f10c41 0x17b42ee830b08f2 0x33cc65f48598582))) (q (q (w 0x39465b48cc0997f 0x27346d383df0179 0x38cc1ef8504817b 0x1862729c9cd1b4e) (w 0x2b442f9858907be 0x2bfe1118afe95a3 0x14dc5bbc2c116ed 0x37e62d58df89cab)) (q (w 0xe6a72bc2230b95 0x3c41864e598b06 0x172a72dc17303ae 0xa6c57544d389a6) (w 0x99272ec3330ae6 0x2124440827d010e 0xd6411482390086 0x1b6431f851b1cbf)))) (q (q (q (w 0xc641b44e618a4a 0x2042731c849102e 0x12b44604e658632 0x39866568e611ccf) (w 0x3982734c2cb117d 0xaea730c1ab02f2 0xa40a146838d06 0xc644f08c568053)) (q (w 0x1fc42488170f4a 0x1474052898893c3 0x23044f0815302a2 0x33dc0b349e1890e) (w 0x6044f08a4a99ef 0x9f452149e19cc2 0x18fc38182649487 0x10dc3c94e6b8db2))) (q (q (w 0x233c4bc86b90a52 0x2c52736c6970d3a 0x2c5613e83190106 0x230442488170f4a) (w 0x39840c089e10086 0x313c26f852493c3 0x233c4d0897915ea 0xc641b686970d3a)) (q (w 0x9dc42488170f4a 0x6044f08e671182 0x75c13049e19cc2 0x3c41ac830d0452) (w 0x24ac0b88173028a 0x7b465f42618c7e 0x8dc5194e6f8016 0x39bc738c9891467))))) (q (q (q (q (w 0x159c27886fe9cdf 0x10ac21f83fb0b9e 0x14944a385291176 0x9f413086d90e1a) (w 0x1e9473780430106 0x21b445588491182 0x24d473843fb941a 0x9441ac46ff941a)) (q (w 0x22fa738c2ad1cdf 0x14fc45f4e739ade 0x54c7388e758426 0x1bfc5068e731312) (w 0xe742b143fb87f6 0xfee73383fa8dff 0x3986730818113c2 0x1cf25a0cb4105f9))) (q (q (w 0x278439e4e619cc2 0x377e1168dde93c3 0x6e41874e6798ce 0x7540098009001e) (w 0x2f2c34e4e779aae 0x9dc148836d1176 0x2f2e45683111cce 0x22ec2158e710b9d)) (q (w 0x251c29481450ace 0x23a44bc81710c16 0x1a5c34c869d119e 0x10c13e808306da) (w 0x22b43d28e771796 0x14725e5c311095a 0x27240f68275014a 0x94c0b349c9845a)))) (q (q (q (w 0x39c60a28e6786b2 0x1a5c4678e7982e2 0x10c13e808306da 0x21ac3d18d3f1392) (w 0x6ac18884871796 0x31ec3ee49c99092 0x10dc43f47dd9aaa 0x39ee2928527095a)) (q (w 0x1b644718a191091 0x1f7464a80431cf6 0x146c0c08179195a 0x4ec09b83111392) (w 0x39844f0832b066a 0x57c1b449c98e7a 0x25e434b8af50a4a 0x2786346898f1372))) (q (q (w 0x22ea730c09d0a39 0x159c2de82770b9e 0x23a434b860b06da 0x247432f88cf0856) (w 0x4140a585bd82de 0x205c3c087a50632 0x30a73ec8c1095a 0x112404c85cd1a8a)) (q (w 0x64c73e88489a8b 0xd5273ec9c9030e 0x250c1344e7f9aae 0x3a0e1148e8182e6) (w 0x355a742c25506b1 0x19d44c48535040e 0x3a1e4568a0d06ae 0x5bc0788e690615))))))) (q (q (q (q (q (q (w 0x32b429286d91256 0x12b43d28e87028a 0x39f40c381931182 0x32b42924e7d9392) (w 0x27845a085bc9d0f 0x21242568311020a 0x28943fd49e18f02 0x82c03f81c11c82)) (q (w 0x5c4305835f04ee 0x24ac474836906da 0x21b436c86d111c6 0x3a1c12087db1156) (w 0x81c0a285bd01fe 0x205c19a832b1cee 0x22b43c087a513c2 0x230418884ad1092))) (q (q (w 0x64c0c38e7d026e 0x20c4b745bd9392 0x16f62de889c9393 0x27861ba8379091d) (w 0x75c12f82730085 0x1a0a12fc27700fe 0x173a0dac1b50196 0x392435c46838b02)) (q (w 0x2d061198126944b 0x10a65ac0a51969 0x39f613b827d1692 0xa1e18a828706d9) (w 0x269608289a515e9 0xe9a1b1c66906c5 0x160469d46698d62 0x1ac630c861b0ba6)))) (q (q (q (w 0x1494743c4dd1541 0xb1409386b1094a 0xdac1b18241117e 0xd4c4d28e7d0626) (w 0x1f6c45688ab0572 0xa1c367800b020a 0x51457a88cf0d2e 0x9f44654241902e)) (q (w 0xd5411482390086 0x2bd4330867b0482 0xd8a120c817028a 0xdb41b4828305b6) (w 0xa1c1208311134a 0x2bd44c488cf0d2e 0x5740a2815302a2 0x64c39e87db1156))) (q (q (w 0x90640b81810f4a 0xa0e13e80831449 0x8a4358c2390086 0x1e940c9873d06b2) (w 0x16f412088170302 0x8647338d568483 0x185c09c813d061a 0x4f619c8a0b0c32)) (q (w 0x232e29a8e670011 0x1861ac806102cd 0x28340a98e731311 0x20c4684a258672) (w 0x232c03089889ccf 0xaf409e8d7901d2 0xd5c19c8a0d1416 0x1862de8241144a))))) (q (q (q (q (w 0x18640a185e705d9 0x90629b8404827b 0x28e22d7c5af0b35 0x160426948cb8746) (w 0x2afa739c2a9144b 0x76c247839b07ea 0x10a4021839d07ae 0x14403285e70cde)) (q (w 0x56416981d70022 0x37417783011abe 0x50a028c2b906a6 0x25d406b80d1008e) (w 0xd54035823302b2 0x14445f86190bd2 0x129425586190c36 0x147412485250856))) (q (q (w 0x22ac5058487195a 0x266c31c81050fb6 0x2bd446786cf0cbe 0x4f2028c145102e) (w 0x157c2b2860d006a 0x1442de413d8ba6 0x1460bc80610356 0x77445d8cd91169)) (q (w 0x8b412a804304fe 0x370c1b6827706aa 0x233c15c86390d2e 0x25d457a89a50cbe) (w 0xc4419f8347102e 0x1e940a285bd00a2 0x129457b405182f2 0x17a45cc861908ba)))) (q (q (q (w 0x2bde11c8d66957f 0x359e2ea85d712c9 0x269273ec207024d 0x77445a4e898296) (w 0x8e409e8e8b8086 0x26241ac81d70082 0xae416786190602 0x14941ab8675094a)) (q (w 0x233c45f86390d9e 0x4143c087bb0cbe 0x12ac21889b4827b 0x32b409e439f873e) (w 0xd5c15c8e88827b 0x5a40d5813d0622 0x18402888170f02 0x18fc72f413d8b7a))) (q (q (w 0x32b439e85270db2 0x1e9428d81871a1a 0x1460308051027a 0x2622030c06b1279) (w 0xc2c1aa811100d6 0x4f67348339141a 0x22fa33ac2330b5d 0x16f4028813d1526)) (q (w 0x20c64a87e280a3 0xcfc1a38c5718ee 0x212209ec7ff0622 0x29413a405180a2) (w 0x397e13e8e668b7b 0x1f1a028c0511139 0xd5c18581530222 0x174c2af4e67941a)))))) (q (q (q (q (q (w 0x22ec45a89eb1c12 0x12b455187ba93d7 0x3a3645c877b1d13 0x1eec35c80830e2d) (w 0x14944838bf69d1f 0x241e4d9876b153a 0x39ec29284ad0e75 0x1dfc6878706953b)) (q (w 0x28961538a248e0f 0x23043c08e89102d 0x10c66281269cf7 0x18640ee85810ba6) (w 0x75c25289eb1572 0x110418085251176 0x92416286390d9e 0x52c45f865f119e))) (q (q (w 0x205c39e81050f76 0x17fc6138cad0f02 0x1cda4f5c2b9068a 0x299e533872b086a) (w 0x1a0a744c23906a9 0x25d445d8e91854e 0x92455f842b0882 0x1cf4082814b117e)) (q (w 0x273c6568781102e 0xd140ca819f13d6 0x39ea4f5c1890f4a 0x6544f587a5195a) (w 0x39bc1b849eb8312 0x39ee663800e957f 0x3a4e0288e6913d5 0x2cbc10c8e7b1311)))) (q (q (q (w 0x273c09c81111572 0x282c749830b0612 0x1444f58331141a 0x2a960a58aa49d27) (w 0x32b43c088c1095a 0x3a4c734830b01e2 0x1444f58331032a 0x227402881890f4a)) (q (w 0x205c358873c80a3 0x58c1ac82291092 0x289a358c0510356 0x64c28649eb887a) (w 0x1ac63d280510d62 0xd5a749c1810a19 0x3a5e2868e9582c6 0x1ac60288e930d61))) (q (q (w 0x355a74cc4831af1 0x4e418682190466 0xce461386190c2e 0xd643588e990bfe) (w 0x1cf274cc05102c6 0x1443588e9307f6 0x2f2c46043fb8326 0x4dc19a88490e7a)) (q (w 0x3a4c0c98e9907f6 0x143435882bd00a2 0x19740288e9700a2 0x1362028c89d00a2) (w 0x185c23f83fb87be 0xa3c138465d8c32 0x25c0de46b1845a 0x3a4e4bd89489797))))) (q (q (q (q (w 0x2f0e5178bc30e8d 0x28be5178a710e95 0x1d0237fc1d70dfd 0x29c62438da901f6) (w 0x375a74bc23318a5 0x7841394e9981f2 0x2b9c1394e9b852a 0x3c6cb4ae783c2)) (q (w 0x38cc1694d9783aa 0x3a760a88163162e 0x1ce40ee8a6d1391 0x273445885811026) (w 0x49c1a38aed0c36 0x186274fc0430466 0x1e7a750c5f3067e 0x238c49f8811134a))) (q (q (w 0x30c21585270db2 0x4fc09383a104ae 0x17c54d84ef0622 0x38cc4e68b11012a) (w 0xb4c0d581590bca 0x51406e8e9d138a 0x14475082b90a36 0xd1c4e688129d47)) (q (w 0x3a7c0828233024e 0x16ac03d4e9f9d42 0x95400680e702ce 0x39e719862505a6) (w 0x2d041a38585093d 0x39c74f87910a0a 0x3a840c989c506b2 0x3640a1449f894a)))) (q (q (q (w 0x27342f882d305da 0x3a8402383471536 0x39f64e28e7c9d4b 0x4f4753c9cd1089) (w 0x3a7424f878d0e4a 0x129415c851b0326 0x273418889a4827b 0x3a8c169878d0ffe)) (q (w 0x3a9473e814501ba 0x146c021813d0356 0x12940288ea10572 0x127e1d88812827b) (w 0x1e8473ec5e51845 0xe7424f84c51d53 0x249422283bb0852 0x13440028011012a))) (q (q (w 0x27140d58d5f09ae 0x37474e8ea302b2 0x14428d814506a6 0xd644e28e9e812b) (w 0x11162f287288777 0x14141c1801505a6 0x162224fc51701ce 0x2c1be8c170b4a)) (q (w 0x17cc28286170706 0x127c0e58b17167a 0xeec26b84d10282 0xeee0c989c506b2) (w 0x3a7e7508ea5024d 0x3a8e58b8c211679 0x3a964e282331d3d 0x24ac3be87bb1025)))))))))) (q (q (q (w 0x189427785250db2 0xb4c00a89250b56 0x3a942688e7d1d46 0x3a8e02889c506b2) (w 0x1df274fc7011d3d 0x3a8c0d54eab89ea 0x4f404a80510776 0x2d021ddc51b0086)) (q (w 0x2864188861b0b0a 0x141429286d911c6 0x10c75080e709de 0x2c5c24f4b4186b2) (w 0x2d0426b84d10a0a 0x1e6c0c983590e32 0x3aa224fc51b0f22 0xd647528b4189a2))) (q (q (w 0x2541dd849f0356 0x4f4028851b0086 0x14945418844812b 0x20c35c88cf0d9e) (w 0x2a8a1ddc1930e4a 0x1dbc24fc7bb09ea 0x2543c687ff0776 0x14428d8043027a)) (w 0x1cbc1148282812b 0x1440c98e9d06b2 0x13d9012 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1188999232510689289),(20,65288783413194361027068039),(33,1425454),(36,7822338328240803946633),(38,1049431082355728518),(40,1135030263950286935),(43,3367548648892260790728930442054176270729756678),(48,1094477526070419595),(51,38718451175941767950235793873742168235),(52,15167774859),(74,338958460036070900708941267449116541853783),(77,788217355763310608),(84,6420237140058287759494),(86,927837191354318991),(87,963870386419859607),(94,76473745663680668939780273),(113,133606166216734),(115,344407132007939307917413192642718380269712),(117,12618036865563303231567),(128,623993417178057513059625566343),(131,1094477526070411403),(135,138554572824763),(142,824246153117778006),(146,129757540368588),(147,1026919683100868776),(158,2776747701292219985234723289458720867061456927),(163,123615100178952994481725446),(181,6288294709540321106910483858055195),(218,2435204432949642608646),(219,2900067),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(239,411078048925814595148352666896638757109794),(250,819750800968704134),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981128999046),(254,1035927981531652230),(259,12550774938),(277,30225064149931420949954570),(287,837765199746654346),(288,133606166601898),(292,3579082725447916797974),(295,18112759891526742782501742838389424141),(303,3288653839),(304,1072112598092432306224916324366),(323,1441187618577784849),(345,1080969475564880016),(346,31435871654542306642878486),(349,168228769128466),(353,102816485163155),(360,837769598330101906),(361,1089971177462849682),(362,599232499111751435999570624679),(369,9335137994166119268546),(374,116560246309013),(403,2434136757675242939008448914014232),(421,1116998273120780440),(423,1116994424628682904),(433,30225396227354094496661532),(450,11437526291494759243798),(451,14794739153262386675778),(463,436896997912944662),(464,139104597450925),(466,8966162581944348033224),(467,12027736546106405347334),(469,7674777890850203615367),(472,139104933011687),(475,963883583378350214),(476,1035941177416278150),(478,1035945575865442438),(487,3200293065054567012813739536248985118822244366),(492,8892398124748299206850),(494,136903225057464),(500,247614305056168015007240699910),(501,1017926778034184330),(503,1121528814205984976),(505,113263389532298),(509,8597191663976556691608),(511,824254950418882710),(514,15168282794),(517,1135039063399211180),(519,8154384215269987958920),(545,8892357580805304344770),(546,9335174031210079502548),(549,8892357587952331268290),(551,9335137965575863779358),(555,1080987069898670224),(556,8265100726655300206736),(564,117661972979858),(565,133055135768722),(566,75264229494205887253414082),(586,14564352151),(591,3579064714899308666909),(600,170980568432728),(610,3247018808627060531226),(615,75264524646614667106132162),(617,75264524646614665025487024),(638,8412728729037172129949),(640,122105197422654854925770786),(642,9335079443521531822237),(646,138553499295900),(647,1085494518957400233),(657,139104395952333),(666,100616656593031),(668,16242229475),(669,136355885244595),(671,1094477526137757862),(681,75264635363109006095352008),(683,139104395854000),(696,2271889873848535090615370251567138),(698,1116994972370542679),(707,1117024664621465768),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(721,1139547609419415733),(727,112713499254954),(730,616566985757421333402327842989),(732,1135039063399170220),(734,932341341542989959),(735,4464634531228745654297),(753,204517015191604),(763,1117027414004564148),(764,1117027414004367540),(765,1135041812513849524),(766,1135043461982617780),(768,124523824041332732282282032),(788,14351864145614343323654),(789,4464580488031405129753),(790,14499438098204019736582),(791,14315123789751604543522),(792,526949196901974034),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,3449143),(797,3023169),(798,235851754471504),(799,3547439),(800,3579082725451138383886),(803,3285257),(804,3350793),(805,3318029),(806,3481873),(807,3514641),(808,3547409),(811,3449113),(812,3514649),(813,3547417),(814,75264635291046463315312792),(817,1585333595798102089),(818,1589819052812132374),(819,255042247670909128711262617617),(820,2069053392970647705593469678927878),(821,2434136767347830231678982132613144),(822,3187015),(823,102816082608267),(824,13208337187768711438383),(825,2068969203979630533421375311396870),(826,112713499369645),(827,15237852804405841354766),(829,3481903),(831,34155991687194967395319822),(832,963869287847886934),(833,1121528812326486185),(834,3055923),(835,136902151168176),(836,1400645325454360590),(839,3547447),(840,783706608773414958),(841,106115221545129),(842,80273610948675),(847,4169432579004432842800),(848,14942313105852063088706),(849,8560329705972183711912),(850,80273610948709),(851,102816082608270),(852,711649014735487006),(853,1085497266327126161),(854,15052993570294320398402),(855,1035908187906162790),(856,842269349196734606),(857,164713781428663573040849641862955673337890),(859,2951834876848101343246),(860,1288077325875011598),(862,2951834874649078087697),(863,8412670174545636294850),(865,3514711),(867,13557440685),(869,3383643),(870,133050705985670),(874,193528878342224),(875,1080944184179867760),(877,35364769950886800243834932),(879,3579082724901046706193),(880,3449191),(881,1400676665629884454),(884,8966180596343327277250),(885,11142297321521979711530),(886,132506319446221),(887,1139544311555645621),(888,702641815480746012),(891,202866405605456),(892,1116972981198831736),(895,127558851551271),(896,16711983320),(897,12550619179),(899,871584748658485019619367772188),(900,15838961803),(903,8523350641186648252554),(904,1035941177416278159),(905,1932088225909227534),(910,134156727574675),(916,1099011914909532372),(929,684627416971264024),(930,1044962121035997319),(947,1085489020191482032),(948,8892357580805304238225),(952,9187505488733838868674),(962,74959009283906837427200087),(963,55501394696090505140790205554872418334),(979,1121523315976560841),(980,136905574064312),(982,819735405792378934),(984,102264380407942),(986,864771402066083904),(988,1896081970556502072),(989,1288077325875011613),(991,927821796849270862),(993,9334921798841869369497),(995,1008886590141939808),(996,133605831188693),(997,64080595611984007657504902),(998,133605831123122),(1000,9187573055923462873301),(1002,1022417731398590602),(1004,1914091971287842864),(1006,623996740100563315673821184168),(1007,6899902035466106880046),(1008,1589832797848731696),(1011,16980541681),(1015,70126220951343373106135234),(1016,139104933011697),(1017,73450729886136926427553966),(1018,102816753819818),(1020,4464634540575601393744),(1068,76473524203658295884832949),(1069,36574175471422335386845231),(1073,72846488431799447537066040),(1121,8264925050529462878257),(1122,8855301942176215605295),(1123,12322934001327489499206),(1124,1026942225639678146),(1125,108202661326189092844003375),(1126,3383655),(1127,3383583),(1128,2398346971950243561486),(1129,2398328957551734112278),(1130,3247018808625449869326),(1131,9150621011627119288416),(1132,9150621011629736509529),(1133,69518842983037269615321177),(1134,1445681871819456526),(1135,9150666047626010296409),(1136,102816283811987),(1137,3547457),(1138,157784281120816),(1139,12550815771),(1140,3449209),(1141,7121276478999942758446),(1142,4464634540573453647920),(1143,3088753),(1144,299616552525258935523852427281),(1145,96722330359095831046922296),(1146,9150593986187708997784),(1147,133606233923782),(1148,8412692696941886718105),(1149,3383599),(1150,207260022423574),(1151,4464634536726975152184),(1152,36574175471427284195803161),(1153,4464634536726706651192),(1154,13872496542763753201752),(1155,337597330710339251349895452273822281416735),(1156,1589814102325452822),(1157,3579064711049407283214),(1158,3088695),(1159,3579060207452397428761),(1160,3579064711049407315982),(1161,3088743),(1162,102816082665619),(1163,3481959),(1164,824256599686439062),(1165,100617260703894),(1166,3579064711049407315990),(1167,1933507),(1168,74962256293719262832951494),(1169,1026940026280878283),(1170,9187505488733100589209),(1171,1044962122311000233),(1172,13577312604388730871887),(1173,3547423),(1174,238046348001294),(1175,12549709851),(1176,91284451760714186305560590),(1177,16980345005),(1178,828762948495417479),(1179,9335147008512400974026),(1180,34156139261147557071765518),(1181,12550750235),(1182,133603213631658),(1183,1441214007528063023),(1184,1080949679992873053),(1185,2482463),(1186,157236404150286),(1187,1585329197751664657),(1188,12987471685631076999248),(1189,8965991420966902775942),(1190,11437526296992653131814),(1191,1121523865061171383),(1192,7933005284633293947047),(1193,3023207),(1194,9335119979767274209474),(1195,36574175493949131160223792),(1196,596757225119620152176533700742),(1197,129754184671371),(1198,132502896615563),(1199,166578092195854),(1200,1364693503376089102),(1201,1288059732078305294),(1202,1121530463943147702),(1203,139104596893867),(1204,1891538234929102862),(1205,139104396050640),(1206,1445681871819423758),(1207,1771099121151404851214),(1208,1121523864993988761),(1209,1139547611231568050),(1210,138550546104488),(1211,963850593868234838),(1212,3514721),(1213,2892097),(1214,176478126571600),(1215,3481935),(1216,3514703),(1217,24181431311148993462222862),(1218,157786428899408),(1219,1035925232752582790),(1220,138548264124550),(1221,9335079445721964413122),(1222,11437814539463432650783),(1223,3383607),(1224,34154552728568326877552662),(1225,2398324453952576495638),(1226,2810167),(1227,1292563883072208918),(1228,16980418780),(1229,3449175),(1230,2810143),(1231,130307363135666),(1232,3383639),(1233,134702725242923),(1234,3209985700644520189978),(1235,69519986937908557633470598),(1236,1292563332980850710),(1237,7896026205551691227270),(1238,26599578134329822517215302),(1239,9150548936445525671993),(1240,1040432131183337622),(1241,9150593984536427307062),(1242,3579064714900986707990),(1243,29319845722928921377816598),(1244,3514655),(1245,9187573042176412975271),(1246,9150593972441799458873),(1247,932341891634380959),(1248,314456800247770870948035793811314557714566),(1249,139104932995265),(1250,2072805),(1251,869297544836251801),(1252,1771099121151404851217),(1253,129755929600175),(1254,1139547611231617208),(1255,869297544769192109),(1256,16309330098),(1257,12550815883),(1258,1589797059895312398),(1259,1589797059895279630),(1260,29319845686878681667256334),(1261,102816149790886),(1262,132504104665263),(1263,1139547611231699122),(1264,188022327369750),(1265,133606502359210),(1266,2398346971951317434382),(1267,3383631),(1268,2892111),(1269,136129065361747252246513225262754831613958),(1270,1139547611231748312),(1271,2744607),(1272,12322934001327489499150),(1273,1085494517078286505),(1274,2941271),(1275,8965991420966903046278),(1276,1040432130981970062),(1277,15503745190),(1278,2398328957551734079502),(1279,1008892084880662555),(1280,16309330130),(1281,1085491217066959015),(1282,74962293209726508034556072),(1283,869295345141883022),(1284,102816619602090),(1285,16711983288),(1286,842274297670213779),(1287,132505715417264),(1288,3481969),(1289,129753781854347),(1290,4169432588351825117201),(1291,1080987070167130256),(1292,1441187618644942865),(1293,34156139369243293977493518),(1294,7084382987553988771984),(1295,12550750259),(1296,12549775403),(1297,102816753819802),(1298,75264524628581574751223977),(1299,2028448957264014187361744988487686),(1300,16616688737389691836617105506075492358),(1301,1693488165703065656),(1302,13872496542762679066649),(1303,1116998270905163831),(1304,132504104665257),(1305,102816082534539),(1306,1085495067505270953),(1307,13872496542762075086873),(1308,13208332681418425950255),(1309,16980476021),(1310,15167873163),(1311,72846488503903778604712080),(1312,36572404372303933834919974),(1313,11806461178466844139537),(1314,13577312602189237444625),(1315,139104396001450),(1316,1103505068840812700),(1317,102816149790862),(1318,36574175493948579860906031),(1319,16980344949),(1320,139104597450972),(1321,7084261359569871495198),(1322,1360165705768886314),(1323,1116999922856960055),(1324,1117027414004408500),(1325,139102986346675),(1326,16979501149),(1327,96218677321870),(1328,16979501165),(1329,106115154444457),(1330,13577943169909817737264),(1331,1080977169931051089),(1332,8264825944947636494359),(1333,8560226104488653357120),(1334,1080959577744744497),(1335,8855301948225745174700),(1336,6715326495140123959319),(1337,1085494518957596873),(1338,1026942225639629000),(1339,74962293209726508034818248),(1340,9187505493132019597506),(1341,1116998273120706712),(1342,13872496542762007986201),(1343,1693488158186733624),(1344,8486326530506415587462),(1346,134702725243050),(1347,8539496118570289373311757392994342),(1348,1094477526070509718),(1349,1094477526070542490),(1350,9187577559523157213353),(1351,977398780709626007),(1352,1094505015673315511),(1353,133603213631642),(1354,4169319985712931749905),(1355,1585320401323089945),(1356,1121530462063894697),(1357,136905573990569),(1358,106394622638968621897580631),(1359,13208413754460270772294),(1360,3247018815222519644182),(1362,3579082729845963333654),(1363,1288077324264357913),(1364,1094498968359362743),(1365,828762948898046099),(1366,11437373169657520209951),(1367,134156727935186),(1368,170976138674190),(1369,2066283061724846407694),(1370,1288077324264382489),(1371,1693488165703065688),(1372,1121523865061171353),(1373,1085497268139204777),(1374,1121528813870252208),(1375,869297544769151130),(1376,3579064710499651502097),(1377,3023201),(1378,1099011914909311159),(1379,12550643851),(1380,1697919189174255696),(1381,1094475876803010707),(1382,1010189298781407367250928271426),(1383,76473561164708137047490754),(1384,626472924366146514227314466984),(1385,3579064711052628934726),(1386,2066283061724846440470),(1387,4464503924087350042638),(1388,8965991420965225054342),(1389,34156139369260889183813712),(1390,4169401058206027432006),(1391,1504253408201793550),(1392,1585329197751697487),(1393,12987629351754437238876),(1394,13577312604388260962352),(1395,824254950418858126),(1396,623996742240588306150480822446),(1397,8486331036855090659496),(1398,1121523315305160857),(1399,1585329197751697425),(1400,1017924578943811722),(1401,4169450606599229603919),(1402,1288077325875011610),(1403,842269348726972551),(1404,869295345343209638),(1405,950360688727310483),(1406,1121523315976634537),(1407,1040455771153162409),(1408,1121529913046130869),(1409,70126220951341723301773506),(1410,1040455772629491847),(1411,1121530463808970968),(1412,1139547611231781084),(1413,8892199937224012447774),(1414,9187577558973266985127),(1415,1121529911972389045),(1416,139104933011692),(1417,36574175471427284195876889),(1418,36573216069575573500059665),(1419,139104932823221),(1420,9298276039463033012434),(1421,11437373169657520111641),(1422,12988012083498749386766),(1423,1540347081171599447),(1424,1089973926376145066),(1425,911224822558414989117568442382),(1426,100949475365906288218857546),(1427,108205650081569638412247138),(1428,1288072926217846801),(1429,11806425149669825175577),(1430,101167352135815),(1431,1121530462130938039),(1432,842273746773524627),(1433,828762948696940713),(1434,3247018815222519644185),(1435,16980541613),(1436,132505111232685),(1437,1121528813869989969),(1438,139104932954293),(1439,9298253519815964197066),(1440,626472923775792142777989668894),(1441,12952477745),(1442,9187518998433074962585),(1443,12618009843415447429145),(1444,7158129430352400441490),(1445,13873091075089707499576),(1446,12655605966224877092920),(1447,129757540491469),(1448,235851754438736),(1449,176478126538832),(1450,1121529912375042229),(1451,11843949168156174057520),(1452,102816619602074),(1453,1121523865061089449),(1454,127008760471591),(1455,1121523315305275561),(1456,1094507216106086601),(1457,134702725243034),(1458,1031447472318914647),(1459,132506990485703),(1460,132506990485680),(1461,1085495067505336465),(1462,76171477315283916290687186),(1463,133606502359242),(1464,819754099772031030),(1465,1139544311555875029),(1466,1044962121573015718),(1467,1139544311555612853),(1468,1585329197751664719),(1469,1139547611097399465),(1470,127008761258150),(1471,16980517084),(1472,132505111208081),(1473,4169450602750334599185),(1474,4169450602750603296816),(1475,16979959901),(1476,16980345037),(1477,1044962122311344343),(1478,1008927826257715356),(1479,132506990280785),(1480,12550815917),(1481,133603213631661),(1482,2066283061724846432270),(1483,1288059732078313497),(1484,1121529911972421813),(1485,139104933011682),(1486,18777373889419200718953653516160606242),(1487,157240564899854),(1488,1121529913046376658),(1489,1121529913046393045),(1490,1085497266528592045),(1491,1094477525197996179),(1492,8965991420966902931590),(1493,1099011913835520147),(1494,4464580493531446706232),(1495,139104530170037),(1496,139104530301109),(1497,1121523865061171369),(1498,9298280542513306992820),(1499,623997044361371742119478616244),(1500,1657452763560935472),(1501,9039999100583060857002),(1502,74962367014717751138255046),(1503,1008889887535603799),(1504,129755929501835),(1505,1116992773347090489),(1506,237501021913168),(1507,102816284008602),(1508,133606166577322),(1509,58639506973898111863349386),(1510,102816283836555),(1511,164713282907295635618136637487778894250018),(1512,932347939015483537),(1513,9150670557827942441133),(1514,1012671525831125987457279295522),(1515,133605831155925),(1516,792729753027223687),(1517,12550791322),(1518,133606166700245),(1519,1085463729074946190),(1520,119311374639250),(1521,8486322025257252274310),(1522,9335169526511208620205),(1523,133603213615274),(1524,124258639757450),(1525,4169401058206027431950),(1526,139102986313901),(1527,1049465169229701254),(1528,1121529913046163637),(1529,1040428282691272873),(1530,12550750355),(1531,157232243384334),(1532,91280688606964826207805454),(1533,1950150451093954574),(1534,1657454962584191024),(1535,1661885444017373222),(1536,571996609764109550677930729494),(1537,100949106403997718168330257),(1538,1950085030084952078),(1539,1950152650117210126),(1540,8265082710607321956496),(1541,873796744135131270),(1542,8966135548799832473746),(1543,1896081971361939512),(1544,8523269561548874842287),(1545,4624869764775942602002249773301894),(1546,1085495065357689003),(1547,8523413684433464967302),(1548,67707557569739948162424879),(1549,69823804979450584575099014),(1550,1040455773166289031),(1551,1612398074918617126),(1552,1067476271821914268),(1553,1139544861177446556),(1554,837748703111815215),(1555,15369437304),(1556,1950085030084952102),(1557,132504104665261),(1558,127008760782983),(1559,1657452763561164848),(1560,139104865894573),(1561,1040455769877831815),(1562,7158165463547197513866),(1563,8486511180284925698087),(1564,1099001468475031648),(1565,1121528813870399654),(1566,139102986543277),(1567,9335174031210079281335),(1568,1121528814205796553),(1569,4169319983513908494353),(1570,911186135677808726171221499951),(1571,927828394320977935),(1572,12322888959833724805134),(1573,13577312602188029493265),(1574,31133086873890274500878350),(1575,12617969311018801094687),(1576,31132238179530654429159446),(1577,132506319167658),(1578,4685796232026425186603036470329518),(1579,3209985700644520189966),(1580,515045322516393907422360887311),(1581,7600923336362504347663),(1582,1089968428347293712),(1583,1089996466230231208),(1584,8412584591307564245134),(1585,8929093425371431690386),(1586,1026922981702860968),(1587,8412526042313250930856),(1588,102815747006603),(1589,873801143859667114),(1590,873801143859667117),(1591,56523923687580202316316702),(1592,810742502202261534),(1593,102266662387880),(1594,1139547061408858292),(1595,864790096045736000),(1596,824256600088977543),(1597,76171477315281164759933111),(1598,8966158068998334627974),(1599,133606166544550),(1600,8486466149785069477952),(1601,133606233923750),(1602,101716571013289),(1603,1860043827621675046),(1604,121510397894802),(1605,9335151513208720973970),(1606,9335169527057608974507),(1607,9298276039463032750258),(1608,139103389049005),(1609,139103388950701),(1610,102816082665626),(1611,138548934877277),(1612,9150670554525783662760),(1613,9150287705671201398812),(1614,72846340947976033335263408),(1615,36574175471427282584936465),(1616,123157785837661),(1617,1860030631871332366),(1618,139104396050608),(1619,102815948292235),(1620,124258371461295),(1621,29319845718421472788291606),(1622,138553498763357),(1623,102816753770665),(1624,123709286932626),(1625,36574175493945280184918033),(1626,1040445325188653191),(1627,1040455770549117063),(1628,9335174030106943537182),(1629,96768768532615),(1630,139104060121269),(1631,7158165463547868733606),(1632,9335115476167445512386),(1633,76472970747285193159450795),(1634,132506319184045),(1635,134702725243019),(1636,1067480117562171565),(1637,13577348635934797389872),(1638,111225640025577860217970735),(1639,8892141388778314014750),(1640,134705611301043),(1641,76472675166977817615925296),(1642,479173073410974450647488144720672986374158),(1643,5132056293794258388798277707759772),(1644,1121528814205984944),(1645,616566985757421325704538464401),(1646,136902151110825),(1647,977399328988913830),(1648,133606166700233),(1649,1117015867252736089),(1650,1121529913381609641),(1651,1508732266602610702),(1652,1089994265327247447),(1653,7896161342680993431751),(1654,134704335896755),(1655,6715425589180903932050),(1656,106115221545133),(1657,96768768655499),(1658,8929061902373466046630),(1659,586850075887736166076705276042),(1660,10604036126),(1661,128104850071694),(1662,1121522216330772632),(1663,134702725243055),(1664,13577943111084603473968),(1665,8892199938323725557814),(1666,1008925627905581208),(1667,1139541010067357750),(1668,9150454355355390812312),(1669,128106460790951),(1670,1135020365459497041),(1671,7600761199081552486428),(1672,106115154485424),(1673,68915892985501815422681256),(1674,828762948898119827),(1675,114912791191690),(1676,125909249671372),(1677,15369781454),(1678,1876174),(1679,16175112368),(1680,1135033563759697991),(1681,101167351849095),(1682,75264635363083714307678358),(1683,1094475325906346131),(1684,9150666051479267508390),(1685,7121154843320854896670),(1686,1135043460975173737),(1687,1099011914909589718),(1688,1062973769357050028),(1689,8966180596340978229422),(1690,1103480874954039442),(1691,8265069165717538734161),(1692,7637740263321761865758),(1693,1135039062660710570),(1694,1117025763930808425),(1695,1116991675178483832),(1696,133056746537130),(1697,711654513434615946),(1698,4888573274855399165251401295134855),(1699,132504104657065),(1700,968375087236792473),(1701,1085495068780265643),(1702,139104395952301),(1703,9335169527061702672557),(1704,130304678707373),(1705,72543851081002966320513192),(1706,124806650757288),(1707,8412557571359201657000),(1708,564559297457987292910505246854),(1709,1089984369185923153),(1710,136902151102633),(1711,914333540103209116),(1712,13872496542763753201720),(1713,106665178693807),(1714,8929246549407895470222),(1715,1121529912039489715),(1716,68915893003520062491336849),(1717,842270998262898835),(1718,896317493198766215),(1719,1094477526137757831),(1720,68915671629080378624761991),(1721,12987516721075648659486),(1722,1139547057717436589),(1723,107212988104734),(1724,9298262511619103187123),(1725,828762948696760467),(1726,124256693625002),(1727,1135039062660751530),(1728,5829819707764255350814),(1729,968375087236792467),(1730,1040432681274720431),(1731,69823878640316744065187990),(1732,69823804974949733793865862),(1733,968375087236694151),(1734,1040437629345456297),(1735,8375664084311025746090),(1736,1121521114201645228),(1737,616567892008974100318041473176),(1738,810742502202212376),(1739,1026919682631098536),(1740,623995229164649726271867469996),(1741,927840490828922958),(1742,626470506219332370287616721040),(1743,8486430115490425069607),(1744,1139547611097211064),(1745,1089984362675576847),(1746,9335137994163635978408),(1747,1139547611231748280),(1748,963870386016215063),(1749,8264843986837359870045),(1750,68917036670121387039621213),(1751,1008905284121591904),(1752,102265050619931),(1753,963872585443115031),(1754,564555065922452710034360025104),(1755,31131869213123432016953358),(1756,569508638951742760314328186927),(1757,9150620988537844391975),(1758,1085495067438227601),(1759,34155733486838173420216342),(1760,12322780866295170981919),(1761,11437373169657520111647),(1762,36574175471422335386771481),(1763,1441214007528095791),(1764,2398346975798534291481),(1765,1135039063398908045),(1766,1121502422369714342),(1767,134705208270944),(1768,1103488573884522677),(1769,8265069139324829949967),(1770,2914801762269296582678),(1771,1288072927291629590),(1772,2398328957001978265617),(1773,12550815903),(1774,837769598330101899),(1775,6899915550115562381485),(1776,138555110088899),(1777,1099011913835569335),(1778,136351187296376),(1779,1139543210836107409),(1780,227051231723542),(1781,792729753027199111),(1782,1288055334031802385),(1783,7895918079570966880271),(1784,64684652508729581664346159),(1785,7896017208799139078230),(1786,74962256293718159898493070),(1787,64684431138816591129526358),(1788,626471715551038915079331922086),(1789,157240296464410),(1790,96768768458891),(1791,963876432860856348),(1792,8523413693231168536719),(1793,1288072927291629594),(1794,932345739992227975),(1795,963856642188509270),(1796,1121530463808970936),(1797,1121530462734844057),(1798,72846377854967832542462128),(1799,8892294512816187367510),(1800,132505044361386),(1801,13577312602188029632529),(1802,1094498968627724434),(1803,1035927981732978822),(1804,963876433397809238),(1805,96768768655375),(1806,1292595221972615247),(1807,1121529912375124149),(1808,963885233048445062),(1809,117570471175457090184601610),(1810,1085473625216540847),(1811,76473450448196202784989341),(1812,8523413689380864647334),(1813,133606166569126),(1814,1010195645752699359689353789506),(1815,1049465169229701263),(1816,616566985757479882396976824496),(1817,139104933011676),(1818,36574175471427284128694297),(1819,117658415185998),(1820,1085481321462112361),(1821,72846193342493847952310448),(1822,10551794345579810906126),(1823,1819651069019217958),(1824,122406174417886809864421391),(1825,950361788171845811),(1826,7896026205551489368087),(1827,76473524271212289489961046),(1828,1292559484488859662),(1829,9187442420744721891414),(1830,1094475876803190934),(1831,8892294512816187121750),(1832,76473450484243693716390064),(1833,76473745663674069454094493),(1834,1139544311891157173),(1835,1085497264984948905),(1836,72846377841457033391915177),(1837,10552366373101231136782),(1838,616566985941803192001534238888),(1839,2398346971400487747601),(1840,8265105211560008229007),(1841,11807051219845541470268),(1842,8855256877040736411705),(1843,554653661671143422792721178720),(1844,138551015956659),(1845,13024243573834878672910),(1846,6511163561824520722253077811437582),(1847,102816216883354),(1848,8117409660680814100507),(1849,75264524628581574147121297),(1850,9298001287447284424873),(1851,68915671624575129729958038),(1852,708168200291177814471410442254),(1853,9039931519648602062987),(1854,9335174031209945268380),(1855,8412557571358731878568),(1856,1734183115005848895502),(1857,6308998163283954548750),(1858,130304678666394),(1859,3431490762308021600278),(1860,12550815919),(1861,1135033561611952167),(1862,5030631840076710720213665880399903),(1863,86443952135163162160128031),(1864,1121528812326625449),(1865,11843773553061084799056),(1866,121508585685149),(1867,132506319282349),(1868,10551929466763308425241),(1869,824254950418817166),(1870,76473745411447200547053723),(1871,5132066189152146416907261819691153),(1872,1139547609419391129),(1875,9335174016364390580288),(1877,133051376738397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2262141c9cd1131 0xc4414184d11cfa 0x202409e89ff134a 0xae404a87971076) (w 0x256028851b0086 0xe6c0a1800b1355 0x145c30d8585044a 0x10a209ec3470a36)) (q (w 0x116c005837d0152 0x164c09e84d7124a 0x17c46cb85a50b56 0x1894311816104aa) (w 0xd5c1aa89c5162e 0x2a628d81931d2a 0x4f602383470285 0x4f4141c2331b2d))) (q (q (w 0x274c0ac80d701a2 0x146c1ddc35706aa 0x12944d5c7011d42 0x2a8e54d8d549507) (w 0x3a8e009800f02b1 0x1afe2cb837f0d7d 0xeea077c0ef0285 0x204a1ddc7011d42)) (q (w 0x149436c892b15ea 0x22642d5862509de 0x26ac26889251cfa 0x56400a8145138a) (w 0x26ae28d835713a6 0x146c4d58b410775 0x2a428d81ab1506 0x24ca04ac051012a)))) (q (q (q (w 0xeee119835902c6 0x14d44d5cac70d99 0x283450583bb1aae 0x25402883390596) (w 0x2a0e16588988777 0x186c12a821903a9 0x4e458b86250376 0x2cb474a835513a6)) (q (w 0x1441dd830b0612 0xeee04a8339141a 0x16b45a0cd5f0b35 0x2552752c51b0466) (w 0x14e436686bf0022 0x355c29a8b5f0b0a 0xb2c5068a0b1d4a 0x2d7e30c85f10c36))) (q (q (w 0x2d7a754c0110d99 0x3aa44924b5f8672 0x35c429c86bf0b56 0xb2c5068a0b1b0e) (w 0xc345af84d109ae 0x2d7c09c8ea50672 0x1afe04a83bb00a2 0x6e41ae823303a9)) (q (w 0x186c10c89d302b2 0xc2459681391d42 0x28341dd86bf0616 0x14428d80950672) (w 0x1414291839a812b 0x186430d85f10afe 0xc44729888c86bb 0x99447d86971432))))) (q (q (q (q (w 0x221c74e83590452 0xeee041827d10a2 0xeec291c2cb1119 0x10c0c9872d1122) (w 0x1afe28b88908777 0x2d7e4e684d11cf9 0x3a7a729c517111a 0x148c72981411d4a)) (q (w 0x1e541dd81ab0d7e 0x145c04a88390a36 0x145c04a88908777 0x77464386ce8a47) (w 0x12942b388890a4a 0x27346d383b10a66 0x201c021888d13be 0x1a0235fc51709ea))) (q (q (w 0x1afc19f83471722 0x145c44180a90eea 0x1afe4e989768153 0x2a419c8a0d165a) (w 0x145c04a83bb0a46 0xbf427284b0812b 0x4142568319134a 0x19ec12182648153)) (q (w 0xc54189866106c6 0x20c72f8c570d72 0x229c3eb873b04fa 0x23da1ddc1050152) (w 0x15a4282880f0752 0x110450a8cd30ace 0x8cc10f8d968963 0x110c5238b690b92)))) (q (q (q (w 0x18942f585d30a0a 0x12c440885a50c42 0xb3c56387ad0016 0x2054409827d058a) (w 0x145c1dd87211366 0x27140ae82b90086 0x10f421f86688777 0x14a40ed81dd08be)) (q (w 0x1b3c180848b091a 0x197c46786391336 0x12b404181050d72 0x20cc42387250ffe) (w 0x10c20983bb107a 0x297429241db8572 0x23a44bc83bb8c0e 0xc6452186990d3a))) (q (q (w 0x1e243d18719095a 0x1440c981db0f1a 0x76e28d8043012a 0x108c1d989f71791) (w 0x75c6dd85370aca 0x1eec32f86390602 0x2a445e886b0efe 0x70221ec2b9020a)) (q (w 0xdac191831f06c2 0x12c613f893f087f 0x155c15182a9024d 0xb1425888110892) (w 0x5bc07f8e411026 0x1b64471892b17ee 0x1dac27a814b0a4a 0x1eac40089b3102a)))))) (q (q (q (q (q (w 0x145c21e880d1016 0x148e256849e887b 0x19a6423876f0ffe 0x38e43cf443d887a) (w 0xdb449f860b04ee 0x1b6436888e311d2 0x12b418c84f50a4a 0x1e343c487a30eca)) (q (w 0x10c0ed81ab087a 0x76e02880950a36 0x98421ec3111431 0x22e2406c27d11c6) (w 0x169439b49b38b4a 0x394e29a800894bb 0x26ae4e289ab1862 0x361a72fc3f10b35))) (q (q (w 0x1b6429c892b1bf6 0x8f41f885250b3e 0x1df436684f50296 0x30c46ab83350a6a) (w 0xb2c45e84ad0592 0xaf40288c750a8e 0xb2415e89ab0596 0x25402881db0596)) (q (w 0x146c0ed82cb0f42 0x1ce45c188b683b7 0x38542d088bd095a 0x5442d28591118a) (w 0x3a54312835706aa 0x10c28b85358326 0x30c622488629357 0x1dec40884f51d19)))) (q (q (q (w 0x108c0038c169b0f 0x145c29b8b6f1c2a 0x3a366c3879e9bf7 0x2bd430382df0369) (w 0x1a6404488cf11d2 0x9fc49f89fd0d2e 0x18da754c319020a 0xc5418986ad06c2)) (q (w 0x9fc49f843b06d6 0x154429986ee9d5b 0xaa44598dbb1a7e 0x155c6fd85670546) (w 0x3ab474689b312d6 0x10ac29284ab094e 0x92437086970d9e 0x13d40a5865f119e))) (q (q (w 0x1dfc45e81050f76 0x229c3eb88150f46 0x12ae021851b10d2 0x2344d089e11d51) (w 0x24fc4fe86970152 0x41418c84ad04fe 0x2a42d28e8c8153 0x3fc72084b09d53)) (q (w 0x16945fb816f1022 0x149436c88e31256 0x20043b584f50296 0x12b4754880b0f56) (w 0x30c4054877a9d53 0x2a62568319093e 0x155c6188277087d 0x39042588e8d0892))))) (q (q (q (q (w 0x24ac5fb816f01fe 0x52c29286d911c6 0x1eac400876b09ea 0x146c75480a91016) (w 0x38e474640a9895a 0xdb449f860b04ee 0x1b6436888e311d2 0x1d9418c84f50a4a)) (q (w 0x12ac25680a90f12 0x1e32054c0430a36 0x26ac0d580a90cd2 0x76c02880950a36) (w 0xcd41958e768153 0x12ae11e8e5e887f 0x177a29ac5350085 0x274c0ac80df0b22))) (q (q (w 0x19a628d835706aa 0x374431049ab917a 0x365c19a8a0c9863 0xd5c1aa8b9302b2) (w 0x30c445e84ab0a36 0x22a6454886b1356 0x2a9221fc43f0615 0x274c37849ab89ea)) (q (w 0x274c3544aa59356 0x3c40888109154a 0x146c2a38d51087e 0x4243784aa5895a) (w 0x1bc63bc843f0222 0x38e62f084ef11fd 0x150c2a48ac51149 0x26ac078843f1cbf)))) (q (q (q (w 0x12b42558ea50de2 0x44408481c28de3 0x3a9421f8c711d1b 0x1e6c3c88c310956) (w 0x146c4548aa50de2 0x145c0ed80a90a6a 0x155a054c051012a 0xdb444b82771832)) (q (w 0x1eec4678697127e 0x376439781930eee 0x20ec40489bd020a 0xcd41958dae83b7) (w 0xd54733862504aa 0x155a29aca831d2a 0x274c3e346f18552 0x354421f81110212))) (q (q (w 0x3a346d748a99126 0x30c42558ea5087e 0x76c29a8a831152 0x2a444988550f2e) (w 0x25428d804300a2 0x12d425c89ea8153 0x5c42928527029a 0x40c07e88cf12f2)) (q (w 0x290c6ec86970d3a 0x12e451341db8106 0x17840b88607029a 0x3f431188cf11d2) (w 0x13bc27984f10206 0x76c6ec86970d32 0x213c39680831486 0x20e444187c1110a))))))) (q (q (q (q (q (q (w 0x2d742e0414d8f2a 0x14dc4c78a11129a 0x24fc44486970d36 0x1694445827f149a) (w 0x10ec51348a98b42 0x22407e84b50972 0x2fdc0b785250a4e 0x1a5c34e88cf12f2)) (q (w 0x2260a584f5127e 0x2244458e4f1a89 0x22a4255894b0032 0xae41628127008e) (w 0x1f044438885109e 0x1dd428d879510a2 0x37a2023cea50a2e 0x24fc04486970206))) (q (q (w 0x142c5bf40898296 0x112453b838f0722 0x19a46fd80891116 0x64c3ba888d008e) (w 0x213c40389af029a 0x20e43e08887110a 0x220c3ca8891111e 0x146c02180950152)) (q (w 0x374472940478a2e 0x188c0a889771aa2 0x3a541ab89d30c4a 0x221c0d5888d0596) (w 0x146c054889110a2 0x1afa04ac0470a2e 0x53628b81110212 0x10fa255c96104d1)))) (q (q (q (w 0x2234165814d1d4a 0x224402380950326 0x11e28b80a9110e 0x172a04ac0e706ad) (w 0x317a054c5810552 0x365c2cc40e7914a 0x10d4669414d9aaa 0x1afe023851c8cd3)) (q (w 0x16ac49248a9890e 0x2a6c26887290706 0x151c2f282c5024e 0x994043873892ef) (w 0x22da4f5c6fd0c7e 0x21f44f58a278b86 0x8a42d28a67118a 0x25dc02185a106b2))) (q (q (w 0x149a552c4871d0a 0x13bc11489d593aa 0x1b625aec62506b2 0x14940eb8c199852) (w 0xfbc2528563118a 0x165c29c8aed0af6 0xe3c2048403076e 0x13bc24182290a16)) (q (w 0x18943108359024e 0x121c59e8043138a 0x81c58882d3000e 0x11c1ab8aa5167a) (w 0x61c0bc818100a2 0x25dc3104aa59152 0xd5c24388990bca 0x22a40bc8aa5040e))))) (q (q (q (q (w 0x39442da497780a2 0xd641d082510be2 0x2d5c52145b59d0a 0x201443f872b10f6) (w 0x13d43834aa594ce 0x39944d94707953a 0x238c508836d0b86 0x231438386d90da6)) (q (w 0x10c2d085a514ce 0x1cec18c8720953b 0x238c1b68b5d010e 0x231455287070db2) (w 0x2a9654e804314ce 0x102453b85771605 0x49c2e9838f0716 0x120c17785f90a16))) (q (q (w 0x27141ab86250c42 0x2a762438a9d154a 0x157437782191b2d 0xe7429b85650b3e) (w 0x106c422884107ce 0x1b3c4f38c030832 0x1c943838437010e 0x81c54e883f106e)) (q (w 0x2df462a4a9d8086 0x225429b8bc9080a 0x226411481d703ba 0x1a5c47d826504ce) (w 0x1cbc50c827d010e 0x20ec4398809137a 0x6040bc8187153a 0x14424380470a3a)))) (q (q (q (w 0x19824bbc9770086 0x2d5c49f47d98fb2 0x173a54ec27f086a 0x9fc5724aa58b06) (w 0x2bb60dc830895cb 0x14a2614c009001e 0x367453388c51832 0x86430d84a509ae)) (q (w 0x75c19c80430426 0x231460c852698ab 0x142c1c585b514ce 0x259c31285f109de) (w 0x8a462a8d571d0a 0xce4505804306b2 0xc34165889903ae 0x5e40bd81870616))) (q (q (w 0x11c19c88a90302 0x1b5a454c97700a2 0x23144f5823d15ca 0x31d42d082290086) (w 0xe4450780ee93d7 0x84c10c89eb1b3a 0x21f40938d71042e 0x27141ac8c751d0a)) (q (w 0xc2c15e82cb141a 0x3a1463a40ef861a 0x27141ab81270596 0xe64285899893d7) (w 0xb2c4224c19872e 0x3be18580ef18ab 0x317e19a832b13d5 0x317c18580ef1505)))))) (q (q (q (q (q (w 0x6040bc817b030e 0x14424380470a3a 0x2e42077c8a912ee 0x128c23d85fb0baa) (w 0x50c1f1804b0056 0x18644b881c9039e 0x26222fdc51d099a 0x58428e85fb0226)) (q (w 0x5e40d5815302a2 0x2b945618ae08bf7 0x2b8456189289153 0x10d43f08ae092ef) (w 0xb4c2e9859e9507 0xb4e1aa8bf51abe 0x73c0c981790466 0x5e428e84cd0c32))) (q (q (w 0x22ea2fdc0470bf6 0x99447d86f30b8a 0x2b0e0218a67118a 0x22422fdc5fb040d) (w 0x2a0a669c1ab0a32 0x37a645d8d4584fe 0x2fda176c48505d9 0x316c3b788431c3a)) (q (w 0x1cf2242cde90f1a 0x28626f4c6971432 0x1c646fdc43712fa 0x37a66f488cf02e2) (w 0x1c940b884371309 0x311c0a28de90f1a 0x23144ea4de98086 0x11524eac04314ce)))) (q (q (q (w 0x27545b485cd0812 0x8a4128825302ce 0x311c6f48e8506b2 0x20f41c34de98086) (w 0x106450c86c907ee 0x11c44bf8697097e 0x198446783750786 0x10dc0b886bd1582)) (q (w 0x13bc39e87a51ce2 0x311c2ff88811bd2 0x4ac0c0889d0086 0x4ec18880ef008e) (w 0x10dc4be413b8bf6 0x1cb46568dfa9bd3 0x1464441883910e2 0x3bc023813b0356))) (q (q (w 0x4ee2fd83110086 0x5626fdc0910f49 0x393e0618e1d80ca 0x173412a825917ea) (w 0x149c13b842b1176 0x1a5c367893f06da 0x233c0b887a49ca7 0x37ec42481451ca6)) (q (w 0x22ec13b8b8e9ca7 0x1b3c49f836d0a4e 0x52c3bd4b8f8d2e 0x2b844bd893e9ccb) (w 0x6f4118807092f7 0x128c01c838101c2 0x106420d83e7073a 0x7dc21580bf0176))))) (q (q (q (q (w 0x7241518cd90b9a 0x39940b840719d0a 0x25ec038879f0177 0x37ec5c788cf13ce) (w 0x220472983571d0a 0x210a05fc0431122 0x25fc367807115c2 0x1dbc5fb8661119e)) (q (w 0xd5c05f878d18b6 0x224465688811ca6 0x64c0c3889d0086 0x50409b813f0276) (w 0x3bc02385fb0622 0x1b3c686852680e3 0x16044ba40bf919e 0x10c2b38d451176))) (q (q (w 0x2fc0b8814516c6 0x10c4408c470f4a 0x335432386c8817f 0x25fc36784bf03fe) (w 0x11c41e181270c9a 0x1af41aa8661119e 0x10dc0a281711582 0x9f40958a8506b2)) (q (w 0x5c40a28b628277 0x19f42c089b91b2e 0x4ec11482651586 0x2fc39e87a504fa) (w 0x18643808c470bfe 0x25c44408567099a 0x2fe42480430302 0x49c09dcd9706a9)))) (q (q (q (w 0x2fc19f83470283 0x11c28e84cd0e02 0x2fe0c0807101de 0x24ac50c8e3d04cd) (w 0x8c613e88e30c7e 0x3bc66980bf1139 0x17ee1dc84a2817f 0x564003810b01be)) (q (w 0x2b0e09383568c8f 0x15cc73d864716c6 0x159c24285810afe 0x133438089710c32) (w 0x191e7518ac2890b 0x2204242833f068e 0x147465684cd0e02 0x2fc0c98187113a))) (q (q (w 0x1c6021804700e2 0x2e7a05fc31903b5 0x8a436c83591256 0x76e53389d50a4e) (w 0x230440b80bf0e79 0x1e9443688ab0fb6 0x275635d8ade890b 0x10dc40b8ac38462)) (q (w 0x2124242873d0f4a 0x227428c8c471102 0x10b45e744859122 0x9e413d8adf86be) (w 0x398c33185270a4a 0x233c34b86cf06da 0x205c3c0831917ee 0x21b445587db1182)))))))) (q (q (q (q (q (q (q (w 0x220442487a50122 0x64c0c3889d195a 0x3bc0238071090a 0x39ac29340718086) (w 0x6040bc877509ea 0x10dc043827d0a3a 0x11c41c88710e5a 0x21f2242c04301de)) (q (w 0x34040ed4b8f8fe2 0x1bf45c78a6710f6 0x20dc395827d0462 0x14646238793100a) (w 0x8c45e24b8f8086 0x29745884bc5886e 0x2f3e2dd8bc50e72 0xb84121820306c5))) (q (q (w 0xdac132826719a7 0x1b64471863f1432 0x1c8421b827d0a4e 0x76a66ac80b0f56) (w 0xd8a5e7c043179e 0x9941898d018486 0x18fc50c828706d6 0x9f429386d911c6)) (q (w 0x1e0c3cc8719086e 0x10c6238cd5179e 0x16d45bd8c76979f 0x1b644958171028a) (w 0x20d40ed84370a4e 0x1c045e7878d0e4a 0xe1a2dac043188e 0xf0c25f86c91146)))) (q (q (q (w 0x14a41bb83f708e2 0x1aec36c84190836 0xd621c3c4370462 0x5c46bb4095812a) (w 0x161433e839b1372 0xd1c462897104ca 0x365c11485a50b56 0x54474e8d5106aa)) (q (w 0x18942f88095028a 0x2e3c2da84ef0c46 0x1c040d58c4702ba 0x121426685191d42) (w 0x2560388043008e 0x290c34b88cf1289 0x1ef443a872b017e 0x201441b887f1096))) (q (q (w 0x188205fcc470f26 0x10ac52e896b1456 0x16ec36c870d0a4e 0x15dc5ba8d9c890b) (w 0x1cd44fd8e27024e 0xb6c4a681d703ba 0x5141b1835705ae 0x5c413b827904f6)) (q (w 0x24ac347836d06d2 0x1cec18c848511c6 0x33545e2871b0e62 0x1062242c9c502ba) (w 0x24ac4f3817109d6 0x10dc29386d90d9e 0x10c0ed84850e4a 0x1c646f48a42890b))))) (q (q (q (q (w 0x12143c687890f46 0x10c28e80bf188e 0x12fe21b8ac2890b 0x1cec18c8a9d14b9) (w 0x12fe2778625097e 0x168437e8ae51a0d 0xc8c18f8d008b6b 0x18fc50c836b04ca)) (q (w 0x9f42da831f91c6 0x202c3d58721102a 0x12fe2778625097e 0x10dc4ea892b1289) (w 0x275225fc4bf0e4a 0x1c64521843711c6 0x12fc3c687890f46 0x311c0ae80bf090a))) (q (q (w 0x290a05fc0430356 0x1cb444784371d26 0x146441c8871100e 0x3bc0238095017e) (w 0x226204ac0710086 0xd1c14140bf8fe2 0xf9c2d0861b0b36 0x384c20c85c30ace)) (q (w 0x1bf405f88971a6e 0x21c44982310d76 0x3a84397827d10e6 0x20ec0218047099a) (w 0x220c28c87971012 0x2fe03880ef012a 0x290c118c6770d2d 0x9f43cb80bf1136)))) (q (q (q (w 0x20243978519010e 0x254441883b10e6 0x25602180ef008e 0x40c17c863f00ad) (w 0x149c6df86d901fa 0x16843ec4057886a 0x13bc0af862502e2 0xc4c18a836b00ae)) (q (w 0x10d40488a9d16ae 0xb4c310405784fe 0x4f205fc5ad0466 0x5646cb810b01a2) (w 0x3a7c4e9835506ae 0x142a09ec4cd1d42 0x4f20afc5cd089a 0x13347508c19017e))) (q (q (w 0x4f60c381930a3a 0x38b2118c23106d9 0x14940a38283885a 0x25e40b886630a4e) (w 0xb4e34b869d119e 0x121627c84f70d59 0xa0e29382830a49 0x142c154844d0aad)) (q (w 0x17b424180bf029a 0x21f42d286250c42 0x21ec0c981871832 0x21d43b983190112) (w 0x20dc43f884b0f7a 0x64c4398793100a 0x15c3bf4089830e 0xc6443488a70fae)))))) (q (q (q (q (q (w 0x233c30044bf953a 0x12fc3b5881517ee 0x12fe048843504fe 0x198c2938adf0a49) (w 0x1b3c13c827b06d2 0xc6446782310d2e 0x227c45c817109ea 0x20444308e650f9e)) (q (w 0x57a27bc0910ef6 0xe842d98d4d0906 0x18842268a4882bf 0x11362d285570c4a) (w 0xc6411884f984ee 0x10c048877f0b6b 0x57e151815e8c03 0xaa413289a31a7d))) (q (q (w 0x26cc226862104ee 0x2445fb86610cf6 0x24430085b502be 0x17b45b845b58086) (w 0x169422686210552 0x13dc0af85b51026 0x333a25fc043097e 0x169422686210bda)) (q (w 0xd7c31b44f78f42 0x1e7a2dac3690d5a 0x1e8c18c8a9d09ee 0x12fe02184bf0f12) (w 0x188415485ed18ed 0x210c0af85a5089a 0x233c42286cf15c2 0x1e3462d84f517ee)))) (q (q (q (w 0x57e02184bf0ede 0x24fc1b684f9112d 0x2440b888cf0d2e 0x1ddc3cb89bd0296) (w 0x4f4044815f1076 0x1c404a8193030e 0x7e2038c0470086 0x13345a280e90052)) (q (w 0x25c408a830d0432 0x171443d40298672 0xa46bc835d14ce 0x18642b382610dfa) (w 0x9f40d58c470f26 0x14646a484cd12e2 0x21cc41b884d0e56 0x282c077804710e2))) (q (q (w 0x22602180710672 0x35e204ac1810a39 0x13340d586190052 0x3bc44885191a92) (w 0x276209ec0710672 0x57e18684f503ae 0x2540d5877502f6 0x1cb421b808704fa)) (q (w 0x113619c88831072 0x25442ac835d0b11 0xa423584a306fa 0x6ac165830d0432) (w 0x3524266811512e2 0x22409e844d0a32 0x283407780470086 0xa603883391416))))) (q (q (q (q (w 0x22601481870d7d 0x2d142ac846b0945 0xbb40a1804103f2 0xb2c30c830d0432) (w 0x3524266811512e2 0x283401481930112 0xc32014c0710672 0x252462f86d917f6)) (q (w 0x2540d5817902f6 0x10dc043827d1122 0x20e444180710e5a 0x11c4388029111e) (w 0xa0a020c0ef0086 0x98431b86d90cc6 0xd8411883110646 0x99a044c09106be))) (q (q (w 0x1a5c16988fb0046 0x244044836b11a2 0x1040c3851c8113 0x39a46a44041808e) (w 0x146462382310622 0x4f60eb8268812b 0x24f454489610452 0x9f439e41f98596)) (q (w 0x14643d28043012a 0x21f41658d48812b 0x1e4c13e82310622 0x10c28c8c470e56) (w 0xfdc278866a8507 0x106429385290786 0x203435d86d90836 0x226c39d87a3086e)))) (q (q (q (w 0x2972169c869114e 0xaf42938c75086e 0x9846a486d90596 0x7e2130c2310622) (w 0x9f439c41f9822a 0x7e40ed85bb04c2 0x10c28c8c470506 0xdc4e083b883b7)) (q (w 0x17e4251839101d2 0xc3415e853b14b2 0x29b2074c1151a92 0xcac1188e770b66) (w 0x188c0748311066a 0x7e40ed84ef0c4a 0x271428c8c47022a 0x9f418f40e98086))) (q (q (w 0x1b644ea852683b7 0x1c6421b823183b6 0x311c07487830f32 0x10c141815d0a32) (w 0x25414182d30a6a 0x6ac01480710256 0x11c0208519188e 0x2a4a04ac0ef0086)) (q (w 0x5c442280e9828a 0x10fa077c6d91256 0xe7438942619aa2 0x189462a82608507) (w 0x2124077852709de 0x20dc392878d086e 0x311c04a883f1076 0x45428c8043008e))))))) (q (q (q (q (q (q (w 0x22fa04ac0710082 0x22043d2809103f2 0x103c52442d38a32 0x1894310807f04a2) (w 0x10fc09f81f9127a 0x21f41658d4904c2 0x45428c80430f26 0x34fa09fc1931832)) (q (w 0x173461882a30552 0x2b8421588b91366 0x2fdc46786cf0a4e 0x21ac44d877f09ea) (w 0x222130c0430122 0x219445188b709f2 0x233c3678ae10fa6 0x3aac048877d17ee))) (q (q (w 0x7e444c809103f2 0x226021809104c2 0x7e61658b93087d 0x10fa130cc19022a) (w 0x9843d042ed9aae 0x11c169813f0112 0x10428c80290086 0xa604a819300e2)) (q (w 0x10ac42182771671 0x75c2938ae104ce 0x2a2433d86cf087e 0x211433088cf0596) (w 0x1e3462d8bf709ea 0x20fc41d88370ede 0x45404a81930052 0x1c402180410a32)))) (q (q (q (w 0x1064188029808e 0x20b2023c313079d 0x1c8a038c8290762 0x1c2044c0430106) (w 0x41413e896f03ba 0x10c04487fd0e46 0x1e2c01480411042 0x19c2020c51b0052)) (q (w 0x185441485330ace 0x17941d88b9b0dc2 0x127c416865f094a 0x10c3fe876d0f76) (w 0x1e2c41088311046 0xa428d80410326 0x9f40238dd88083 0x1c8c08286b9086e))) (q (q (w 0x207c3d7881b104a 0x5a462387fd1046 0x1c60b4851c808f 0x20b460183b11051) (w 0x13d429386cf13ce 0x1c8c21b81810eda 0x2084411881f0f16 0x10c02080711062)) (q (w 0x339c62440898052 0x15cc571409583ba 0xc4431b8829090a 0x25bc4fe81d903ba) (w 0x4fe412881b0f5e 0x7742938b3b1051 0xd9c31b8dc3090a 0x20ac09f827704f6))))) (q (q (q (q (w 0x1ebc1af836100ae 0x4141cf88251036 0x233c367865f0c72 0x2b3202bc0910d72) (w 0x12142928527094e 0x9e413d83130c6e 0x1b3c02b88d106d2 0x1ae41cf88cf0d2e)) (q (w 0x20943b68091020a 0x207c3c587af1036 0x64c02188310ffa 0x1040448823030e) (w 0x1e92020c0291042 0x2c5439140578a36 0x146c3fe878b105e 0xa441080410086))) (q (q (w 0x11e02388208113 0x1e5c2568e6d1485 0x76662387a30e32 0x238c4178a430e45) (w 0x60441187070db2 0x22402387fd03b2 0x10401488210086 0x20bc291876c808f)) (q (w 0x20843fe88230113 0x64c0c381d98f16 0x20640148041008e 0x141449940418052) (w 0x86416083831aaa 0x1344186830b0e52 0x27346d3813909ae 0x282c418882d0bca)))) (q (q (q (w 0x11e28d81ab0672 0x1c6014804100e2 0x6040bd815f0ed9 0x57c038878a82bf) (w 0x11c40f8437010e 0xce4021872304fa 0x20b2023c0290082 0x1c619c883116be)) (q (w 0xd7c1b08203064d 0x1a741b5836d04ce 0x64c03842618cfa 0x208c0208029008e) (w 0x107c2e640478052 0x16945b78d3300e3 0xb4e10f82ac84f7 0x13bc2ab896b1266))) (q (q (w 0x14a4292882b0856 0x5740ed86d9128e 0x10c39181ab0106 0x20c441287af02d2) (w 0x159c1888b2683b7 0x16944b588631052 0x6dc415844904f6 0x5c472086dd0962)) (q (w 0x1b3c471892b119a 0x20b407880ff0db2 0x32840a589ab0a4a 0x20c40ed81930eda) (w 0x1ebc40d8825095a 0xa44108043105e 0x33d207fc0470082 0x13bc5bf41b783d2)))))) (q (q (q (q (q (w 0xa407f882283b7 0x9ee2ab887a81ff 0xc7e2a0853d0c05 0x3fe0b480ff0a39) (w 0x3fc014851b0f15 0x57c471843c8647 0x9f421b80870db2 0x6040c387230e0e)) (q (w 0x10c191881f0f16 0x11c02080291042 0x106014882301fe 0x14dc5e484230ac9) (w 0xa40208818808f 0x155c5b48c088083 0x20c207fc5a50b36 0x2f1427783871c66))) (q (q (w 0x19f20afc5ff0256 0x33b413384a30506 0xc34185861903ae 0x57c3fe81150672) (w 0x10dc13e8487099a 0x20ba0afc517103e 0x1c8c21b815f0462 0x311c3d78825103e)) (q (w 0x14640d5815d0a2e 0x208c02080290086 0xbe409f415f8052 0xdb41b5824305c2) (w 0x20c209fc26504ce 0x4fc118c2770aae 0x10ac34b86610cf6 0x2fdc46786cf0a4e)))) (q (q (q (w 0x4fc1188260827f 0x20943d7812b0bfe 0x1b3c293842b1372 0x2f5209fcbf7119e) (w 0xdb41b5824305c2 0x20c42ab827704ca 0x4fc41784b50d5a 0x10ac21684311056)) (q (w 0x1b3c293852515c2 0x1984467867b0d2e 0x1db40488ca117ee 0x1ebc40d8825103e) (w 0x10428b80290086 0xa4411815f0326 0x10428c80290f16 0x186a014c0291032))) (q (q (w 0x274c0df40418ae6 0xb2c6b78e15027f 0x1dac27a890682bf 0x18a4106862e8463) (w 0xd546a88d96841b 0xe0c1be855c84c3 0x155c151814c8507 0x2ee430d43238b4a)) (q (w 0xc9e37e84a50a42 0x199429284e51d0d 0x35bc0df8e1486bb 0x54c6fb43878596) (w 0x140038158873f 0xf3e1c386cc8787 0x89c2bd8581115d 0xd5a1fbc1d703ba))))) (q (q (q (q (w 0x4c6da440f9752 0xbbc09344238012 0x10c62c0861a885b 0xb4e2e682d30b91) (w 0x30a221ec5071879 0x6f4576444d824e 0x121e216862288d7 0x2c42253c5371839)) (q (w 0xb046a444b18b5a 0x2cb40dd44bf8656 0x1f1a268c35513a6 0xc0227bc15302a2) (w 0x14dc6c444f98d12 0x148e6bc86188a43 0x8cc2d683f30b35 0x188229ac517087a))) (q (q (w 0x373c37782c5133e 0x88c10a855e8bf3 0x188c2c88d2e8c03 0xd1c21846298c42) (w 0x18de2f486188863 0x169c3554663867e 0xc64256860a8cd7 0x19de071879c8ce3)) (q (w 0x2fa2344c56919f1 0x146c6cb800f1aaa 0x201418c887e8d57 0x1b762bd86168d7f) (w 0x1b5a383ca0b1ce5 0x1b5e00780090026 0x1c4e2ec8e430bb5 0xe0c008837f15e1)))) (q (q (q (w 0x165c20186248e37 0xa8c3924731824a 0x1f5e21584370b9a 0xd54406c2b90601) (w 0x229e4fb84049127 0x20624a2c38f1779 0x174c30b4949927a 0x210c2d987d692a3)) (q (w 0x16b439847d7886a 0x258629b8e5518ee 0x87c4d1c2511b2d 0x275621b87189383) (w 0x20ba4ecc1890051 0x2966414882b1ac2 0x297627a898517ed 0x2a7610f82130abd))) (q (q (w 0x3852561cd810f3d 0x12942514acd824e 0x754009844c95bf 0x17b442c8622889b) (w 0x72c0e782b090b3 0x1b5636a862495c7 0x2bb640f80910f15 0xc3258ac19f0051)) (q (w 0x30944154b278426 0x2cee08a851c9673 0x343c21b8bf70e31 0x25e4623887d0a4e) (w 0x8a4132867d1372 0x17b428584030b36 0x18846aa84ef0bea 0x9dc15382a10c4a))))))))) (q (q (q (q (q (q (q (q (w 0x311c2d2873106e2 0x67c0c488310086 0x1db25a2c029032a 0xdc40144b7197ee) (w 0x13bc532894096eb 0x233c50886cf0a4e 0x2dc43c54b8f8cc2 0x6246238195171e)) (q (w 0x9dc0cf8a670086 0x20c45a28b750052 0x2da46614b459046 0x150c6aa80ff0aae) (w 0x1694398819f06de 0x3fe38d833b0682 0x20c25bac5471a61 0x3fe0148b4501fe))) (q (q (w 0x149c36888e914b1 0x17dc29b882314ce 0x189431084ef0bc2 0xc4463985ad0e62) (w 0xd1407f833b0682 0x20c458a8029168a 0x18842018a4881ff 0x357c5e48a048e63)) (q (w 0x191c11985a91642 0xd141a0833b1a3e 0x2c560c4819506e2 0x129460286d90a49) (w 0xe3c470804b0286 0xd5c1e1850b02b2 0x17d417982ef0452 0x13bc6e78a85198e)))) (q (q (q (w 0x189431089c5029a 0x62462382770b4a 0x67c58a82a70542 0xa402180ff032a) (w 0x355468d86468097 0x149c0b889d48beb 0x301433e86d91372 0xd5c114814504ca)) (q (w 0x22fc44082c506aa 0x17d4656889d188e 0x62413b81950096 0x67c58a82a70542) (w 0x12e014804301fe 0x35545f48d1b1b2d 0xcec2fa8ac713ab 0xa9c15081890096))) (q (q (w 0x12e07f8029162a 0x2c561198d5f0d8d 0x6241b8819f0562 0x12c07f8029032a) (w 0x2ea60ca8028968b 0x2ee619d81890be9 0x227453386411101 0x4dc62384a3073a)) (q (w 0x167c47c85d7033e 0x357c0878cad0cea 0x2c840e8851d017e 0x2ee411983550676) (w 0x10c5a281891752 0x2fe02580ff0052 0x1e8c27a86891505 0x24e2320c79f0eca))))) (q (q (q (q (w 0xd645ae82290b42 0x2e3c0b881451cca 0x190632087928d13 0x1b6431f892b1261) (w 0x19043448cad0a4e 0x312a320cc4714ce 0xe74508856311ae 0x34dc5fb86bd0cc2)) (q (w 0x225c3bb872f13fe 0x25c432088730f2e 0x9dc62381950a3a 0xdc410f821306e2) (w 0x2fc1a089d9033e 0xa402180ff0096 0x2cb408481b88097 0x188205fc30b0612))) (q (q (w 0xa842d28c19085a 0x1b1c398862481ff 0x20c407f82b104ae 0x6540c4851d1a92) (w 0x12c1988371033e 0x2c542fa40ff8052 0xdc428e8d49057a 0xcc407f81950312)) (q (w 0x285207fc0290096 0x1c643ca87a3095a 0xc32320cac30f3e 0xcc41b882131676) (w 0xa402580ff0312 0x3fe10983708097 0x14e41f680671c21 0x5340ca85ed0a16)))) (q (q (q (w 0x155c4b582a11a62 0x188424185490886 0x19e38d85a50c4a 0x1a2602580291062) (w 0x189431083ed1491 0x67c15882570d8e 0x22448346bd86e2 0x31cc2d6862509de)) (q (w 0x145c410851b0f16 0x1af419d8345033e 0xa402586891752 0x31c2044c8311046) (w 0x169475286210bda 0x1a260ca851b0f42 0x41438dc4ad06b9 0x53448385ed117a))) (q (q (w 0x169475284ef0c42 0x2714344819f16fe 0x65402585171386 0x391a344c0290112) (w 0x1a2444685a51d4a 0x2240ca804b0a2e 0x17e46d746898052 0x65434488991d4a)) (q (w 0x17e602580290112 0x65475287c30d79 0x224014804b0bf2 0x145c02888908bf3) (w 0x22604485f90096 0x17e6220808314b9 0x1cb43ba87951116 0x1cc61a08a308d13)))))) (q (q (q (q (q (w 0x204a3b2c51b0f41 0x22343b2835d020a 0x145c5af8ab9094a 0x19dc3b247c3832a) (w 0x1e7c3d186410ad2 0x1cea483c51b0a2e 0xd745c784ad0882 0x8c46c381051d1e)) (q (w 0x8c602189070a2e 0x1dd444585f90e59 0x87c3e189070462 0x145c1b88277054e) (w 0x67c1a081950086 0x8c602580290112 0x8a444a80471131 0x25bc13281d703ba))) (q (q (w 0x2bd4330867b020a 0x145c441851b0f2e 0x20c39888971186 0x20243cb872f13fe) (w 0x12c28d81950462 0xa4044819f0086 0x22440288830808f 0x11c02580518a2e)) (q (w 0x1d94506815e808f 0x146c19885170f16 0xa4033804a8113 0x4444e983ce80cf) (w 0x19c50682ed1aae 0x30641b882a10a2e 0x11c198804b032a 0x274c0ac40678052)))) (q (q (q (w 0x19c35e411186ae 0x11c198804b032a 0x1a243f540678052 0xa9c19883708463) (w 0xa40338047079f 0x253c09c830c8d13 0xcc41b8821f0426 0x1db42fc882a8d7b)) (q (w 0x3c438d45f98e46 0x57c109830d117a 0x1af42fc8a0d06e2 0x6540cf85170112) (w 0xa402380670662 0x8c4021804b0d12 0x146c28b819f0d12 0x22601481950096))) (q (q (w 0x75c44c853f1045 0xf3c44b88c304ce 0x20c5fb86610cf6 0x1e5c033819f0e5e) (w 0x11c19881950eee 0x146c04487ed0052 0xa602580510096 0x17cc023c65d0c45)) (q (w 0x27146a684868097 0x179432e8e3280a3 0x2265c58afc80cf 0x8c607c84af06b9) (w 0x20e21e7c3370db9 0xa43c6874b0462 0x17e628b851f04ba 0x1a2628b82311119))))) (q (q (q (q (w 0x974014851700ce 0xccc033875f0a3e 0x145c28f825d0052 0x17b46a386808d7b) (w 0x222c31286230b66 0x1b76292894709de 0x24ac0b880e91041 0x1cb404186dd0db2)) (q (w 0x355456646dd8332 0x1b74446471b8026 0x9740148ce30462 0x85473b46dd8a3e) (w 0x18a4187830b0bda 0x3c4165893d1aea 0x1d64671835d0e92 0x147c12e80290ea6))) (q (q (w 0xa435e86dd0ebe 0xd7628b851f04ba 0x145c19980670ec9 0x15a433b46bd8a3e) (w 0x145c3cf86410cef 0x216458546418f46 0x113c63846dd86e2 0x1b74194832f1616)) (q (w 0x1af428b81990c82 0x147c12e802906ba 0x11321aec35d0eca 0x69c152829f0096) (w 0x8c43a4444f8d0e 0xc2a35ec8210c83 0x35a41ab89d31a86 0x191a36ec371034e)))) (q (q (q (w 0xca419787c39aea 0x147c60c86bd0dba 0x1af4199844e8d7b 0x306428b825d0052) (w 0x3a8a227c51f06ba 0x1b741ab8329065e 0x1e2c3b28b930596 0x306412e8029089e)) (q (w 0x69a1aec51f06ba 0x1b5a227c3710556 0xd742fc46bd9142 0x17e61d188ae86bb) (w 0x21fa36bc51f0a39 0x29723f6c751097a 0x237c3f68091086a 0x30643e148c39936))) (q (q (w 0x1f0e19783290a3e 0x149429484351281 0x2445b888cf0d9e 0x35346d64907903e) (w 0x233c367852509de 0x241c40f809116e2 0x2e92483c51f1832 0x1c52498cd3f1366)) (q (w 0x237c49884bd1bce 0x2974570842b086e 0x2dc446786cf09ea 0x241c64d87ed0122) (w 0x147c12e80290f86 0x39323e1c32f0652 0x1dcc4d5887d01e2 0x10d44a08524920f))))))) (q (q (q (q (q (q (w 0x2dc44678b8f0d9e 0x113446189070122 0x69c13b829f054a 0xa422783710dba) (w 0x1f0c28f8c1904ba 0x18842618c208f87 0x11342f98b2f0c46 0xdc40d3829f054a)) (q (w 0x1f0c461c3331832 0x147c12e80290dae 0x1e2c6ba8c708f87 0x241e1948333065e) (w 0x170c2d08c310f15 0x12f429486d31422 0x1e4428f80290e82 0x1e8c461804a9263))) (q (q (w 0xa7c1528c711262 0x1e7c0d382771a56 0x147c014844f06e2 0x9743e18793120e) (w 0x113e6ba8d9a8097 0x1443e1c19914cd 0x14a4277862504c2 0x5c446786cf0a4a)) (q (w 0x5144e2844f0122 0x14ec251405193d6 0x18943118261060a 0x2b8420d84ef073a) (w 0x3532130c9c5086a 0x98446f814102c6 0x1984467897f0d9e 0x12943f6809102e2)))) (q (q (q (w 0x27144f5814500a2 0xca428f825d0052 0x14a2028c32f0666 0x6c433942618f86) (w 0xa042e282670ade 0x1c8c415882f1202 0x3cc07a805b06ee 0x1d240b981710832)) (q (w 0x18fc49589e71422 0x299c36c86cf0da6 0x974014819904c2 0x16e40f80910a3e) (w 0x6642d982a1147d 0x16c6398261887a 0x12f4417405b8a3e 0x14402d83058e92))) (q (q (w 0xca4199832f0dae 0x97401482f70622 0x99a028c04b0a3e 0x16e31f892b1cb6) (w 0x10f612b8a670da9 0x1c52227c51f04c2 0x1fb421b873b097a 0x270c0ed85250a4e)) (q (w 0x147c12e80290562 0xdc40cc86d9089e 0x18945fe88de83b7 0x149c25284ef0c36) (w 0xa9c10f8a670a52 0x16c36c86fd03b6 0xdc40cc8277188e 0x147c12e802900a2))))) (q (q (q (q (w 0x38c2fb40518096 0x24042d0879d0c42 0x2b0c3cf8a671706 0x66413084bd0e32) (w 0xccc1978c710f46 0x1d0402583110652 0x14428f825d0052 0x18fc4f3878683b7)) (q (w 0x95c22786d90d9e 0x9dc0cc879b089a 0x15a450a426186e2 0x1e8c3ce84bd089f) (w 0x1264250861b0ac6 0x84c10f851d061a 0x1d04585879f04c2 0xdc413b851f0052))) (q (q (w 0x702130c1990e32 0x8141fc80730c96 0x2dc20c805d048a 0x279c13382650172) (w 0x1b64367863f0ca2 0x270c3d184bd0a52 0x10dc13082d715c6 0x66413b8c470e32)) (q (w 0x12c0ae81db06e2 0x147c12e80290e82 0x1443c987990f06 0x51410388188097) (w 0x14636c892b02e2 0x1f5c0288b870a4d 0x206202ecc7700a3 0x5cc42280f11512)))) (q (q (q (w 0x29aa039c6d91256 0x14a20edc42b086a 0x211c25e81db00e6 0xcdc10d82150446) (w 0x147c12e80290e96 0x1494077881880e7 0x188c42384ef097a 0x1cc02e82f1065a)) (q (w 0x1e3462d874b106e 0x974014835d0096 0x14441b405d8a3e 0xd74025878d18b6) (w 0x5145ac881880a3 0x2dfc421407382e2 0x14a4292843509de 0x12f42d1884681df))) (q (q (w 0x233c36780ef094a 0x316c3a5883700e6 0xa41ae804b0f1a 0x1ce02e851f04ba) (w 0x75c13487031031 0x5c40788145061a 0x3be31f892b02e6 0x10dc42186f10e49)) (q (w 0x20dc294842b086a 0x12f47538846840b 0x3bc36c8205094a 0x174028807318ee) (w 0x12c3c68c5b0e96 0x147c12e802906ba 0x14619685a28097 0x20a42d686e91265)))))) (q (q (q (q (q (w 0x279c624882d103a 0x17628d85191042 0x1b3c02e817913d5 0x353c66b862480bb) (w 0x1ce2d983a10542 0x299a02ec33300b9 0x147c199805d00e6 0x1760c681850a36)) (q (w 0xdc40bd827717f1 0x17636c863f00ba 0x1ce2077cd750e45 0x21c077833300ce) (w 0x3064355805d031a 0x147c12e8029030a 0x299c294405d8a32 0x1ce28f8ce300e6))) (q (q (w 0xccc6d0843d0d0d 0x14640c6818500e6 0x266435540738a36 0x1a04257852509de) (w 0xa402e80731b2a 0x17628c851f04ba 0x21f2039cd75103d 0x366c039833300ce)) (q (w 0x147c12e802900ba 0x20b202ec51b0a32 0x21640bd830b057a 0x17628c805d0652) (w 0xcbc1b8817b164d 0x1ccc211405d80ba 0x21044b0884480cf 0x14a436789e71806)))) (q (q (q (w 0x12bc28d8837086e 0x147c12e80290e96 0x12c28c805d1072 0x1cc0c1872480e7) (w 0x2522039c04b00ba 0x31dc1a885e512ce 0x97428f8029108a 0x142a077c04b00ba)) (q (w 0x322c2ee840d08ca 0xbc465e82eb0c46 0x147c039884501de 0x2062039c04b00ba) (w 0x14644228acb02be 0x12c02e807301df 0x2a2458f8de280e7 0x17844d088451032))) (q (q (w 0x20e429489030d9e 0x854111884703b6 0x20dc18883370436 0xa43a584af0a36) (w 0x17441c851f04ba 0x3bc039804b0a32 0x1cf2025c04b00ba 0x17629484370332)) (q (w 0x1ce6cd85170d01 0x3be3b184bd1181 0x14a20edc08302e5 0xbbc22642059a1a) (w 0x253c50582a11cba 0x16c1934245965e 0x299c29387a51176 0x311c10284a5048a))))) (q (q (q (q (w 0x251c45d424584ee 0x91407742618e7a 0x147c12e8029040a 0x21dc57088a0848b) (w 0x6641558c970dba 0x147c12e8029048a 0x1342122c3711062 0x25d46ab8b5902a2)) (q (w 0xdc415088ad10de 0x1d8c257889085af 0x69c16b8261064f 0xa441882450a2e) (w 0x221a130c51f04ba 0x325c36e852516ca 0x91428b82610332 0x20c428f825d0052))) (q (q (w 0xa7c15586bc848b 0x816077820484c3 0x149464b805d1101 0x2fd40268e4e80bb) (w 0x3a1412a82590786 0x2dac68f85cd0c8e 0x149c46f82610856 0x6643f68c9715c2)) (q (w 0x974014820500ba 0xccc19488310a3e 0x8c4448404d848a 0x13428b80570ec6) (w 0x13628f825d0052 0x15e0cc80290db9 0x1e6c43b809100b5 0xdc413b825d00ae)))) (q (q (q (w 0x1766038a0880af 0x91613b805b1615 0x1e440eb8d8b0379 0x16c13382c902a6) (w 0x91415889cf157e 0x311c0d3851d00ba 0x18fc12e802900ae 0x48a02bc37104ee)) (q (w 0xaf40a8830b165a 0x3e40ed405b96b2 0x11345858d950e66 0x1c5202ec2a100e6) (w 0x1ce0b88aa70106 0x76e3968ded0f29 0x5140ed80730f49 0x16c02e82b1157e))) (q (q (w 0x147c12e8029034e 0x1de455a888680b7 0x66436e879b0eb2 0x15c209851700b6) (w 0x147c12e802906e2 0x24444040579256 0x1f745c988be80b7 0x1b6402b83290666)) (q (w 0xdc2026c831009a 0x20c4026832f1cea 0x1fb421a88de809b 0x15e28f85250a4e) (w 0x22fc41882cb1bb5 0x12e0258849009a 0x13614f82a114cd 0x277a02ecc27024d)))))))) (q (q (q (q (q (w 0xb45444073824e 0x9860488c4c848b 0xb5e19481271b31 0x6fa1aec4090a11) (w 0x1ce208cc119023e 0x32b21fcc87d086e 0x72c0db44238332 0x24421a890a836f)) (q (w 0x1b3c21b8ca2887b 0x7540048d588a77 0x10d440f456f801e 0x192e2f28b0c8b47) (w 0x20a44158c9f0e45 0x3fc5754673905e 0x58c10340ff8612 0x1b7612b82b08daf))) (q (q (w 0x253a378c1091555 0x2b8c34347038ae6 0x1de62b48a448eb3 0xb046aa8b75024d) (w 0xb5467a478395d6 0x87c2af42d595d6 0x9923ccc1e90f0f 0x8f4235479b92be)) (q (w 0x1f5e2158b508f87 0x222a3eec3650095 0x1d2242cc75d095e 0x368c39c46738ce6) (w 0x96612c8dca9143 0x2312053c0a71a71 0xbdc53848c384ba 0x241e0a98ca6918b)))) (q (q (q (w 0x222485c5171101 0x36447040898af6 0x24c62c08e5c91c3 0x281229ac9070a69) (w 0x73c6a749399a3e 0x257e1c88e309293 0x25624b0c5491bf1 0x74466d49599a3e)) (q (w 0x27661998bb692e3 0x257a269cd1f09a5 0x347c71d495f8712 0x25c6151897093d7) (w 0x11624ffc1cd1449 0x43c3e144598722 0x46c08b81ba8f87 0x46e12a8d96822f))) (q (q (w 0x1c0a502cae31a21 0xe042ec4703899e 0x72c10f89d8941b 0x285621c8c4893b3) (w 0x2412512c9e1109d 0x276a477cccb11de 0x7bc6944a3183c2 0x20842568822947f)) (q (w 0x8e40878c6a948b 0x227425688909493 0x20bc5d6882294d7 0x1814097860294e3) (w 0x1bd432888e90172 0x4be21c8c4b0dfa 0x180e45782810e69 0x6da097c569025d))))) (q (q (q (q (w 0xa4c60841b7865e 0x2ccc5754651865e 0x2aae3ee88228deb 0x1d0438c812f0f25) (w 0x4be3cf87a30f3a 0x35542a381270bb5 0x4ba55ccb370c42 0x20a2097cc471586)) (q (w 0x2afe417882b089e 0x1c62040c0810c69 0x113e3d18797089e 0x22e444584ad112d) (w 0x2b0e2d088ee8c6b 0x20ba566c32f18cd 0x3cc0404a45948a 0x33c4093408181ea))) (q (q (w 0x3d61648d8281e7 0x2b8e184826b06a9 0x2b8a575c22d1b2d 0xc1455f4ae39aae) (w 0x7846794abf8e46 0x2c561668d829617 0x6a258fc0931bf9 0x2a2203ac0c300ea)) (q (w 0x2cc2593c2cb134e 0x238c49f49a7934e 0x2cc631d893e965f 0x1772599c1870e45) (w 0xe8c43e4b3b88c6 0x269e16489a6968b 0x22c62468b451161 0x9ba585c2971615)))) (q (w 0x2f4a5a2c29703c2 0x38457d4b518b52 0x2d66640883695f7 0x1262c1804907c9) (w 0x2d7606e80df0bbd 0x2b0a5afc7c90a11 0x2b0e31186250bc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1188999232510689289),(20,15033811097),(32,1121528813870317752),(33,1425454),(35,76473745668175471400386712),(36,40047374898444427758836872034806734993),(37,100611824025647),(38,7600927850414807457873),(40,1139547609419407541),(43,106394622792125097779667036),(45,1135020358949396495),(46,6789212565475876470904),(48,1094477526070419595),(51,810742502202146832),(52,15167774859),(56,1085497266461565104),(57,626472924476817994559859818664),(58,37222603098597377640259602120770150536),(64,1012654900665982928595003252751),(68,1121523315976626345),(74,255041945181199821217651351566),(77,788217355763310608),(83,932341339932188702),(84,1121528814205477009),(86,927837191354318991),(87,963870386419859607),(93,10552618559841855856654),(94,76473745663680668939780273),(95,7158165463548002771082),(113,133606166216734),(115,133052987965608),(116,133603213631515),(117,12618036865563303231567),(119,1135043455740551257),(121,68915892990007614341767336),(122,968376736571383955),(127,8486371569801828384942),(128,623993417178057513059625566343),(131,1094477526070411403),(135,138554572824763),(136,842270997457633426),(139,7158160953350030549130),(140,1022435325195247754),(141,1067478468093370536),(142,824246153117778006),(146,129757540368588),(147,1026919683100868776),(151,41210936217151952041760599673294675998),(157,8412557569709867106472),(158,1360178899841269774),(159,1022419931696873606),(160,1026923531458674856),(163,123615100178952994481725446),(166,1062974868466008232),(175,8966081492959786098834),(181,6288294709540321106910483858055195),(218,2435204432949642608646),(219,8929264569304701395113),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,74961665921324617764683932),(237,86446092020557445413068826),(239,411078048925814595148352666896638757109794),(250,819750800968704134),(251,1035927981531660455),(252,8966144543354501931158),(253,1035927981128999046),(254,1035927981531652230),(258,106394770402106484475428961),(259,12550774938),(262,16616688727486171559200521059907477510),(277,30225064149931420949954570),(280,53332152672281),(287,837765199746654346),(288,133606166601898),(290,8965959893569615552647),(292,3579082725447916797974),(295,18112759891526742782501742838389424141),(300,138554573168781),(303,3288653839),(304,31133086873890275574669337),(317,9334989363281035919438),(321,15571148995),(323,1441187618577784849),(345,1080969475564880016),(346,31435871654542306642878486),(349,168228769128466),(353,102816485163155),(360,837769598330101906),(361,72846488431838485972091024),(362,599232499111769452597506064552),(363,623995230455957841328267952296),(369,9335137994166119268546),(374,68915671624570731414888598),(386,1116994972370608217),(399,206716307021912),(401,76473450448203899634778257),(403,1135024764042879065),(421,1116998273120780440),(423,1116994424628682904),(430,1135030266232471761),(433,30225396227354094496661532),(450,11437526291494759243798),(451,73450139590326567721648266),(463,7896048723000072126550),(464,139104597450925),(466,8966162581944348033224),(467,12027736546106405347334),(469,7674777890850203615367),(472,139104933011687),(475,963883583378350214),(476,1035941177416278150),(477,113652014691080266635214904),(478,1035945575865442438),(481,86871888846983),(487,1121530463137489065),(492,8892398124748299206850),(494,136903225057464),(500,247614305056168015007240699910),(501,1017926778034184330),(503,1121528814205984976),(505,113263389532298),(507,5050775606442694630595751628365863),(508,1089984369185792081),(509,8597191663976556691608),(511,824254950418882710),(514,15168282794),(517,1135039063399211180),(519,8965991420965426512006),(529,1135030264352874589),(534,1103507265045233832),(536,1121528812863299737),(542,34155733468823774910734358),(543,68915671624574030218207382),(545,8892357580805304344770),(546,9335174031210079502548),(549,8892357587952331268290),(550,8412544060560386654376),(551,5030592226601097161536542526013470),(555,1080987069898670224),(556,1008923428546789520),(564,117661972979858),(565,7158165463545855164550),(566,75264229494205887253414082),(578,123314123386407213708361757),(579,9335079442970366541992),(586,14564352151),(591,3579064714899308666909),(595,1094501717473804423),(597,56523849319566429298876430),(600,139104933011629),(607,1094492919233421465),(610,3247018808627060531226),(615,75264524646614667106132162),(616,7158178974896976445586),(617,9187564043773922443440),(635,8264983604474263158880),(636,16624574905800796888285198),(638,8412728729037172129949),(640,122105197422654854925770786),(642,9335079443521531822237),(646,138553499295900),(647,1085494518957400233),(656,73450766901234358413500550),(657,623997043402050974995499638963),(666,1139528915775496349),(668,16242229475),(669,13023838208638473871374),(671,1094477526137757862),(681,75264635363109006095352008),(683,139104395854000),(695,1026919682631073959),(696,2271889873848535090615370251567138),(698,1116994972370542679),(707,1117024664621465768),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(721,927843785403801681),(727,112713499254954),(730,3568255358670103675185909797356260992454246429),(732,1135039063399170220),(734,932341341542989959),(735,4464634531228745654297),(753,204517015191604),(762,62266579603179472071934108),(763,1117027414004564148),(764,8855473044873370263623),(765,569517707998579937309006938246),(766,1135043461982617780),(768,127008761127081),(769,8855473062466562695215),(788,1139544862452531371),(789,4464580488031405129753),(790,14499438098204019736582),(791,14315123789751604543522),(792,526949196901974034),(793,14942159955973048975366),(794,9150666047630171045977),(795,1121529912375050421),(796,3449143),(797,3023169),(798,235851754471504),(799,3547439),(800,837753100084895775),(803,68915671611059932532818076),(804,3350793),(805,76473745663680668939780263),(806,3481873),(807,3514641),(808,8523269566496677159081),(811,3449113),(812,3514649),(813,3547417),(814,75264635291046463315312792),(817,1121529912375025817),(818,1589819052812132374),(819,255042247670909128711262617617),(820,76472675166977817615917104),(821,132504909906065),(822,3187015),(823,102816082608267),(824,113643491624268673533354039),(825,614090803521065521110080823352),(826,112713499369645),(827,8965829255092004266014),(829,3481903),(831,34155991687194967395319822),(832,963869287847886934),(833,1121528812326486185),(834,3055923),(835,136902151168176),(836,1089984915786948633),(839,3547447),(840,783706608773414958),(841,106115221545129),(842,80273610948675),(847,4169432579004432842800),(848,14942313105852063088706),(849,8560329705972183711912),(850,80273610948709),(851,102816082608270),(852,711649014735487006),(853,1026919682631073951),(854,15052993570294320398402),(855,1035908187906162790),(856,842269349196734606),(857,164713781428663573040849641862955673337890),(859,2951834876848101343246),(860,1288077325875011598),(862,1080962878159519856),(863,9150512902143969075257),(865,3514711),(867,13557440685),(869,3383643),(870,133050705985670),(874,1585406172893814864),(875,121508585644189),(877,35364769950886800243834932),(878,8855504605810728960144),(879,3579082724901046706193),(880,3449191),(881,1400676665629884454),(884,8966180596343327277250),(885,11142297321521979711530),(886,132506319446221),(887,1139544311555645621),(888,828762948898070675),(890,8486331036855090684078),(891,202866405605456),(892,1116972981198831736),(895,127558851551271),(896,16711983320),(897,5050916748534422449210336013197495),(899,9187564022882530304145),(900,15838961803),(903,8523350641186648252554),(904,1035941177416278159),(905,9003105606937009897652),(909,8966144558197707735208),(910,134156727574675),(916,1099011914909532372),(920,132504104542361),(929,684627416971264024),(930,1044962121035997319),(940,75264487577461392254812304),(946,16242040862),(947,1085489020191482032),(948,8892357580805304238225),(952,9187505488733838868674),(956,111225640025575111036100625),(961,601708379190340213146901643432),(962,74959009283906837427200087),(963,1040455770616176806),(972,1040455771018895529),(973,1771099123350428139534),(979,1121523315976560841),(980,136905574064312),(982,819735405792378934),(984,102264380407942),(986,864771402066083904),(988,1896081970556502072),(989,1288077325875011613),(991,927821796849270862),(993,623994322248919582815240208518),(995,1008886590141939808),(996,133605831188693),(997,64080595611984007657504902),(998,133605831123122),(1000,9187573055923462873301),(1002,1022417731398590602),(1003,235859270705240),(1004,1292595222710714416),(1006,106115153797167),(1007,6899902035466106880046),(1008,1589832797848731696),(1011,16980541681),(1014,9150512885652569923662),(1015,70126220951343373106135234),(1016,139104933011697),(1017,73450729886136926427553966),(1018,102816753819818),(1020,4464634540575601393744),(1030,1396214294466838550),(1068,8855401009271242760281),(1069,36574175471422335386845231),(1073,72846488431799447537066040),(1097,11437823592292419944470),(1104,1089984369185382415),(1107,73450582393254627870400646),(1108,34156139337732942140547119),(1112,103372086837123639759527958),(1121,1080969473349263407),(1122,711652309847171095),(1123,12322934001327489499206),(1124,1026942225639678146),(1125,108202661326189092844003375),(1126,3383655),(1127,3383583),(1128,2398346971950243561486),(1129,2398328957551734112278),(1130,3247018808625449869326),(1131,9150621011627119288416),(1132,9150621011629736509529),(1133,69518842983037269615321177),(1134,1445681871819456526),(1135,9150666047626010296409),(1136,12550594707),(1137,3547457),(1138,157784281120816),(1139,12550815771),(1140,3449209),(1141,7121276478999942758446),(1142,4464634540573453647920),(1143,36574286196933771584536624),(1144,299616552525258935523852427281),(1145,96722330359095831046922296),(1146,9150593986187708997784),(1147,133606233923782),(1148,8412692696941886718105),(1149,3383599),(1150,207260022423574),(1151,4464634536726975152184),(1152,36574175471427284195803161),(1153,4464634536726706651192),(1154,13872496542763753201752),(1155,102815948316811),(1156,1589814102325452822),(1157,16913195086),(1158,3088695),(1159,3579060207452397428761),(1160,3579064711049407315982),(1161,3088743),(1162,102816082665619),(1163,3481959),(1164,824256599686439062),(1165,100617260703894),(1166,3579064711049407315990),(1167,1933507),(1168,74962256293719262832951494),(1169,1026940026280878283),(1170,9187505488733100589209),(1171,1044962122311000233),(1172,13577312604388730871887),(1173,3547423),(1174,238046348001294),(1175,12549709851),(1176,75264524651099022461124785),(1177,16980345005),(1178,828762948495417479),(1179,9335147008512400974026),(1180,9150670557827942449320),(1181,12550750235),(1182,133603213631658),(1183,1441214007528063023),(1184,1080949679992873053),(1185,2482463),(1186,74962367014717751138296006),(1187,1585329197751664657),(1188,1139547061408899245),(1189,8965991420966902775942),(1190,11437526296992653131814),(1191,1121523865061171383),(1192,9187573050975391776947),(1193,3023207),(1194,9335119979767274209474),(1195,36574175493949131160223792),(1196,72846340956976084891861126),(1197,129754184671371),(1198,132502896615563),(1199,9187564041576979701936),(1200,76473598089726430063116454),(1201,1288059732078305294),(1202,1121530463943147702),(1203,139104596893867),(1204,1891538234929102862),(1205,139104396050640),(1206,1445681871819423758),(1207,1771099121151404851214),(1208,9187564032778806075537),(1209,1139547611231568050),(1210,138550546104488),(1211,4169450606599229636687),(1212,3514721),(1213,34155733486838174628380719),(1214,176478126571600),(1215,3481935),(1216,3514703),(1217,24181431311148993462222862),(1218,157786428899408),(1219,1035925232752582790),(1220,138548264124550),(1221,9335079445721964413122),(1222,11437814539463432650783),(1223,3383607),(1224,34154552728568326877552662),(1225,2398324453952576495638),(1226,2810167),(1227,1292563883072208918),(1228,16980418780),(1229,3449175),(1230,2810143),(1231,130307363135666),(1232,3383639),(1233,1026919682966642856),(1234,3209985700644520189978),(1235,69520134534379144305860742),(1236,1292563332980850710),(1237,436897544447172630),(1238,26599578134329822517215302),(1239,9150548936445525671993),(1240,1040432131183337622),(1241,1139547061072363632),(1242,3579064714900986707990),(1243,29319845722928921377816598),(1244,3514655),(1245,9187573042176412975271),(1246,9150593972441799458873),(1247,932341891634380959),(1248,1049464069583937707),(1249,139104932995265),(1250,2072805),(1251,869297544836251801),(1252,1771099121151404851217),(1253,129755929600175),(1254,1139547611231617208),(1255,869297544769192109),(1256,16309330098),(1257,12550815883),(1258,927840490828923018),(1259,1589797059895279630),(1260,76171514204247570341306537),(1261,102816149790886),(1262,132504104665263),(1263,1139547611231699122),(1264,188022327369750),(1265,133606502359210),(1266,2398346971951317434382),(1267,3383631),(1268,2892111),(1269,8892326058356624605360),(1270,1139547611231748312),(1271,2744607),(1272,12322934001327489499150),(1273,1085494517078286505),(1274,2941271),(1275,8965991420966903046278),(1276,1040432130981970062),(1277,15503745190),(1278,2398328957551734079502),(1279,9187564022883134406825),(1280,16309330130),(1281,1085491217066959015),(1282,8855306450726129352848),(1283,869295345141883022),(1284,102816619602090),(1285,16711983288),(1286,134156727894211),(1287,132505715417264),(1288,3481969),(1289,129753781854347),(1290,100949475365900790123339790),(1291,1080987070167130256),(1292,1441187618644942865),(1293,34156139369243293977493518),(1294,7084382987553988771984),(1295,12550750259),(1296,12549775403),(1297,102816753819802),(1298,188030850195478),(1299,13577893641308697395248),(1300,16616688737389691836617105506075492358),(1301,1693488165703065656),(1302,13872496542762679066649),(1303,1116998270905163831),(1304,842273747444818089),(1305,102816082534539),(1306,1085495067505270953),(1307,13872496542762075086873),(1308,13208332681418425950255),(1309,16980476021),(1310,15167873163),(1311,74962256293718160435437736),(1312,36572404372303933834919974),(1313,11806461178466844139537),(1314,1117015867253014617),(1315,139104396001450),(1316,1135039060043497647),(1317,102816149790862),(1318,36574175493948579860906031),(1319,16980344949),(1320,139104597450972),(1321,7084261359569871495198),(1322,1360165705768886314),(1323,1116999922856960055),(1324,113648177709826069249294392),(1325,139102986346675),(1326,436893146400661518),(1327,96218677321870),(1328,16979501165),(1329,106115154444457),(1330,13577943169909817737264),(1331,1080977169931051089),(1332,8264825944947636494359),(1333,1135030265761964121),(1334,1080959577744744497),(1335,8855301948225745174700),(1336,74961665795178742181199928),(1337,1085494518957596873),(1338,1026942225639629000),(1339,74962293209726508034818248),(1340,9187505493132019597506),(1341,1116998273120706712),(1342,13872496542762007986201),(1343,1693488158186733624),(1344,8486326530506415587462),(1345,4169432588352093806640),(1346,134702725243050),(1347,8539496118570289373311757392994342),(1348,1094477526070509718),(1349,1094477526070542490),(1350,9187577559523157213353),(1351,977398780709626007),(1352,1094505015673315511),(1353,133603213631642),(1354,4169319985712931749905),(1355,1585320401323089945),(1356,1121530462063894697),(1357,136905573990569),(1358,127008761061545),(1359,13208413754460270772294),(1360,3247018815222519644182),(1361,9187577551825501847724),(1362,1085481872895901865),(1363,1288077324264357913),(1364,1094498968359362743),(1365,1008912431886819375),(1366,11437373169657520209951),(1367,134156727935186),(1368,170976138674190),(1369,2066283061724846407694),(1370,1288077324264382489),(1371,1693488165703065688),(1372,1139544862452252840),(1373,1085497268139204777),(1374,1121528813870252208),(1375,614090803521065521110080823344),(1376,3579064710499651502097),(1377,76472675203015411734609968),(1378,1099011914909311159),(1379,12550643851),(1380,1697919189174255696),(1381,1094475876803010707),(1382,564558995411049376183882211500),(1383,76473561164708137047490754),(1384,626472924366146514227314466984),(1385,3579064711052628934726),(1386,2066283061724846440470),(1387,4464503924087350042638),(1388,8965991420965225054342),(1389,34156139369260889183813712),(1390,4169401058206027432006),(1391,968389381894357081),(1392,1585329197751697487),(1393,564557181985426464443366473896),(1394,111225344855148633803726895),(1395,824254950418858126),(1396,623996742240588306150480822446),(1397,8412557569709665771688),(1398,927843788423290895),(1399,1585329197751697425),(1400,1017924578943811722),(1401,4169450606599229603919),(1402,1288077325875011610),(1403,842269348726972551),(1404,869295345343209638),(1405,116010826260627),(1406,1121523315976634537),(1407,1040455771153162409),(1408,1121529913046130869),(1409,70126220951341723301773506),(1410,1040455772629491847),(1411,1121530463808970968),(1412,1139547611231781084),(1413,1085468127255666827),(1414,9187577558973266985127),(1415,1121529911972389045),(1416,139104933011692),(1417,36574175471427284195876889),(1418,1094492919300546707),(1419,139104932823221),(1420,9298276039463033012434),(1421,11437373169657520111641),(1422,12988012083498749386766),(1423,96768768483467),(1424,1089973926376145066),(1425,911224822558414989117568442382),(1426,100949475365906288218857546),(1427,73450729886136376067539078),(1428,1288072926217846801),(1429,11806425149669825175577),(1430,101167352135815),(1431,1950120765420929071),(1432,1661890389269217327),(1433,102265252945936),(1434,3247018815222519644185),(1435,16980541613),(1436,1080966174814380079),(1437,1099011914171326642),(1438,139104932954293),(1439,9298253519815964197066),(1440,1062952327806435484),(1441,12952477745),(1442,1085468127255675049),(1443,12618009843415447429145),(1444,7158129430352400441490),(1445,13873091075089707499576),(1446,12655605966224877092920),(1447,129757540491469),(1448,1117025214175502509),(1449,176478126538832),(1450,1121529912375042229),(1451,11843949168156174057520),(1452,8486466157489234174016),(1453,1121523865061089449),(1454,133605830647955),(1455,9298253512118913179852),(1456,1094507216106086601),(1457,134702725243034),(1459,132506990485703),(1460,132506990485680),(1462,76171477315283916290687186),(1463,133606502359242),(1464,1288131758478581774),(1465,1139544311555875029),(1467,1139544311555612853),(1468,1585329197751664719),(1469,1139547611097399465),(1470,127008761258150),(1471,16980517084),(1472,132505111208081),(1473,4169450602750334599185),(1474,4169450602750603296816),(1476,16980345037),(1478,1008927826257715356),(1480,12550815917),(1481,133603213631661),(1482,2066283061724846432270),(1483,1288059732078313497),(1484,1121529911972421813),(1485,139104933011682),(1486,18777373889419200718953653516160606242),(1487,157240564899854),(1488,1121529913046376658),(1489,1121529913046393045),(1491,1094477525197996179),(1493,1099011913835520147),(1495,139104530170037),(1496,139104530301109),(1497,1121523865061171369),(1498,9298280542513306992820),(1501,9039999100583060857002),(1502,74962367014717751138255046),(1503,1008889887535603799),(1504,129755929501835),(1505,1116992773347090489),(1507,102816284008602),(1508,133606166577322),(1509,58639506973898111863349386),(1510,102816283836555),(1512,932347939015483537),(1515,133605831155925),(1516,792729753027223687),(1517,12550791322),(1518,133606166700245),(1519,1085463729074946190),(1520,119311374639250),(1521,8486322025257252274310),(1522,9335169526511208620205),(1523,133603213615274),(1524,124258639757450),(1525,4169401058206027431950),(1526,139102986313901),(1527,1049465169229701254),(1528,1121529913046163637),(1529,1040428282691272873),(1530,12550750355),(1531,157232243384334),(1534,1657454962584191024),(1535,1661885444017373222),(1536,571996609764109550677930729494),(1537,100949106403997718168330257),(1541,873796744135131270),(1542,8966135548799832473746),(1543,1896081971361939512),(1544,8523269561548874842287),(1545,4624869764775942602002249773301894),(1546,1085495065357689003),(1547,8523413684433464967302),(1548,139103590678684),(1549,69823804979450584575099014),(1551,1612398074918617126),(1553,1139544861177446556),(1555,15369437304),(1557,132504104665261),(1558,127008760782983),(1559,1657452763561164848),(1560,9335115457474271305909),(1561,1040455769877831815),(1562,7158165463547197513866),(1563,8486511180284925698087),(1564,1099001468475031648),(1565,1121528813870399654),(1566,139102986543277),(1567,9335174031210079281335),(1568,1121528814205796553),(1569,4169319983513908494353),(1570,911186135677808726171221499951),(1571,927828394320977935),(1573,13577312602188029493265),(1575,12617969311018801094687),(1576,31132238179530654429159446),(1577,132506319167658),(1579,3209985700644520189966),(1580,515045322516393907422360887311),(1581,7600923336362504347663),(1582,1089968428347293712),(1584,8412584591307564245134),(1585,8929093425371431690386),(1586,1026922981702860968),(1587,8412526042313250930856),(1588,102815747006603),(1589,873801143859667114),(1590,873801143859667117),(1591,56523923687580202316316702),(1592,810742502202261534),(1593,102266662387880),(1594,1139547061408858292),(1596,824256600088977543),(1597,76171477315281164759933111),(1598,8966158068998334627974),(1599,133606166544550),(1601,133606233923750),(1602,101716571013289),(1603,1860043827621675046),(1604,121510397894802),(1606,9335169527057608974507),(1607,9298276039463032750258),(1608,139103389049005),(1609,139103388950701),(1610,102816082665626),(1612,9150670554525783662760),(1614,72846340947976033335263408),(1615,36574175471427282584936465),(1616,123157785837661),(1618,139104396050608),(1620,124258371461295),(1621,29319845718421472788291606),(1622,138553498763357),(1623,102816753770665),(1624,123709286932626),(1625,36574175493945280184918033),(1626,1040445325188653191),(1627,1040455770549117063),(1628,9335174030106943537182),(1629,96768768532615),(1630,139104060121269),(1631,7158165463547868733606),(1632,9335115476167445512386),(1634,132506319184045),(1636,1067480117562171565),(1637,13577348635934797389872),(1638,111225640025577860217970735),(1640,134705611301043),(1641,30225396249871542810591260),(1644,1121528814205984944),(1646,136902151110825),(1647,977399328988913830),(1648,133606166700233),(1649,1117015867252736089),(1650,1121529913381609641),(1652,1089994265327247447),(1653,7896161342680993431751),(1655,6715425589180903932050),(1656,106115221545133),(1657,96768768655499),(1658,8929061902373466046630),(1659,586850075887736166076705276042),(1660,10604036126),(1661,128104850071694),(1662,1121522216330772632),(1663,134702725243055),(1665,8892199938323725557814),(1666,1008925627905581208),(1668,9150454355355390812312),(1669,128106460790951),(1670,1135020365459497041),(1672,106115154485424),(1673,68915892985501815422681256),(1674,828762948898119827),(1675,114912791191690),(1676,125909249671372),(1678,1876174),(1680,1135033563759697991),(1681,101167351849095),(1682,75264635363083714307678358),(1683,1094475325906346131),(1684,9150666051479267508390),(1686,1135043460975173737),(1687,1099011914909589718),(1688,1062973769357050028),(1689,8966180596340978229422),(1690,1103480874954039442),(1691,8265069165717538734161),(1693,1135039062660710570),(1694,1117025763930808425),(1695,1116991675178483832),(1696,133056746537130),(1697,711654513434615946),(1700,968375087236792473),(1701,1085495068780265643),(1702,139104395952301),(1704,130304678707373),(1705,72543851081002966320513192),(1706,124806650757288),(1707,8412557571359201657000),(1709,1089984369185923153),(1710,136902151102633),(1711,914333540103209116),(1712,13872496542763753201720),(1713,106665178693807),(1714,8929246549407895470222),(1715,1121529912039489715),(1717,842270998262898835),(1718,896317493198766215),(1719,1094477526137757831),(1720,68915671629080378624761991),(1721,12987516721075648659486),(1724,9298262511619103187123),(1725,828762948696760467),(1726,124256693625002),(1727,1135039062660751530),(1730,1040432681274720431),(1734,1040437629345456297),(1735,8375664084311025746090),(1736,1121521114201645228),(1737,616567892008974100318041473176),(1738,810742502202212376),(1739,1026919682631098536),(1741,927840490828922958),(1743,8486430115490425069607),(1746,9335137994163635978408),(1747,1139547611231748280),(1748,963870386016215063),(1749,8264843986837359870045),(1751,1008905284121591904),(1752,102265050619931),(1753,963872585443115031),(1755,31131869213123432016953358),(1756,569508638951742760314328186927),(1757,9150620988537844391975),(1758,1085495067438227601),(1759,34155733486838173420216342),(1760,12322780866295170981919),(1761,11437373169657520111647),(1762,36574175471422335386771481),(1763,1441214007528095791),(1764,2398346975798534291481),(1766,1121502422369714342),(1768,1103488573884522677),(1769,8265069139324829949967),(1770,2914801762269296582678),(1771,1288072927291629590),(1772,2398328957001978265617),(1774,837769598330101899),(1775,6899915550115562381485),(1776,138555110088899),(1777,1099011913835569335),(1778,136351187296376),(1781,792729753027199111),(1783,7895918079570966880271),(1784,64684652508729581664346159),(1785,7896017208799139078230),(1786,74962256293718159898493070),(1791,963876432860856348),(1792,8523413693231168536719),(1793,1288072927291629594),(1794,932345739992227975),(1795,963856642188509270),(1796,1121530463808970936),(1797,1121530462734844057),(1798,72846377854967832542462128),(1799,8892294512816187367510),(1800,132505044361386),(1802,1094498968627724434),(1803,1035927981732978822),(1804,963876433397809238),(1805,96768768655375),(1806,711654513434574991),(1807,1121529912375124149),(1808,963885233048445062),(1809,117570471175457090184601610),(1810,1085473625216540847),(1812,8523413689380864647334),(1813,133606166569126),(1815,1049465169229701263),(1817,139104933011676),(1818,36574175471427284128694297),(1819,117658415185998),(1820,9039899958162292932664),(1823,1819651069019217958),(1826,7896026205551489368087),(1828,1292559484488859662),(1829,9187442420744721891414),(1832,76473450484243693716390064),(1834,1139544311891157173),(1835,1085497264984948905),(1836,72846377841457033391915177),(1839,15369461943),(1840,8265105211560008229007),(1842,1080949679992332315),(1847,102816216883354),(1848,8117409660680814100507),(1851,68915671624575129729958038),(1852,708168200291177814471410442254),(1854,9335174031209945268380),(1855,8412557571358731878568),(1856,1734183115005848895502),(1857,6308998163283954548750),(1860,12550815919),(1861,1135033561611952167),(1864,1121528812326625449),(1866,121508585685149),(1867,132506319282349),(1868,10551929466763308425241),(1869,824254950418817166),(1872,1139547609419391129),(1874,1139524517728985244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d963cf8dc50e81 0x9cc13a821b15d5 0xe3c2d58ace95d7 0x16162c28b5a959f) (w 0x177a59dc5eb1675 0x17225b5c2cd08ce 0x25b25bac5450a8e 0x9ba4b6c93f04fe)) (q (w 0x23147224b8784ee 0x2e2e6af859e918b 0x2e3e201840d0b2d 0x2f8a5d2c1d71c55) (w 0xae41c24ba9846e 0xe0400a8c0c870b 0x16940924bad8706 0x2ee651787fe976f))) (q (q (w 0x1c8a1aec45906b9 0xc6c6004bc58332 0x2f4e2a18d18979f 0x2f561c783910a11) (w 0x10dc043853b0a4d 0x2fe62f48b068a77 0x2fee04b82cd0375 0x1ba429b840d16bd)) (q (w 0x10dc4c28b2896bf 0x1d9e2048766930b 0x1026204840d14ed 0x301620186c70ecd) (w 0xa841b786371aa9 0x10343b38597054e 0x1c06c85fa86df 0x154e38085528c6f)))) (q (q (q (w 0x1882603c0f71b7d 0x355418785d31992 0x4541ff81ef147e 0x30262888029097e) (w 0x157260ec99702dd 0x150c2a28a010936 0x280614e8b688a8b 0x142a610c5a516d1)) (q (w 0x1ba429b840d16e6 0x2e361c78b8c984b 0x30a63c984350f3d 0x31262d28cc114ed) (w 0x2802626c5ed1aa9 0x18ec6224a018b4a 0x1fc42a9463b927e 0x17945c68c250fe3))) (q (q (w 0x3dc7404c458a22 0xa9c1508c4c98ab 0x169461081250c42 0xffc079830a989b) (w 0x3ce08a8331097e 0x141c5e98c4d0a09 0x14dc3288a3e897f 0x2e3461284088ca3)) (q (w 0x317e5e1836c989b 0x31de17185071899 0x1422640c47f1845 0x322e1c5838d0a22) (w 0x14325cbc14b172d 0x2fdc3c9450d8a22 0x7743904c978ee6 0xfdc62a4c9b8e6a))))) (q (q (q (q (w 0xfde3ae879f1022 0x328e162822d024d 0x329e0b18e9506b2 0xd5a56cca3315b1) (w 0x6ea651c3591946 0x24f4549806b02a2 0x330e0a881be80d7 0x331e1da81f10ac9)) (q (w 0x252c0a881bb06a9 0x2b665198ad91993 0x3322661c1531985 0x241c0074cc982a6) (w 0x333e07b8dd6920f 0x3356408879f0eba 0x5ae6cf816b1009 0x31aa66bc6cf16f1))) (q (q (w 0x100c4e54cdb84ee 0xd742e74ce7881a 0x78c0dc8bef0126 0x49c14b826f04e2) (w 0x336c5414bef96a2 0x242c45d889d1a5a 0x177416282cf17de 0x2f4c23c84831bc6)) (q (w 0x14445af8ce70a12 0x2fbe41884ef0472 0x24fa543c319150d 0x2e52676ca870d32) (w 0x1d8c5e18d018122 0x242c42488170f4a 0x11e424185dd0572 0x146401484090a12)))) (q (q (q (w 0x2d7c5ea8bef0086 0x164453b4d078a22 0x58c0cc835906ba 0x341c20485090f92) (w 0x2d7c5ea88310a1a 0x34b4541435d8a22 0x2204424889d04fe 0xd745af84ef1176)) (q (w 0x10265f780430a22 0x205c3d28c070ec5 0x341e48588bb113a 0x1d8a687cc4704c9) (w 0x205c3d28c07032a 0x13bc45d8881113a 0x614021851106ba 0xd765f7850d0812))) (q (q (w 0xe5e1cb83990a11 0xe6623c84831bc5 0xd741658e950a19 0xd764188511072e) (w 0x102645781dd1021 0x1dc42418a9b194d 0x2fbe1cb8ce70a12 0x120c5cc8a9b1b25)) (q (w 0x2a46cb4c0788f2 0x10345cc82d30b36 0x1dc446484910cea 0x3dc4c942d394ea) (w 0x1d8c13b81dd14eb 0x212445a88170f4a 0xb4c60385090ece 0x14345f780290086)))))) (q (q (q (q (q (w 0x1464418839717aa 0xb4e1ae851116be 0x14243b884830aa5 0x341a5eac39717aa) (w 0xa45f7c0430a32 0x20c41698bd519ce 0x14445af835d09de 0xdbe201836e85a7)) (q (w 0x120c3e48b991545 0xdbe1b7850908f2 0x10345cc82a70299 0x1dc4464849113d6) (w 0xdbe1cb86d706de 0xdbc5ea8ce717dd 0x13bc1698831032a 0x14445af835d0a1a))) (q (q (w 0x165c6c887f285a7 0x100c2068767180a 0x3d43e1436f99ce 0x166c33a8d911ade) (w 0x1034201836f0b2e 0xd7441883990a12 0x3d6169851116be 0x12d425c88e30b69)) (q (w 0x29c436c82850512 0x20ac2b48ae11506 0x209c27783f5189a 0x206c412881f0f5e) (w 0x20a4411876d105e 0x25da169c0f5184a 0x16842d2882b0ad2 0xb4c28584830c42)))) (q (q (q (w 0x3d42778c251052 0xc642888823103e 0xb4e41787fd1032 0xc143918a010051) (w 0x25e42938525086e 0x308413b836d0d3a 0x2e9452c435d9046 0xd8c16d82e705f6)) (q (w 0xdb41b482850512 0x1b44471868f11d2 0xd744158ae10db2 0xc64169815d0a0a) (w 0x209c07a84ef1032 0x1ff4412881f0f5e 0xa162888823105e 0x2e34144c8271891))) (q (q (w 0xb4e28880f5184a 0x3f446686331c7d 0x1b3c045808f04be 0x2b8452e82491506) (w 0xb4c41584350ad2 0x20a428c878b0296 0x3d4277876d184a 0x1ff440d881f0f5e)) (q (w 0x3f62888823105e 0x92636f84eb1309 0x3f428c878b178a 0x208c40f84ef050a) (w 0x32043f840fd8a22 0x20aa142c5e5171a 0x159c2bf85a112ee 0x35544e68615197a))))) (q (q (q (q (w 0x141425887711532 0x209c27782850a0e 0xec45cd85e51046 0xb4e6408552850b) (w 0x207c288828501f9 0x265c6eb40fd81ea 0xb9e32b8698850b 0x1fb41b7c0f71355)) (q (w 0x33cc4a543978ea2 0x3d42888c2487eb 0x20146cf8cec896b 0x1afc43d88790ad2) (w 0x15a454344b990fe 0xa12286c6990a13 0x77454345b581ee 0x24fc44a88d70d32))) (q (q (w 0x2c7a36bc31912f6 0x272c22c83f3053a 0x325a36fc5a514ee 0x9bc03f827711ca) (w 0x25323b3c2390d4e 0x15a43b381d70dc6 0x14cc15c86df10f6 0x339c28587c91676)) (q (w 0x21e43c983970052 0x21fc3b986bf100a 0x306428c8b8d10e6 0x1b7c01481a8872f) (w 0x14645c68c4d0a16 0xdb236fc0f51832 0x1c4425146e399b6 0xbf40eb80f10d4e)))) (q (q (q (w 0x1b8c34b898f129a 0x17d2388c2390632 0x1cec3588271052a 0x52c52e898500fe) (w 0x22e43d1889b086a 0xae416287110efe 0x142c23c8b3b08fe 0x3d4277823919ce)) (q (w 0x1d722fac519171a 0x225c3cf88df06de 0x25ec44d436f8ef6 0xa4517836f0dae) (w 0x146427785f50086 0x24413b87de86df 0x15a452e8a8300fe 0x203c4088789086a))) (q (q (w 0xdbc40a876b1012 0x13bc28c83970dbe 0x144425a80fd01ea 0x24452587e286df) (w 0x2a0c52e827700fe 0x1e344218569086a 0x20dc27785190dbe 0x20ec42388410ede)) (q (w 0x144425a80fd06de 0x2b8404889d686df 0x226c6dd87a304fe 0x14244b443979172) (w 0x1e5c0ee827f0122 0x3352284c895112e 0x35ca2fac6d91256 0x1a74467897902e2))))))) (q (q (q (q (q (q (w 0x12942658c5f0d2e 0x115c13a83e500fe 0xa54109821f043a 0x9dc0a282c5024e) (w 0xd641aa83af0b4a 0x8e456c89cb18d6 0x1bbc2be89d48997 0x1b7e1d6853711ee)) (q (w 0x308407b82771325 0x12e46cf87930ea2 0x23ec68744b9900a 0x317c4ea86970552) (w 0x166c13b85ed0452 0x1c462d28c210c42 0x142436b85f500ad 0x25ec4084397872e))) (q (q (w 0x12e438883971012 0x10c01486df1786 0x2b1c29a83f30996 0x1464281850709de) (w 0xdbc07e89c50a0a 0x924392439781ea 0xd541628127052a 0x1d2a25cc23918d6)) (q (w 0xa40ee8bb90b6a 0x1b7c42084b90086 0x20ec3c68ac70a6a 0x14141cb88370ffe) (w 0x140c2778519138a 0xdbe07a80fd06de 0x1e244088c430e41 0xa341498646872f)))) (q (q (q (w 0x132e4e28c488973 0xd5463582c50971 0x17ea25cc9c50472 0x136c1e1846711c2) (w 0x142659d83570222 0x17d6152829f0c8d 0x19420684530185 0x357c0ac805f0b36)) (q (w 0x1882032cb8d06b2 0x17ee2e984538b22 0x1b5e5b98b8f0a15 0x17d41b8822100c9) (w 0x174c2fd81a71572 0x271428482c5059e 0x144436b8b8d0a32 0x12d426584b90052))) (q (q (w 0x3d407e836f171a 0x49a032c5190a22 0xd5463582c50526 0x32f225cc9c50472) (w 0xe2284c6ef0b22 0x124424e83e50432 0x17ec092861d0bb2 0x6641ac8457015a)) (q (w 0x49c1d7804502c6 0x144474a82c51296 0x271428285070a32 0x14d425c8ac7097e) (w 0x3d407e836f00ca 0xdbe10d80bc80cb 0x39f2039cd5500e5 0xe8432345358a22))))) (q (q (q (q (w 0x11fc5cc8a9b0aa6 0x14645c6853508f2 0x12d45cd85430a22 0x3d403285e501fa) (w 0xb140b1835a8743 0x2e6c2d685911aaa 0x271428285e51532 0x3f403283a11622)) (q (w 0x184549406581ea 0x2a0c12f8c8680c3 0x2b842b48a5d0d9e 0x20a4144882b086a) (w 0x1b5c5c68c250a66 0x207c07a84ef0eda 0x208c28c878b105e 0x159c57940fd8a22))) (q (q (w 0x23dc2d0882b060a 0xeb43748b611812 0x208c40f806501ea 0x175c25142898a22) (w 0xc943a481151a92 0x31dc5b381250622 0x3d427785a506ba 0x20bc40f882700ca)) (q (w 0xb345e5435b8a22 0x15440eb830f04e6 0x256c09281190a66 0x9fc49480430b42) (w 0x1c8c4668a1104ee 0x92436786d31506 0xd6c4158ae10ad2 0x141c28282891052)))) (q (q (q (w 0x1464411878b01fa 0x207c41788190a22 0x19407a84ef104e 0x2a240f38b268513) (w 0x30c411e86470232 0x10342018ce70b36 0x306436b8c250a16 0x3d40328b930732)) (q (w 0xd421adc5190a22 0x2a240fc81e70a12 0x1ac49e811f1ade 0xa241ad850717a6) (w 0x19ca08fc06501ea 0x19440cc8abf1686 0x10c07980fd097e 0x209c28888230096))) (q (q (w 0x19408f80f506ca 0x3f626d84a281e7 0x3cc1658e9506b5 0x2d5463940f380ca) (w 0x12c428287711532 0x47e41385e50a0e 0xa742ab88c91889 0x1e0a0fcc0f501e6)) (q (w 0x29742158b811b22 0x2a40fc804315da 0x1b5c3b688270b4a 0x47c2888c251046) (w 0x1e2c07a806501e6 0x261439182d30a32 0x2e34612878b0296 0x1db428885191046)))))) (q (q (q (q (q (w 0x194277881f023e 0x2a607a80f30bca 0x36444e684950615 0x30fc1658de31726) (w 0x19407980a90bca 0x187448f406581ea 0xe0c1c08c8b0bb2 0x1fd4185406580ca)) (q (w 0x9d2054ce771aae 0xb2418381bd005a 0x3d60d0875e81e7 0x2eca08fcaeb0085) (w 0xe0c50641f98b02 0x36a446287888513 0xd6e6dc87fc85a7 0xd761c185430895))) (q (q (w 0x13e21ccc0371ad9 0x86c38d43a183ba 0x95c30a861b0bd2 0x1c044af8c410afe) (w 0x12562f38a9a881b 0xf9225ac99d091d 0x1032012c031004a 0x150c1ae898b14f2)) (q (w 0xa2427d84ff0e52 0x15fc4c5435d8bca 0xd7426387010c2a 0x7ea1aec5e50512) (w 0x38bc13841fb805e 0x36c40b7440d84de 0x201c6db8888897f 0x37bc39644c78f2a)))) (q (q (q (w 0xdc419e8b2089f3 0x13fe042817289f7 0x25ba283c2391715 0x12ec356450983ae) (w 0xbc41a444b7896e 0xa0460880428977 0x59c0d4453584ee 0x149c1fe85c28bf7)) (q (w 0xff621d86cf0de6 0x2e2328cd49034d 0x13340d646738882 0x18de28b8636899b) (w 0x5ca36bcb5706d9 0x1ba604186df9c92 0x1c06002800d0245 0xb84190824d03bd))) (q (q (w 0x238c31f836d06d6 0x24fc173813083bf 0x234412186de85cf 0xc7419085010382) (w 0x92c00d820c863b 0x2e40b880c900a6 0xb840418173016e 0x8c1018a2880a7)) (q (w 0x99c13280c900b2 0x24ac31f817302e2 0x17c4583402385c2 0xfbc12b8abc80b3) (w 0xdb4011836a8407 0xcec073402391c6 0x55c5e6420d8682 0xc8621a8b528497))))) (q (q (q (q (w 0x197c4748a4f14f9 0x23a45a54501864a 0x334c1b545f18cbe 0x19ec34b826706da) (w 0x5c43cd8661119e 0x1d7a388c27f0122 0x1dee25e8767830e 0x14923b3c3250ecd)) (q (w 0x24fc34e897909ea 0x61c3be875f064a 0x10ec36d41838306 0x14942b6847305d2) (w 0x25e430586070a52 0xb9c34c869d11d2 0x1fda173c325127e 0x22f43bd88bd0306))) (q (q (w 0x178c34282ba8307 0x10ee014875e8577 0x1694239ce510aad 0x229413b827f116e) (w 0x33022b6c8bf10ce 0x178e43388a508a2 0x13bc45e84bd0a49 0xa8c0738b7f167a)) (q (w 0x16942f185570552 0x146c11887a08bc7 0x24943af8a791132 0x219c4528771111a) (w 0x20b467380288d0b 0x16ac312851709b2 0x1a1428f838f072a 0x1a1428988988d0b)))) (q (q (q (w 0x2234118875e8d0b 0x1e0e44c85170052 0x78418480f30619 0x229473f40f38472) (w 0x339c38483f28f87 0x16b449982071396 0x321433780f28fbf 0x8e443387c303c2)) (q (w 0x14e421289f88fc7 0x16b464887df1396 0x20b445f87e30472 0x2b9401186fc8fbf) (w 0x228c3c1887d0122 0x147c3fb87d310ca 0x2b9467486f68fc7 0x146443e888d086a))) (q (q (w 0x15b43f187a10eca 0x1fdc28f804b0052 0x1bfc45846f78fbe 0x24407c88d51baa) (w 0x144c43e80f50dff 0x144444685150f42 0x1a8418e40f58ace 0x1d7c07c84a913fa)) (q (w 0x10bc21980f50342 0x1bf42e185c11ab6 0x228c2b680230d8a 0x144444687d310ca) (w 0x1e84289887d0122 0x22dc37b88990a2a 0x1f7c3fb85a10b4a 0x2844617894e81eb)))))))) (q (q (q (q (q (q (q (w 0x3a642598661117a 0x30bc37f431d894a 0x284432f899b063a 0x1f7c3fb8e990cc2) (w 0xcbc073431d90fa 0xc7413b83711a22 0x3d442281a30ebe 0x14543d085130b5a)) (q (w 0x1bdc44c8511111a 0x3d62d085a5116e 0xc7629585851315 0xc7407382331681) (w 0x229463a86250a06 0x20b4618851510ce 0x1a9a18ec0f510ce 0x25c0d6442f83da))) (q (q (w 0x24e04986b0812f 0x10ce2de80a10379 0x3a164c2c91ad5 0x12a611b8c9514be) (w 0x20ea2c2c3370615 0xcac185404b8096 0xfac51985068d43 0x103a283c5130a2a)) (q (w 0x12d40ba440f9992 0x1bfe22e8c388def 0x47e03f8091023d 0x10c23f1c5811519) (w 0x32f430c4431924a 0x32e43d147f18be6 0x231620183f29163 0x234600780091825)))) (q (q (q (w 0x2536468822f17bd 0x256e1488c1517bd 0xa0a4afc7f51641 0x3ec3ff49698ae6) (w 0x2f0c5dc49778e96 0x264e0d0874a930b 0x265e1f785490895 0x106620c89ef1651)) (q (w 0x265e5838059132d 0x286434e89790da9 0x1cac43982910fd2 0x25c44cb8cd90856) (w 0x20dc6cd85b30406 0x2dec2b9828300b2 0x1041888b070be6 0x16c43d387ca8083))) (q (q (w 0x3554009800f0012 0x104221820307de 0xa0c5bd85490be6 0x10658380590ae6) (w 0x25ac2c08b751b49 0x2c4429c8a4680b3 0x169402c85cd04a2 0xfbe2d28cbc80b3)) (q (w 0x10402c85f30c32 0x169448f8cc080b3 0x27143d3c4470dab 0x49202cc0590f97) (w 0x31b24b8c5970802 0x2e6c43e49978522 0x26745888538933b 0x10602080590b4a))))) (q (q (q (q (w 0x36443798d9f190d 0x21e42d085ad0b82 0x20dc13f8b110a66 0x207a02cc5670a72) (w 0x2c442d685911b1e 0x27344f680590fd2 0x10443d899d0a72 0x17cc3fa861880b3)) (q (w 0x1641d8887c933b 0x275e0f08cbe80b3 0xc943a849eb866e 0x27e611c86e293df) (w 0x280658183d30ab9 0x20dc13f8d630fd1 0x144c426881f034a 0x233c55a47e984ee))) (q (q (w 0xdb43a887730d2e 0x20dc4f781a10336 0x21ec3f481a50342 0x21fc28a879310e2) (w 0x15423f4c5130a22 0x24ac466817504be 0x2414477870d0e0a 0x14cc29b88790ad2)) (q (w 0x97e6f18aa90bc2 0x3e42f088fd14f9 0x21fc3a888050636 0x23f60a88e1491df) (w 0x27be25980f90915 0x10fc084813702bd 0x21dc499887d0596 0x1eea09bc5130a22)))) (q (q (q (w 0x57e40286bf11ca 0x57c40f81371101 0x68c3b988370516 0x14543c98871032e) (w 0x14b4289872b0a22 0x144c43d87e90ea2 0x14dc4828878826f 0x57e6f18aa90bc2)) (q (w 0xc6c2ee82b91349 0x21f40af880511de 0x2cd432f845d11d2 0x12cc095814b156a) (w 0x23ba0afc81f10fe 0x11a40b3814504be 0x16ac003807b01da 0x103c2f685eb0b42))) (q (q (w 0x24cc3118625158e 0x2134440887d0a06 0x21fc28a879310e2 0x57c3b985130a22) (w 0x4ac25980f9103e 0x21c443d87e9026e 0x144443f85150f26 0x14dc283407b8a26)) (q (w 0x380467d855e826f 0x3184139415f9a52 0x10fe5678a7884bf 0x213444085e513da) (w 0x21f403d851310ee 0x144c43e46bf8a26 0x24ac4738aa68fd3 0x179421f89cc91cf)))))) (q (q (q (q (q (w 0x144c43b884d1102 0x23be289887d00f6 0x16221fc43f0c31 0x220459b8d9b067a) (w 0x88c03d86130c1e 0x184e28986bf11de 0x1afe1658d7b070d 0x2c82477c32f0d25)) (q (w 0x8e41c18a850972 0x141e31189330a0e 0x33c44778ae306e1 0x5d2506c1d3120b) (w 0x3e427f4a298122 0x6940d187170e7e 0xc34547861a8e2f 0x28ce22485cc945f))) (q (q (w 0x297e50c89f90085 0x173a472c8e502e1 0x73c1574a718aee 0x38cc4484a838396) (w 0xa346354a8d89de 0xc41db4a8f845a 0x144c01484d89547 0x2bf42ae87ef07aa)) (q (w 0x186a1eac57b10a2 0x2fc225dc6150976 0xf523f7c8210a6e 0x97429b8afd17ae) (w 0xf54672804287ab 0x9042f3846c87ab 0x14dc11989650d46 0x1a0444388511042)))) (q (q (q (w 0x278a120c7ef07aa 0x24541168b4904ae 0xf5434082411946 0x208444388510fde) (w 0xf560d180288483 0x9fc49f809111b9 0x1ca43e4862288db 0x10d448188910bc2)) (q (w 0x21c4441802919c6 0x1fbe447851b0a2a 0x1a043008a9d06e1 0x237629b8c910dde) (w 0x11a254ec3d50ea5 0x177c3e68ab581be 0x224255cc2c506ae 0xb4c17348dd91ba))) (q (q (w 0x220c0148ce30ea6 0x1fac447884f110a 0x11b44978170957b 0x233c55e807b0122) (w 0x237441c893f0d2e 0x9042dd87ef0f2a 0x1fbe3f588210a6e 0x1fbc4d7831b1539)) (q (w 0x906120888f100e 0x1fbe64882571491 0x1e1e0f2878717e5 0x8e44f187ef0d02) (w 0x208429b8ab90482 0x2e1c66542418b76 0x1a6c5438a1103ae 0x26bc2b486e30d32))))) (q (q (q (q (w 0x2e6c25c888f1072 0x8e42cc8d3b0b42 0x16ec410880710a2 0x220a46ec2411112) (w 0x1a7c21c844100f6 0x16ec44789af0ad2 0x1ee41c828b1072 0x9ba46ec1c911b9)) (q (w 0x35f40fdc27103f6 0x2ae446e8681045a 0x224246ec2411042 0x8e41aa8cd1166e) (w 0x8e45f3492f9042 0x1a0254ec821150f 0x174c1aa492f925e 0xa4c10f807b0c2e))) (q (q (w 0x37cc396892f190a 0x237411c8889153a 0x1b8a03dc8210482 0x20e44d7888f0a1a) (w 0x214444884b90c96 0x75c44485bb100e 0x7ec0e4826f042a 0x904410823900f6)) (q (w 0x7f601781fc80f7 0x20e225cc27f14e9 0xa43a984b906e2 0x201c3ca80910c26) (w 0x223a25cc7eb0b76 0xc5c4bd8901151a 0x63441c450d886a 0x21c3a9872d0a1a)))) (q (q (q (w 0x145443888830052 0x98a286c7eb0a36 0x514114816f1286 0x1a04162835706aa) (w 0x29d441c82a5053e 0x1d4c16984b904ee 0x13e404886130052 0x16ec410850d0f2a)) (q (w 0x22343f5880703ba 0x338c70f888c8973 0x1dd416989ab094a 0xa7c3408199033e) (w 0xdc43ca851f054a 0x192e49289cc8a1b 0x131c0b881491c45 0x201c42787c10f2a))) (q (q (w 0x237628a802890e3 0xd84317818710e1 0x1d4c4dc81930eea 0xc5c18a83130cfa) (w 0x9fc4b6826713ca 0x152c3e088851072 0x18be3f5880703ba 0x694441818d0a19)) (q (w 0xfa286c4b90c5e 0x19cc33f821107a2 0x99c33e864f0882 0xc4c4b6403f8502) (w 0x279414383610382 0x1a5c3e088851072 0x3864140826711f6 0x5243218633007e))))))) (q (q (q (q (q (q (w 0x32442787c110e2 0x99c33e89b903b6 0x3dc08182d303ba 0x1cb414084b9098e) (w 0x201c2a587eb0a1a 0x110470340c98f2a 0x20e44b689e500a6 0xb4c0648775032a)) (q (w 0x1f044428795098e 0x26e4327854b109e 0x1cb414082670cfa 0x1fac40381dd0a1a) (w 0x64441c40538972 0x3260c587531656 0x192435641038fd6 0xf440968471007e))) (q (q (w 0x251c33f85270036 0x220c22083fd0ce6 0x193c42788850206 0x23ec34b867d12f2) (w 0x774396828104ce 0x11c4127401b8fd6 0x149c05b821107a2 0x19cc4a3867f0b86)) (q (w 0x25e4327844107fa 0x99c47d86f30cfa 0x324441403f8502 0xbfc18082d9007e) (w 0x18e434b80530036 0xa04133867911f6 0x77425c850d0e5a 0x201c42787c1110a)))) (q (q (q (w 0x904446401b8fd6 0x6e00d803f9112 0x223c63a85a11965 0x2de51082fa80a7) (w 0x201c01f81dd04c6 0x1a5c4c788fb04fe 0x1fac00d8311127e 0x52c6ff403f9042)) (q (w 0x90444481dd183a 0xb4c18887eb100e 0x6c01f8839033e 0x257a064c88d02d2) (w 0x131c36f82410452 0x5a427c88210036 0x40e3f5872d0502 0x2cda096cc8d12bd))) (q (q (w 0x99c33c88e914fe 0x90444481dd0ad2 0xcec4e3888f025a 0xa0408182d3068a) (w 0x201c064872d09f2 0x20e400d83110fd6 0x3260b48821007e 0x1e5401f81891071)) (q (w 0x327c39641038192 0x22240c8818d1106 0x223c3a983110482 0x32cc2d08cbc825b) (w 0x1cb40c8888300a6 0x6c096888f031a 0x1e546f881030ea6 0x1fac01f88390192))))) (q (q (q (q (w 0x95c588895e80a7 0x8cc4af410384a2 0xcf434088211622 0x2e342a9412d8686) (w 0x12941208e330bca 0x168412a8b8309f6 0x6140c88883025a 0x1a040c6872d0206)) (q (w 0x37c40298343067a 0xfc41c80c90f2a 0x6c3f585bb1042 0x1ec446401b9122) (w 0x7c42de401b8036 0x14e5428620807f 0x15c203dccbd18e9 0xf4c55140c98416))) (q (q (w 0x79453882730ac2 0x159c47641038aee 0x4b62e685c904ee 0x189463a88c916f5) (w 0x15dc4b581cb0b4a 0x88c65241498a72 0x222c34082a706e2 0xf541a741c18036)) (q (w 0x208442889971856 0x76e00d888b1386 0x188c2ee871d1911 0xb14108c5ed0417) (w 0x22340ed81c10483 0x383c6b141c19042 0x22343f388510bda 0x76e00d888b1042)))) (q (q (q (w 0x93e54d88c90fc5 0x290a143c6490909 0x112c396888312fa 0x4b4277842b0ed2) (w 0xb6644388510c4a 0xb6219dc7690b9d 0x17ac44789af0b4a 0x222c40385e10bca)) (q (w 0x70441c888d0036 0x222a0e0c1db0fd6 0x6e0e0801b0fce 0x22420e0c4791569) (w 0x21420c401b8036 0xb6610d89a283b7 0x2fa219ec4af0a51 0x2eec59b43618a6e))) (q (q (w 0x2a3c56643d18b5a 0xc6440c43fd997e 0xc6449f4419905e 0x112e4098845117a) (w 0x11c60e485b31271 0x1cea23cc27f04c5 0x2fca25cc7150636 0x82401e44c7852e)) (q (w 0x4411b8c6a807b 0x72c0f083fc8413 0x5c00a8a8f1a26 0x283200bc7330412) (w 0xa346ef42098652 0x348c00b43fd99e2 0x19c149832f140e 0x10200bc20907fa)))))) (q (q (q (q (q (w 0x145c446404185c6 0x22f421a887d095a 0xfc411d859e89f3 0x14360cc873889f7) (w 0x158615082a701cd 0x20b22b8c47d02cd 0x87c4b545b3958e 0xfe458e462f8aae)) (q (w 0x178c21d43f990fa 0x8c35d86d907f2 0x21943e9825d0ada 0x147c43e80911146) (w 0x5143cd43f9917e 0xbbc13b822906ae 0x1ec63a837100a6 0xfe442286211386))) (q (q (w 0x24445f882d0b4a 0x13ac4f8407b90fa 0x1b3c49589e702e2 0x1ec45b8ae10db2) (w 0x27f203dc87d0122 0x1a9a1fcc31701ee 0x10ee11c82710426 0x356c6eb82810fb1)) (q (w 0x69408280430e72 0x3d445b88130a0e 0x21f43128b7f0b42 0x223428a87a10a26) (w 0x20b445f852d0a22 0x188c5428b2081eb 0x19ec13282290bc7 0xc74296882d0cc2)))) (q (q (q (w 0x144c43e8091117e 0x21142b685150f42 0x1ae440940f581ea 0x144444688bf063a) (w 0x1e84289887d0122 0x2dfc45b46338a2a 0x3d607a86328c87 0x3d43fb82390bc5)) (q (w 0x22fc416852d063a 0xc764338d6281eb 0x3cc59045e3905a 0x110452e877d0b66) (w 0xa5c14a88b70e72 0x226443380e7190a 0x2fb4416823901ea 0x2392079c8bf0bc6))) (q (q (w 0x204c0a282770632 0x1f0c1ac8d63117a 0x3cc0e581cf162e 0x20b411c8867117e) (w 0xae418c8a4081e7 0x1f0c1aa88bd1026 0x10ec45f81cf162e 0x75c11c827104ee)) (q (w 0x20b4079807f0d4e 0x324c6b28b208b67 0x1fc21d85b311a2 0x219c45288bf01e6) (w 0x70a079c82d0472 0x10ec04f80a317ea 0x16ce416823910ce 0x178e45f893301cd))))) (q (q (q (q (w 0x2bdc0f88d3d12ad 0xadc2d083190ef6 0x204c0ab86cd04ee 0x358c45b8627117a) (w 0x2c5c3e1835917ea 0x178c0e78b7f150a 0x8e407987a10b66 0x226443388bf105a)) (q (w 0x19a2079c36501ea 0x2374446887d19d2 0x226445f85190a36 0x3cc021856d01ea) (w 0xade45f86430f42 0xd622d9cb7f117d 0x169451345e3829e 0x1e0a319c8bf0b42))) (q (q (w 0x21f407a82b701e6 0x3d444c88b7086a 0x18cc31245b38b66 0x10c2b688bf0dfa) (w 0x21f22d9c5b301e6 0x16cc01180910f06 0x3cc021856d056e 0x3d445188650fa6)) (q (w 0x5bc04084b68047 0x1e843af873902e2 0x1df40c281950332 0x14a427284f309ea) (w 0x18cc37d89790a4e 0x226445188650fa6 0x8c422862501ea 0x1a243af4081917e)))) (q (q (q (w 0x21f40c6819f0f42 0x3ce22084350e72 0x22dc07a88990102 0x22fc011884516fe) (w 0x284407985c28103 0x3d444c80810cc2 0x2dfc45b86250b42 0x20645f8023108a)) (q (w 0x13d4220850d0ef9 0x22f425e88ff1206 0xbc43af80e719ba 0x9dc1b88311041a) (w 0x24cc45b85e10102 0x8c4228b7f0c46 0x8e07a8899117e 0x6346b187830f41))) (q (q (w 0x110439c8867105a 0x155c45b843510fa 0x3d444c88bf0856 0x15b45e887f68103) (w 0x1ce443e8081108a 0x155c45b8441086a 0x226445f882d0856 0x34f2079c27701ea)) (q (w 0x164445b8adb0abe 0x31d465284bd0b42 0x33741118215117a 0x1d7c07984ef0396) (w 0x1f744af8233041a 0x21141b880f51132 0x8c18e80430ada 0xade4168277117e))))))))) (q (q (q (q (q (q (q (q (w 0x1ce45cb818d0f41 0x22dc0b182810efa 0x9dc1b883ef1446 0x12dc15b80e6896f) (w 0x257c119820d0ebe 0x21141b887dd1026 0x24ac18e80430ada 0x9dc07985270db2)) (q (w 0x3d444c88bf105a 0x18ca079c02309de 0x31d4106c6d31422 0x22fc0408cdd0a4e) (w 0x8c27780f51132 0x149a15bc1cb01e6 0x13bc07a8899041a 0x1d92106c0f30046))) (q (q (w 0x13d643e84b78f06 0x16842d288b71152 0x13bc07a8899117e 0x1ea286c0430046) (w 0x3d444c807b8f06 0x15b6011804309de 0x77a2d9c0f5096d 0x2b843af86d9062e)) (q (w 0x22dc46e88a912f6 0x165c29c81490a96 0x1e842d9887d118a 0x229445187d30ada) (w 0x13bc07a889910ce 0x8f4114804301e6 0x8c45f850d105a 0xc7415b88450293)))) (q (q (q (w 0x2fc3af41df905a 0x1b5c5ab83250896 0x3d444c8867117e 0x2fe45e836501e6) (w 0x1ce42b681830f41 0x3d444c80bf0882 0x2fe416823d0086 0xbbc05f8473116d)) (q (w 0x143459e8621197a 0x365c45f831d10ce 0x2294416823303be 0x2041068cbc817f) (w 0x365c05f884506e2 0x8cc45288bf03be 0x13e42924081905a 0x13d205fc69d12f2))) (q (q (w 0x155c45b8183886a 0xc7407a88990856 0xd8a0efc82d117e 0x170c2e2824d041e) (w 0xb840ae8c21116e 0xdac1b6850b0736 0x238c50884030906 0x1b64369859b0c42)) (q (w 0x22fc0ef8527041a 0x219c45288a30fa6 0x8c27780f51132 0x1b520efc08101e6) (w 0x9362ab820f9842 0x21141b887dd12bd 0xc74021808103be 0x20607a8899105a))))) (q (q (q (q (w 0x110421a8c5d09e9 0x14c2d2820d116e 0x20407a88991642 0x1fda0efc82d117e) (w 0x77c3ee8a0918c6 0x20407a889917ea 0x22820efc82d108a 0x1b6431f8265096e)) (q (w 0x22dc152873915de 0x13bc45285611b2e 0x8a404080f30046 0x77c11c80430466) (w 0x211407a8899105a 0xc6c25e88fe856f 0x22f40cf82e18ebe 0x13bc3108b3d0bc2))) (q (q (w 0x1f7440988bf0046 0x20b40ef82390086 0xadc42280f51132 0xc740c1820c863b) (w 0x3d444c85bb0562 0x77c11c82330102 0x60e15b81cb105a 0x1e842f0818905c1)) (q (w 0x270c2b68621117a 0x204c0c188b70b4a 0x77c11c80430fba 0x226445f882d108a) (w 0x60e01184ef01ea 0x1da445e87670259 0x365c2f084830be6 0x22940a48621055a)))) (q (q (q (w 0xd94040802310ce 0x1e8445f85a50306 0x107c22c412d8ada 0x142c6aa82a90c5e) (w 0x15b43d085e300a6 0x4b4523859b0806 0x20401180f5105a 0x14ea096c8bf0b4a)) (q (w 0x1b1c39c804107ce 0x4b41518949180a 0x226443388a5117e 0x20401184ef01ea) (w 0x106021818306ca 0x142c2f1807b0f41 0x18842cd84830806 0x22fc41682330b5a))) (q (q (w 0x8c27780f51132 0x55c61a407b8086 0x15b43d083591642 0x2a0c433882d0292) (w 0x1ec157821314de 0x2040c183650082 0x1a7405f863c8083 0xc643ef881280f7)) (q (w 0x3d444c807b06da 0x60c079802309de 0x31d203dc041117a 0x1ec45b85a500a6) (w 0x20b40208239117e 0xa4402980e680f7 0x8e445f85a5052e 0xfc3664053905a)))))) (q (q (q (q (q (w 0x272c3848539118a 0x267205fc2390b32 0x21f414a80e70d0a 0x83422084350e72) (w 0x14c45b80bf0b5a 0x8e403d8bdb17ea 0x226445f882d0082 0x8e040802301ea)) (q (w 0x1a7a020c0dd1c39 0x8a43cd40538ad2 0xd5c1aa814500f7 0xa1c00e408184fe) (w 0x2e42938529078a 0x19344bc82670836 0x1a6c34e88fb13ce 0x31a200ec4370d2e))) (q (q (w 0x178447f40b9847a 0x2dfc71c87e6817f 0x39e28d88c481bb 0xa2079c0f71321) (w 0x12d435c40f58a26 0x2bcc3cb412d820a 0xe441ef85228293 0xaf41658bb50b12)) (q (w 0x77e16580228307 0x83638a82310e5d 0x1d6a143c40b12e1 0x1e7444488950462) (w 0x1cf454a88808547 0x249409142ad9176 0x5243cf42af8ee2 0x22ec13f88488293)))) (q (q (q (w 0xade69b88968563 0x1ba439a42bd94ce 0x28f41ac42e18f3a 0x33f2205c23d063b) (w 0x1662225ca0b0672 0x78422644738472 0x1f7434842098412 0xc2c4e988e10f8e)) (q (w 0x273c10481df165a 0x22b2241c1df0612 0x12d62a485470c42 0x18844ba44838906) (w 0xca42a481d10a8e 0x4ea0e8c483065e 0xff6197832907fa 0xca46d787dd11d5))) (q (q (w 0x7441fe8b91065e 0x35020e8c48303be 0xbbc1848d8504d6 0x18842f68cbd1a22) (w 0x120e678844c87fb 0x2fa25bc51700c9 0x12dc67184830622 0xff42fb84830662)) (q (w 0x23bc310862509de 0x32cc6ca40bf938a 0xa6419886bd00ce 0x319c22682770536) (w 0xcc6160802280cf 0x120e19483fd8612 0x167a27aca671709 0x33da27cc38306fe))))) (q (q (q (q (w 0x35c06782f50c3a 0x3454378830b034e 0x1942067c46b057e 0x13ec28e806302ce) (w 0xbcc29c859f147a 0xc2c0bd86230bda 0x59409a81a6857f 0x5ec15f861d05ea)) (q (w 0x13ec27a41358616 0xb0452d853909de 0x33c0f78277026a 0x7b44ee826b09f2) (w 0xca468882990906 0x151c2d088ef00ce 0xca44ee882b017e 0x23bc2d0854700ce))) (q (q (w 0x2fc2d681d1017e 0x19c0e8882e80cf 0x2fe0b787a280cf 0x1a82067c5191c6d) (w 0x19c41841358582 0x5960e8804300cf 0x19a0bdc92d0dcd 0xccc67842bf83a2)) (q (w 0x24043a442f3857e 0x744179882285eb 0x120e0e8882285e7 0x38941778d2500cd) (w 0xca424181d10616 0xafe15f848280cf 0x11a27ac1d11061 0x1442f984990272)))) (q (q (q (w 0x19c19482bf09ea 0x309c477844c80a3 0x9740b285ff0666 0x146028848305e6) (w 0x19e109836f19e9 0x1460288aab0085 0x10e420d413983a2 0x10c358872082cb)) (q (w 0xafe03f8091010a 0xbce10a8a231b2d 0x12bc226c0fb0919 0x296c0b18d5e8907) (w 0x272227ac35506b2 0x2ce4391878b1b66 0x148e14f86868a1b 0x4e429dc52d16fd))) (q (q (w 0x4e428988810ac3 0x15b430980508adb 0x60a2b6c1d100a3 0x1a1c07f87f313b2) (w 0x282c48241838666 0x184c2b645b38666 0x17160ef8dcc8adb 0xca418588e109a1)) (q (w 0x21dc4268d9b1aae 0x178e02881d10a26 0x17de02887e903a1 0x18761538a0315f1) (w 0x14c449e82550b99 0x74430e85e30542 0x1442fb82cb0ada 0xdc01a8a8880a3))))))) (q (q (q (q (q (q (w 0xbe017824483a3 0x6ec0df83811551 0x15b649e88e1048b 0x32722f1c1cf1641) (w 0x23a433845f79cb2 0x12b4292461d8d32 0x18f614e85ce8c67 0xcdc321c1df0611)) (q (w 0x1f6459441e783ce 0x1842b646498516 0x46e2a3811a80c3 0x17622b6c93f0085) (w 0x12dc697464d8bca 0x194600389a68c9f 0x11ca0e6c1cd0861 0x2dd453b44318fde))) (q (q (w 0x19c64e28cc08cd3 0xc8a339c34313fd 0xcbc16b43238c5e 0x19e61418a0085af) (w 0x18da0eac1d511a1 0x14f406440e181c2 0x1261c880488193 0x12a21b2c3650c75)) (q (w 0xa5c08144a982ae 0x18de21c86488207 0xb9a00ec0870039 0x3a5c21842e7897a) (w 0x18ee1968ad08863 0x12a2024c4510091 0x67c39e4451813e 0x19260528dea8953)))) (q (q (q (w 0xb7c23a80c50575 0xc6c51b813105fa 0x1a3c32d84b301f6 0x3164d087050d8a) (w 0x18aa15dcb4d0915 0x19fe0ee84758ad2 0xe2340c4ad11fd 0x294c3c44685815a)) (q (w 0xf3416d80c88d13 0x1a5c302860706d2 0x6c413c827f11d2 0x27f462b865f119e) (w 0x4140488dd7050a 0x10d452789028193 0x15401081b48363 0x2bd46e18aad06be))) (q (q (w 0x24ac34783690d72 0x8041b1402191c6 0x6d61b682db048e 0x2bd4467869706d2) (w 0x80608289a5183a 0xbf2123c2771c35 0x233c31c8697036a 0x37240b78c1d0cbe)) (q (w 0x15843d241b581ee 0x31c216dc1390322 0x189468885ad14c6 0xd7e09c81910a5a) (w 0xd7c13b8ac319f1 0x1e54259852d0f3e 0x1d043d182db0a22 0x1e9409c81910346))))) (q (q (q (q (w 0x1dd216dc1390322 0x2fdc288819d0e2e 0xb24741804286bf 0x48c07881d70412) (w 0xb5c596830b0612 0x34745c982cb010a 0x104c01188310e7a 0x6940c881a300a2)) (q (w 0x48e09c851105b6 0x222a104c52d0c49 0x19430f42c98a76 0x1962a48547114a) (w 0xc2c18480f10a11 0xca41978d3e85af 0xf364d9862486c7 0x24cc1b1853514c9))) (q (q (w 0xf3421c8a151166 0x2fdc3308a1112fe 0x21ac3bf873b111e 0xb6c0d2819d00a2) (w 0x48c09c852d0a22 0x48c104813886c7 0x20a450a8820879b 0x241407f45098e46)) (q (w 0x14440d285090596 0x25fc091852d1332 0x4e416d835f0cc2 0x30cc18640ff80a2) (w 0x3fc0f485210a6e 0x144209871b065e 0x4e429689990a22 0x8c09183cd0b5a)))) (q (q (q (w 0x9ac29c8be881ff 0xc246c285ed0e02 0x344452d86230616 0x16ec07f8329140a) (w 0x6440d180510826 0x14b42888123034a 0x158445b40ff8272 0x23da194c0ff0246)) (q (w 0xe744578aaf156e 0x2354333845d11d2 0x12cc07c8ad70cbe 0x39943ae873706be) (w 0x15840d2819d0346 0xd8c07f83290592 0x4e428882db00a2 0x5c39140ff8246))) (q (q (w 0x3fc04280910e3e 0x4e40d282db00a2 0x3fe4e28140802f 0x48e4ea8d1d001d) (w 0x8a45088bfd0b35 0x2a543cd866107ce 0x506140843902e2 0x72c00b833300cd)) (q (w 0x15ec6d381b680cf 0xc220dbc0170666 0x17fc613805d0ade 0x19a02ec0170666) (w 0x21405d4067836e 0x1e7c02881a50e6e 0x1b7458840bb8322 0x33c42918cf506e2)))))) (q (q (q (q (q (w 0x171419981cf0392 0x69439e41b7802e 0x35e44e7805c8593 0x185c4a784810eb2) (w 0xccc32181ef03d2 0x312c05d42db802e 0x19f447d89b90de6 0xb240eb819d04ce)) (q (w 0x10c62382db0ace 0xccc418864303de 0x104c0c881a5002e 0x1a1c00b405180a2) (w 0x2ec13b80508177 0x5c2d9818280a3 0xb52028c0511062 0x19c31d805d19e2))) (q (q (w 0x60e00b8333017a 0x33c41ac83c3130d 0x6442f9805d1346 0x60c3218b0d0426) (w 0xccc2ff8c270176 0x2ee00b8051033a 0x7bc0d286dd0411 0x5c19986430426)) (q (w 0x143205dc0bb00a2 0x14440d18191034a 0x60e0eb80bb0086 0x19c0c181b71aa5) (w 0x1ea20c1c0510176 0x60c678805d0be6 0x5c19980bb00ce 0x4e400b868700a2)))) (q (q (q (w 0x1e940c6873c80a3 0x1c0a02ec091010e 0x309c37a893112d2 0x4e400b83330bfe) (w 0x20c2033c0510536 0x5c4e1806703be 0x5e00b868700a2 0x2bfc10a85d3061d)) (q (w 0x1e4c33b814880a3 0x16842d2879f0f46 0x38cc3d184bd0c4a 0x145c25b87a50f2e) (w 0x19e28c87410a22 0x35fa05dc0690875 0x9c41ec8257090e 0x79411d806913c6))) (q (q (w 0x331c47b8565037a 0x119c24d84630bb6 0x347425b8aaf0a6e 0xfaa09cc2890a2e) (w 0x15dc49340bb8176 0x323a0a4ccc50246 0x10c464983611bba 0x5240918a3f045e)) (q (w 0x164464241838a6e 0x345c2cd41b78b96 0x8bc4ae82910b9a 0x102c1f542098b52) (w 0xb562dc81248593 0xb6e0348d7f04e1 0x25c42e689c10b91 0x3032194c4050b4e))))) (q (q (q (q (w 0xd840068a3d06b2 0x1aec31f82690452 0x10ac48580910836 0x75c109839d14e2) (w 0x15dc2878c8311ee 0x5242d480430246 0x145c092846316e6 0xcbe28c80e3072a)) (q (w 0xfcc199c40b1061 0x145c5b9832f167e 0xccc5f4432f872a 0x4945b985b904aa) (w 0x20c2199c3950a2e 0x1f345b983638596 0x2445598816879b 0x1d8c07b881687b3))) (q (q (w 0xae43d283d907d7 0xc745f44413930a 0x230407788fe863b 0x11540cc8cad113a) (w 0xdc418882230b9e 0x10c0148413054e 0x4942d481230176 0xccc1e6890b181a)) (q (w 0x146428b832f01c2 0x2f5c1ca83910a22 0x17845d187cd16e6 0x205a197c4630bb2) (w 0x22744608763145a 0xdc57581428667 0x44c251802b0062 0x19bc70b8c6a8057)))) (q (q (q (w 0xc944174237846e 0x4e460b43cd8e92 0xcbc58c85fd0936 0x27ec1fa41398596) (w 0xfd60f28927043e 0x48c1cd80bb1835 0xcbc28b8c91114e 0x4e609c82cb0a8a)) (q (w 0xe241c0837d01f9 0x48419785110272 0x3f628c82cf0596 0xa2409cc60d0945) (w 0x104e1c0837d0506 0x186209cc1390bb1 0xd2409c84910baa 0x49c2ae8c17151e))) (q (q (w 0x48420985450112 0x106e28c82cf0596 0x6a41b885f5034d 0x2a3c25d45098c1e) (w 0x126c2ec85090d46 0x252c483841b092e 0x3f404481270826 0x151428885190242)) (q (w 0x6aa07ec2cf0596 0x49a049c9070126 0xa42a280890862 0x24a044c51101fa) (w 0xa428c8011151e 0x2482049c1270a22 0xe241be8de11a9a 0x12dc09380931296)))))))) (q (q (q (q (q (q (w 0xfd404480fd0a8a 0x22628880fd0052 0x3dc15c89a91bad 0x51403b81668127) (w 0x2e5c0b78c470ee6 0x203434689b912c6 0x146428b80f70126 0x1de2b281d7096e)) (q (w 0x19ec134822906c1 0x39c43b540938cc2 0xafc0498bf702e2 0x12dc28b8077100a) (w 0x1de2b281d70596 0x24c73c8bf70e7d 0x12dc03b87510122 0xb3c19780ed000a))) (q (q (w 0x75c2a281eb024e 0xa402183b50aca 0x145c2888089198e 0x189203bc51901c6) (w 0x8cc1b040899aa2 0x8642b78357147a 0x177c24d855d0aca 0x1de2a2851700ee)) (q (w 0x24e03b89df1061 0x26c4185802906a1 0x24cc64740fd802e 0x159410c856f0126) (w 0x12dc2ef849b0aba 0x16b441840938a8a 0xc0c235823513c6 0x7a4093838103e6)))) (q (q (q (w 0x119c16885650a8a 0x7ae03b80930936 0xc3215fc4b71265 0x157c2b2860f0942) (w 0x125c2ac861a87eb 0x104c09c855c8827 0x17641fa83070606 0xc3425085648273)) (q (w 0xafc093860103d2 0x151419781390bfa 0x4e60f585d90126 0x207c415830517d5) (w 0x33ec1f3807f1046 0x25842bb8d3116de 0x2eb409382250286 0x34a215fc55f0bca))) (q (q (w 0x179415f81c90652 0xafe5d68b7d0736 0xafc1118c3d024d 0x157c2b2839b092e) (w 0x12dc288851716fa 0x34c5d68545065e 0x1dc09c8c0d01b2 0x34e0f585d90126)) (q (w 0x7240f2823f06c1 0x49c64981f4857f 0x151428b80d3057e 0x4e4606800d000e) (w 0x24e049807703d6 0x20c2069c22f06c1 0xd6a03bc0770126 0x102c03480751186))))) (q (q (q (q (w 0x95c08d837117d2 0xe3c1ee83e3024a 0x10c01481c90b12 0x24e1b881a880eb) (w 0x1d4091821f0052 0x144403b89650c1e 0x2c8a09cc5170a32 0x1b3c36989e71422)) (q (w 0x22741fb890b15c2 0x4920f5c5190a22 0x30c03cc07904b2 0x1e6a0fac07f188e) (w 0xafe39e828109ca 0xafc0cc82b11305 0x138c0b842bf886a 0x168449486fd1256))) (q (q (w 0x242c15f83e70b2e 0x7d41fb81eb0f4a 0x89410f8139113a 0x34ec14381230452) (w 0x145c014804300ea 0x159c28c851100ee 0x7ea03ac9650c1e 0x20c209cc123045e)) (q (w 0x1d40f5c5170592 0x1044203859680eb 0x89616c8d7e83eb 0xafa16cc4351055) (w 0x22743d28cad09c2 0x25ec42442bf9176 0x227448588bb057e 0xd0c62c85190a22)))) (q (q (q (w 0x14641888221044a 0x34ec11482871a3a 0x145c0e482d503ea 0xa1e6ee823e844b) (w 0x1b6401c863f14a9 0x149413b8213043a 0x3b40b38cad0126 0xa1c16789f706a6)) (q (w 0x124424c84970bbe 0x2274112861b094a 0xb54114838b03ea 0x12dc28b81c91a76) (w 0x10c2888029065e 0x2b82049c51903d6 0x89648589f113d2 0xa1e1128091103d))) (q (q (w 0x145c09182331061 0x20ac1438822857f 0x3b40b38cad00ce 0x102c51e83e700c6) (w 0xafc5f4859f001a 0x7ac01480430126 0x145c19784b700ea 0x23a419940758a22)) (q (w 0x59c65680570da2 0x3b444e82d503ea 0x2fa4014823306a6 0x1c4c233840b0592) (w 0x1d464785fd1632 0x144419784b70a2e 0x8cc0f38d9680eb 0x2b145f481bb15d2)))))) (q (q (q (w 0x3474205810f0596 0x7d451e85fa8127 0x5c25b82d5047e 0x144401480ed0a32) (w 0x1dc03a8b6b0126 0x17ea087c517065e 0x43c11a825302b6 0x3b428c8017096e)) (q (w 0x2dac04985110052 0x145c197807700ea 0x28f403185fa8127 0x3b40498be90b3e) (w 0xcbc25b85170052 0x1d400b8b6b0a22 0x56a03ac1eb0a32 0x1e40b34093947a))) (w 0xb6c5f44079835a 0xffc091810f845e 0x56e01482c90e26 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1581239),(13,14362787926),(14,53337301812014360908795231627752177681),(16,1072082370592978918742648152093),(17,242),(18,8560262142083443318919),(20,15033811097),(21,37887379412722183536706387780398383239),(23,1094477526070321287),(30,9740205157030922625030),(31,1040445325121503367),(32,806231205188165775),(33,1425454),(35,76473745668175471400386712),(36,596752388456989396940082192529),(37,1008911881928704047),(38,7600927850414807457873),(40,74055672609449090823299222),(41,36574175471417937340334128),(43,106394622792125097779667036),(44,9335174016365330169934),(45,1135020358949396495),(46,1135013214271430671),(48,1094477526070386822),(50,139103590605006),(51,133605092425758),(52,15167774859),(53,8965991420967171367046),(56,1085497266461565104),(57,76473745663674068514472104),(58,76171292834329630661312628),(59,1094501718212403380),(60,2810220603642337302189400775223195410147508372),(61,6309002671831384277006),(64,56523849616816649693028366),(68,1139531664554606765),(73,1017915780971585682),(74,255041945181199821217651351566),(75,67706930236360344661516423),(77,788217355763310608),(83,932341339932188702),(84,68915671624570731549229206),(86,927837191354318991),(87,963870386419859607),(91,11437823529620257202214),(92,12550660235),(93,1017926778034184361),(94,76473745663680668939780273),(95,10552654589738923278358),(98,1544801198480482329),(100,20106926448326941237111782343765778463),(103,10671013966),(105,8966158064598207799434),(110,9335137935334193168440),(112,8486475169636828995731),(113,133606166216734),(115,121509659271306),(116,133603213631515),(117,12618036865563303231567),(119,1135043455740551257),(121,34154552728568326877601817),(122,13892960409),(126,614088083216596963906486075542),(127,1139513522142937256),(128,623993417178057513059625566343),(129,72846304045474638944657577),(131,1094477526070411403),(135,9298240001318822731949),(136,842270997457633426),(139,7158160953350030549130),(140,1022435325195247754),(141,130304208887976),(142,824246153117778006),(143,564557182022306435738145906703),(145,113261778665640),(146,129757540368588),(147,1026919683100868776),(150,3210102802481504575502),(151,41210936217151952041760599673294675998),(154,1094475326912929942),(155,1094501718145065135),(156,69520835506153645921394856),(157,8412557569709867106472),(158,1360178899841269774),(159,1022419931696873606),(160,34155069201363146956218382),(163,123615100178952994481725446),(164,8892371099300566302895),(166,1062974868466008232),(173,41875631376879543984862297774628216982),(175,614090803558139187331616596134),(178,12322933991431280402446),(181,422000318004268870413859115859993249964059),(189,197364417773582),(193,74962366974171607375143080),(216,626464155263102249631390228536),(218,2028401909497264911422810151403545),(219,72846340943450441059262633),(220,873790146729820294),(221,873792345753075846),(222,873796743799586950),(223,124804368777350),(224,121510397894811),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(230,9187564028380759531673),(232,1094484123408851079),(234,8412526041763293757582),(236,74961665921324617764683932),(237,2951834876848101343249),(239,12550856883),(243,1121499123834757255),(245,138553633464495),(250,15168282765),(251,1035927981531660455),(252,1121528812863496361),(253,8486322025807343861928),(254,1035927981531652239),(256,2028456381579113550353210418626586),(257,1121528813870252205),(258,106394770402106484475428961),(259,12550774938),(260,132504977006765),(261,9335151513211137122482),(262,8264825971335915364368),(263,1139543212178415792),(264,9335146993666779160754),(274,76170259244633423495118862),(277,30225064149931420949954570),(280,53332152672281),(283,69520392806814974473232518),(287,837765199746654346),(288,1139544310750339253),(290,73449143448125039587704966),(291,96218407903247),(292,436899746691670033),(293,102816283877515),(294,139104396017840),(295,75264635367611505741152425),(300,138554573168781),(303,8412584591307429953678),(304,31133086873890275574669337),(317,9334989363281035919438),(321,15571148995),(322,23878351220449002249248790),(324,16376553667),(337,8486511197881273352294),(342,76171182000697711633096730),(343,5050884557558932928429125058838662),(344,1135039060378001455),(345,1080969475564880016),(346,31435871654542306642878486),(347,8855446074956477890641),(349,626464155262989654142744985622),(350,1080987069696835665),(351,1135025315678347432),(353,102816485163155),(360,837769598330101906),(361,963870386419859479),(362,9298240001318822969516),(363,55617340012271044837761038),(364,1080966171660525647),(368,569500175954271391087774220310),(369,9335137994166119268546),(371,2454451366717455073229086317027350),(374,68915671624570731414888598),(377,68915671633577930871070874),(378,460559638259927847398076448824),(386,1116994972370608217),(398,124258639896746),(399,206716307021912),(400,1445717609303179343),(401,9335137994165515092113),(403,1135024764042879065),(404,8892357588501684396212),(407,1094498968695120052),(408,12282405043),(413,72846340947968885301575825),(414,1585320400987488281),(421,1116998273120780440),(423,1116994424628682904),(429,569508639837213501854170087471),(430,9335174031211086225629),(431,10552551026186195820558),(432,1094501716869857418),(433,138554774053043),(434,510065452324945934145810792495),(439,76473745663680668939722921),(450,11437787536557365993494),(451,73450139590326567721648266),(459,594266230811594686652995780634),(460,109413756493959),(463,7896048723000072126550),(464,31131869222130632009891854),(466,8966162581944348033224),(467,12027736546106405347334),(469,7674777890850203615367),(472,139104933011687),(475,963883583378350214),(476,1035941177416278150),(477,113652014691080266635214904),(478,1035945575865442438),(481,86871888846983),(486,1116994972370346041),(487,1121530463137489065),(488,9335146987069172457642),(490,12953436313),(492,623976788839461916892794707990),(500,247614305056168015007240699910),(501,1135007171856293911),(503,139104395665589),(505,113263389532298),(508,2398324453952106733582),(509,8597191663976556691608),(510,101167352160422),(511,824254950418882710),(514,15168282794),(516,8855473083357954695207),(517,15168135307),(518,8597218666330316988586),(519,1094481374629568646),(524,1116998273186865207),(529,1135030264352874589),(534,1103507265045233832),(535,842273747377438855),(536,124257364730029),(537,512565815771121345115649622159),(541,102816082632846),(542,34155733468823774910734358),(543,76473745668177671161921720),(545,8892357580805304344770),(546,9335174031210079502548),(549,1121522216330772663),(550,12617969311017995788313),(551,5030592226601097161536542526013470),(552,8412557569709665673355),(553,139104597336235),(555,1080987069898670224),(556,1008923428546789520),(564,117661972979858),(566,34155069282441685553725471),(568,9335169526511208628397),(569,129757540212911),(570,36574175471421784959795225),(572,11142342363015744405542),(577,12618009843414642122777),(578,123314123386407213708361757),(579,9335079442970366541992),(586,1121529912375287977),(591,3579064714899308666909),(595,1094501717473804423),(596,138551418363920),(597,56523849319566429298876430),(600,139104933011629),(602,229),(603,16309264599),(604,9150269686871960772624),(605,75264192533143952200892568),(607,1288131758478581782),(610,3247018808627060531226),(611,1085494515534741673),(613,9335169526511208825026),(614,75263897389755017530163344),(615,75264524646614667106132162),(616,7158178974896976445586),(617,9187564043773922443440),(634,9334966834837874622622),(635,8264983604474263158880),(636,1597610),(637,124258706907275),(638,8412728729037172129949),(639,1288072926217814033),(640,86749762600709384632279065),(642,9335079443521531822237),(643,76472860116356498042831023),(647,1085494518957400233),(656,73450766901234358413500550),(668,16242229475),(669,16980517089),(671,1094477526137757862),(681,9187577558973267247304),(683,139104395854000),(694,1441247545854009400),(695,1026919682631073959),(696,8117526775161846710412),(698,1116994972370542679),(706,1121496924475957398),(707,1117024664621465768),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(721,927843785403801681),(727,112713499254954),(730,23878351220449002249248793),(732,1135039063399170220),(734,932341341542989959),(735,4464634531228745654297),(753,1089973926376087722),(760,10589570629969407311928),(763,596756016009261034817843495081),(764,8855473044873370263623),(766,1135043461982617780),(768,127008761127081),(769,8855473062466562695215),(777,16107970638),(782,97020761604567522381144119),(788,1139544862452531371),(789,4464580488031405129753),(790,14499438098204019736582),(791,139104395853993),(792,526949196901974034),(793,1585333595798208599),(794,9150666047630171045977),(795,34156139256653302219358225),(796,3449143),(797,76473745650164369345388712),(798,1085495067505189009),(799,3547439),(800,837753100084895775),(801,102816686727334),(803,68915671611059932532818076),(804,932341891634372743),(805,626472924476817982466171535513),(806,1139547611231699154),(807,134156727894237),(808,8486344547653704138899),(811,3449113),(812,3514649),(813,3547417),(814,75264635291046463315312792),(817,1121529912375025817),(818,1589819052812132374),(820,9150670557827942711496),(821,132504909906065),(822,3187015),(823,102816082608267),(824,1139540462124204226),(825,1121528811387101353),(826,112713499369645),(828,8560329705974331482318),(829,3481903),(831,36574175471421784959868953),(832,4464634536726975143992),(833,1121528812326486185),(834,4178666655202199301842048650379399),(836,7084369466306188484638),(839,3547447),(841,106115221545129),(842,80273610948675),(847,4169432579004432842800),(849,8560329705972183711912),(850,80273610948709),(851,102816082608270),(852,711649014735487006),(853,1026919682631073951),(855,1035908187906162790),(856,842269349196734606),(857,164713781428663573040849641862955673337890),(859,2951834876848101343246),(863,73450139590326567721721994),(865,3514711),(867,13557440685),(869,3383643),(875,76468727491679102341414960),(877,35364769950886800243834932),(878,8855504605810728960144),(879,1771099123350428106766),(880,3449191),(881,96721223748140282277273656),(884,1771099123350428106769),(885,11142297321521979711530),(886,132506319446221),(887,1139544311555645621),(890,8486331036855090684078),(891,26297162157915291007500302),(892,1116972981198831736),(895,1099001466326876243),(899,9187564022882530304145),(903,8523350641186648252554),(904,2292159897099179059767403927011354),(905,9003105606937009897652),(909,8966144558197707735208),(910,134156727574675),(916,1099011914909532372),(920,132504104542361),(929,684627416971264024),(930,1044962121035997319),(948,8892357580805304238225),(952,9187505488733838868674),(956,111225640025575111036100625),(962,74959009283906837427200087),(963,1040455770481967273),(972,1040455771018895529),(979,1139543212178415823),(982,819735405792378934),(984,102264380407942),(986,864771402066083904),(988,1896081970556502072),(989,1288077325875011613),(991,927821796849270862),(996,133605831188693),(997,139104395862223),(998,133605831123122),(1000,9187573055923462873301),(1002,1022417731398590602),(1003,235859270705240),(1008,1589832797848731696),(1009,1121530463808782505),(1011,16980541681),(1014,9150512885652569923662),(1016,1139547610761855157),(1017,73450729886136926427553966),(1018,102816753819818),(1020,4464634540575601393744),(1068,8855401009271242760281),(1069,36574175471422335386845231),(1073,72846488431799447537066040),(1097,11437823592292419944470),(1112,9335137963375833579550),(1122,121509860958346),(1123,12322934001327489499206),(1125,108202661326189092844003375),(1126,3383655),(1127,3383583),(1129,2398328957551734112278),(1130,3247018808625449869326),(1131,9150621011627119288416),(1132,9150621011629736509529),(1133,69518842983037269615321177),(1134,11678245017),(1135,9150666047626010296409),(1136,12550594707),(1137,3547457),(1139,15975722638825163579417),(1140,3449209),(1144,299616552525258935523852427281),(1145,96722330359095831046922296),(1146,9150593986187708997784),(1147,133606233923782),(1148,8412692696941886718105),(1149,3383599),(1150,73450582433783175621877915),(1151,4464634536726975152184),(1152,36574175471427284195803161),(1153,4464634536726706651192),(1155,8412557569709195894923),(1156,1589814102325452822),(1157,16913195086),(1158,3088695),(1159,3579060207452397428761),(1160,3579064711049407315982),(1161,3088743),(1162,102816082665619),(1163,3481959),(1164,824256599686439062),(1165,100617260703894),(1166,3579064711049407315990),(1167,1933507),(1168,74962256293719262832951494),(1169,1026940026280878283),(1170,9187505488733100589209),(1172,13577312604388730871887),(1173,3547423),(1177,16980345005),(1178,828762948495417479),(1179,9335147008512400974026),(1180,9150670557827942449320),(1181,12550750235),(1182,133603213631658),(1183,1441214007528063023),(1184,1080949679992873053),(1186,74962367014717751138296006),(1189,8965991420966902775942),(1190,72846193220876314833387662),(1192,9187573050975391776947),(1193,3023207),(1194,9335119979767274209474),(1195,36574175493949131160223792),(1196,72846340956976084891861126),(1197,1085495065290580110),(1199,1089973926577488042),(1200,76473598089726430063116454),(1202,1121530463943147702),(1203,139104596893867),(1205,139104396050640),(1207,1771099121151404851214),(1209,1139547611231568050),(1210,138550546104488),(1211,7084369463005371957271),(1212,3514721),(1213,34155733486838174628380719),(1215,3481935),(1216,3514703),(1218,1116998272919207993),(1220,138548264124550),(1221,9335079445721964413122),(1222,11437814539463432650783),(1223,3383607),(1224,34154552728568326877552662),(1225,1013415479005937688),(1226,2810167),(1227,1085474175374975149),(1228,16980418780),(1229,3449175),(1231,130307363135666),(1232,3383639),(1233,1026919682966642856),(1234,3209985700644520189978),(1236,1292563332980850710),(1237,436897544447172630),(1238,26599578134329822517215302),(1241,1139547061072363632),(1242,3579064714900986707990),(1243,29319845722928921377816598),(1244,3514655),(1245,9187573042176412975271),(1246,9150593972441799458873),(1247,932341891634380959),(1249,139104932995265),(1250,2072805),(1251,869297544836251801),(1254,1139547611231617208),(1256,16309330098),(1257,12550815883),(1259,7158165463547868733609),(1261,102816149790886),(1264,188022327369750),(1265,133606502359210),(1267,3383631),(1269,9187352347652193116329),(1270,1139547611231748312),(1271,12618117929806504124441),(1273,1085494517078286505),(1274,2941271),(1275,8965991420966903046278),(1276,11806790008317904691256),(1278,2398328957551734079502),(1287,132505715417264),(1288,3481969),(1289,129753781854347),(1290,100949475365900790123339790),(1291,1080987070167130256),(1292,1441187618644942865),(1293,34156139369243293977493518),(1294,7084382987553988771984),(1295,12550750259),(1296,12549775403),(1297,102816753819802),(1298,188030850195478),(1300,10551893420373029634070),(1301,1693488165703065656),(1303,616564265157791339876579729574),(1304,842273747444818089),(1305,1085497266461343889),(1306,1085495067505270953),(1307,13872496542762075086873),(1308,13208332681418425950255),(1309,16980476021),(1310,15167873163),(1314,1117015867253014617),(1315,139104396001450),(1316,1135039060043497647),(1317,102816149790862),(1318,36574175493948579860906031),(1320,139104597450972),(1323,1116999922856960055),(1324,113648177709826069249294392),(1325,139102986346675),(1326,436893146400661518),(1327,11806790008310522642449),(1328,16979501165),(1332,8264825944947636494359),(1333,1135030265761964121),(1334,1080959577744744497),(1336,1085494517749383337),(1337,1085494518957596873),(1339,74962293209726508034818248),(1340,9187505493132019597506),(1341,1116998273120706712),(1342,13872496542762007986201),(1344,8486326530506415587462),(1346,134702725243050),(1347,133603213615279),(1348,1094477526070509718),(1349,1094477526070542490),(1351,873804443132747949),(1352,1094505015673315511),(1353,133603213631642),(1355,1585320401323089945),(1356,1121530462063894697),(1357,136905573990569),(1359,13208413754460270772294),(1360,3247018815222519644182),(1362,1085481872895901865),(1363,1288077324264357913),(1364,1094498968359362743),(1367,134156727935186),(1368,170976138674190),(1369,2066283061724846407694),(1372,1094498968627798197),(1373,1085497268139204777),(1376,3579064710499651502097),(1378,1099011914909311159),(1380,1697919189174255696),(1381,1094475876803010707),(1385,3579064711052628934726),(1386,2066283061724846440470),(1387,4464503924087350042638),(1388,8965991420966634496134),(1390,4169401058206027432006),(1391,968389381894357081),(1394,111225344855148633803726895),(1395,824254950418858126),(1396,623996742240588306150480822446),(1400,1017924578943811722),(1402,1288077325875011610),(1403,842269348726972551),(1405,116010826260627),(1406,1121523315976634537),(1407,1040455771153162409),(1408,1121529913046130869),(1410,1040455772629491847),(1412,1139547611231781084),(1413,1085468127255666827),(1414,9187577558973266985127),(1415,1121529911972389045),(1416,139104933011692),(1417,36574175471427284195876889),(1418,1094492919300546707),(1419,139104932823221),(1420,9298276039463033012434),(1421,11437373169657520111641),(1422,12988012083498749386766),(1423,96768768483467),(1424,1089973926376145066),(1426,100949475365906288218857546),(1427,73450729886136376067539078),(1428,1288072926217846801),(1430,101167352135815),(1431,1950120765420929071),(1432,1661890389269217327),(1433,102265252945936),(1434,3247018815222519644185),(1439,9298253519815964197066),(1442,1085468127255675049),(1443,12618009843415447429145),(1444,7158129430352400441490),(1447,129757540491469),(1448,1117025214175502509),(1450,1121529912375042229),(1452,8486466157489234174016),(1453,1121523865061089449),(1454,133605830647955),(1457,134702725243034),(1458,4868169539872460803255099275468830),(1460,132506990485680),(1461,1094498968694874259),(1462,76171477315283916290687186),(1463,133606502359242),(1464,1288131758478581774),(1467,1139544311555612853),(1468,1585329197751664719),(1470,127008761258150),(1471,16980517084),(1472,132505111208081),(1476,16980345037),(1477,1017916331532730524),(1478,123160135016604),(1480,12550815917),(1481,133603213631661),(1482,2066283061724846432270),(1483,1288059732078338073),(1484,1121529911972421813),(1485,139104933011682),(1486,18777373889419200718953653516160606242),(1487,157240564899854),(1488,1121529913046376658),(1491,1094477525197996179),(1492,69520134529876093897367686),(1493,1099011913835520147),(1494,133603750527158),(1495,139104530170037),(1496,139104530301109),(1499,1139543212044173516),(1502,74962367014717751138255046),(1503,1008889887535603799),(1504,129755929501835),(1505,1116992773347090489),(1507,102816284008602),(1508,133606166577322),(1511,571996609764109550677863374870),(1515,133605831155925),(1516,792729753027223687),(1517,12550791322),(1518,133606166700245),(1519,1085463729074946190),(1520,119311374639250),(1521,8486322025257252274310),(1522,9335169526511208620205),(1523,133603213615274),(1524,124258639757450),(1528,1121529913046163637),(1530,12550750355),(1532,9187573055923462799541),(1533,4929105909737559610537468450955402),(1535,1661885444017373222),(1536,571996609764109550677930729494),(1537,100949106403997718168330257),(1541,873796744135131270),(1542,8966135548799832473746),(1543,1896081971361939512),(1547,8523413684433464967302),(1550,2066283055127776673814),(1551,1612398074918617126),(1553,1139544861177446556),(1556,8855364983771751915550),(1557,132504104665261),(1558,127008760782983),(1560,9335115457474271305909),(1563,8486511180284925698087),(1565,1121528813870399654),(1571,927828394320977935),(1575,12617969311018801094687),(1576,31132238179530654429159446),(1577,132506319167658),(1578,16624464202816157001129998),(1581,7600923336362504347663),(1583,11807033199947460124720),(1586,1026922981702860968),(1587,8412526042313250930856),(1590,873801143859667117),(1591,56523923687580202316316702),(1592,810742502202261534),(1596,824256600088977543),(1597,76171477315281164759933111),(1598,8966158068998334627974),(1599,133606166544550),(1600,9335151502766246666396),(1601,133606233923750),(1602,101716571013289),(1604,121510397894802),(1607,9298276039463032750258),(1608,139103389049005),(1609,139103388950701),(1612,9150670554525783662760),(1613,8486322008206566809616),(1614,72846340947976033335263408),(1615,36574175471427282584936465),(1616,123157785837661),(1617,8966144543353965183130),(1618,139104396050608),(1620,124258371461295),(1621,29319845718421472788291606),(1622,138553498763357),(1623,102816753770665),(1624,123709286932626),(1626,1040445325188653191),(1627,1040455770549117063),(1629,96768768532615),(1630,139104060121269),(1631,7158165463547868733606),(1633,1022419930287661190),(1637,13577348635934797389872),(1638,111225640025577860217970735),(1639,10551893424772149927961),(1642,708174244735740890134583304239),(1643,1855545175393894479),(1646,136902151110825),(1647,977399328988913830),(1648,133606166700233),(1649,1117015867252736089),(1650,1121529913381609641),(1651,121509793718447),(1653,7896161342680993431751),(1655,6715425589180903932050),(1656,106115221545133),(1657,96768768655499),(1663,134702725243055),(1664,23878351220450652120670233),(1665,8892199938323725557814),(1666,1008925627905581208),(1668,9150454355355390812312),(1669,128106460790951),(1670,1135020365459497041),(1675,114912791191690),(1678,1876174),(1680,1135033563759697991),(1681,101167351849095),(1683,1094475325906346131),(1684,9150666051479267508390),(1686,1135043460975173737),(1689,8966180596340978229422),(1690,1103480874954039442),(1691,8265069165717538734161),(1693,1135039062660710570),(1697,711654513434615946),(1701,1085495068780265643),(1706,124806650757288),(1710,136902151102633),(1711,914333540103209116),(1712,13872496542763753201720),(1713,106665178693807),(1715,1121529912039489715),(1719,1094477526137757831),(1720,68915671629080378624761991),(1727,1135039062660751530),(1734,1040437629345456297),(1736,1121521114201645228),(1739,1026919682631098536),(1743,8486430115490425069607),(1747,1139547611231748280),(1749,8264843986837359870045),(1751,1008905284121591904),(1752,102265050619931),(1753,963872585443115031),(1757,9150620988537844391975),(1758,1085495067438227601),(1760,12322780866295170981919),(1761,11437373169657520111647),(1762,36574175471422335386771481),(1763,1441214007528095791),(1768,1103488573884522677),(1769,8265069139324829949967),(1771,1288072927291629590),(1772,2398328957001978265617),(1776,138555110088899),(1777,1099011913835569335),(1778,136351187296376),(1786,74962256293718159898493070),(1793,1288072927291629594),(1794,932345739992227975),(1796,1121530463808970936),(1797,1121530462734844057),(1798,72846377854967832542462128),(1800,132505044361386),(1802,1094498968627724434),(1807,1121529912375124149),(1808,963885233048445062),(1812,8523413689380864647334),(1817,139104933011676),(1818,36574175471427284128694297),(1829,9187442420744721891414),(1834,1139544311891157173),(1835,1085497264984948905),(1839,15369461943),(1840,8265105211560008229007),(1847,102816216883354),(1856,1734183115005848895502),(1860,12550815919),(1861,1135033561611952167),(1864,1121528812326625449),(1867,132506319282349),(1868,10551929466763308425241),(1869,824254950418817166),(1872,1139547609419391129),(1874,1139524517728985244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2440b884eb0449 0x1b6449588bb1216 0x2274656806700ae 0x145c11f835302ce) (w 0x15e0218511096e 0x1c4c00b80790351 0x15c03cc40b147a 0x48c16a8a9b03ea)) (q (w 0x3b424885db1a76 0x145c288849d02b6 0x7ac2ec8467065e 0x146425b80750bc2) (w 0x56c076807880af 0xcbc28b8511093a 0x1d42f085d908ce 0x2fa203ac519096e))) (q (q (w 0x15c0e48075057e 0x79c2fe40578a2e 0x1d65b58ac5048a 0xebc03cc0490359) (w 0x2c339839b0ee2 0xcbc28c85110052 0xca409285a90246 0x3b628b80571a3a)) (q (w 0x1d0c0ee809118a9 0x1eb435787bf0d52 0x119c16785de82b7 0xe431f813c8353) (w 0x8140568c470db2 0x124424e889d0092 0xe6c58c8045075e 0x6a40ad800b01da)))) (q (q (q (w 0x2fa411f822900ea 0x16a40918077065e 0x145c68e8329024a 0x15c02185110052) (w 0x8f441840458a32 0x41c4184075808a 0x323a076c045147a 0x19cc0d6413d99de)) (q (w 0x124424d8049027a 0xa40068a3d0a32 0xcbc008839b0a22 0xca409285a90246) (w 0x1d402b85171a3a 0x2562024c04501da 0x1dc430d84a30436 0x3b409080491632))) (q (q (w 0x44006839b0b06 0x14640148045000a 0x48c03b832f0a22 0x347419481250b52) (w 0x6b2022c51700ae 0x73433986830ed2 0x14445d687130bfa 0x2ec14b8519065e)) (q (w 0x4942d48123008a 0x145c02b8d1d0652 0x6ec19a80968093 0x2dac2888519197e) (w 0x9cc00b8b0b168a 0x11414b804903c2 0xca409285a90246 0x207402b85171a3a))))) (q (q (q (q (w 0x16a409180450176 0x347402b8329024a 0x3405540458a2e 0x52c3b54049800e) (w 0xa7c02682b680af 0xcec024404d86e2 0x12614b8271081a 0x1d61cd87691549)) (q (w 0x1444014811507fd 0x3b614a81ac812f 0x1ff208ac6890f45 0xc6445c413d8832) (w 0xc120adc8111086 0x9243fc8723033e 0x20ac6508569086a 0x178440f878b1052))) (q (q (w 0x146428880770e26 0xd6c02141cd8a2e 0x48c1b882770526 0x7ae49981950332) (w 0x145c0f581cd105d 0x11403b84b70a32 0xd046498122839b 0x240441742258052)) (q (w 0xb643a4882904a7 0x73418882251056 0x144403b8045103e 0x15a46f241cd8a2e) (w 0x168458f892917d2 0xa2c02186250e46 0x20641b6893f04ee 0x1c2c4718a111052)))) (q (q (q (w 0x207c52c82258e1a 0x1c4c2f0813d1056 0x11425b8517039a 0x736288882300ee) (w 0x182a143c329176d 0xf341828569044a 0x5c40f882b1032 0x25c41788231052)) (q (w 0xa1c09285ad0246 0x7345c485110a2e 0x1941438077096e 0x1145cd8517008a) (w 0x89625b8e32839b 0x3cc3b042b7808a 0x3ce40a88b9108e 0x1ffc3a58c5b1729))) (q (q (w 0x11425b8622857f 0x144405d80288593 0x44216dc517039a 0xc160e681a90a32) (w 0x211c3a58e351085 0xc1e41d88371082 0xcce45c88df0be1 0xcd6048846d02e2)) (q (w 0x1ef440281b50ea1 0x2614183833510ea 0x6d405d8042836b 0x16c403c839a866b) (w 0x1e7c25e81b080f3 0x1e4c3cb87a30e82 0x57403c8985066a 0x8a41ab81450c4a)))))) (q (q (q (q (q (w 0xc6c64f407986aa 0x1e8c3a0879f0e32 0x6c63cb879d0f12 0x236446d8ac91ac1) (w 0x87434243359206 0x255210ec2930426 0x329419dc45707ca 0x8741b882230442)) (q (w 0x274c0e180790332 0x146416d83050c4a 0x1dc19784b70a22 0x6a428b804500ca) (w 0x12741c082b7039a 0x1e616485d50936 0x175403c89191511 0x1e60e6849d0592))) (q (q (w 0x255210ec23d0639 0x87610e894b075e 0x145c032832f06fa 0xb2602281cd0bbe) (w 0x20243aa811f1729 0x1daa182c31110e6 0x1d421adcab314ba 0x21e443d887f1202)) (q (w 0x19c182835b023e 0xf9421584570332 0xcbc28885ab0736 0x73428b804500ca) (w 0xd2c078831100ee 0x2c0898287056e 0x177c15c851700ca 0x128c02281cd1552)))) (q (q (q (w 0x47c559435b8592 0xd6c35487bf0f5a 0x145c02280650a32 0x2aa42ef82b90352) (w 0x128c0788311039a 0xa4090411f8592 0x128c08f80050cde 0x88c11086250592)) (q (w 0x12dc2888519042a 0x1e455481a9008a 0x11b444b411f839a 0x1d72164c79710e6) (w 0x1e7c43d88111a02 0x8a418382c906ca 0x18942d08287063a 0x89c4c280430ace))) (q (q (w 0x12dc288837104e6 0xae428b804500ca 0x47c03b82b70bbe 0x484013802d0066) (w 0x6a403c8aa905b6 0xf9208fc519039a 0x16ac159839b0182 0xcbc28b8065050e)) (q (w 0xa1e25b80450c4a 0xa1c15382a50675 0xcbc25b85110c4a 0x128428b804500ca) (w 0xb6c09080270016 0x87c0e681a91552 0x9e28c8079023e 0x47c013825f01d9))))) (q (q (q (q (w 0xb6c0908033005a 0x11403285110a32 0x1e455481a90a2e 0x145c05d4027839a) (w 0xcbc10e40ed839a 0xdf40e6851700ca 0x177c25b80450c4a 0x9e03c80270946)) (q (w 0x5641e18011046d 0x6d427288fe80f3 0x1e8a079c98501e6 0x3cc3ce811f96ca) (w 0x6b4061807d02ba 0x89c18381fd0592 0xa40e4834b130a 0x5ac0b8407d8086))) (q (q (w 0x18fc495868f086a 0x240c47f870d1282 0x3dc1d040c38c0e 0x30c40a88b30ec2) (w 0x2b40cc8067060a 0xc4410a803900fe 0x27dc11e807d06e2 0x194507831d0452)) (q (w 0x125c24c84a50a2e 0x2aa42ec85e10572 0x12dc0228077039a 0x146424885df0086) (w 0xf7c1c7838911ea 0x3b401484db07c2 0x9c28882b7065e 0x1a5c62f830680fb)))) (q (q (q (w 0x99415288fb130a 0x27dc01c807f015a 0x10c014831d0452 0x1f4171821304ee) (w 0x136c1c4838f07c2 0x177c55480ed0052 0x9c2488499092e 0x1dc19785110a32)) (q (w 0x73428b804500ca 0x24cc0934027856e 0x1dc044812280ef 0x11403281cd004e) (w 0x113a013c4b70a2e 0x22d4485873d1582 0x11628885191176 0x225c3978d3703b5))) (q (q (w 0xaa032c79710e6 0x19402284a502c2 0x1b1c20783e7035a 0x2a3c03c8277051e) (w 0x144428b820918da 0x175c6aa85430706 0x174c3118519059e 0xb2c0138145096e)) (q (w 0x242c4678e028057 0x2614183836d0d2e 0x146428887a50a2e 0x311c35b890a808b) (w 0x1e94022804d0332 0xfcc6af838f14ee 0x1b1c1f3806d1a2e 0x146428b827704ae))))))) (q (q (q (q (q (q (w 0x1362888359028a 0xafc032c27f1175 0x146428b87a5008a 0x1341b88c99130a) (w 0xac0148043069a 0xae46aa85430a22 0x9c2e986230596 0x14dc1ac8145096e)) (q (w 0x13342a9402b804e 0x1b1c03683f3071e 0x2a3c4cb828f0a6e 0xe0c288851718da) (w 0x9c2e985191aaa 0x6b2022c02b06b2 0x16bc20085891702 0x186430b87710992))) (q (q (w 0x13628885190692 0x17342cd805f1a2d 0x17e15085a904b6 0x13c24c84970071) (w 0xe3c0cc8553015a 0x1b41f98d5f037e 0xa41ac85190a2e 0xf643d240398a22)) (q (w 0xf5c25180f11216 0xdc430a85530622 0xe433a86c70ee2 0x14dc0fb804d00be) (w 0x35542a183830a2e 0xb2c16785d70572 0xa401583590c46 0x174c02280430a22)))) (q (q (q (w 0x8cc28c84b7004e 0x35545c880271aaa 0x12042fe402b804e 0x24cc01588308073) (w 0xae0138d55096e 0x9ba022c6251061 0x3a6c08c830f17f6 0xa54013838303c2)) (q (w 0xa545ec404d8056 0x17e2c88624809f 0xa5401384b704de 0x94c3a4406d8056) (w 0x20a441189851056 0x208c415881f086a 0x20a460f84a280ef 0x197c2d586e111f2))) (q (q (w 0x42c0c98b710c4a 0x18942c8827080f3 0xe0c03b807900fe 0x145c3c585430a66) (w 0x119c28c84b70a22 0x75c1c1804f0386 0x86410a8da7194a 0x134013853700da)) (q (w 0x358c0158295163e 0xac14a80270706 0xa545248830809b 0x1032036c04d0056) (w 0x1de2e685cf0b22 0x20c203cc4c30929 0x128c06b807d978e 0x1340e1846701c2))))) (q (q (q (q (w 0x145c02783910772 0x150c1c1866b00ea 0x2c7c013853700da 0x20c2044c02b052a) (w 0x22424085dd059e 0x150c036866b00ea 0xe0c02781c308ce 0xac14a8b1f004e)) (q (w 0x14c3d1404d809a 0x2552027c78d022a 0x179458480791532 0xa2c3d2804f00a7) (w 0x1e7438c8c290f3e 0x12dc28b87970f1a 0x14dc01585430706 0x1b62888519004e))) (q (q (w 0x150c1c184b700a5 0x1b5a029c02b004e 0x208c415813d0516 0x16441aa87231032) (w 0x14c31186250ba6 0x1342888027096e 0xc456f891080eb 0x103c2eb81450226)) (q (w 0x8e41c1835517b6 0x20c43c087630876 0x2141458a5d07f2 0x9c44088bb0e7a) (w 0x1444026889d0056 0x1d442488170a2e 0x14fa036c04d00da 0x1d60f08a310436)))) (q (q (q (w 0x27ac184821f12a1 0x7840e483831b22 0x20a417a882a8113 0x22440c882f079a) (w 0x1b404b80751046 0x14dc0158517057a 0x1b6288804d004e 0x2d1465f85911cad)) (q (w 0x25e14b838303c2 0x128c25287f91bc9 0x20c452889370bc2 0x159c4118239096e) (w 0x2ac2e58cbb0062 0x9cc11c85910b2a 0x146428b826f19e6 0x2ac418040318a22))) (q (q (w 0xae42eb84a301e2 0x1fc1ed881700fa 0x12413884551692 0x25643d285910b4e) (w 0x8640f18ca50b96 0x150c1c1803103ae 0x25c03b84590a32 0x14dc015806d052e)) (q (w 0x14440268517004e 0x16040db84d28063 0xac14b80270706 0x12421580308093) (w 0x1b414b809700ee 0xc601385370056 0x1b644718a5f0e79 0x3bc4884049840a)))))) (q (q (q (q (q (w 0x242c048893b009b 0x20c428880290086 0x16d2036c5190f4a 0x21cc4048755186e) (w 0x1e942c8806d00ef 0x10c28b8ca50b96 0xa44c285370a32 0x303c6dd407d8a22)) (q (w 0x9e432f80cb0c62 0x1b7c6eb83d91d02 0xfac048804d0122 0x1dc03682291102) (w 0x10c28b87a51092 0x144401489850a32 0x1f42b385830996 0x14dc01581ff0706))) (q (q (w 0x20c2026c031004e 0x172c036c591127a 0x132c418407d994a 0x86411185830a7e) (w 0xac1c1804d00fa 0x20c2026c0270a6e 0x1fcc37a85d314a2 0x27f203ec21b0a6e)) (q (w 0x2dfc3d2884907d6 0xaa4623807d130a 0x12dc28b804d04ee 0x144401480270056) (w 0x13628c80310086 0x248c0a2807b0b35 0x169c41885c906ae 0x186c62385d30ee2)))) (q (q (q (w 0x9dc10d82a90c2e 0x150c1c185190a2e 0xac03c8581004e 0x376439e407b80a6) (w 0xf4c2e884a301e2 0x169c3b8839b1536 0x173c2e583110ed2 0x1e94424807b09a6)) (q (w 0x10c01385430706 0x1e42c085190062 0x13602680530056 0x134215862f00d9) (w 0x1722036c0270056 0xf6203cc5cd043e 0x1e944c2890b143e 0x1e9441883eb0a32))) (q (q (w 0xc401480430b02 0x164431785190a22 0x10ac03c806d004e 0x1c9203dc02b009a) (w 0x1e9403b84370092 0x1dc430d4049930a 0xaa448588310092 0x1b403d85cf0436)) (q (w 0x10ac31780790b4e 0x150c1c18517009a 0x10c01385370056 0x146428880310052) (w 0x205c1fc87628093 0x14643d288490562 0x1b66e98796809b 0x1343d280911215))))) (q (q (q (q (w 0x1fb46e2404d8a32 0x21e443d875110fe 0x1e7c13f804e80f3 0x244027c79d1852) (w 0x2614183806d00f2 0x13e027879680f7 0x6cc272853d0e21 0x11b44bd869f14ba)) (q (w 0x335203ec27f086a 0x1dc03c807d0666 0x2614183807b009e 0x12dc28b804d00a6) (w 0xa402180270a6e 0x12428c85110062 0x17c40748170809b 0x22e446f83251056))) (q (q (w 0x1f2027c0910eba 0xb2c1e6407b8122 0x9fc03d831105ae 0x145c03c8091009e) (w 0x13e288804b096e 0x208c03682cb0101 0x14dc28b804f112e 0x12c0248029004e)) (q (w 0xc40218511009a 0x1e8a027c0530a32 0x30a43cf87411626 0x14c02787970f3a) (w 0xa401385370a2e 0x1444026804b0092 0xc628c80310086 0x13e54d8b0d19bd)))) (q (q (q (w 0x161418484991375 0x9c6c8804f0ba6 0x284a027c02b0392 0x16e44188107047a) (w 0x4642ee85fd072a 0xac01881c9093a 0x14dc024804d009e 0x134015891b004e)) (q (w 0xc6026803106c6 0x126153820f0c5d 0x5cc021807f0875 0xfac4848528809b) (w 0x10c03b888101de 0x173c2c8842b04de 0xc4410a82231576 0xa9c288851706e2))) (q (q (w 0xe0c01586730a6e 0x19c0188017004e 0xac01385430092 0xc401587310062) (w 0xa41a086928093 0x13e018802b0a22 0x233c4bf86cf1639 0x1b621a8b710cc2)) (q (w 0x1de01586930061 0x12dc03b805f1909 0x1b202fc0270056 0x20ac40f88230122) (w 0x1444027851700ce 0xcd4417406d8092 0x208c15e81eb0622 0x6642f085a11056)))))))) (q (q (q (q (q (q (q (w 0x145c03686230c4a 0x124288804f096e 0x10c013853700a6 0x17c28c8031002e) (w 0x18942e9899e80a7 0x9c25b80530c46 0x14c28c87a480a7 0x186c10f837080bf)) (q (w 0xc6c71a406d8686 0x1e66ae804280ef 0x230403684a5087a 0x220445a80f700ee) (w 0x145c40b88bb0ec6 0xc400b804f0092 0x9c29b802b00a6 0x1444029889d00be))) (q (q (w 0x2ebc288889c804f 0x2302015c027096e 0x17b446040318c46 0x2e6441840498bd2) (w 0x9c1128e1f0922 0x8e47458c1c809f 0x176c1aa81450a6e 0x3dc41882c506ae)) (q (w 0x12a2029c7a50636 0x17e0ca8cad0492 0x205c44080530ec6 0x13c01886230f4a) (w 0x12dc28885190a2e 0x3432018c02b004e 0xc6c48188ff0846 0x220402f876301de)))) (q (q (q (w 0x17b402487a5102e 0x145c01885e10bd2 0xac01385110a32 0x12667f88308063) (w 0xb142ee84670221 0x20c2027c0270a32 0x13c25b80538c46 0x13c2f68048809f)) (q (w 0x1262888029004e 0x13e01384671755 0x10c1ab8091173d 0x1b64471892b13f2) (w 0x3bc16285251092 0xac01388311216 0x124018898500ce 0x2ebc6f08511195a))) (q (q (w 0x442015c027096e 0x8940278831058a 0x1464013802b0bd2 0x22d40ee88168057) (w 0x9a40eb84a70063 0x2440b886610cf6 0x8e40e380430f4a 0x5140a8886f0452)) (q (w 0x242c4e9835706aa 0xac28c80271062 0x9c5d78831058a 0x16c255402b896e) (w 0x8a40f680430f4a 0x72c28b80a900d6 0xe0428c81d3039e 0xbc4311830f03ae))))) (q (q (q (q (w 0xac160849d0616 0x14a024c4b7004e 0xb0424e830b05e2 0x1240158027096e) (w 0x12408888308093 0x119c18582f10c46 0x9c16084b7093a 0x20c2024c5190056)) (q (w 0x17b46f08b1509a2 0x1242ee8b0f05e2 0x9e013802b0582 0x167a015c43304e9) (w 0x11a2024c5970236 0x17e443d404f942e 0x203c082879c80a7 0x17e4d08cd680b7))) (q (q (w 0x123a033c0fb1955 0xd1c039406d93ea 0x1ee1c984d71d42 0x1f64218435106d) (w 0x193a040ca790c35 0x8c41885e50a6e 0x192c258807a8153 0x127c3fe407b871e)) (q (w 0x208454d8089094a 0x3a82044c023004e 0x12c4044871b1902 0xa403d85050eda) (w 0x208c3c582310e92 0xe8c40f85130a36 0x9c41080a91052 0x17943278827103a)))) (q (q (q (w 0x3202044c0231062 0x1d2403d8ea10a0a 0x146c411878b0462 0x207401388210a26) (w 0x8c41885e5104e 0x2a62828c2280f7 0x3a8423f84d709aa 0x20c42f28827103a)) (q (w 0xb6403340ab8046 0x19746c887fd0fce 0x9c41084ef1046 0x8c41885e50c9e) (w 0x2ac3a4807b103e 0x84373854e80f7 0xc443fe85671032 0x18ec4f68e1f0eda))) (q (q (w 0x14ac281843f0f16 0x72c03d851506ba 0x206c40e80271042 0x14dc4148533104e) (w 0x8c41885e50c9e 0x146c2d180668043 0x8c46c8878b0ffa 0x208427787490cba)) (q (w 0x19e011864f004e 0x208c03384d70151 0x93c23f852b1056 0x12c401080731536) (w 0x20c42f28827103a 0x1a0a010c0890046 0x17c0754067852e 0x17a4580896480bf)))))) (q (q (q (q (q (w 0x2264c08b2480f7 0x8c41880211c65 0x21e4665887e8043 0x20ba054c5c3086a) (w 0x254c54f40ab8042 0xa5c4eb40ad9996 0xa3c14a8c708187 0x21c14080948197)) (q (w 0x3865888022812b 0xd52074c8e10221 0x262a020c3590082 0x179454d40eb8af2) (w 0x20a4259826081db 0x3ce41080ab0e92 0x1d2c3ae89f90ad9 0x3a6402641078e9e))) (q (q (w 0x42e2598b34809b 0x20ba088c3250155 0x188c71985e114fa 0x23a42968111105a) (w 0x14444108aa70cbe 0x4463a488191b62 0x206441586370e45 0x36c42d086130342)) (q (w 0x169429686250222 0x14543c5852d0c4a 0x44e28a878a8223 0x5c0d182571a11) (w 0x10a08cc52d0c4a 0xef4012827301e6 0x16ac4b0839b07ca 0x85411185cf0c26)))) (q (q (q (w 0xdc4298852f0442 0x2eb408985130346 0x1c6c31280170bd6 0x266428885e50232) (w 0x962968111175e 0x184c0d1896101e5 0xa4c15382130086 0x189408c871b004a)) (q (w 0x2ebc5d681131332 0x5c28885e50a5a 0x285441540258222 0x6944148723010a) (w 0x3ce25f866112fe 0x46600b85370e25 0x16c0cf83a3072d 0x14ec07982d3020a))) (q (q (w 0x44c6d888210232 0x144401280170a2a 0x207c2968111175e 0x10a012c0230a26) (w 0x1ffc62d87251d36 0x14418640f380fe 0x13a4553405183d2 0x20bc1e682bb0a02)) (q (w 0x14b440c80210aea 0x36cc3c587491042 0x940ce85150a22 0x1ca012c025032e) (w 0x121c09d407381da 0x1cc01141119332 0x14bc2968b171332 0x4661e183588227))))) (q (q (q (q (w 0x5c2079cb2901e5 0x6c6eb810500ae 0x371c0ad40578122 0x3cc0b8412186d2) (w 0x4b2079c78d0f76 0x10a09dc41d09ce 0x58603f8c5b0876 0x1e7c0718ccd0f39)) (q (w 0x233c50880570f46 0x48609086970d36 0xe745ac857d11ed 0x123c274817482d7) (w 0x1aec35a892b1336 0x1c942df899282e3 0x5c420e816507d2 0x32c454887ff020a))) (q (q (w 0x144441c80070032 0x1ecc41e85150f1a 0xe6c1df8513106e 0x18448d4019906a) (w 0x25fc09d87ff0596 0x1dbc0a580f30cc2 0xe6c0b58019081e 0x16942d581611086)) (q (w 0x4442f585e10c4a 0x1e3401286230bda 0x144c41b88350a2a 0x14b44cc88390046) (w 0x6608988470a22 0x21342d882a70bed 0x18944cc85130c26 0x188c2f681110bd6)))) (q (q (q (w 0x3ce29680250046 0x1dac408814b0281 0x174c5c541418e42 0x1804301416186aa) (w 0x3a0413b81dd06e2 0x5c0a081050dbe 0x504071812e8283 0x58411485910346)) (q (w 0x2dfc2838043188e 0x6c0d280f3033a 0x44c2888513002e 0x17b408885e10c4a) (w 0x14b401280230c46 0x1afc54940f38a2a 0x1e745268311022a 0x38e3d180e30f3e))) (q (q (w 0x3a616580e91235 0x22e440881dd0191 0x994134836704fe 0x48402b86610cf6) (w 0x38c04880e90036 0x3a630985150a22 0x204410084e90259 0x24444f87cf02b6)) (q (w 0x41440a41158746 0x9fc50d86df0ad2 0x103a08ac091022a 0xa0c47b855f006e) (w 0x286c36f856700b6 0x324408405b84fe 0x45402d88b902b6 0x184c28a809102ba))))))) (q (q (q (q (q (q (w 0x144407185110036 0x8e402180e90b22 0x642d28229047a 0x14542f6811101e6) (w 0x18942d086230bc2 0x14b401281130046 0xb2c47e8a9280b7 0x164402180e900b6)) (q (w 0x1444114823d0472 0x4442f085a10226 0x9401186230bda 0x18942d280f30032) (w 0x174c18e40198a5a 0x144c00c805b86aa 0x8c2968623004a 0x6429689328033))) (q (q (w 0xe9c33686528033 0x11bc16e803b01ca 0x33432b81310266 0x12cc0b98ad70cbe) (w 0x7c32b8132804b 0x2e540b980250cbe 0x9618d84b301ee 0x13e201dc2f10c45)) (q (w 0x3364fc80c98472 0x34a2071c53716b9 0x13ac37b40e595fe 0x3ce4a58bc681d3) (w 0x3de2d28b4f176d 0x3372088c0270045 0x82c5f3812706de 0x29e432e41138bca)))) (q (q (q (w 0x4562f2864b139a 0x4865ee8ce10735 0x12a097c0171031 0x12e02180170a26) (w 0x12c0a0c0a5085d 0x12e00b812f0f6a 0x4be39b80830f3d 0x56e396820d0e31)) (q (w 0xecc0b0cc7f0045 0x2e4c011416583e6 0x190c196800902d7 0x2e4c2b7400983ce) (w 0x8c0f38d6f065a 0x5d622580098012 0xb840ad86e9023d 0x8a42c885cb14da))) (q (q (w 0x3c449e8ce30086 0xb2c70a83511236 0x5d453d8a1d000e 0x47e6b780170052) (w 0x378c2e5804f0851 0x1fd46e885910b2a 0x29ec70a8a1d023e 0xbc6b782cb03a2)) (q (w 0x5d4014800b002e 0x146c289814102ca 0x13e00280070096 0x24e4223858f0755) (w 0x287470a858b0b0e 0xb2c0278a7b0446 0x5d4011802f1ade 0x144c0a0802902ca))))) (q (q (q (q (w 0x24f2017c007002e 0x74404c84290b2a 0x226c42d8896809f 0x1e7c118888a8133) (w 0x1b64471893f020e 0x112415180990a52 0x3854671804f0856 0x146c28980290622)) (q (w 0x12c00b8d6f0596 0x10c0178005000e 0x2bda027c1650046 0xbe017804f03da) (w 0xba027cd6f0045 0x2b1401140098012 0x2672f80088133 0x1a72083c5170042))) (q (q (w 0x24d4014411f8fae 0x2ac18883250e92 0xe643d384288283 0x25c0a641659a46) (w 0x944238414d847e 0x2dbc0b28cbd029a 0x20c42d285970b36 0x41c00280270012)) (q (w 0x338c431414d8046 0x144c0838b510052 0x59600280070096 0x5d665e82c11659) (w 0x31944a68d3302c9 0x107c317855702ea 0x5042d2814d084a 0x12c41888270156)))) (q (q (q (w 0x8c28980270012 0x12e0058007000a 0x5363058b2f0e19 0x159c2b487451051) (w 0x596055804b1056 0x53619284b30299 0xdb402182771c09 0x182c38688e3127e)) (q (w 0x5044118821095a 0x20640b28513004e 0x5c011882b0156 0x145c017404b8096) (w 0x2a4a017c1070096 0xb2c5548e1501be 0x35c74486508097 0x9c02585370596))) (q (q (w 0x50611887a281af 0x12c09f80d71525 0x8c01782cb004e 0x2ddc2f6845281af) (w 0x8bc18781e10026 0x35c41882cd13a2 0x2a0428980fc827f 0x73c06b8021005e)) (q (w 0xb3409f823f0392 0xbc3d8802301ae 0x246c00940fd81ae 0x16b44e885ed027f) (w 0x59616680d71062 0xc2c10a803b0025 0x166c2d689d1061e 0x3f43d882cd1062)))))) (q (q (q (q (q (w 0x18ca0bac02f01ae 0x208c2a886e512f2 0x2ac187851303ae 0x5d427780d71052) (w 0x5942ee84671042 0x166c2d2882b0ad2 0x20a429988310156 0x3f43d882cd0a6e)) (q (w 0x1a020b2c0d7005e 0x208c01388211476 0x13bc18585130622 0x163c06b88310156) (w 0x35c0224175859a 0x1ec40b2858f02ea 0x4fa022c0d7005e 0x1142cc8b770b5a))) (q (q (w 0x1ec416689d11062 0x8c01780d701fa 0x159c0f48c82808b 0x338c6e2814d1052) (w 0x9c01488210e92 0x2ac01180210a26 0x10c00b80d71032 0x1242d2882b01fb)) (q (w 0x20c45bb84fb0b2e 0x1141f8802301ae 0x1e2c0148640827f 0x208428988230a36) (w 0x255a0a6c023004e 0xb042b4830b0622 0x16842d2800f1056 0x9c42cd827704ae)))) (q (q (q (w 0x5340508ae70476 0x9c4118821095a 0x4fc29b88290a26 0x2ac413883107e2) (w 0x3e06b80450046 0x9dc0eb8bff1995 0x13ec13882750a66 0x1162b480a10476)) (q (w 0x4fe3d881090c81 0x3c01785a1008a 0x9c410878b0156 0x144c411814d0046) (w 0x208a022c0d70a36 0x2f0209fc821027e 0x11409f816587e2 0x8c013800f005e))) (q (q (w 0x146c289814d0f16 0x17b4009404581ae 0x36c2ef85dd012e 0x247c0b287b11816) (w 0x1144158be50b4a 0x840178829029a 0x8c4188827001e 0x268c038401381ae)) (q (w 0x1694523850f16de 0x4fa022ce550a6e 0x3c0178b6f07e2 0x146c289878b004e) (w 0x3e06b80230026 0x3f40f087991c51 0x20ac00785ad0e36 0x4c29b8e55008a))))) (q (q (q (q (w 0x35c4188827004e 0x2845d4400f8046 0x1c740114013800a 0x1161628022805f) (w 0x1c661681f11be9 0x25e0f980e50619 0x30ea06bc321127d 0x186a072c56f1aaa)) (q (w 0x385207ec581146a 0x18ac44d413f8582 0x149a0a6c8090eaa 0x28437c41658fc2) (w 0x8e46bf8a4882eb 0xe8c256848c8327 0x32a427a8b20833b 0x1a9a0cfc0170472))) (q (q (w 0x11320d4c033005a 0x19c42e641ad8966 0xce418541b396d2 0x131c2bb8d4a836b) (w 0x10942cf41038206 0xa5c08141b784e2 0x4cc05a85288207 0x7362e3840c816b)) (q (w 0x3ae71980eb13d9 0x8a0e8c1ef0c85 0x84407f41d39736 0x2714179821506a6) (w 0x1534474860883b7 0x5b42628c1d0cbe 0x5dc42f85e10f22 0x9cc2b2820b00fe)))) (q (q (q (w 0xdf418881db06a6 0x2c008878510d6 0x541c183810c9a 0xdc44e3874f01f6) (w 0x5c6b188030036 0x2f9c093416d828a 0x26da093c355190a 0x21546d583a3086e)) (q (w 0x6440c2809b109a 0xae45ca8791014e 0x15941ab807f10be 0x49c0ed816d04e6) (w 0x271c3a7878501f6 0x2c1b88311138a 0x200c00a801106fa 0xe0432680170036))) (q (q (w 0x1e4200acd630706 0x6240a282b9134a 0x8b41a78ca306aa 0x5c40183110392) (w 0xe0c1c0864d002a 0x5c00d83711ac6 0x2a1c07f4015938a 0x5600a8293051a)) (q (w 0x26e5ed8179033d 0x10a42898b8d08b5 0x8e4015826d0ab6 0x1472053c5390192) (w 0x49e5ed81570032 0x7c435381770231 0x163c0538127037a 0x2fd4064809b0a72))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c11c816306aa 0x5431086230b56 0x3fc67f829b0532 0x8e44af409b8526) (w 0x5404d8371002e 0x26c11685e28137 0x120a00ac017002a 0x8cc2f1409b8d86)) (q (w 0x179468440a7802e 0x46600b896704a2 0x189471986dd1a11 0xf42093c1c9002e) (w 0x69409381631abe 0x5408c835906aa 0xd3c6154157814e 0x5c0d181571386))) (q (q (w 0x5401481578322 0x142c201859c82db 0x18840b185eb0ba6 0x30ac14f8257024e) (w 0xd640ab801506e2 0x29c0b6811906aa 0x464258834c8233 0x73c0e480a702da)) (q (w 0x164408940a7802e 0x271458883b11736 0x8c089c9c3014e 0x1b7c5108ab28233) (w 0x326c23a8734824f 0x4bc04187150e76 0x77418d875a825f 0x4bc4b781271b76)))) (q (q (q (w 0x1e8c33f879c824f 0x55e3a087890f3e 0xdc40ee86391319 0x5cc13b86030cbe) (w 0x5c0ab812f024e 0x4be31c8892824f 0x5cc740865f0452 0x367c23a416383ba)) (q (w 0x201443c887f0ea2 0x904011416d90f6 0x225c2b4814c82ef 0x53644d8c37112a) (w 0x55c0a686650a49 0xc4427289a4830b 0x55c09382a506e2 0x8c43a34127802e))) (q (q (w 0x338c15c8185024e 0x534053817701fe 0x10c0ab82d30032 0x5c00d8119002a) (w 0x1b3c26e8524824f 0x5140b78aa1119e 0xb4c0ab812706ae 0x54021814d19c6)) (q (w 0x5c00d81190032 0x20420c2c51b024f 0x1d6a0c8c75d01f6 0x67e3b087150ef2) (w 0x205440787790e41 0x6f60c8819f01f6 0x180c51b8a610151 0xe8c0cf880f1166))))) (q (q (q (q (w 0x23a40de89b500a6 0x14a436986d11422 0x6340c2816d057a 0x6c021814d024e) (w 0x6408c8ce3002e 0x146c3a840a9802a 0x1b3c4f38c03024f 0xb4c0c687150a52)) (q (w 0x46467180430eb6 0x5400b801b0032 0x53421b8126829b 0x5c169818d0e2a) (w 0x5b628d8804829b 0x8c1208d030499 0x2a44e2814d01f6 0x20220a6c0170036))) (q (q (w 0x5c00d814d14d2 0xf4375414d8032 0xd6431682290c8a 0x58c0a280550106) (w 0x21cc28d8797183a 0x31c1e2801f0746 0x4c4099848d0916 0x1a3433d86590d86)) (q (w 0x1d5418d82ff0d16 0x22543e288531012 0x338c021889b186e 0x5c00d80190232) (w 0x56a00fc14d002a 0x77431585671b7a 0x6c00c80a90086 0x3fa01ec015002e)))) (q (q (q (w 0x36f41b8822307de 0xf439a40558556 0x46405380550e76 0x1214292403d8152) (w 0x3074346814712f2 0x2343b9856b05fe 0x58c0cc862b0636 0x21fc42587bd10ea)) (q (w 0x1e4c6cf872b10f2 0x4646718043007a 0x5400b801b0032 0x99a01ec01f029a) (w 0x19ec32c8979016a 0xc6c17f868b0d1a 0x2360ee81631162 0x25e409980b30a51))) (q (q (w 0xc6c17f868d0cb2 0x77404680831162 0x20c01288d4811b 0x574046879d1166) (w 0x29c01e80b1034e 0x46467180a90086 0x5400b801b0032 0x372012c01f029a)) (q (w 0x22c201ec8b30636 0x1a3c66782ff0636 0xe8c24686c51256 0x29c012803d03ba) (w 0x46467180a90086 0x5400b801b0032 0x12e2012c01f029a 0x1a3c4bf82ff1806)))))) (q (q (q (q (q (w 0xe8c24686c50d82 0x146c43f408d83ba 0xeec43f40b18636 0x263c4bc87050a36) (w 0x23405882ff0d1a 0x464671804303ba 0x5400b801b0032 0x940c6801f029a)) (q (w 0x46467180a9007a 0x49a012c01f0032 0x7c0a6818d011a 0x338c02180250eb6) (w 0x5c00d80190232 0x15438a403d802a 0x58c04880830ea2 0x943ad803d0e82))) (q (q (w 0x540548043014e 0x8c43c44025829a 0x7c00d8747007b 0x26d202ac025002e) (w 0x5b4041c3a3086e 0x203c02a818d0e42 0x338c0a6801f004a 0x5c08c801b0032)) (q (w 0x966418022803f 0xdc4109821f1905 0x90407f85370c02 0xf5400f80a70046) (w 0x15242164015802a 0x1562ef8022803f 0x8a046c28310bd 0xec405e40a792e6)))) (q (q (q (w 0x2c60428a148153 0x197a04ac4390129 0x146c3d140b3825e 0x146c05980be816b) (w 0x514007881503ae 0x5d413a40b386b2 0x2ce5fa80b30b7a 0x223a05ecba70045)) (q (w 0x2ce05981050a2e 0x205405fc93d0045 0x392059c0b50166 0x212205ac20317f2) (w 0x3c28e40c78032 0x1ca06ec0c7004e 0x147442488191d4a 0x12bc423874b0cc6))) (q (q (w 0x20ec41f84a5095a 0x127c0138839018e 0x31c41d80dd0ffe 0x9c41c876f0f1a) (w 0x31e00c87a480e7 0x1b2418c83170981 0x10c00183c713f2 0x244045808f082e)) (q (w 0x4ec273846108be 0x266c4bf8697091e 0x197c33088cf1062 0x52c08287bb098a) (w 0x21b43c088171a42 0x147c03987db10de 0x6c06380190a26 0x144c00c8881004e))))) (q (q (q (q (w 0xc11c893c8007 0x22c0308b268117 0x20c40018a930786 0x12c41840038032) (w 0xc29b8019004e 0xe542e381248117 0x320c6b3846900e2 0x32dc0f88e15181a)) (q (w 0x1c629b8027000e 0x248409285c704e1 0xe441ca823b00d2 0xbbc1638729038e) (w 0x79429b8d1d0306 0x1a60138c7d1a16 0x14dc68e894505a9 0x37600c8830811f))) (q (q (w 0x2ae474b85770e35 0x992072c537004e 0x1984114867b00ca 0x102c048805706c2) (w 0x14dc00c80270c26 0x15e28981370086 0x19e4032c21314e1 0x3a5c072871b1906)) (q (w 0x9c06e8ab900ae 0x22c29b85131a3a 0xe03980c70006 0x31b408a80290691) (w 0x188c31082570b6e 0x44c2a183831aaa 0xa2013c019004e 0xa3c0ea40579cc2)))) (q (q (q (w 0x8cc02d4073852a 0x348454f405b8a26 0x22e45a88911182 0x31e5b685ef155d) (w 0x1d4207fc9e30045 0x33e46e80cf01f6 0x8a089c53700f5 0x17a40114115858e)) (q (w 0x49e2f680228233 0x8a097c5db0045 0x1774011413b8bb2 0x52e29b8022828f) (w 0x8a0a6c94b0045 0x1794011415b8ba6 0x58e231802282bb 0x8a0b6c4650045))) (q (q (w 0x179c011417588ce 0x67e1678022830b 0x8a0d3c2cd0045 0x2aa401141bd9376) (w 0x76e544802283ab 0x8a0f0cb0f0045 0x1f4401141e396da 0x7de47b802283d7)) (q (w 0x8a0fecacb0045 0x1f3401141ff8f92 0x8165b780228403 0x8a104c7290045) (w 0x2ef4011420b96aa 0x83e5eb8022841b 0x8a108c9650045 0x2fc4011421d967e))))))) (q (q (q (q (q (q (w 0x89663d80228443 0x8a113cc8f0045 0x1fcc0114237874a 0x9266f080228483) (w 0x8a127cde30045 0x2e6401142519b4e 0x96e606802284a7 0x8a12fc6ef0045)) (q (w 0x273401142619c66 0x99e72a802284cb 0x8a136ce150045 0x2f2401142798762) (w 0xa0e67280228503 0x8a143c3870045 0x1484011428d8e26 0xa663148022852b))) (q (q (w 0x8a14fcaaf0045 0x2b6401142a196ba 0x1ae03580228547 0x8a154cca30045) (w 0x359c01142ab975a 0xade1b780228567 0x8a15dca8b0045 0x111401142bd8e36)) (q (w 0xa261448022857f 0x8a160cab90045 0x4dc01142c586c2 0xb1e5498022826f) (w 0x8a164c64f0045 0x1840114245848a 0xb2e5d0802280c3 0x8a069c0d30045)))) (q (q (q (w 0x60c011407b80f6 0x14602880228307 0x8a076c0ed0045 0x4fc011407580ea) (w 0x38e0718022827f 0x8a090c1210045 0x12c01140f381e6 0xb3669380228097)) (q (w 0x8a167cc7d0045 0x2ec401140eb81d6 0x2a6054802285af 0x8a05ac0b50045) (w 0x4d401142d98cc6 0x1c60388022826b 0x8a034c0690045 0x394011408f811e))) (q (q (w 0xe001802281cb 0x8a013c0270045 0x31c011405b80b6 0x8e0898022818f) (w 0x44e3fe83190155 0x1404f823b17c5 0x8ee00a8816813f 0x64a16dc1930d45)) (q (w 0x8b40fd42dd8296 0x35402a42e18392 0xbce28d878881ab 0x2361c4858d0119) (w 0x5f6116817d17bd 0xbd605181f104e9 0x2302182c0c91ac5 0x144c50b430794d6))))) (q (q (q (q (w 0x187c418430f8852 0xa42de81a90b26 0xcc057830f0a26 0x3c094802d006a) (w 0x36c234847b1912 0x20c40d48028861f 0x3c09480af14a2 0xc3c289846908f6)) (q (w 0x20c2187c0db1912 0x10a218ec20114b6 0x1cc18e85950182 0x6a425a81a10052) (w 0x6840148cbb0b7a 0xb46448469061e 0x4a40578033006a 0xb628b800f01b6))) (q (q (w 0x22d44248c510ec5 0xb2019c2b1102e 0x12d4194402d8a36 0x12d41cd40af8dda) (w 0x36e25a81e28183 0x2492094c4b505c5 0x12d426741a1896a 0x78e25a820c8353)) (q (w 0x3272106c4b50885 0x12d463342b1896a 0xc3e25a8d7085c7 0x191a176c4b505d9) (w 0x12d4191431d896a 0xc8e25a8d968643 0xaa2194c4b50d55 0x12d448342a9896a)))) (q (q (q (w 0xcce25a84fc865f 0xaf219ac4b51299 0x12d422842bd896a 0xd2e25a89a28677) (w 0xaba1a6c4b50add 0x12d404042af896a 0x48625a81208103 0x392075c4b501d5)) (q (w 0x12d403940e5896a 0x31e25a80c680e7 0x2d2126c4b50499 0x543c540b5896a) (w 0xc3c321434f8f4a 0x2892187c1cf065a 0x1d321a9c84f020a 0x5145ed80f50462))) (q (q (w 0x1b144958af51036 0x145c427810513c2 0xd76088851c86b7 0xd6e429835b02d2) (w 0xd6c1b0c01910d9 0xd8e2ab886c86b7 0xdb4126c2770499 0x146c3c743658632)) (q (w 0x194012436786b6 0xb0407283290cf2 0x3a5c1ad878f06ce 0x19640d81110296) (w 0x9dc14d836d1065 0x1fc353881a86b7 0xde41ba812d06cf 0x1a3c6e1836f83ae)))))) (q (q (q (q (q (w 0x1e3c0828a250d8a 0x1c9a1c3c84f0a36 0x21421585670c7a 0x245c20e84170a9e) (w 0x41451286c112fe 0x213c1bd837706ea 0xd9a042c06510ba 0xbfc20e836783ae)) (q (w 0x1b14360868f12fe 0xe261bb8375144a 0x245c20e83670aa9 0xddc1ba86c112fe) (w 0x19c19a436786f6 0x214c256886905b2 0x19e25283730316 0x153c2b3896b10d9))) (q (q (w 0x1fc20e86b50dc2 0x12241bd837700ce 0x19e1ba837906ce 0x159c1ad8ca510d9) (w 0x1ad447186e10a9e 0x19c21584170d76 0x1e3c1c480fb0e9a 0x213c1c3884b010a)) (q (w 0x21741bd837706ea 0x206a033c11100ca 0x1a3c17d82b906aa 0xdd41bd85550dce) (w 0x217403387e503ba 0x934131408580ca 0x18fc43680850452 0x1f940ee85550dce)))) (q (q (q (w 0x21741bd837500ce 0x9f4393406780ca 0x16941b88a331066 0x18fc375886d04ee) (w 0xdd40ee85550dce 0xc44032885d06f6 0x145c427408580ce 0x26fc03f878f025a)) (q (w 0x8e41bc83751496 0x62e0d0861a825b 0x93611c8e1106e6 0x15fc06081850c31) (w 0x21a43a681a1049a 0xa6c4198319062e 0x8e4096ce11025a 0xc441b980850fca))) (q (q (w 0x62c3a6408580ce 0x20cc18c831710d2 0x173c2e4829b0b4e 0x62e033831106e6) (w 0x1d34705843710a5 0xc5c542841710d2 0x1c9c6aa89810632 0xa7423986e51066)) (q (w 0x153c148829b052e 0xdd42b3840d039a 0xc4417b837b06ee 0x73611c806510ba) (w 0x155417c81111449 0x10ac20b86b50dc2 0xdd41b381cd0316 0x2174033837b06ee))))) (q (q (q (q (w 0x10ac1b1418b80ca 0x2604375841704ee 0x155437386e50c7e 0x212c0c587e503ba) (w 0xdec1bb8375010a 0x20ca042c06510ba 0x61c3a68317031a 0x3704043878f0e4e)) (q (w 0x1b944c08377083a 0xdec3f281dd0aaa 0x21e032885d06ea 0x44407a82d31449) (w 0x1b0c043884b0a36 0x1f940ee85550dca 0x217417b837b06ea 0x212a032c06700ca))) (q (q (w 0x8a4032818b025a 0x19c1888373010a 0xdd451c40659036 0x145c425406786f6) (w 0xddc1ba8dc106a6 0x21b2042c9a113ce 0x90c115408784f2 0xdb41b58313062a)) (q (w 0x1b9c471863f0dd6 0x215c043885d00ce 0x20cc13f80010f6e 0x63f2806510c2) (w 0xdd454f8b2f0dcd 0xc64032886106f6 0x1e3c11e80e680cf 0x21407f82050c4e)))) (q (q (q (w 0x17042f085a110da 0x21a403288610c0a 0x75c05b8478810b 0x28440428567004a) (w 0x1a6c47d898f11d2 0x21741b686970d32 0x4434831900ce 0x194430883304fe)) (q (w 0x8cc19140018fca 0x15ec2e085a101fe 0x19e0a582210ace 0x444000801510d9) (w 0xdbc2aa40019036 0x1e3c1a986c1122e 0xdd428b884f0a36 0x21642e800106f6))) (q (q (w 0x1c9c1a9818f0f1d 0x231c20b88530872 0xddc1ba89810d86 0x214425806510c2) (w 0x55407940878222 0x1e3c04f80a30d2a 0x107435a899b06a6 0xdcc1bb86a700fe)) (q (w 0x214425800105ee 0x15540eb81111036 0xdd41bd80870dca 0xd34694407f90ba) (w 0x9e412f8c910f0e 0x2160a582dd0472 0x1fc00080651036 0x21a407881b48003)))))))) (q (q (q (q (q (w 0x12bc2568a250e9a 0x10d435a89ad1336 0xde41bb8375118e 0x19642780011002) (w 0x9ca03fc00f1095 0x1f5448d4087852e 0x14746188d550496 0x206c0ef816b0096)) (q (w 0x20041b9800f0b4a 0x4441b0886d0002 0x19400c8852816f 0x21b405b88610222) (w 0x1fc000880103be 0x640d80011002 0x24ac1b6824702e5 0x79c191406591c6))) (q (q (w 0x75460b407f861e 0x2c1c0837d0192 0x16c168400b8706 0x2bc205bc2ef003e) (w 0xe540f183f301ca 0x9b405b82090722 0x8640a585130222 0x5840f881f303ee)) (q (w 0x9b2064c005000e 0x3241088511016e 0x1c0fb82190296 0x1a205bc16103e6) (w 0x52c12d826d0566 0x383404740698556 0x9ac08a80230402 0x340698be90246)))) (q (q (q (w 0x6409b82ab00d2 0x305c08885310a26 0x5840fb82190296 0x3540b34069816e) (w 0x6ec0fa81a70542 0x2fa41bf83f3118a 0x326088804b15e2 0x34e6588c890ae1)) (q (w 0x3560b381971a69 0x7fc19985790bf9 0x18c069813b01aa 0x3451e813f0092) (w 0x6400180c90022 0x52c08885150a26 0x5c05b81f70432 0x460b0806903de))) (q (q (w 0x7c04085ad01b5 0x2df407f81e90606 0x1260a584050182 0x36c57e80b505b5) (w 0x11a4024825b0032 0xfcc104800d04da 0xea41e983d7075a 0x101409082810182)) (q (w 0x126008837d0296 0x145404981670005 0x11f404c8259002e 0x614075816d0566) (w 0x48407f81eb0596 0x804008837d080a 0x18e0a5804903fe 0xdc0dc83f1046d))))) (q (q (q (q (w 0x16e40e48d290b1a 0xeda034c37d0296 0x58c28983f3000a 0xe4400884050502) (w 0xeda040c14b0092 0x314c28981010222 0xe44008840501fe 0x204063814b0092)) (q (w 0x444034408180c6 0x101414080ff0102 0x52c02483910022 0x144c1f9404980c6) (w 0x10141408049001a 0x33aa024c0190296 0xfb406040638926 0x8da034c37d0752))) (q (q (w 0x4ec06d85110c1a 0x64008814b00c6 0x183c18682d080c7 0x1540038037006a) (w 0x33ac1db823700b6 0x2bf428882bd0412 0x18c008814b00f6 0xed40ba81c6800f)) (q (w 0x36c3878ceb044e 0x1a4092838f000e 0x64008837d0296 0xd6024820500de) (w 0xd41ca85130249 0x9cc57840358296 0x30b401b85c701ca 0x4441db8237000a)))) (w 0x87428983910022 0xd42c98019072a 0x1bc14b0092 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,123707944321180),(3,9187519003930566181064),(4,963884132261617799),(5,15503745211),(7,1695927),(8,15503990982),(9,8486434621845811880075),(10,139102583791803),(11,1581239),(12,2072801),(13,14362787926),(14,53337301812014360908795231627752177681),(15,134702188298408),(16,2039994),(17,16711999669),(18,15571148966),(19,626472924513706957667309093032),(20,15033811097),(21,62569069307998211073687698),(22,14161666199),(23,16376094867),(24,1135033562148757543),(25,623994323835375601400248918038),(26,15839584481),(27,15503990997),(28,1135043461982658740),(29,139102986379445),(30,6715326464903554187289),(31,1040445325121503367),(32,842266599411122319),(33,1425454),(34,12550840499),(35,76473745668175471400386712),(36,15503990954),(37,124259176767671),(38,708158225988695854670416125974),(39,102816686727303),(40,1103508914581086358),(41,8855473096552094556231),(43,8265105202213823848591),(44,9335174016365330169934),(45,134705275429037),(46,1135013214271430671),(47,34155954870290006558785615),(48,102816619356294),(50,130872677081342682534764566),(51,111230362932560310750289968),(53,873801144329281670),(54,1616840100485316630),(56,8523323605843847798919),(57,810745251450986638),(58,102816619552937),(59,36574175471427284128686105),(60,136902151053358),(61,16711958709),(62,8855365002463449587776),(63,9187320822454533054599),(65,31133418919791602167889937),(66,131956899012783),(67,1085463728806477966),(68,129661463581753731118129226),(69,886441239605589004601581772898),(70,1117024662070820966),(71,76171477301773115932065964),(74,34155954825249060334985233),(75,74962256293718160435232903),(77,15827743312240104103961),(79,1035927981598695563),(83,139104932741298),(84,1139547611030028465),(85,1523832),(86,36574175493948582075613232),(87,132506319429812),(88,100949475365900790123454481),(89,9150517408498885935224),(92,12550660235),(93,1017926778034184361),(94,102815746965651),(95,12550856874),(96,116561924391106),(97,8892204443023065866409),(98,1544801198480482329),(99,1135043461043077301),(101,6641625099887354978334),(102,1441254696840339512),(103,7600842272119907082263),(107,34155733468823776118898735),(109,1135043461043093714),(110,1843386),(112,16980582636),(113,15503417491),(116,26297162180454729956638734),(118,139104932790441),(119,1135043455740551257),(121,7158178969947227635846),(123,1139543212044296398),(126,1121528812863619241),(127,15839584426),(128,623993417178057513059625566343),(129,8892371092703496495273),(131,136903090692231),(133,4464503924087350050841),(135,9298240001318822731949),(136,215),(137,102266795728953),(139,7158160953350030549130),(140,16712114357),(141,130304208887976),(142,824246153117778006),(143,176485642805336),(144,127008157302978),(145,113261778665640),(146,129757540368588),(147,16980549813),(148,1139543211440177346),(151,16376414386),(154,100617461899414),(156,69520835506153645921394856),(158,1116998273187889209),(159,1017931175812309138),(160,9150296695278270079001),(163,16376283314),(164,8892371099300566302895),(165,1892579),(166,873801144060690566),(171,5030631862444421202007187568058398),(173,16443531443),(174,16980582645),(175,614090803558139187331616596134),(178,4169432588352093814832),(181,12550856877),(182,14295916691),(184,12359710381037968343054),(187,139102583742645),(189,197364417773582),(190,1085470326278955167),(193,9150625505335638876328),(194,16712114389),(200,8855256894083166822423),(201,1135039062660833455),(206,103367622153040725921095702),(207,12550824083),(208,1121515617918664857),(212,9187564043776003088578),(214,12618117929805699014681),(216,5030631862445970836599073125040158),(217,1139543212715163824),(219,1017927327051800746),(222,1121515066820493479),(223,124804368777350),(224,121510397894811),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(232,1040434330609311919),(233,16980582626),(236,74961665921324617764683932),(237,102816619479190),(239,12550856883),(240,136903292018869),(252,1121528812863496361),(253,8486322025807343861928),(254,101167351980179),(257,1121528813870252205),(259,12550774938),(260,134155586945236),(261,136903694672053),(262,1085484072456282306),(263,15168381141),(264,136905574072502),(270,1135039062996517066),(274,9298276030114566709431),(275,1135043460707287218),(280,53332152672281),(285,963876435680215094),(287,837765199746654346),(288,8486344548204064153774),(290,6899906536317224304774),(292,16913465539),(293,102816283877515),(295,134154512982199),(296,139104932921528),(297,136903292051637),(304,16980582620),(306,139104932790456),(307,139103724560565),(310,124259176693906),(316,16980582631),(317,9334989363281035919438),(321,136904701239465),(322,23878351220449002249248790),(323,7896048737845358248074),(324,1999043),(326,1099002566376079540),(330,8523359645636050100358),(332,139104597229739),(335,16376455378),(337,873801143792410758),(340,102816082624666),(342,76171182000697711633096730),(343,616559731316978837805251838086),(344,8892375602350840627376),(346,31435871654542306642878486),(347,9335174029561080193193),(349,102816619511962),(350,117659825176744),(351,1139547610090750164),(352,124259176767669),(353,102816485163155),(354,127007418826890),(355,12550856858),(356,16376414429),(358,100616455315603),(359,1040449175492542598),(361,963870386419859479),(362,9298240001318822969516),(363,16980476085),(364,136903694655641),(368,8486344547104082747565),(369,810744701695393960),(371,2454451366717455073229086317027350),(374,6899906536868456636566),(377,113811667730462),(378,1040427732599824519),(386,12550799535),(387,1135043460573347929),(398,6899893026069574566044),(399,206716307021912),(400,1139543210836000913),(403,1135024764042879065),(404,98967590600863),(407,842272097640358027),(408,12282405043),(413,842272098110136459),(414,1585320400987488281),(421,98967926169768),(422,98967590600871),(423,117660697477150),(430,15034073246),(431,10552551026186195820558),(434,11807055750379109621815),(450,11437787536557365993494),(463,7896048723000072126550),(475,963883583378350214),(487,1121530463137489065),(505,113263389532298),(509,8597191663976556691608),(510,101167352160422),(511,824254950418882710),(514,15168282794),(516,8855473083357954695207),(536,124257364730029),(541,102816082632846),(553,139104597336235),(564,117661972979858),(577,12618009843414642122777),(605,75264192533143952200892568),(610,3247018808627060531226),(617,9187564043773922443440),(635,8264983604474263158880),(637,124258706907275),(639,1288072926217814033),(734,932341341542989959),(777,16107970638),(782,97020761604567522381144119),(793,1585333595798208599),(794,9150666047630171045977),(796,3449143),(799,3547439),(801,102816686727334),(804,932341891634372743),(813,3547417),(814,75264635291046463315312792),(820,9150670557827942711496),(825,1121528811387101353),(832,4464634536726975143992),(839,3547447),(847,4169432579004432842800),(849,8560329705972183711912),(850,80273610948709),(851,102816082608270),(856,842269349196734606),(857,164713781428663573040849641862955673337890),(865,3514711),(867,13557440685),(869,3383643),(877,35364769950886800243834932),(881,96721223748140282277273656),(886,132506319446221),(895,1099001466326876243),(899,9187564022882530304145),(982,819735405792378934),(984,102264380407942),(988,1896081970556502072),(989,1288077325875011613),(997,139104395862223),(1002,1022417731398590602),(1009,1121530463808782505),(1011,16980541681),(1016,1139547610761855157),(1018,102816753819818),(1068,8855401009271242760281),(1073,72846488431799447537066040),(1125,108202661326189092844003375),(1126,3383655),(1127,3383583),(1129,2398328957551734112278),(1131,9150621011627119288416),(1134,11678245017),(1137,3547457),(1139,15975722638825163579417),(1140,3449209),(1144,299616552525258935523852427281),(1145,96722330359095831046922296),(1158,3088695),(1159,3579060207452397428761),(1161,3088743),(1162,102816082665619),(1163,3481959),(1165,100617260703894),(1166,3579064711049407315990),(1173,3547423),(1183,1441214007528063023),(1197,1085495065290580110),(1210,138550546104488),(1211,7084369463005371957271),(1212,3514721),(1215,3481935),(1218,1116998272919207993),(1220,138548264124550),(1223,3383607),(1224,34154552728568326877552662),(1226,2810167),(1227,1085474175374975149),(1232,3383639),(1234,3209985700644520189978),(1236,1292563332980850710),(1237,436897544447172630),(1241,1139547061072363632),(1242,3579064714900986707990),(1244,3514655),(1246,9150593972441799458873),(1261,102816149790886),(1271,12618117929806504124441),(1273,1085494517078286505),(1287,132505715417264),(1288,3481969),(1292,1441187618644942865),(1297,102816753819802),(1300,10551893420373029634070),(1301,1693488165703065656),(1303,616564265157791339876579729574),(1314,1117015867253014617),(1317,102816149790862),(1323,1116999922856960055),(1336,1085494517749383337),(1337,1085494518957596873),(1341,1116998273120706712),(1342,13872496542762007986201),(1351,873804443132747949),(1355,1585320401323089945),(1357,136905573990569),(1359,13208413754460270772294),(1385,3579064711052628934726),(1386,2066283061724846440470),(1390,4169401058206027432006),(1394,111225344855148633803726895),(1396,623996742240588306150480822446),(1402,1288077325875011610),(1405,116010826260627),(1406,1121523315976634537),(1410,1040455772629491847),(1414,9187577558973266985127),(1421,11437373169657520111641),(1432,1661890389269217327),(1433,102265252945936),(1434,3247018815222519644185),(1443,12618009843415447429145),(1452,8486466157489234174016),(1453,1121523865061089449),(1457,134702725243034),(1468,1585329197751664719),(1470,127008761258150),(1471,16980517084),(1483,1288059732078338073),(1486,18777373889419200718953653516160606242),(1503,1008889887535603799),(1505,1116992773347090489),(1507,102816284008602),(1511,571996609764109550677863374870),(1517,12550791322),(1520,119311374639250),(1522,9335169526511208620205),(1524,124258639757450),(1536,571996609764109550677930729494),(1550,2066283055127776673814),(1575,12617969311018801094687),(1591,56523923687580202316316702),(1596,824256600088977543),(1602,101716571013289),(1609,139103388950701),(1620,124258371461295),(1622,138553498763357),(1623,102816753770665),(1626,1040445325188653191),(1633,1022419930287661190),(1646,136902151110825),(1649,1117015867252736089),(1651,121509793718447),(1653,7896161342680993431751),(1656,106115221545133),(1663,134702725243055),(1666,1008925627905581208),(1675,114912791191690),(1680,1135033563759697991),(1686,1135043460975173737),(1697,711654513434615946),(1710,136902151102633),(1734,1040437629345456297),(1751,1008905284121591904),(1796,1121530463808970936),(1808,963885233048445062),(1818,36574175471427284128694297),(1829,9187442420744721891414),(1847,102816216883354),(1860,12550815919),(1864,1121528812326625449),(1867,132506319282349),(1874,1139524517728985244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083882 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c06d811119d5 0x1e01b80190022 0x9b4025800d047d 0x84c135801f0d46) (w 0xeb410e82b10412 0x52c1c78b7d07ae 0x164c00c801106fa 0xdc024803504aa)) (q (w 0x342898006801b 0x360f28086800f 0x22a008c00f06b9 0x184c45d809102f6) (w 0x2ba40a3401f8032 0x7c334839108d2 0x164400c85310f4a 0x1c088804b0a66))) (q (q (w 0x77c00781450022 0x10c119824500fe 0x54c0a880bf0472 0xc5c142401f829e) (w 0x2864095801c806b 0x22ac39e81af04fa 0x3c44080171092 0x76000889d0f02)) (q (w 0xde0ee805d04d1 0x8c0db822f05c5 0x302024c2830296 0x15ec012405582da) (w 0x64c0ad835480bb 0x6a407e40638472 0x3ca034c5810a62 0xc14010406f82fe)))) (q (q (q (w 0x18c010407f8052 0xa5c10f82b70c2e 0xd1c014828300fe 0x68c0cb800280c7) (w 0x158a031c0630a2a 0x15ec19b81e9145e 0x2c40cd873c80ff 0x13445d866112fe)) (q (w 0x224444080f900d2 0x1d8c3d288b510de 0x144c00c80630042 0x145400180070222) (w 0x22ec04a8816809b 0x184c034c8b50e7a 0x35740218e910032 0x13400b81a50036))) (q (q (w 0x1360888531000e 0x283c339838d09b1 0x2202040c2a703f2 0x8c444e406980d2) (w 0x146c1a780878ec6 0x84c152805d00d2 0x20400b801b19ba 0x1a60888063009a)) (q (w 0xd0c03480a906e1 0x444031804d0102 0x83c15f406980f2 0x11fc13040798222) (w 0x232c13d408181da 0x1e7c345851b122e 0x20440c8823105fe 0x1d7444b88af0812))))) (q (q (q (q (w 0x117415c80a68117 0x26844c7848b05fa 0x1d6c46580ce8127 0x24c16980fb0a36) (w 0x233412e81110036 0x8c41798804812b 0x254404874715ca 0x24fc34b869b1422)) (q (w 0x44400d80e10b42 0x146c03e8528812b 0x8c4049878d0d9e 0x20ec3a589770ffe) (w 0x6c299808b012a 0x114c642407d8222 0xc4419b807d0086 0x13641ed83df04a2))) (q (q (w 0x4a409082b70102 0x1294682828900f2 0x18c08880ed02ba 0xca03ec069009a) (w 0x10c3b1881701f6 0x1f400d8021195e 0x1844144812100d2 0x444031804d1a0a)) (q (w 0xc458d88168067 0x9bc02180818ec6 0x48401985cb0b22 0x18c0268d050422) (w 0xc4403e81110036 0xa2410d82150446 0x22ea019c98f0c22 0x1f8c1e582e5173a)))) (q (q (q (w 0x13c421581330262 0x3ec1b4836d09e6 0x1d8c42485250a52 0x43ed88ab113a) (w 0x44400d804d00c6 0x205c188806900fa 0xcc34b86550d9e 0xce252807d0c22)) (q (w 0x21bc0888d050241 0x1a6031804d00fa 0x1cf421a87071175 0x22046908083121e) (w 0x22d411887a50a36 0x21bc3b180fb00d2 0x6c0198817113a 0x1f402680630222))) (q (q (w 0x139c56e4033894a 0x904010405f80be 0x22ec2c084d30186 0x146c4408d2100be) (w 0xcdc25282310f4a 0x21bc026889d0066 0x224445a80630ec6 0xa1a034c07d0222)) (q (w 0xaba045c1df0496 0x146c083830901b2 0x1fc1e781e900a2 0x341403e886f00d2) (w 0xcdc0888063009a 0x44404540338066 0x190c010405183fa 0xcc0e48337037a)))))) (q (q (q (q (q (w 0x243c02e8d2080d3 0x186c215820d042a 0x2a6c0c2858101fa 0x52c57e405d90de) (w 0x22ec21a890f1a42 0x1e9428d888100ba 0x22743b18817010e 0xcc03481110036)) (q (w 0xce031804d00fa 0x34b418c861d0199 0x22ec44e8849102e 0x13cc27886da809b) (w 0x2654241405d8002 0xbdc0958d210102 0x2624080812480c7 0x22ec05c8e97015e))) (q (q (w 0x20c413682b91322 0x1a60a5889101f6 0x1a4071819f06ad 0x146c031814b0582) (w 0x224404387a51062 0x18e18b812b0a3e 0x1a64608385044d 0x15e411984050181)) (q (w 0x8443518123030a 0x26a03ec14b0066 0x1a45e7868d073a 0x52c160807d1182) (w 0x3ec17b883110de 0x1e94193851b04ba 0x4ac28f8891010e 0x14cc1258be880ff)))) (q (q (q (w 0xc0446582290572 0x18fc3478917006e 0xc424186c50d82 0x220403f88b51a42) (w 0x1e9403188490a36 0x20c4095851f010e 0xde44880fb05ee 0x10c402d87fb113a)) (q (w 0x1a4019821112ea 0x3ec17b88310582 0x28c037405b9122 0x15540eb86a700c7) (w 0x348424186c1122e 0x1e94021851b013e 0x22444378231006e 0x1a645a82f71062))) (q (q (w 0x664424831700c9 0x15543c0873d03ae 0x24ac48b8b9709fe 0xab2037c6c50d82) (w 0x25d409c8291051e 0x139c46082530066 0x123c0d6845d09d2 0x3ec17b883100de)) (q (w 0x1be6908881116a 0x1b9c424892b06bd 0xc404888cb006a 0x1e94440806f0ff6) (w 0x1a444e85150a26 0x3ec17b805b0a66 0x1fea018c8b51122 0x1e94440806f1196))))) (q (q (q (q (w 0x1a2c28a8513122e 0x1a445a8031113a 0x44444885330296 0x10ec21280ba8063) (w 0xb046548431057a 0x13a424740358222 0x1e944408d211452 0x227428a8513000e)) (q (w 0x1b0c01a87fb006e 0xc402d868d1372 0x20c4088889101f6 0x107427380e8800f) (w 0x4ba018c09102e2 0x75c0a580251456 0x23a417e82ff0572 0x70401d40258c72))) (q (q (w 0x49c198830b028e 0xee07b8b7e806f 0x12b4055817917b5 0xa7a02dc5190036) (w 0xca2034c0c7024e 0x52c0118149021e 0x1be019851b04f2 0x4e412b80e11139)) (q (w 0x1bc28d80330652 0x1bfc036407f8a2a 0x159c07d82eb0a9e 0x12ec3aa85330c32) (w 0x202416c807b0232 0xcc28c801b0a2a 0x1bc44a83a300fe 0x1b628c801b0a2a)))) (q (q (q (w 0x1784673861f060d 0x233438286051046 0x225444d88d7153e 0x14540c38ce280f7) (w 0xd4411407f8a32 0x8e441140818a2a 0x19a431a408b8a2a 0x345c1f9838f00f6)) (q (w 0x1ee28d85150a32 0xe8c03d808b0b35 0x2b203dc515112a 0xc1c2d286350516) (w 0x22541d1807b0b42 0x204299814b013e 0x226c4de807f0e5e 0x16c41d84a500da))) (q (q (w 0x16e28c801b0a2a 0x159c036c0330975 0xc5c44a83a3056a 0x20243aa80fb1076) (w 0x1ee28c801b0a2a 0x15cc44b80670155 0x19c18b8b3080cf 0x12ec2b9889704fe)) (q (w 0x20ec3aa807b0066 0x2efc02184a51012 0x16c46e8ce30036 0x1d8a033c5190a2a) (w 0x10d40b284ef04c2 0x1fc4013407b84fe 0x1d8c0ae81d30b4a 0x1ec42c85810156))))))) (q (q (q (q (q (q (w 0x338c5df84a50ace 0x146400d84af0a2a 0x19c257874b00da 0x16c02188dd19c6) (w 0x146400d8515094a 0x16428d888080b7 0x12b428d887f0a36 0x146c252805b10e6)) (q (w 0x16628c801b0a2a 0x124117825701fd 0x2d6c10c86428093 0x2434303405b866e) (w 0x1b60f782cc80cf 0x181c29282df00b9 0x233c1e088e90d9e 0x131448e89a50cbe))) (q (q (w 0x17203dc10515ea 0x182c29282df0792 0x233c47486cf0c0e 0x5bc48e8ad50cbe) (w 0x20600086b280ff 0x2082000c00105cd 0x444160408b873e 0xe28a80028123)) (q (w 0xa62049c1110529 0x2bec5f040958222 0x26610581e1065a 0x1174288810b1121) (w 0xcac1788763028e 0x23040ef816b12ea 0xb1c0a281db042a 0x444448409b9062)))) (q (q (q (w 0x51c22e8b35013f 0xcac178876301de 0x25d2053c83103be 0x85405380a982d6) (w 0x20c4163814503b6 0x29ec0c3801c814f 0x10c0a78311002e 0xb1c0aa898903da)) (q (w 0x760ed81df0496 0x9a427684150aa9 0x220431f86cb119a 0x117400786d90d9e) (w 0x8a407781470a4a 0x25d43fa832b05e2 0x26240f68043003a 0x92c0aa814f195a))) (q (q (w 0x52c45a80a70f4a 0x75c112853303be 0xb1c0a281db042a 0xc200ec51f1062) (w 0x224404d8d2101e2 0x3c440811106ba 0x5a441882250296 0xc474480428063)) (q (w 0x2272018c83103be 0x92c3ea801d0a2a 0x77c11280310f4a 0x184185401d9062) (w 0x2a2018c1df009e 0xc400e832d066e 0xc60cb8002803b 0x5c163801f0005))))) (q (q (q (q (w 0x14c0d6400381ba 0x324c087401f8eba 0x14e0398272809f 0x9cc13a821b0695) (w 0x10ac4bc833c80c3 0x4440ae8ce280e7 0x26e0888755064e 0x29e088802119c5)) (q (w 0x2a6196811b017d 0x9c51181c104a5 0xb2408886210152 0x2a6c31180a70153) (w 0xc9c04d84a50c32 0x26e0888ce30eaa 0x2084103808b1d49 0x574054408b8222))) (q (q (w 0x16c056c26104ca 0xc9c088801b1042 0x12bc08884a519c6 0x2b444e405b8136) (w 0x338c2528033014e 0x186202dc11100b6 0x27a04dca2316c6 0x1c40b40a78032)) (q (w 0xc058c019015f 0x643b1805b016b 0x1cc34e405b80b6 0x1ce2d2836510c6) (w 0xd3205bc03706a1 0x76c163891b006e 0x2244125816b023a 0x44441081df0022)))) (q (q (q (w 0x16b411a80fe806f 0x99c1678093069a 0x2062002c0050222 0x24e0558017064a) (w 0x25c021806d0f61 0xb14415811701ae 0x207c0a580050076 0x138456940058a36)) (q (w 0x14cc040c42b0102 0x20ac2d2803b10c6 0x1441483a31c6a 0x207c3d78825103a) (w 0x5c04988190a36 0x16c00880ab006e 0x246c05b40059062 0x92c3ea8051058e))) (q (q (w 0x44402581df002e 0x1400ec01d006f 0x1f2c43140058022 0x93a028c3250b4a) (w 0x27bc53e85e108ba 0x77c47386c50e1a 0x4fc0c14093864a 0x52c28d811100da)) (q (w 0x57c28d81110206 0x7bc28d81110296 0x24c00e879680db 0x226c08888831046) (w 0x1600280171076 0x44400d82310f15 0x94368401d800a 0x20ac03b8b791052)))))) (q (q (q (q (q (w 0x20c43fe807301f6 0x2ac00e851b103e 0x1400d805b1786 0x8c41a7401d8222) (w 0x52c60040258222 0x6741ce882900ef 0x31418d80fb0906 0x1ff4012851b103e)) (q (w 0x16c00e80ab1032 0x7608880050036 0x172012c14b0075 0xc7c53e82e90796) (w 0x1c1409881330a4a 0x1b144d0865b0d9e 0x17607d8483136a 0x10c04e80cb1495))) (q (q (w 0x1dc11881570362 0x1442418177073a 0x50401e8007018a 0x6c02d835d05a6) (w 0x145e1801d0222 0x10c06b88b8807b 0x14643f80350076 0x22e44d982d70641)) (q (w 0x243c02f873b0856 0x52c45983a30106 0x21fc07d88c100a2 0x146088801b102a) (w 0xec02180d71021 0x218a041c805006a 0x38d440885a50102 0x14cc0a5880f0746)))) (q (q (q (w 0x202c40288170106 0x206088801b0f56 0xa2404a86e30085 0x15042f0800111c6) (w 0x2a5c340801f0db2 0x1cc1ce84dd00ee 0x314003805d168e 0x44400d808101f6)) (q (w 0xf428d805100b6 0x145e1801d00b6 0x1e3400a87a48003 0x444002801b0462) (w 0x2302003c001003a 0x1ffa00fc847002a 0x54690403d8476 0x1741ce807716b2))) (q (q (w 0x6c01e80fb0636 0x7c003851b0222 0x16c002801d0002 0x15343dc40018222) (w 0x1e5c57a8c1d0cbe 0x22541d188730a36 0x122c1ce84e900ee 0x3ec18d80c5035a)) (q (w 0x16c000889b1012 0x608880050036 0x145406e80930f49 0x2c400c80171092) (w 0x405380191182 0x16004806a8003 0x25417e85e100cd 0x5141ab83590572))))) (q (q (q (q (w 0x143a3898500fe 0x1d843a787570e92 0x16c4d5873f0222 0x1600087630002) (w 0x14088800f05a5 0x1d0408887550a3a 0x643b140058002 0x160008005000f)) (q (w 0x400280370e91 0x10a007c0010ec6 0x1d7406b8749010a 0x1d5402d814b0076) (w 0x146c3a8874b0a2a 0x3c4c28001000a 0xd9408f88628033 0xe8c02f875d0b4a))) (q (q (w 0x1d8402d80190eb6 0x14543aa81110ea6 0x1428d87510e96 0x3c4c280010e8e) (w 0x1d22002c0010ec6 0x40888005002a 0x1dd2000c0010ec6 0x14744d5810700d6)) (q (w 0x402d80a71106 0x2144410801b02d2 0x22c04f40058222 0x29c0b4851d020e) (w 0x14078830b1c96 0x6c000882103be 0x5a400840058222 0x660888098801f)))) (q (q (q (w 0x185a001c003001d 0x26c511847707f6 0x94c22e8b35028a 0x46402d81110042) (w 0x3e00280b50002 0x4088815d008d 0x3c1a48005010e 0x2d400080330006)) (q (w 0x1940eb82fe8007 0x19740548020800b 0x4088815d04c2 0xaf40b58020801f) (w 0x401981110032 0x444058851c8033 0x145400780ae803b 0x40198019003a))) (q (q (w 0x144c00787a48033 0x6428d80010066 0x1bc03e40038006 0x146c010800b0046) (w 0x8400a80ae8017 0x44400180170002 0xcc00787628007 0xc00380030002)) (q (w 0xe0a882c28003 0xb82003c33903a1 0x654000400f8522 0x760d180008033) (w 0x40f7832b07f9 0xcfc08c8e08803f 0x10844ad40238002 0x71a01bc2030ae6)))))))) (q (q (q (q (q (q (w 0x1bb45828a7300aa 0xf60a5806909f6 0x27ca002c68f0009 0x18ca021c00d084e) (w 0x1b1436c8c4f09be 0x2914082807b000a 0x2064412882f027a 0x401488230ffa)) (q (w 0x1600881111042 0x44401180370579 0x8400240118066 0x5c0ec40058f16) (w 0x40ca8111000a 0x92002c021000a 0x8e41880050a36 0x9609382c90c45))) (q (q (w 0x23c16a838f076d 0x4440a58071004a 0x4014801f039e 0x8e01180050a36) (w 0x60c03881e5059d 0x146c011806d0222 0x8e0008029000a 0xde000810d0269)) (q (w 0x11e41881270fcd 0xca41c182970365 0x20c45f2803b0b4a 0x1400080290a36) (w 0x2a7a01dc0470046 0x15a41d1860b1226 0x207c414882b0226 0x20c2023c8190156)))) (q (q (q (w 0x20840238533004a 0xec08880230a36 0x96002803700b2 0x2a7c1f380890dc9) (w 0x16b41d185330b36 0x20a4415804f045e 0x401480ab103e 0x1428d81111042)) (q (w 0xca4411803b0046 0x4014810d07fe 0x2cca01bc025000a 0x2ac414882b11e2) (w 0xa342f080011032 0xec02c80470a66 0x2084002851b0046 0x208c01280370222))) (q (q (w 0x1400081891062 0x28412240058042 0x76c03083550212 0x7c0ef80090c86) (w 0x26000811103de 0x9c200fc11102ed 0xc7411682910082 0xf200fc043003e)) (q (w 0x141ae801f0492 0xc72010c0010052 0x7c1248021132e 0x1400080290086) (w 0x15c029401f86ba 0x8600080290222 0xa4002801f0109 0x52c048401f8002))))) (q (q (q (q (w 0x295c03d4023800a 0x1a943d684ad028a 0xaa44cb891518de 0x8b4148803f0166) (w 0x10c011832f057a 0x141ae80090036 0x7c08880010052 0x140008029010a)) (q (w 0x4440be82bc803f 0x960008029000a 0x27cc53880a31c41 0x36012800d052e) (w 0x401481110046 0x2f2012c01f0a36 0x8b417a81c502aa 0x152c088808d057a))) (q (q (w 0x52c0af40378676 0x94011803703ca 0x1400080290222 0xaa200fc01f0a36) (w 0x44400640258396 0x3628d80010052 0xb6408c802f17c1 0x7c002811104a6)) (q (w 0x9c03c402f8002 0x9e01980ad02ba 0xaf40d580570d61 0x140148111005e) (w 0x2c00f80330002 0x14014801f000e 0x2f8416c402f8002 0x408882530006)))) (q (q (q (w 0xd7400880848007 0x7c00280010052 0xcc01782a9029e 0x140008029003e) (w 0x56417680128023 0x2f1c0a380df005a 0x72c0e7804519fe 0x8b405f401f8002)) (q (w 0x39bc48a8158805b 0x8b4016801303f6 0xbe00f8111057a 0xbc11c80410875) (w 0x14000802906ba 0x2f1a01ec0110077 0x6fa020c04502f2 0x77c63c82bb02aa))) (q (q (w 0x11e00081110096 0x11c0fd81791cdd 0xcec08882bd045a 0x18c21d40478082) (w 0x12e19d80350706 0x4401e8041008e 0xf60008029000a 0x4014802f06b9)) (q (w 0x114744402f800a 0x56c310804c808b 0x8b40598355001e 0x14008802d0036) (w 0xd408880010052 0xd7401681fb04ae 0x11408882bd045a 0x401480050022)))))) (q (q (q (q (q (w 0x110434f88488037 0xa3c13b88bb0e7a 0xac5868311004e 0x18542b3800f122a) (w 0x7ec36383ed0342 0x56c1c1835d005a 0x44415e822d06aa 0x40148011008a)) (q (w 0x1401a801b000a 0x3ca007c0010052 0xe0c21d80a51986 0x6e03a8013006a) (w 0x4401e835d001e 0x6040008029000a 0x26f2007c001007a 0x20ec11686e30092))) (q (q (w 0xa4002800910aa 0x225a008c00f0002 0x10c4de802111e6 0x4418e803303ca) (w 0x1eec46786970046 0x20ec08888830eee 0xd7400488090f2e 0x3c0008029000a)) (q (w 0x32d413b88d28023 0xc1518145137a 0x41442a883b004a 0x141ae80091012) (w 0x44444180010052 0xe008800f0f2e 0x36bc27b822d007d 0x401480030552)))) (q (q (q (w 0x441ae800f000a 0xc02180848007 0xd7400280010052 0x2bd2004c03b0007) (w 0x75c15c81051352 0xb42de83551012 0x36bc0a284f7045a 0x220c3cb835d0552)) (q (w 0xa400280450222 0xc004801b0002 0x14000802906ba 0x3401b4003801e) (w 0x1400080290046 0x1c00540098006 0x1400080290012 0x3404240078006))) (q (q (w 0x401480070396 0x140238003000a 0x1e00180010052 0xa400280410095) (w 0xe00380030002 0x33c454783450491 0x1e08880150002 0x1c0118d8d0579)) (q (w 0x1400180010052 0xe40a140078222 0x37c0688217028e 0x5345e389db1a86) (w 0xa4c12486490386 0xbc00f80330682 0x5c1ae80070026 0xc00c8111002a))))) (q (w 0x6240008029000a 0x2001c0010006 0xa000c0030062 0x1003a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h94 h95 h109 h117 h119 h123 h125 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4036,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z3091⟩,⟨⟨Z302,(R Z4113 u62 62),Z302,Z302⟩,Z1192,(R u98 Z2157 98),Z3559⟩,⟨Z528,(R (R Z1367 u31 31) u59 59),Z2370,Z3849⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1694 65) 98),Z2691,(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4054 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),(R u111 Z1993 111),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z342,Z4146,Z342,Z342⟩,Z1223,(R u111 Z2214 111),Z3620⟩,⟨Z559,Z1411,Z2446,Z3901⟩,⟨(R u80 Z821 80),Z1754,Z2753,(R Z3978 u57 57)⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,Z1076,Z2031,Z3341⟩,⟨⟨(R u80 Z399 80),(R Z4167 u62 62),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1265,Z2249,Z3721⟩,⟨(R u80 Z610 80),Z1437,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R (R Z2881 u55 55) u64 64),Z3995⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4095,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1150 u31 31),(R u45 Z2077 45),Z3464⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),(R u61 (R u45 Z2284 45) 61),Z3787⟩,⟨(R u80 Z698 80),Z1514,(R Z2643 u119 119),Z3938⟩,⟨Z948,(R u98 Z1840 98),Z2965,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u98 Z1942 98),(R Z3095 u59 59)⟩,⟨⟨Z314,Z4118,Z314,Z314⟩,Z1200,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R Z2376 u109 109),Z3861⟩,⟨(R u80 Z809 80),(R u98 Z1730 98),Z2696,Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4059 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R Z2007 u119 119),Z3317⟩,⟨⟨Z347,Z4150,Z347,Z347⟩,Z1227,Z2227,Z3637⟩,⟨Z564,Z1421,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3905⟩,⟨(R u80 Z826 80),Z1778,(R u117 Z2783 117),Z3982⟩⟩,⟨⟨⟨Z186,(R Z4078 u62 62),Z186,Z186⟩,(R u18 Z1089 18),Z2047,Z3359⟩,⟨(R u1 Z417 1),Z1273,Z2257,Z3729⟩,⟨Z620,Z1441,(R u98 (R u82 Z2587 82) 98),(R Z3924 u29 29)⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2112 u109 109),Z3489⟩,⟨Z498,(R u18 Z1308 18),(R u61 (R u45 Z2295 45) 61),Z3794⟩,⟨Z724,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2652,Z3943⟩,⟨Z952,(R u45 Z1854 45),Z2995,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4046,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z986 18),(R u98 Z1950 98),Z3113⟩,⟨⟨Z320,(R Z4123 u62 62),Z320,Z320⟩,Z1212,(R u111 Z2197 111),Z3582⟩,⟨Z546,Z1394,(R u127 (R u111 Z2414 111) 127),Z3868⟩,⟨(R u80 Z813 80),(R u98 Z1736 98),(R u117 Z2733 117),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4064 u29 29) u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z2016,Z3324⟩,⟨⟨Z353,(R Z4155 u57 57),Z353,Z353⟩,Z1231,Z2231,Z3644⟩,⟨(R Z588 u16 16),Z1426,(R u111 (R u80 Z2470 80) 111),Z3910⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,Z2793,(R Z3986 u29 29)⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,(R u82 Z1103 82),Z2056,Z3399⟩,⟨(R u65 Z437 65),Z1282,Z2265,Z3760⟩,⟨Z650,Z1446,(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),Z2946,Z4010⟩⟩,⟨⟨⟨Z244,Z4103,Z244,Z244⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3498⟩,⟨Z512,(R u82 Z1329 82),(R u45 Z2330 45),Z3823⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2670,Z3948⟩,⟨Z962,(R u117 Z1894 117),Z3003,Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4050 u29 29),Z88,Z88⟩,(R u82 Z1000 82),(R (R Z1982 u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z333,(R Z4138 u57 57),Z333,Z333⟩,Z1216,(R u111 Z2203 111),Z3616⟩,⟨Z554,Z1401,(R u127 (R u111 Z2427 111) 127),Z3897⟩,⟨(R u80 Z817 80),(R u98 Z1742 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3973⟩⟩,⟨⟨⟨Z139,Z4068,Z139,Z139⟩,(R u117 Z1064 117),Z2021,Z3333⟩,⟨⟨(R Z378 u16 16),Z4163,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1235,Z2240,Z3686⟩,⟨(R u80 Z598 80),Z1430,Z2538,(R Z3915 u57 57)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1795,Z2805,Z3991⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4089,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),Z2062,Z3437⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),Z2271,Z3764⟩,⟨(R Z666 u109 109),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2630,Z3933⟩,⟨Z922,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨Z288,Z4108,Z288,Z288⟩,Z1184,(R u98 Z2148 98),Z3539⟩,⟨Z519,Z1349,Z2344,Z3830⟩,⟨(R u111 (R u80 Z754 80) 111),(R u34 (R u1 Z1668 1) 34),Z2681,Z3954⟩,⟨Z966,(R u34 Z1912 34),Z3015,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4037,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z308,Z4115,Z308,Z308⟩,Z1196,(R u98 Z2160 98),Z3560⟩,⟨Z529,Z1369,Z2371,Z3854⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1695 65) 98),Z2692,Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u111 Z1995 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z343,(R Z4147 u57 57),Z343,Z343⟩,Z1224,(R Z2220 u123 123),Z3632⟩,⟨Z560,Z1412,(R (R Z2456 u47 47) u64 64),(R Z3902 u29 29)⟩,⟨(R u80 Z822 80),Z1763,(R (R Z2778 u53 53) u62 62),Z3979⟩⟩,⟨⟨⟨Z176,Z4075,Z176,Z176⟩,(R u18 Z1081 18),Z2040,Z3351⟩,⟨Z402,Z1267,Z2252,Z3722⟩,⟨Z615,Z1438,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),(R (R Z2883 u55 55) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4096,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2093,Z3465⟩,⟨Z455,(R u18 Z1303 18),(R u45 Z2285 45),Z3789⟩,⟨(R u80 Z701 80),(R (R Z1525 u29 29) u62 62),(R (R Z2645 u119 119) u123 123),(R Z3939 u62 62)⟩,⟨Z949,(R u98 Z1841 98),(R (R Z2990 u57 57) u62 62),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z315,Z4120,Z315,Z315⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3577⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),(R Z2377 u109 109),Z3862⟩,⟨(R u80 Z810 80),(R u98 Z1731 98),Z2697,(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4061 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1048 u29 29) u53 53),Z2011,Z3318⟩,⟨⟨Z348,(R Z4151 u62 62),Z348,Z348⟩,Z1228,Z2228,Z3639⟩,⟨Z565,Z1423,(R u111 Z2462 111),Z3906⟩,⟨(R u80 Z827 80),Z1779,(R u117 Z2787 117),Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4079,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1093 18),Z2051,Z3378⟩,⟨(R u1 Z423 1),Z1274,Z2258,Z3733⟩,⟨(R u45 Z622 45),Z1443,Z2594,Z3925⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4100,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R Z2115 u109 109),Z3493⟩,⟨Z501,(R u82 Z1316 82),(R u61 (R u45 Z2296 45) 61),Z3813⟩,⟨Z735,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2655,Z3944⟩,⟨Z953,(R u45 Z1867 45),Z2997,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4047 u57 57),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1958,Z3117⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,Z1213,Z2198,Z3602⟩,⟨Z547,Z1395,(R u127 (R u111 Z2416 111) 127),Z3881⟩,⟨(R u80 Z814 80),(R u98 Z1737 98),(R u117 Z2736 117),Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1058 117),Z2017,Z3325⟩,⟨⟨Z360,Z4156,Z360,Z360⟩,Z1232,Z2233,Z3680⟩,⟨(R Z590 u16 16),Z1427,Z2488,Z3911⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2794,Z3987⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4085,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1108 82),Z2058,Z3412⟩,⟨(R u65 Z440 65),Z1285,Z2266,Z3761⟩,⟨Z652,Z1490,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2947,(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4105,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3500⟩,⟨Z513,(R u82 Z1334 82),(R u45 Z2331 45),Z3826⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1659,Z2678,Z3949⟩,⟨Z963,(R Z1900 u109 109),Z3004,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4051 u29 29),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1007 82),(R (R Z1983 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,Z1217,(R u111 Z2207 111),Z3617⟩,⟨Z555,Z1404,(R u127 (R u111 Z2428 111) 127),Z3898⟩,⟨(R u80 Z818 80),(R u98 (R Z1745 u66 66) 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3974⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,(R u117 Z1065 117),Z2025,Z3335⟩,⟨⟨(R u80 Z388 80),(R Z4164 u62 62),(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1260 u29 29) u57 57),Z2241,Z3688⟩,⟨(R u80 Z603 80),Z1432,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),Z1796,Z2859,Z3992⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4090,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1126 u94 94),Z2063,Z3439⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),Z2275,Z3765⟩,⟨(R Z670 u109 109),(R (R Z1498 u94 94) u125 125),Z2636,Z3934⟩,⟨Z934,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4110,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1187,(R u98 Z2151 98),Z3540⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),Z2367,Z3831⟩,⟨(R u111 (R u80 Z757 80) 111),(R u34 (R u1 Z1669 1) 34),Z2682,Z3957⟩,⟨Z967,(R u34 Z1916 34),Z3016,(R Z4033 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z309,Z4116,Z309,Z309⟩,Z1197,(R u98 Z2163 98),Z3561⟩,⟨Z531,Z1370,Z2374,Z3858⟩,⟨(R u80 Z806 80),(R u34 Z1723 34),Z2693,Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4057 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),(R u111 Z1999 111),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z345,(R Z4148 u57 57),Z345,Z345⟩,Z1225,Z2223,Z3633⟩,⟨Z561,Z1413,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3903⟩,⟨(R u80 Z823 80),Z1766,(R u117 Z2781 117),(R Z3980 u62 62)⟩⟩,⟨⟨⟨Z177,(R Z4076 u57 57),Z177,Z177⟩,(R u18 Z1082 18),Z2041,Z3352⟩,⟨(R u1 Z414 1),Z1268,Z2253,Z3724⟩,⟨Z618,Z1439,(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨(R u82 Z902 82),(R u34 Z1803 34),(R (R Z2884 u55 55) u64 64),Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4097 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2100,Z3467⟩,⟨(R Z484 u2 2),(R u18 Z1305 18),(R u61 (R u45 Z2286 45) 61),Z3791⟩,⟨(R u80 Z710 80),Z1606,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z950,Z1850,Z2992,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),(R u98 Z1948 98),Z3111⟩,⟨⟨Z317,(R Z4121 u57 57),Z317,Z317⟩,Z1210,(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R Z2378 u109 109),Z3864⟩,⟨(R u80 Z811 80),(R u98 Z1732 98),Z2699,Z3966⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4062 u29 29) u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,Z2013,Z3319⟩,⟨⟨Z350,(R Z4152 u62 62),Z350,Z350⟩,Z1229,Z2229,Z3641⟩,⟨Z574,Z1424,(R u111 (R u80 Z2465 80) 111),Z3907⟩,⟨(R u80 Z828 80),Z1780,(R u117 Z2788 117),Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4080,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2053,Z3395⟩,⟨(R u1 Z426 1),Z1277,Z2259,Z3756⟩,⟨(R u45 Z633 45),Z1444,Z2604,Z3926⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4101 u62 62),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1161,Z2117,Z3495⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R (R u45 Z2298 45) u47 47),Z3816⟩,⟨(R (R Z746 u16 16) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2664,(R Z3945 u29 29)⟩,⟨Z960,(R u117 Z1881 117),Z2998,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),Z1971,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z330,Z4135,Z330,Z330⟩,Z1214,Z2200,Z3613⟩,⟨Z548,Z1399,(R u127 (R u111 Z2418 111) 127),Z3895⟩,⟨(R u80 Z815 80),(R u98 Z1739 98),(R u117 Z2745 117),Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u117 Z1059 117),Z2019,Z3327⟩,⟨⟨Z372,(R Z4157 u62 62),Z372,Z372⟩,Z1233,Z2235,Z3683⟩,⟨(R u80 Z592 80),Z1428,(R (R Z2513 u53 53) u57 57),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2795,Z3988⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4086,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2059,Z3432⟩,⟨(R u65 Z441 65),Z1286,Z2268,Z3762⟩,⟨Z656,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3931⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2948,(R Z4012 u57 57)⟩⟩,⟨⟨⟨Z275,Z4106,Z275,Z275⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3517⟩,⟨Z517,(R Z1337 u94 94),(R u45 Z2333 45),Z3828⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2679,Z3950⟩,⟨Z964,Z1905,Z3010,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4052 u29 29),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),(R (R Z1984 u47 47) u55 55),Z3220⟩,⟨⟨Z336,(R Z4140 u62 62),Z336,Z336⟩,Z1218,(R u111 Z2209 111),Z3618⟩,⟨Z557,Z1406,(R u111 (R Z2430 u109 109) 111),Z3899⟩,⟨(R u80 Z819 80),Z1746,(R (R u117 Z2751 117) u125 125),Z3975⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4071,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u117 Z1069 117),Z2026,Z3337⟩,⟨⟨(R u80 Z393 80),(R Z4165 u57 57),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1262,Z2242,Z3716⟩,⟨(R u80 Z604 80),Z1433,(R u34 (R u18 Z2557 18) 34),(R Z3917 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1798,Z2878,Z3993⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4091,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,Z2064,Z3460⟩,⟨(R u65 Z449 65),(R u18 Z1296 18),(R u61 (R u45 Z2282 45) 61),Z3773⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨Z935,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z4016 u62 62)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4111 u57 57),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,(R u98 Z2152 98),Z3542⟩,⟨Z524,(R (R Z1364 u31 31) u59 59),Z2368,Z3832⟩,⟨(R u111 (R u80 Z759 80) 111),(R u98 (R u65 Z1689 65) 98),Z2683,(R Z3958 u57 57)⟩,⟨Z969,(R u34 Z1922 34),Z3017,(R Z4034 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z310,Z4117,Z310,Z310⟩,Z1199,Z2170,Z3572⟩,⟨Z532,Z1381,Z2375,Z3860⟩,⟨(R u80 Z808 80),(R u34 (R Z1729 u2 2) 34),Z2695,Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4058 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u111 Z2002 111),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z346,Z4149,Z346,Z346⟩,Z1226,Z2224,Z3635⟩,⟨Z563,Z1418,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3904⟩,⟨(R u80 Z825 80),Z1769,(R u117 Z2782 117),Z3981⟩⟩,⟨⟨⟨Z184,Z4077,Z184,Z184⟩,(R u18 Z1087 18),Z2043,Z3355⟩,⟨(R u1 Z415 1),Z1271,Z2255,Z3726⟩,⟨Z619,Z1440,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2898,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4098 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3488⟩,⟨Z486,(R u18 Z1306 18),(R u61 (R u45 Z2293 45) 61),Z3792⟩,⟨(R Z722 u94 94),Z1617,Z2647,Z3942⟩,⟨Z951,Z1852,Z2994,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z1949 98),Z3112⟩,⟨⟨Z318,Z4122,Z318,Z318⟩,Z1211,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R Z2379 u109 109),Z3866⟩,⟨(R u80 Z812 80),(R u98 Z1735 98),(R u117 Z2732 117),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4063 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1053 117),Z2014,Z3323⟩,⟨⟨Z351,Z4154,Z351,Z351⟩,Z1230,Z2230,Z3642⟩,⟨Z585,Z1425,(R u111 (R u80 Z2468 80) 111),Z3909⟩,⟨(R u80 Z829 80),Z1781,(R u117 Z2789 117),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4081,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1095 18),Z2054,Z3397⟩,⟨(R u65 Z434 65),Z1280,Z2261,Z3758⟩,⟨Z647,Z1445,(R (R Z2615 u55 55) u59 59),Z3927⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),(R (R Z2910 u119 119) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4102 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2126 34),Z3496⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),Z2329,Z3817⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1649 80),Z2665,Z3946⟩,⟨Z961,(R u117 Z1888 117),Z3001,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4049 u62 62),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),(R (R Z1979 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,Z1215,(R u111 Z2201 111),Z3614⟩,⟨Z550,Z1400,(R u127 (R u111 Z2425 111) 127),Z3896⟩,⟨(R u80 Z816 80),(R u98 Z1740 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4067,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2020,Z3328⟩,⟨⟨(R Z377 u16 16),(R Z4162 u57 57),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1234,Z2236,Z3684⟩,⟨(R u80 Z597 80),Z1429,(R u117 Z2525 117),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),Z1794,Z2799,Z3989⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4087,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2061,Z3434⟩,⟨(R u65 Z443 65),Z1288,Z2269,Z3763⟩,⟨Z658,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2623,Z3932⟩,⟨Z917,(R u98 Z1828 98),Z2958,Z4013⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,Z1182,(R u98 Z2145 98),Z3536⟩,⟨Z518,Z1341,Z2342,Z3829⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1666 1) 34),Z2680,Z3952⟩,⟨Z965,(R u34 Z1910 34),Z3013,(R Z4031 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4053 u29 29),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1009 82),(R u111 Z1986 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z340,Z4145,Z340,Z340⟩,Z1222,Z2211,Z3619⟩,⟨Z558,Z1407,Z2435,Z3900⟩,⟨(R u80 Z820 80),Z1751,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3977⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4072,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1070,Z2029,Z3339⟩,⟨⟨(R u80 Z394 80),(R (R Z4166 u57 57) u62 62),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1264,Z2247,Z3719⟩,⟨(R u80 Z608 80),Z1436,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R (R Z2880 u55 55) u64 64),Z3994⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4092,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,(R u45 Z2065 45),Z3463⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R u45 Z2283 45),Z3784⟩,⟨Z681,Z1512,(R (R Z2642 u119 119) u123 123),(R Z3937 u57 57)⟩,⟨Z941,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,Z1191,(R u98 Z2154 98),Z3543⟩,⟨Z525,(R (R Z1366 u31 31) u59 59),Z2369,Z3848⟩,⟨(R u111 Z765 111),(R u98 (R u65 Z1692 65) 98),Z2690,Z3959⟩,⟨Z970,(R u34 Z1923 34),Z3071,Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
