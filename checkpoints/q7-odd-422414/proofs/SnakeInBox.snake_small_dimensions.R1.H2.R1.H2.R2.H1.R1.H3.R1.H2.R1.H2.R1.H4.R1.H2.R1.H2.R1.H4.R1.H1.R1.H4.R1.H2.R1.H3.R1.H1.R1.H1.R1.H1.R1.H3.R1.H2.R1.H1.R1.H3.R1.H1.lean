import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128652524994576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 120410282221707) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 12215238710) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 981902380739747986) (lf 68727329366109)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 94300641436780481642561560) (lf 136903762026649) (lf 3326251)) (node (lf 35736342732817) (lf 11806492703664571351088) (lf 1013430876934635680) (lf 3228003))) (node (node (node (lf 10134560903) (lf 15369175064) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 15906513101) (lf 64329148555315)) (node (node (lf 7674638256168252850312) (lf 117659958689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639445) (lf 14832836821) (lf 1056865)) (node (node (lf 7969822190145161576584) (lf 15033401440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 121510733439179) (lf 3277117)) (node (lf 1368227) (lf 811075) (lf 1908965) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 827420) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702671) (lf 6510223433) (lf 133605831098546)) (node (node (lf 12013756563) (lf 15369453626) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 118761685926038) (lf 3383707)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 68725987057749) (lf 3244363)) (node (lf 56628540153895) (lf 127008023060679) (lf 8121032807) (lf 3424633))) (node (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 63228026216531) (lf 2039929)) (node (node (lf 47832446984211) (lf 12885917760) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 66526963769417) (lf 3490079)) (node (lf 157232310468622) (lf 68723839311925) (lf 1843297) (lf 3539287)) (node (lf 7046766631) (lf 14564335817) (lf 1630361895557480490) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 10200776728) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 5436448843) (lf 1892527)) (node (node (lf 95667176464518) (lf 14362722390) (lf 95667176464518) (lf 95667176464518)) (lf 133602945163411) (lf 5973385299) (lf 14020102025498824900700)) (node (node (lf 84628054252200188107210772) (lf 15369715802) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719529) (lf 136903761928345) (lf 3277107)) (node (lf 53328528744465) (lf 106115557171377) (lf 106994141352965631956762658) (lf 3408231))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 15369420854) (lf 1812111379) (lf 1812111379)) (lf 12416622771) (lf 16443416725) (lf 3187075)) (node (node (lf 1946378251) (lf 15705350250) (lf 1946378251) (lf 1946378251)) (lf 9150449853405299277976) (lf 120960977617050) (lf 3408193)) (node (lf 10773348927599370633250) (lf 1876169) (lf 1612345848116297766) (lf 3506545))) (node (node (node (lf 1812045835) (lf 16241279004) (lf 1812045835) (lf 1812045835)) (lf 1450033) (lf 663569) (lf 66528306159669)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 53332287348821) (lf 3211543)) (node (node (lf 119859250946194) (lf 16644014200) (lf 119859250946194) (lf 119859250946194)) (lf 103366643761306) (lf 68725987057693) (lf 3440975)) (node (lf 100617059377319) (lf 126457260597382) (lf 8121032745) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 1876003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 66527500640313)) (node (node (lf 84023517546404981246148614) (lf 15435874371) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524816023607) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 2214830105) (lf 68723570810909) (lf 53332287299617) (lf 3440987)) (node (lf 7046897705) (lf 14564270217) (lf 15772442827) (lf 9663905808)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 7315529805) (lf 7315529777)) (node (node (lf 82209907429036952849072140) (lf 1876142) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929043885775664726162) (lf 7852466261) (lf 3129472)) (node (node (lf 101715094462601) (lf 136354072559706) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297257) (lf 51133398278219) (lf 3506487)) (node (lf 123708011454609) (lf 869298094524989600) (lf 1089997568963535010) (lf 3309929))) (node (node (node (lf 13356032135) (lf 1425436) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 5033746447) (lf 134706483716275)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 48934106488855) (lf 3285391)) (node (node (lf 50031738724379) (lf 16644874360) (lf 50031738724379) (lf 50031738724379)) (lf 33539064422427) (lf 1810525) (lf 3547567)) (node (lf 1417385) (lf 125358554317000) (lf 15638257863) (lf 3424627))) (node (node (node (lf 2885902347) (lf 1425571) (lf 2885902347) (lf 2885902347)) (lf 3288670225) (lf 5436416017) (lf 68727597867061)) (node (node (lf 1677910035) (lf 119859653066816) (lf 1677910035) (lf 1677910035)) (lf 100617327796375) (lf 66526963769431) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 100617059360903) (lf 7047028807) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 112161729912970) (lf 15704342563) (lf 112161729912970) (lf 112161729912970)) (lf 32439284424723) (lf 133605092925651) (lf 13872528070709319761976)) (node (node (lf 118207768879239) (lf 1015875) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023605) (lf 123709622509769) (lf 3162407)) (node (lf 2214797329) (lf 106115557187757) (lf 12987084341976047943712) (lf 3342685)) (node (lf 12416589993) (lf 7181279307) (lf 8389501035) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 117657945423896) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 14832738507) (lf 1657395038864932912)) (node (node (lf 6493974569610265067656) (lf 16644423800) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 7852433429) (lf 8658067521)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 1558296054712647754) (lf 3359035)) (node (lf 319523) (lf 106115221553312) (lf 860261) (lf 3457387))) (node (node (node (lf 110510650499207) (lf 548892) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 183623408467982) (lf 134156727894194)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 6107127819) (lf 133056342933606) (lf 6107127819) (lf 6107127819)) (lf 1414162721943142426) (lf 53332555816989) (lf 3260741)) (node (lf 1876141) (lf 56630687899719) (lf 15504007335) (lf 3342709))) (node (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (lf 97318524526737) (lf 114912656949392) (lf 136905641320661)) (node (node (lf 5838675991) (lf 126456722931776) (lf 5838675991) (lf 5838675991)) (lf 101167352037526) (lf 66526426882073) (lf 3359007)) (node (lf 2214780943) (lf 33539064438813) (lf 123160135155924) (lf 3408215)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 139279) (lf 16643981347) (lf 139279) (lf 139279)) (lf 92487031301390908245950482) (lf 120410953375891) (lf 136905573990584)) (node (node (lf 819738705199775878) (lf 15369683030) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023577) (lf 119311441666201) (lf 3326247)) (node (lf 6509830161) (lf 35738222010417) (lf 1013430876934635680) (lf 3473761)) (node (lf 15637881001) (lf 7181262859) (lf 8389501005) (lf 123154966773776))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 129207314768011) (lf 130307430383788)) (node (node (lf 783705509597364358) (lf 12483674170) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213615283) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 31337759301653) (lf 14362312790) (lf 31337759301653) (lf 31337759301653)) (lf 106115288719541) (lf 136904298930377) (lf 3211569)) (node (lf 53328528777233) (lf 11806492703664571351072) (lf 1859683) (lf 3309923))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 14027432077) (lf 64329148424243)) (node (node (lf 7674638256168252833928) (lf 119858981978166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852204085) (lf 16443449557) (lf 1056833)) (node (node (lf 7969822190145161560200) (lf 15435874405) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084382990303170461848) (lf 121510733439131) (lf 3326269)) (node (lf 1400995) (lf 11953940565911115726914) (lf 2007269) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 1875996) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452199) (lf 663625) (lf 2007157)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 118761685827734) (lf 3391755)) (node (node (lf 120409073868939) (lf 15704490090) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 53332555767837) (lf 3342667)) (node (lf 56628540137479) (lf 118210990497927) (lf 7047274569) (lf 3449251))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 50033618214931) (lf 66528306077785)) (node (node (lf 3691175943) (lf 14362001475) (lf 3691175943) (lf 3691175943)) (lf 66524279136309) (lf 53332287234073) (lf 3522847)) (node (lf 157232310435854) (lf 35738221912093) (lf 53332555800657) (lf 3211609)) (node (lf 3825606697) (lf 15638077641) (lf 15906726115) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (lf 96218878664843) (lf 6241755211) (lf 15705358510)) (node (node (lf 1187857) (lf 14631157850) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 6241820755) (lf 14020102025498824900668)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 8265118743802991411352) (lf 3309875)) (node (lf 106113677861009) (lf 106115557171361) (lf 106994141370980030466244642) (lf 3424615))) (node (node (node (lf 13355835527) (lf 10201563160) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 5436432455) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 1761367) (lf 3195139)) (node (node (lf 3959660571) (lf 16241279077) (lf 3959660571) (lf 3959660571)) (lf 1531963) (lf 120960977551514) (lf 3440961)) (node (lf 1384611) (lf 1745101) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 1812062219) (lf 16643981340) (lf 1812062219) (lf 1812062219)) (lf 4362477613) (lf 6510223437) (lf 68727329415253)) (node (node (lf 10182981059645284720658) (lf 12483264570) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957927) (lf 66526426882133) (lf 3375385)) (node (lf 119859250946186) (lf 102816283967642) (lf 68725718556701) (lf 3457359)) (node (lf 96218610196615) (lf 1646665) (lf 108807751456828358694338600) (lf 3375485))) (node (node (node (lf 15944059559947) (lf 1876131) (lf 15944059559947) (lf 15944059559947)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 13872528070710125199448)) (node (node (lf 100615582834835) (lf 15704342595) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 123709622509781) (lf 3260709)) (node (lf 2214830097) (lf 95507501207548606221221916) (lf 12987084341976316444752) (lf 3490139)) (node (lf 11879653543) (lf 15638012041) (lf 15772442795) (lf 10939924496)))) (node (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 5436448781) (lf 1657395038865129552)) (node (node (lf 114908697059465) (lf 15436464230) (lf 114908697059465) (lf 114908697059465)) (lf 8929061900174174208146) (lf 5973385237) (lf 8658067577)) (node (node (lf 119309428007063) (lf 14630748250) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297241) (lf 51133398278171) (lf 3522871)) (node (lf 105563922038928) (lf 106115490054320) (lf 1089999767986790562) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 12214255644) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 183623811153990) (lf 134706483585203)) (node (node (lf 5570256915) (lf 12214829110) (lf 5570256915) (lf 5570256915)) (lf 12416622741) (lf 1540279456911474758) (lf 3293443)) (node (node (lf 3959644179) (lf 1015909) (lf 3959644179) (lf 3959644179)) (lf 1414163272303001642) (lf 53332555817045) (lf 3178821)) (node (lf 1482921) (lf 1630279) (lf 15638257831) (lf 3178869))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 4362477585) (lf 6510223377) (lf 112434528969722038816768052)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 828762948696850582) (lf 53332287348761) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 123709890978005) (lf 3277139)) (node (lf 127005875364007) (lf 5973352521) (lf 1117020816129425608) (lf 3473789))) (node (node (node (lf 1171471) (lf 15704809578) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 133605361361107) (lf 136905641107641)) (node (node (lf 118209782161559) (lf 119861129461846) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119897) (lf 136904298930391) (lf 3211559)) (node (lf 4362346521) (lf 103916332548268) (lf 123709890961569) (lf 3318163)) (node (lf 11879653513) (lf 58829979623499) (lf 7315742797) (lf 105562780467216)))) (node (node (node (node (lf 2617434119) (lf 119856968712216) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 15906480331) (lf 1657395038596497456)) (node (node (lf 7674566190327676371080) (lf 1425532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 14564368595) (lf 1056889)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 1558296054712647706) (lf 3391803)) (node (lf 352291) (lf 581699) (lf 893029) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 14362001436) (lf 92919001325703) (lf 92919001325703)) (lf 97318524510375) (lf 1712209) (lf 134156727763122)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 119311441748119) (lf 3482023)) (node (node (lf 6107389979) (lf 136354877866086) (lf 6107389979) (lf 6107389979)) (lf 103916399648939) (lf 68725718605909) (lf 3293509)) (node (lf 1876149) (lf 6912925767) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (lf 106114751783081) (lf 1728595) (lf 136905641320629)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (lf 100617260679318) (lf 66526963769429) (lf 3408159)) (node (lf 1812127759) (lf 68723570860077) (lf 123160135155916) (lf 3424599)) (node (lf 1384489) (lf 14564270279) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 122891) (lf 16644333688) (lf 122891) (lf 122891)) (lf 92487031319405306755432466) (lf 133605092909203) (lf 1121530463204868280)) (node (node (lf 963853893275631750) (lf 126458199326806) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279021593) (lf 136903762043033) (lf 3162411)) (node (lf 6510092321) (lf 35738222010401) (lf 123709823844512) (lf 3490145)) (node (lf 15637749897) (lf 58829979607051) (lf 8389500973) (lf 9664503824))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 10994520700901422022666) (lf 128656552321162) (lf 1925351)) (node (node (lf 79174434898054) (lf 12886327360) (lf 79174434898054) (lf 79174434898054)) (lf 102816619585683) (lf 1089990970819895442) (lf 68727329235005)) (node (node (lf 48929945346069) (lf 123159932829786) (lf 48929945346069) (lf 48929945346069)) (lf 101717107974297) (lf 123709622395033) (lf 3244337)) (node (lf 53330676293661) (lf 11806492703664571285536) (lf 63229100089443) (lf 3342691))) (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 15906611405) (lf 63228563054643)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 4094074901) (lf 16443482325) (lf 8657838145)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 121510733373595) (lf 3350935)) (node (lf 1466531) (lf 1679561) (lf 1892455) (lf 3457393))) (node (node (node (lf 1138699) (lf 15435874332) (lf 1138699) (lf 1138699)) (lf 11745452175) (lf 794705) (lf 68727597867123)) (node (node (lf 14161436819) (lf 128655343566906) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 118211594469526) (lf 3457297)) (node (node (lf 102264984453258) (lf 136355683172466) (lf 102264984453258) (lf 102264984453258)) (lf 103366643826858) (lf 68725987057741) (lf 3359055)) (node (lf 10846928731713944436742) (lf 127008023044231) (lf 7047274537) (lf 3506553))) (node (node (node (lf 13624369291) (lf 15033172003) (lf 13624369291) (lf 13624369291)) (lf 797232803100295312) (lf 63227757748243) (lf 66528306077753)) (node (node (lf 5838659591) (lf 15033172035) (lf 5838659591) (lf 5838659591)) (lf 35737953558569) (lf 66526963769369) (lf 3178789)) (node (lf 157231907782670) (lf 68723839311917) (lf 53332555800609) (lf 3359067)) (node (lf 3288670217) (lf 14027399305) (lf 15906726091) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7315497035) (lf 7315726417)) (node (node (lf 26940249612303) (lf 15033811040) (lf 26940249612303) (lf 26940249612303)) (lf 6863008549520194945170) (lf 7852433491) (lf 14020102025498824769596)) (node (node (lf 101715631349911) (lf 128657491050586) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184567) (lf 9150562459341049888920) (lf 3359031)) (node (lf 123705863905425) (lf 106115557105825) (lf 133606435250403) (lf 3457383))) (node (node (node (lf 11208417415) (lf 286748) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 5436432399) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 48934106587207) (lf 3227907)) (node (node (lf 6107144219) (lf 16242221170) (lf 6107144219) (lf 6107144219)) (lf 33539064487979) (lf 990912328639266970) (lf 3506497)) (node (lf 1417379) (lf 1876173) (lf 1612345298024710182) (lf 3359091))) (node (node (node (lf 2885804043) (lf 1015836) (lf 2885804043) (lf 2885804043)) (lf 3288702993) (lf 5436448785) (lf 68727329415221)) (node (node (lf 116560313360530) (lf 12885450816) (lf 116560313360530) (lf 116560313360530)) (lf 101717107957911) (lf 48934106603545) (lf 3244315)) (node (lf 33537051025421) (lf 1548349) (lf 68725718491165) (lf 3490127)) (node (lf 100616656707719) (lf 5436416071) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 15435874339) (lf 24740957921293) (lf 24740957921293)) (lf 32439150206995) (lf 102158438020455122562727954) (lf 13872528070710125199416)) (node (node (lf 118207768879251) (lf 16241279043) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 136903762043093) (lf 3309861)) (node (lf 4362346525) (lf 95509714816837451367415836) (lf 12987084341976316444704) (lf 3539291)) (node (lf 12416524455) (lf 1663051) (lf 1062978719843958954) (lf 11678122000)))) (node (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 7315628109) (lf 1657395038865129520)) (node (node (lf 114909770817679) (lf 15704899690) (lf 114909770817679) (lf 114909770817679)) (lf 8929061901273685835922) (lf 7852499029) (lf 1056893)) (node (node (lf 119309428007061) (lf 15033213024) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 51133398212635) (lf 3211577)) (node (lf 123156108083344) (lf 106115490054304) (lf 1876069) (lf 3359083))) (node (node (node (lf 84122371432583) (lf 12482723868) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 183623811153934) (lf 133605898215603)) (node (node (lf 5570453523) (lf 105565599039546) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 1540279456911474710) (lf 3326211)) (node (node (lf 6107127827) (lf 1876092) (lf 6107127827) (lf 6107127827)) (lf 1414163272303001626) (lf 53332555817037) (lf 3195205)) (node (lf 1876137) (lf 5839069255) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 11215908654132547092496) (lf 123709085556881) (lf 112434676543674628493180980)) (node (node (lf 1677910023) (lf 12885729344) (lf 1677910023) (lf 1677910023)) (lf 101167352135846) (lf 66526426882121) (lf 3490077)) (node (lf 2214813719) (lf 68723839311931) (lf 123709890977997) (lf 3342675)) (node (lf 127005875298439) (lf 7047094345) (lf 1049465172316979368) (lf 3506557))) (node (node (node (lf 1140973575) (lf 16241279011) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 120410819158163) (lf 136905574121688)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 123709622509721) (lf 3227943)) (node (lf 6509830169) (lf 105565801316524) (lf 123709890896033) (lf 3375457)) (node (lf 15637815465) (lf 7181393995) (lf 7315742765) (lf 117657408552976)))) (node (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 13758980237) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 102266795671606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 14832804051) (lf 8658034785)) (node (node (lf 7969822190145161576596) (lf 133055940280416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184553) (lf 1558296054712582170) (lf 3506491)) (node (lf 417827) (lf 614467) (lf 958565) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 14630469660) (lf 110512261111943) (lf 110512261111943)) (lf 11879702699) (lf 6510223437) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 118761685926086) (lf 3514795)) (node (node (lf 50031738707987) (lf 15436054630) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648923) (lf 68725718605901) (lf 3342661)) (node (lf 1026919682631073954) (lf 5839052807) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 50033618231379) (lf 1103514964915290292)) (node (node (lf 3691175955) (lf 133053792796736) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 53332287332377) (lf 3440927)) (node (lf 1288047087359016974) (lf 68723570860061) (lf 121510666338508) (lf 3473751)) (node (lf 3288670247) (lf 15638012103) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 122887) (lf 1015843) (lf 122887) (lf 122887)) (lf 102816619602099) (lf 133605361344659) (lf 136904768684216)) (node (node (lf 963870386017198226) (lf 128657222615126) (lf 963870386017198226) (lf 963870386017198226)) (lf 94298575369917379513745432) (lf 136904298930389) (lf 3244331)) (node (lf 35736342732825) (lf 35738221944865) (lf 123709823778976) (lf 3514795)) (node (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 7315497005) (lf 15369109520))))) (node (node (node (node (node (lf 1335431) (lf 9664692240) (lf 1335431) (lf 1335431)) (lf 10994736873683535806474) (lf 1679437) (lf 1925295)) (node (node (lf 95667176464522) (lf 1425475) (lf 95667176464522) (lf 95667176464522)) (lf 133603213631667) (lf 1744981) (lf 68726792364093)) (node (node (lf 31338296188951) (lf 14630559834) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297269) (lf 136904298930329) (lf 3162419)) (node (lf 35736342700049) (lf 11806492703664302850080) (lf 106993846205060452603936802) (lf 3359079))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 1543675923) (lf 12214640694) (lf 1543675923) (lf 1543675923)) (lf 7852236853) (lf 14832803989) (lf 3162371)) (node (node (lf 1946378259) (lf 15704342629) (lf 1946378259) (lf 1946378259)) (lf 9150418326558640242840) (lf 120960977617098) (lf 3375425)) (node (lf 1859747) (lf 1745097) (lf 1612345848116297798) (lf 3482023))) (node (node (node (lf 1006739467) (lf 15704342556) (lf 1006739467) (lf 1006739467)) (lf 792729753094504590) (lf 6510223377) (lf 66528306159701)) (node (node (lf 7748434236364146507923) (lf 133053390143546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 1777753) (lf 3178773)) (node (node (lf 119857170497674) (lf 16241361010) (lf 119857170497674) (lf 119857170497674)) (lf 103366643826842) (lf 53332555702301) (lf 3408207)) (node (lf 10847144904496058220550) (lf 126458200129735) (lf 8121032777) (lf 3187075))) (node (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 63228026183699) (lf 66528305946681)) (node (node (lf 5838921751) (lf 1876035) (lf 5838921751) (lf 5838921751)) (lf 35737953558553) (lf 66526426767385) (lf 3195173)) (node (lf 1318945) (lf 68723839311901) (lf 53332555735073) (lf 3391835)) (node (lf 7046832169) (lf 15638143177) (lf 15906726059) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 11678187544) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 6241787981) (lf 7315726385)) (node (node (lf 44533509398543) (lf 1425509) (lf 44533509398543) (lf 44533509398543)) (lf 8929061901273753084066) (lf 6241853525) (lf 14020102025498287898684)) (node (node (lf 119307817394327) (lf 133055537627226) (lf 119307817394327) (lf 119307817394327)) (lf 101717107875993) (lf 1794139) (lf 3424567)) (node (lf 123708011454617) (lf 106115288670369) (lf 1053968771944571042) (lf 3506535))) (node (node (node (lf 13355901063) (lf 1335324) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 5436399631) (lf 134706483716307)) (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 48934106587159) (lf 3260675)) (node (node (lf 50029725442067) (lf 16643981413) (lf 50029725442067) (lf 50029725442067)) (lf 33539064487963) (lf 120410617757850) (lf 3522881)) (node (lf 1482915) (lf 1876181) (lf 128108608643271) (lf 3391859))) (node (node (node (lf 5033287691) (lf 1425443) (lf 5033287691) (lf 5033287691)) (lf 4362477609) (lf 6510223433) (lf 68727597867093)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 53332287348809) (lf 3293467)) (node (lf 85835946946058649289785356) (lf 35738222026805) (lf 105180088500219139439820828) (lf 3539279)) (node (lf 127005875314855) (lf 5973286983) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 15436374118) (lf 95117487743115) (lf 95117487743115)) (lf 63225878454323) (lf 120410953392339) (lf 13872528070710125068344)) (node (node (lf 100615582834823) (lf 16643981379) (lf 100615582834823) (lf 100615582834823)) (lf 35737953542169) (lf 119311441764505) (lf 3326245)) (node (lf 6509830173) (lf 106115557187765) (lf 12987084341976316379168) (lf 3244381)) (node (lf 15637749927) (lf 6107537483) (lf 1941613) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 6862972516324592599178) (lf 14027432139) (lf 1657384043480219696)) (node (node (lf 114910844559497) (lf 16241770610) (lf 114910844559497) (lf 114910844559497)) (lf 1482805) (lf 6241820693) (lf 8658067553)) (node (node (lf 119309428007049) (lf 15369764960) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184565) (lf 50033349713947) (lf 3277113)) (node (lf 123158188531864) (lf 106115489988768) (lf 827491) (lf 3391851))) (node (node (node (lf 92918464454791) (lf 12885426204) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 183623811121166) (lf 134156727894226)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 1540279456911376406) (lf 3350935)) (node (node (lf 3959644171) (lf 128658296356966) (lf 3959644171) (lf 3959644171)) (lf 1414163272302936090) (lf 68725987057755) (lf 3227973)) (node (lf 1482925) (lf 6912811079) (lf 15504007367) (lf 3309941))) (node (node (node (lf 80396297311661228071944203) (lf 12482723875) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783085) (lf 123709085524113) (lf 112434676557187076642734132)) (node (node (lf 3691192343) (lf 15369502784) (lf 3691192343) (lf 3691192343)) (lf 101167352135830) (lf 48934106505241) (lf 3522845)) (node (lf 2214813711) (lf 68723570860085) (lf 1008927827197329612) (lf 3359063)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 1925227) (lf 3539325))) (node (node (node (lf 1140973575) (lf 16241680498) (lf 1140973575) (lf 1140973575)) (lf 63225878437907) (lf 133605361377491) (lf 136905574121656)) (node (node (lf 118209782145159) (lf 14362124374) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023593) (lf 136903762043081) (lf 3309863)) (node (lf 4362346513) (lf 1581121) (lf 123709823844560) (lf 3408225)) (node (lf 12416524425) (lf 6107521035) (lf 68726792478765) (lf 119856431841296)))) (node (node (node (node (lf 9597689991) (lf 10201374744) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 14832771277) (lf 64329148555347)) (node (node (lf 7674638256168252850316) (lf 105565330604086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 16443416787) (lf 8658034753)) (node (node (lf 7969822186296669536392) (lf 136354475212896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 1558295504352788506) (lf 3522875)) (node (lf 811043) (lf 680003) (lf 1876195) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 15033171996) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 663629) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 12483076154) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 972895731106496662) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 133056611369066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399583387) (lf 68725718605853) (lf 3162443)) (node (lf 1368103) (lf 6912794631) (lf 1908841) (lf 3408249))) (node (node (node (lf 11476787339) (lf 14362001443) (lf 11476787339) (lf 11476787339)) (lf 106114751783057) (lf 63227757764691) (lf 1117027413064843444)) (node (node (lf 5838659603) (lf 136352327729216) (lf 5838659603) (lf 5838659603)) (lf 35737953558581) (lf 66526426865689) (lf 3473695)) (node (lf 157232310468630) (lf 35738221977629) (lf 123160135106764) (lf 3490135)) (node (lf 3825541159) (lf 13490512009) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 96216999387275) (lf 1335420) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 1089990970954121427) (lf 1121530463204868280)) (node (node (lf 963870386017198214) (lf 133055269191766) (lf 963870386017198214) (lf 963870386017198214)) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3309867)) (node (lf 53328528777241) (lf 35737953509409) (lf 123709555343520) (lf 3539297)) (node (lf 1400875) (lf 129207314784459) (lf 110016824868412175078228012) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22124a5c4770979 0x10ca4a6c7ed04a6 0xe842d3494f888a 0x67c2d449518736) (w 0xf841d849538332 0x255e129880492ab 0x1e1a4acc94d0c35 0x1f6c36c495b8fb6)) (q (w 0x247a4aec7270db3 0x208a4afc9190b82 0x258e2e0896189ca 0x57a4b2c7db0e4d) (w 0x1afc39749678276 0x24ec4b089188e5f 0x25a6092834692c3 0x1cac4b5c7c30f81))) (q (q (w 0x25be3e187a292db 0x4ec45e49718f82 0x13e627c83b092e7 0x19aa4bac17b0ae1) (w 0x4ec46149778b82 0x1b643ba49799216 0x1b043ec869092f7 0x25fe3ed87bc92fb)) (q (w 0x1dd44c0c7db0fb1 0x26162b889838d22 0x1ffa38cc7db0e31 0x1dcc376498788a6) (w 0xe8c4c4c1a90e76 0x263635d878c9317 0x7b416b498f8b5a 0x26064c087bc9323)))) (q (q (q (w 0x26564bb89938d22 0x25524cbc2dd05ad 0x1f6c3cf4999882e 0x1a4430d87d91337) (w 0x267e35f86e2933b 0x17fc39b87bb0f35 0x1f8c34845ff8746 0x1a4435f87e48f37)) (q (w 0xd4c41e49a18dc6 0x33c16b49a38706 0x269e07884c2934b 0x25624d4c13b02c1) (w 0x5dc3fc49598b82 0xa2c00749ab82f6 0x1f1c38349ad834a 0x9e60d482790dca))) (q (q (w 0x197a383c2e90585 0xd5c34549af856a 0x130a4d8c6930ca2 0x1e1a4d9c3d907c2) (w 0x18524dac6131336 0x17c42e0867112e2 0xd344b449b78d26 0x5d406b816292d3)) (q (w 0x26ee154828c9373 0x15ec2be849b1331 0x1cda4dec52b0a52 0x153c1d1876f0f76) (w 0x270627d867c937f 0x270e1c2895d02c5 0x27163e687cf0eed 0x1f2a4e3c861001d))))) (q (q (q (q (w 0x1df43bd49c98d82 0x27363d3874a9397 0x274621b89cf8fc2 0x24c418f85070cfd) (w 0x1d324e9c5a10b46 0x1ae4387474d8efa 0x1c3e4bd856e8d73 0x27563e687cf0e51)) (q (w 0x1f6c3b249d7870a 0x1c6a4edc77513b3 0x277636d871b8f9e 0x3a4efc9d90f95) (w 0x217400749e190fe 0x219e433800e90bb 0xdca42cc859001d 0x278e1ca83990466))) (q (q (w 0x1a424f2c6b70e79 0x13bc27c49e78fbe 0x52c004814889f3 0xec4435800e8293) (w 0x1c363ed870c8297 0x1c9a435c96d0cdd 0x99c19a496d8e1a 0x1c4635e871093d3)) (q (w 0x1d6a4f5c6e1058e 0x27be36e89ed8f86 0x1ef44f8c7db0ead 0x1ae436e49f3896e) (w 0x1b8438882c893eb 0x2154007471184e6 0x2284174890090ab 0x74c16d49f7919e)))) (q (q (q (w 0x228426888b093f3 0x1f3c3e649fb914a 0x1af635e86e093fb 0x247a370c4fb0cf1) (w 0x27fe45288d305d2 0x6a438a87c90dcd 0xdbc12d81bc9403 0x22e447c88611112)) (q (w 0x95c0de4a038466 0x24d443f889b140b 0x9ec3588708940f 0x96c44d46b18dd6) (w 0x21840de4709940e 0x1ccc1d1486191f2 0x24d443f81bc940f 0x6a435b86ee90ff))) (q (q (w 0xe8c15089888d6f 0x1bbe12d8a048543 0xdc41c9822f0689 0x28162d186389313) (w 0x27243a24a098b3e 0x28363ed87449417 0x1f3c3b34a0f8eea 0x1a6434988de9423)) (q (w 0x1a6c35188de9427 0x285e4e686de942b 0x1a8448f4a19886e 0x7d40de4a1b8d36) (w 0x8cc33c867d0572 0x287e34a882a943b 0x28860d081a505a9 0x198428389d3143a)))))) (q (q (q (q (q (w 0xc2c0c783950732 0xadc25380cc93a7 0x8fc15582d4943b 0x2872377ca210dde) (w 0x52403440b7816e 0xd541a9884c943b 0xe144b287d89443 0x288e1b389658d22)) (q (w 0x289646183531089 0x289e468846111b9 0x28a641883671135 0x28ae42383671285) (w 0xbfa516c5c10b55 0x3a17fc92f1402 0x161448d4a2f90a2 0xab615680cc9463))) (q (q (w 0x28ce41f812d1209 0x28d62cf85a30c6d 0x211251bc1a103ad 0x1f8a51cc8c30256) (w 0x26840b14a3b8efa 0xdbc13e8344947b 0x16842d18676947f 0x1aee35d87a49483)) (q (w 0x290e44484d11131 0x20fc490853f1209 0x6c40db8326948b 0x1ec63e187b0948f) (w 0x16e02d805f0131 0x17e2ee899b0f29 0x14a429784190809 0x27564ea83828f2b)))) (q (q (q (w 0xdca3d6c9c90f59 0xac41a349c98562 0x27f43df4a498552 0x29363e386a69497) (w 0x293e0d480010dca 0x1eba528c6470cdd 0x1f3c3c44a538f9e 0xfa402047898f5e)) (q (w 0x250417488da8f5f 0x295e13382d294ab 0x1a9e35486a70001 0x18aa354c9fd0f41) (w 0xba44144a598c8a 0xba44424a5b85ce 0x1afc38f4a5d9102 0x69c2cf85908d7f))) (q (q (w 0x297e38c87ca8b23 0xe1a530c5490d11 0x17043384a6385d2 0x266e4cd874494cb) (w 0xb1210bc347042d 0x504294496d92da 0x1e663d3879894cf 0x1e5a534c2730669)) (q (w 0x1afc19947978f9e 0x1d463e3875094d7 0x169a536c6430cdd 0x1f1c39f4a6f8b7e) (w 0x29c612486188e7f 0x1e7a539c5f10d1d 0xbb446f4a7593e2 0x13041ed83c894ef))))) (q (q (q (q (w 0x11dc2974a79898a 0x29f62f8861894f7 0x28da53fc7c30f15 0x15541d849919322) (w 0x2a0e2aa85269503 0xec2542c35d106d 0xc42614a878942 0x25fe4bf87449513)) (q (w 0x2a2e27584f10761 0xb6a546c5030761 0x10642944a8f84ce 0x19f415a865c9523) (w 0x154c5404a938cea 0x2a5e3e78758952b 0x236a54cc6071109 0x19f254dc8d90b0a))) (q (q (w 0x7e42ea4a9d8b7e 0x19f254fc6750cf2 0x1e642ef4aa183ea 0x2036406800e9547) (w 0xe5a552c2490731 0x994553c3990562 0x1a3a554c1b3036e 0x1cca360c6c10f96)) (q (w 0x1cce1d18001149a 0x293630486070b1d 0x2aae1348271149d 0x18e2556c2b90cbd) (w 0x2aa655482ab149a 0x2abe260849d0af5 0x2a4a0d5c1ab001d 0xb6a558c6750b46)))) (q (q (q (w 0x107c2bd4ab3850e 0xeac2868ab58afe 0xa1c1a54ab7874a 0x2aee1b883489573) (w 0x2af61cc82330729 0x2afe2be83e10af5 0xec22c7c59f0b1d 0x156a01fc1b5007e)) (q (w 0x1ea22acc5590756 0x11dc260455b8efa 0x13e627c89a69583 0x14a44d3c4a50c6d) (w 0x7e433c4ac388e6 0xf6c26041f98cea 0x1ac40d44ac5898a 0x2a46548852e8d63))) (q (q (w 0x1902563c0d902bd 0x1f3c36d4ac9850e 0x64422a857c9597 0x1a444c0866e959b) (w 0x15b2567c6451303 0x28443ee4ad19306 0x1a4456ac51915a7 0xfbc1fb873295af)) (q (w 0x2b6e4ee833695b3 0x130256ec12b158e 0x1942024adf89e6 0x58a570c5290a4e) (w 0xe0a571c2c513ea 0xe0a572c69906ce 0x1a42435c69f10d6 0x1b043b24ae78d46))))))) (q (q (q (q (q (q (w 0x17c42ed46c18a32 0x2b2e565876695d3 0x37c575c45d0e65 0x2baa576c4b70966) (w 0x17140e24aeb88c6 0x1a42577c5ad0b4e 0x2bce3d38af18fc2 0x1bdc5778af58f1a)) (q (w 0x39400086b30ee6 0x12e406f83f70776 0x10dc00b85c315d6 0x1e2c3a585ad0b4e) (w 0x1f843e187a70eb6 0xfbc1fb83bb0fbe 0x141427f83b095ef 0x2a3627e8a8c95f3))) (q (q (w 0x2bee1fa812d0a39 0x2bf615782b90689 0x57a57fc97b0ae1 0x5ac4044b018256) (w 0x14dc28e4b038fce 0x156e2ad877a960b 0x184a583c2870c71 0x10ca584c5c3089e)) (q (w 0x2c362b88b0b941e 0x6f24fac9f50589 0x57a587c885063a 0x11143094aff95fe) (w 0x2c4e22085709623 0x169a58ac1eb146d 0x1d7a58bc7830b16 0x12dc51dc6911476)))) (q (q (q (w 0x2c6e3ee86909633 0x20c258ec54915a1 0xc3c16c4b1f8a72 0x14dc568430f839a) (w 0x2c8e04e87ec9643 0x2c963e687cf0fb9 0x2ca63448b278d22 0x203a39ec73d0745)) (q (w 0xb740838167023a 0x1d64337856d096e 0x1f343e787bf0eee 0x12a444d85370d12) (w 0x2652083c6430946 0x2a5c25b44a98c86 0x41c34480cf0f9a 0x41e321889b0a6e))) (q (q (w 0x18dc32c84a91131 0x1d6657a85a68953 0x3cc40747bf8b82 0x2bd621d8576952f) (w 0x18da4dac9b50b4d 0x2cb62518b2b8bc6 0x19645954b2f897a 0x2cce3be875e9663)) (q (w 0x2c963488b250d1d 0x17bc1dd81071655 0x2cde0738b18966b 0x22644448a431669) (w 0x22041dd8b36966b 0x1a40074b399126 0xa240a48239012a 0x1904564860308b2))))) (q (q (q (q (w 0x178c2f3857b0aee 0x214425284a30756 0x223459c8b2b1122 0x2cbc4448b31166a) (w 0x256449888b0792 0x15dc2bd818d08b1 0x179e1d584a50473 0x2caa301c18d0afd)) (q (w 0x131c26c880f0bce 0x2cd44468899012a 0xf2459788891662 0x1f9204ac8931116) (w 0x1a4419c8b2f8d7e 0xcd452f868e9663 0x3c0a1888306ba 0x20c409282670182))) (q (q (w 0x129444d863b10a2 0x25429785270a62 0x2b9204ac5e50bde 0x1c4a2f2c77f0e5e) (w 0xb143f287138e62 0xd74418477f8d22 0x2ce61ae8b24966b 0xbe25e802f0981)) (q (w 0x18c42544b2d965a 0x178c32044a99126 0x12a659584a90c63 0x2cee32c8891153d) (w 0x290a59ec3130cf1 0x131c04a8b2d1676 0x13642f3880e9677 0x2cac26386591132)))) (q (q (q (w 0x223404a8b2d1112 0xcd204ac4a91676 0x156c2b544a986ba 0x63c1ca45e78c26) (w 0x2cee01b809c965b 0x1da63e087c30ed1 0xd341ae83451105 0x10ec0b3857c8f83)) (q (w 0x1e7c36e861302be 0x1d5c3ad87db0f86 0x2563028094967f 0x2a7c3508a8d1119) (w 0x18dc2c68b419122 0x25434d88990cb2 0x131c33e40958756 0x1114309856b0b7e))) (q (q (w 0x2d0e5738885063a 0x2d1601783c90979 0x2d1e222856b098e 0x59c124809f0fd9) (w 0x1864046c073011a 0xeec22284370ade 0x1d1c3d08b471112 0x1a243e687cf0eee)) (q (w 0x226c34a86370c86 0xc4433e409f9126 0x17bc2f1809e8e8f 0x226c29b84290842) (w 0x27e44880950762 0x1f8c1548ae7161d 0x1dec2df877d0cee 0x2a7c263856b0bce)))))) (q (q (q (q (q (w 0x2a7a573c89110a2 0x13cc2bb4b0f89e6 0x1d6c06c84b6968f 0x203c34887df0f86) (w 0x222426385070776 0xabc32f8b470aee 0x2cac44d86951122 0x108404f888d1126)) (q (w 0x25444883b1084a 0xb5c0168a36813f 0x27c3184a3785aa 0x18c62df89b4813f) (w 0x106c04f85271115 0x224404a83b1084a 0x18cc57340958c0a 0x1e845a1409f8d42))) (q (q (w 0x1f343e787dd0eee 0x190c32d8689037a 0x106e350889110a2 0x106c2f1809f0c71) (w 0x27e04a85ef088a 0x27a20dc9db0add 0x27e300889b0a6e 0x126c2f1c49f153d)) (q (w 0x254448809f0762 0x1e8657987a4813f 0x1a8422287a58c26 0x27c44c85c10bde) (w 0x12ca04fc893111a 0x11141dd861314ea 0x23421b47cd8d42 0x1e7c3a485710c32)))) (q (q (q (w 0x1d6c3ed87c30eea 0x23622284b30eae 0x1e0c33e858b0c61 0x1cec0de87730642) (w 0x2a7c40783a30cb6 0x131c26784d30992 0x221c22283bb011a 0x22444478851109e)) (q (w 0x116c2f785d70c3a 0x57a046c893012a 0x234444463181ce 0x1804210840708ee) (w 0xec444d86970852 0x25404f888b08e6 0x1f32046c88d1122 0x23444c8a430b82))) (q (q (w 0x27c44584771112 0x25422d85ef111a 0x10842bb408d9126 0x11c427983b1084a) (w 0x1f8c34a8690813f 0x12cc3af877d0853 0x1d2622d88890c03 0x226c2bb84c70c01)) (q (w 0x222422d84250842 0xec454685e28c03 0x22241dd86008bc7 0x254046809f0bc6) (w 0x19c204fc8931122 0x1d7e17686019326 0x2b3444247cd9102 0x19c422482f90fda))))) (q (q (q (q (w 0x1f6c3cf87bd0c26 0x13d440786910fb2 0x1f8e26388990b82 0x1d6c224896f0c2d) (w 0x63425987ed129a 0x222428683bb031e 0x15f42bb84c70fc6 0x1a6c04a845b0bde)) (q (w 0x10941d588990b82 0x63440744218842 0x27c210808c884b 0x2cfc25944219126) (w 0xeec26c80d9025a 0x170411c880f1062 0x127444588890c2f 0xec423984710936))) (q (q (w 0x116c2f788910842 0x226434d808d012a 0x169a046c893013e 0x6343f640958b82) (w 0x10864f684b4813f 0x18e24b7c0bf05ad 0xe8a4dac65b0502 0x16fc30947378e6e)) (q (w 0x236302808c93b7 0x15aa53aca290705 0x226c29b8ae79306 0x2bce2228b45098e) (w 0x2d1422284c715cd 0x222c1ff85270a62 0x2bce44883b115e6 0x2234595c4f31689)))) (q (q (q (w 0x4ec19c4af395e6 0x2d0e34a889a967f 0x2bac56c80e10971 0x1e0c2c585ad0386) (w 0xfdc1d1873b0ee6 0x15ac4a784cf0992 0x1dd43ad878b0e96 0x1f843ed87c30f4e)) (q (w 0x11141dd87d90fbe 0x223c42788870d22 0x22441d884070bae 0x14dc44488811126) (w 0x1dd40b7856e9693 0x111434887d90fb6 0x149c2988b4b9062 0xec45a4888b07fe))) (q (q (w 0x28a44424b499122 0x190c0c8868d169b 0x2d3e2638a9f0afe 0x224c1dd8891166e) (w 0x10ec3ec87db0f96 0x20c25a8c4490fda 0x2d465a88b538a7e 0x11540af81670afd)) (q (w 0x1e425c87ed0a2e 0x10cc59b84c701ce 0x1cc437183bb086e 0x1f7c3e1875b0fca) (w 0x1a443f087a70e96 0xec43488b511126 0x22044448b519122 0x2bcc30e8b49111a)))))))) (q (q (q (q (q (q (q (w 0xffc5414b559686 0x2d545abc88b1507 0xec430e8b49111a 0x226c5a18af31122) (w 0x2bbc00b85ac9693 0x1dcc3c186f70b16 0x133c26483a30e76 0x1e2c3a5856b086e)) (q (w 0x1f6c3e187a70eea 0x221c3ec87df0fc2 0x11141dd888f109e 0x170c3b98b1695df) (w 0x540008aeb0d66 0x12cc25b83f708c6 0x1d143ab894f086e 0x1dd43be87db0f1e))) (q (q (w 0x11141dd856b0ef6 0x2c5e0f785d48eaf 0x2bbc3484b558cfa 0x101c2eb861d15df) (w 0x222415e88931686 0x14c45774b598a6e 0x2d6444583ff0a4e 0xec420385d70c3a)) (q (w 0x2d0c57988891122 0x2bbe5a482bd1126 0x2bb456c81390a39 0x12dc231845d01ca) (w 0x1f743e787670966 0x2d3c3ef87c30eb6 0x10ec22484430fda 0x2244447884f110e)))) (q (q (q (w 0x1f2c44983bb080e 0x2cfa3adc7d90fb6 0x17b4133888303fe 0x2bdc2c186411592) (w 0x221c3ad843307da 0xeec15e888f109e 0x1d2c3f287310e3e 0x224c34887e10f4e)) (q (w 0x1a323adc08d1686 0x2d4c3ad4aed8c86 0x2bbc4468b490762 0x2d0c57988891122) (w 0xec4577888d16ae 0x1a223adc89b1122 0x4ec28e4aef8c86 0x2bde39d83a295e7))) (q (q (w 0x1bb42d38773076e 0x78c31b81a90b06 0x186c321864f0ca2 0x1e3c3d489770ce2) (w 0x17ec3bd877d0f8a 0x170434d85e70ad6 0xffc293477b888a 0x1dec29885371116)) (q (w 0x221c4468b45098e 0x101c449888f109e 0x1d6c44c88910762 0x2cfe17c880e8f1f) (w 0x169c32185830c6d 0x1f0c3de878b12ee 0x1a6c3ec87df0fb6 0xabc32f4b498b82))))) (q (q (q (q (w 0x1a425a7c6370c82 0x226434d8b499692 0x279437c4b579126 0x193c17d81c50746) (w 0x1e2c4bb86710b52 0x1f7c3ed87c30f7a 0x221c3af86910fb2 0x170434d888f109e)) (q (w 0x22445a785831132 0x224c5ab83b7077e 0x2d1426384f5101e 0x22441d884070f1e) (w 0xeec3ac46f98eb6 0x224c44c85c10d36 0x22443ad8b4f0b06 0xe0a37cc6f91112))) (q (q (w 0x226a3acc2f902fa 0x8ac2ff46f98df2 0x10d4507856e8bff 0x1e3e2768b448eb7) (w 0xfbc3ed8745129d 0x14dc2b587570eea 0xeec22284c71136 0x213c4438b41153e)) (q (w 0x175c30e8891111e 0x1d1632c83ab1126 0x22223b5c77d0ed5 0x2a7a3a2c88d0e8a) (w 0x22443c78745151a 0x1d1637c86590756 0x17a454f84a10a4d 0x283e0a1852e93cb)))) (q (q (q (w 0x222a597cb2f0d21 0x18dc448874513ca 0xb123a2c6f90cb2 0x17e43ab49e581ce) (w 0x290c1dd81070a6e 0x213c4438b451112 0x22642eb861d111e 0x226c25188930e8a)) (q (w 0x1efc44941078df2 0x2d064ca88928eaf 0xeec4a7897f12ed 0xfb45a288891486) (w 0x2264083888b0a4e 0x128c32188930e8a 0x19aa083c6f9094a 0x170426c80d913e6))) (q (q (w 0x25fe11c880f0776 0x1f6c0c7879f12b1 0x1a4426c87d9101e 0x21aa4f9c8931682) (w 0x221426c82f91452 0x11640c68191101e 0x15ec0b385770756 0x2d144bf888890d7)) (q (w 0x22641d58107111a 0x128c32188930e8a 0x179a083c6f9094a 0x222c29b877b0bf2) (w 0x17a429384450b82 0x2234447884f110e 0x224c3a2889909d6 0x128444d84c70c6e)))))) (q (q (q (q (q (w 0x2d222f4c1070df2 0x222426388930776 0x17a63a288990bd2 0x224c44483bb0f7d) (w 0x18dc2c188990df3 0x17a40838745168a 0x17a62758b44820f 0xcd22f2c5e50ad9)) (q (w 0x254449477b965e 0x297417c8a968f7f 0x27c2bc4a43910a 0x226a04fc43b0892) (w 0xd341c94a5d8d26 0x226452e8106952f 0x1e44e841078e8a 0x2b4c28d47458d22))) (q (q (w 0x297609889d18d22 0x253a569c3bb0865 0x18140834b2f8776 0x2d261dd8756820f) (w 0x160c44984711112 0x2d5e083889b0d2a 0x1f3c3b3812d0a35 0x16a25acc6910fba)) (q (w 0x4bc56c4b5b837e 0x1a3428c851b0c9e 0x1f6c3e787cb0ece 0xedc1df87d90fba) (w 0x213c44387570d22 0x1f044498695111e 0x14c42aa888b1062 0x17ac31a858308b6)))) (q (q (q (w 0x2d5c1d881071136 0x51c1a5412f9122 0x33c37189668f83 0xecc3f284c30e62) (w 0x1f0444187570d22 0x222c34a857b02ce 0xbb437b81c48f83 0x19c42d4877305f6)) (q (w 0xe8c3de878b0e76 0x1f7c32787db0f86 0x1a445a083b70fb2 0x131c27a880f0eae) (w 0x221c00780110f82 0x17044478851109e 0x4bc1d884071126 0x1a545ab86f908f6))) (q (q (w 0x18d42f588911136 0x28f239dc1070b06 0x33c3f6875780f2 0x15ec261845502ce) (w 0x22023c5c6950aee 0xb7417687c185ae 0x1f643ed87bd0ce2 0x12ec27a880f0d22)) (q (w 0xc1e4878b098e 0x18d42c186f90e76 0x1704083889b0d2a 0x22445ab83b11126) (w 0x63c4ac46f9825e 0x15ec407843b08aa 0x12cc26384d90aee 0x1f6c3d3879f0eba))))) (q (q (q (q (w 0xeec3df87870f1a 0x4bc37c84771112 0x224c22d8b570762 0x41c44d86950b06) (w 0x28ec259412f9122 0x131c44483bb0df3 0x4bc44c8a9f161e 0x2244317889b0d2a)) (q (w 0x4be449810708b6 0x10cc39dc9cf0d21 0x12742bb843b0ebb 0x1d223c3c1070936) (w 0x106420b8577098e 0x41c44887870762 0x17b41f688890776 0x4bc449889b011a))) (q (q (w 0xa1c56e88828e93 0x185c26c87cd0d06 0x203c0b385c112fe 0x15ec31c88311132) (w 0x127c24e85e30472 0x116c44883ab0936 0x185e449812f020e 0x197c55681b7042d)) (q (w 0xb6c0f681d6842f 0x2d4410b41d785ae 0x22440ff861710a2 0x75c440812f0c72) (w 0x2405f80c3018a 0x214430b8481000a 0x7fc444888b020e 0x2b520ebc89b0e92)))) (q (q (q (w 0x1f8c5a086910d02 0x224c44c84c708b6 0x105c5a385771136 0x2342f683ed0832) (w 0x11c41d8888b025e 0x236448810703ae 0x1e444281910fd9 0x1b6c34681611452)) (q (w 0x1d9c3ed87cf0f96 0x20c4096851b0eca 0x2d6210bc1671136 0x222c418853108b6) (w 0x1e40b04617820e 0x20c43b2c12d0e93 0x1fb43f287310dc6 0x15ec22a81670d22))) (q (q (w 0x1a0c30946e38aee 0x1fb444184490666 0x22144408acd050e 0x1c7c33882f905da) (w 0x1f6c398879f0f7a 0x1a445a087d90fca 0x1b8c26384f5101e 0x2c3c44d88990b82)) (q (w 0x222c44982670c66 0x7fc44884710762 0x1c7e1d984368dc7 0x33c3d384c30e96) (w 0x1d2e3488a3d0fc2 0x1d2a3b3c2e7070d 0x1fb40b3874b80f2 0x15dc2bd843b08aa))))))) (q (q (q (q (q (q (w 0x13cc5a088988f0f 0x18e43218787098e 0xec404686170dc6 0x41c44881d708e2) (w 0xb416a408d825e 0xeec3a2412f85ae 0x11543f6843b1126 0x5820ebc5550aee)) (q (w 0x1be230bc0791432 0xec41dd81d7098e 0x23423b84731112 0x224c083845b1122) (w 0xc3433c408d9686 0xab605c82ac83af 0xa4a2c7c1a70b1d 0x168c32e4293834a))) (q (q (w 0x164e0d385928cbb 0x86a148c1a50521 0x68c10c421b8346 0x7660d081d88433) (w 0xa3a14ac1a50529 0x694146428f834a 0x1b8e2d189ae851b 0x174a32fc5a30cbd)) (q (w 0x16842ea45d38b42 0x1be60d289ba8bab 0x29323a2c3771299 0x12945564787834e) (w 0x81e0cd82068f17 0x19523c6c69b12ed 0x1a944ba46558b3a 0xff61ce83fc8f87)))) (q (q (q (w 0x195a2e5c5990b95 0x167432946578b3a 0x9ee0ce827a8ca7 0x11b20e2c1990389) (w 0xe7c234446d873e 0x11ae1cf846a88d3 0x71a102c19b0409 0x67c2c441c78332)) (q (w 0x161e0cf85868b13 0xc3a2c5c19f0b15 0x67413c430f81de 0xbfe43c82fe84f3) (w 0x2baa3e6c39d15b1 0x1a842f347d9873e 0x1f6e34c8a228bcf 0x259a0d7c1af1551))) (q (q (w 0x1acc00047dd82e2 0x1ad635a80008d67 0x2355c6ab0001 0x1abc00046ad8d5a) (w 0x15e36180568003 0x6a2357c6e50351 0x1ba40d446c38dce 0x1b9e37581a88dcb)) (q (w 0xe8a0d4c6ed0351 0x1ce41d146e98e6a 0x1a463f286908747 0x15a369c7cf0da5) (w 0x1e9c36240578f9e 0x1b563be86d48d8b 0x1bc236bc7310dad 0x1f1c37d46eb8f8e))))) (q (q (q (q (w 0x1aae3e486aa8ddb 0x1ba2361c7c90d85 0x1eec3c046e98f92 0x1bd63dd86f48de3) (w 0x1b92356c7bb0d59 0x1eec39b46e58f76 0x63ce80008df7 0xe8a373c79d0dcd)) (q (w 0x1dcc36743a38f3a 0x1ace3b986b28d9f 0x1c02398c77315ed 0x1c9439147018e4a) (w 0x1ad639286b48e47 0x3a0d0c1a1001d 0x68c00741a7834e 0x6960d2800e8347))) (q (q (w 0x3a0d6c1ad001d 0x21dc007472590de 0x1cde417800e8e6b 0x3a39cc87b001d) (w 0x1fac007477390e6 0x1e00381bc801f 0x6f2005c00b0379 0xe842c4400d801a)) (q (w 0x161e1d08586837b 0x6f22c4c3a10b15 0x165c2c341bd8b2e 0x16262cb85888b0f) (w 0x1e1a2c5c59f0b25 0x168c3c545938b3e 0xe261c486ee8efb 0x2c82377c69b12b1)))) (q (q (q (w 0xae40d747818d2e 0x13542658730835f 0x12e40ad84388f0f 0x28444f689cd0a3e) (w 0x1e2e58d89e715e2 0x2b4a046c6050119 0x234305479d87ea 0x1eee38d83348f4f)) (q (w 0x12a23e3c30d1101 0xb3437c44a98262 0x1f261bc866c8df3 0x27f43de86150d16) (w 0x2bc458d897d0d76 0x1f7e06286388f9f 0x1f8600580070349 0x1f7e31b87df0901))) (q (q (w 0x1f8e17680d70efd 0x4ec3f2c3f50a3d 0x20be1a983828fd7 0x2c6a428c2f915c9) (w 0xfd456b486f9422 0x21de1e9898a90e7 0x1e7243dc5f10d11 0x2cd4346479d8e76)) (q (w 0x18c10c49598a62 0xd1c118821892eb 0x25de00480c30696 0x25624bfc97d0e4d) (w 0x25a428d4959964e 0x1f2c50889698d1a 0x18624d7c97d1636 0x1acc38549bb8f42)))))) (q (q (q (q (q (w 0x1e6c35e8ac68e17 0x288e0958334939f 0x36425a4a4d86a6 0x1e40b14aa99476) (w 0x1b6a569c0d9155b 0x4b431847bb8f76 0x269e24e89a695ab 0x2b5e31c849f0c81)) (q (w 0x10e456cca1702c1 0x1e6c3b58afa95bb 0x2bc43cc8ae895d7 0x160c44d83f515ef) (w 0x269c44a8b219116 0x4f41024b518aa6 0x22545708b20827b 0x23444883b116a2))) (q (q (w 0x2bde57b88949643 0x222425e83b30eb9 0x2b8444583f510d6 0x10ec32c88990c86) (w 0x18dc5a884a30aee 0x225444883b11642 0x4f4353475d811a 0x10543988a070dfe)) (q (w 0x1341de83b5044a 0x176c2f085190a3e 0x1e643b584350866 0x223c578879b139a) (w 0x4f61fa884f110e 0xef402581350d65 0x10d4219851f0f06 0x4f44e6876b037a)))) (q (q (q (w 0x213c4438af10f36 0x169444a861d07ea 0x15dc21d8889090e 0x11c424d888b16a2) (w 0xec43ae845b08e6 0x4f604687a71122 0xe123aec3650d6d 0x2c864a6886b9452)) (q (w 0x2baa5a8c53f15f5 0x2fc2404aeb8a7e 0x2d6606c875696af 0x2bac4184b5d8fda) (w 0x1a3a5b0c89516bf 0xb744fe8395069a 0x220406d877f1636 0x1a2a5b1c267050e))) (q (q (w 0x2345b04b658d52 0x2d9e4bf838696c3 0x1ec03e84430fb1 0x2dae35a875496d3) (w 0x2c0068007145d 0x2dbe22d863a96db 0x1e421a4b7184ce 0x1fb43cd83f50e9a)) (q (w 0x2dce44a843b08aa 0x10d25bac9a102bd 0x2dde03c8ad995b2 0x2b625bcc2ed1301) (w 0x4b45bdc0790892 0x2d865b0889a96fb 0x203c418812d158d 0x2c925bfc167031e))))) (q (q (q (q (w 0x2dea5c0c8950be2 0x99c4cb4b8382e2 0x1b7426c8420970b 0x33c077815d101e) (w 0x5ac03c81d51566 0x4940a18a2f1062 0x1e40738a3c83ab 0x754418888102d6)) (q (w 0x108616e8a9683ab 0x1e1c32789810d16 0x171c35b81a90e7a 0x184c124824d03ce) (w 0x27f42f889b10c32 0x226c4be879f1636 0x221c44781d51106 0x1e9c0468895109e))) (q (q (w 0x4f45b0888b080e 0x18642f8889a83ab 0x7544a6897d0f3e 0x7563f6808d112a) (w 0x22223d3c5f11375 0x116c23b847d03aa 0x115420b85270a56 0x2d8444585550876)) (q (w 0x2e0a0eac899027a 0x2a44293812507da 0x1fb4407850d08ee 0x15f41d58acd031e) (w 0x25924d8c5550aee 0x6344428a290e8a 0x15f40b383ab0a1a 0x7544d885550aee)))) (q (q (q (w 0x75609e8b611116 0x226c5a7858315ed 0x11dc29383ed1122 0x15541d5808d03aa) (w 0x75609e8b611116 0xe624d8cae51061 0x12d440780db0f8e 0x26ee55a84c70a0e)) (q (w 0x59c0c78ac7101d 0x2ccc30c82491376 0x1a443cd879f133e 0x116c09285f112fa) (w 0x10ec20b85270a56 0x203a4ddc555112a 0x2d660c78a9796b2 0x1fb44dd857d02ce))) (q (q (w 0x2b1a4ddc555159a 0x21aa0c3c125030e 0x203c2838ab502ce 0x1eac397899f030e) (w 0x14ac3a285f10c32 0x10ec22a84170fda 0x61e44d8555112a 0x12d4092845b0a51)) (q (w 0x1af459980d9158e 0x131c2be81670f36 0x141c40785550aee 0x26ec44281870aee) (w 0x149a0c3c89b0aaa 0x15545a38477082e 0x21ac0c3888890d7 0x2345b0888b03aa))))))))) (q (q (q (q (q (q (q (q (w 0xf14262408d827a 0x2365a1808c827b 0xb741cc80970245 0x1ef426c866d101e) (w 0x170422c897d1682 0x222204bc6451126 0x128404b8187968a 0xec444d849d094e)) (q (w 0x15d404688971122 0x756593868c812f 0x26ee44283c59452 0x225c3228531012e) (w 0xe5a04bc89b011a 0x2d861248b43869a 0x10da5c3c16b0c2d 0x10ca03bc077077e))) (q (q (w 0x25c44c4b898766 0x146c3b4878c812f 0x4b40c3846109b2 0x1284298818f101e) (w 0x154c4458831093a 0x226c04688970c8a 0x26ec44988910762 0x191425085310afe)) (q (w 0xec444d808d112e 0x277c28d41879122 0x26ee52183828ed3 0x25e44c8097030d) (w 0xfd434489df0a31 0x61e30288950be2 0xfd43448a0b0865 0x181444a4a0b8be2)))) (q (q (q (w 0x222425e83b31416 0x14c4505c18708c2 0x1274250843b1136 0x226432285531116) (w 0xec444d808d112e 0x1fb2521c0971122 0x282e0c88a0b0892 0x118444489bb0981)) (q (w 0x1a343eb872f030e 0x59c50588851452 0x14c444d86450afe 0x290c04688971132) (w 0x154c445849d0942 0x25e04b88910762 0x2a7a0c3c2dd0729 0x22441d884a50942))) (q (q (w 0x1dac3d449bb812e 0x17c41fa86130a32 0x10ec2988605112a 0xfd436047a988c2) (w 0x181444a86c18be2 0x226a505c8851452 0x16c425e47a98f52 0x16fc3d485b19112)) (q (w 0x203c09689ce8f53 0x282c0b3818f139f 0x16c4418889b08c2 0x26ec33a87a90afe) (w 0x129424e84a10a62 0x22441d885531116 0x25e04b808d112e 0x2db22d8c97f15c9))))) (q (q (q (q (w 0x1ea64488317063a 0x1a324ddc97f0705 0x1da61ae81310ed2 0x1a3425486230a35) (w 0x188e311868c9417 0x26bc52982670c55 0x6344e749af9636 0x18624e7c16708b2)) (q (w 0x1c9c53a4a43954a 0x2214407897d05f2 0x15dc22c8191031a 0x29d604b857b02ce) (w 0x14fc1b389d70d19 0x2e2425e49d78c8a 0x1cbc428880e954b 0x1a344a687d7031a))) (q (q (w 0x221429f836713ae 0x15ea428c1670c8a 0x33c26149d7812e 0x29d653a88989713) (w 0x12d45c5c2671349 0x2ccc16e88810c56 0x1e6c5678b7914a6 0x131c44d86451636)) (q (w 0x222423084ff101e 0x225c44883b109d6 0x2de653a8899011a 0x2e361de83b50f99) (w 0x1e425c7c6430c4d 0x26840b047918e62 0x2e4e03c8b91825a 0x224a5cac1671062)))) (q (q (q (w 0x2ec5174b978c0a 0x194517c4c1005e 0x11bc5ccc5270a52 0x2e764d087489737) (w 0x2e7e32286051681 0x2e862638ae11136 0x2de44458a750936 0x226404b88910762)) (q (w 0x1d2253ac08d112e 0x1fb44188b798256 0x1da25d1c1670322 0x17e44c547698a7e) (w 0x92430d4ba58bf6 0x19c416e86650732 0x1ef4335879f0f7a 0x2ea61a68394974f))) (q (q (w 0x17c43094bab8d16 0x29d427e89d6975b 0x15da4ebc8910762 0x2ec627e8baf88b2) (w 0x20c459589cf1111 0x15dc4eb86050bc6 0x22441d884fd012e 0x226a4e7c88b14ea)) (q (w 0x222c4e7889516be 0x2b1c0928528939f 0x1a4440785e3133e 0x275c0b382390c0a) (w 0x13f44e78b9b1112 0x22441d8809714ea 0xfb4092852a8473 0x2214572889a8bc7)))))) (q (q (q (q (q (w 0x59c5d881911062 0x13f433c82dd012e 0x1c9c44883b114ea 0x8e4570849f12fa) (w 0xec404b89cf13ae 0xfb429340979122 0x1d3425c843308b6 0x8e64f3879b13da)) (q (w 0x19e24e7c45b0981 0xd544b249d78c86 0x14fc0988a0a96bf 0x4b429f851a9417) (w 0x2ece55a80969763 0x6444cf87650fd9 0x226c0b388510d22 0x23444b88991062))) (q (q (w 0x191429f82168ecb 0x1d945d942179062 0x99c1a347659116 0xecc2624851824a) (w 0x1da44d788829767 0x26be41885310c8a 0xbe43468ba91109 0x2c6c56789fd05ba)) (q (w 0x222427a880f0c8a 0x131c29889af08c2 0x2d043028b72935f 0x2eaa5a0c097098e) (w 0x2dce5cf88950be2 0x26bc3228b410af9 0x226c44c808d112e 0x2db24d7c7651116)))) (q (q (q (w 0xeec5cb4b419122 0x2ea658f888c96db 0x2d2a5d5c44515cd 0x78c3364b1f963e) (w 0x12125dac5c90c36 0x2ede26184bd017e 0x22125dcc3650351 0xa8c32a4bbb870e)) (q (w 0x130a5dec66b0ce2 0x102c2194bbf81e6 0x5435a4bc1881e 0x2f0e21b8433009e) (w 0x12cc25b80af08d9 0x11b45e18754978b 0x2f1e25984b7015e 0xe8a5e4c441076a))) (q (q (w 0x116c3a981070796 0x221c44784b3178a 0x1dbc2a84107912e 0xafc3e0476f8df6) (w 0xb74067862b04ce 0x189c05a84688f83 0x13c1fe4bcb8c52 0x20c21fec4370866)) (q (w 0x2f3e44d8bcd8a92 0x57a09ec0f70279 0x10542ff4bd1819e 0x17fe2e086130c36) (w 0x176a5e9c3b30985 0x2e625eac4150816 0x1f0425a4b9988ee 0x1e4e35b87928f83))))) (q (q (q (q (w 0x2f5e34689c50ad9 0x2d2a5ecc64510f5 0xab408f4bcf979e 0x2f6e15c865e855b) (w 0xd245eec2ab0521 0x1c3c0af4bdf8696 0x14ac061848297c3 0x15541ff8a8317c7)) (q (w 0x2e7c44c43ff8756 0x17e41ad868a97cb 0x1e0c3c287870d6e 0x189c315858704de) (w 0x10cc5da83bb095a 0x131c26c880f013e 0x19144278887111e 0x1d3435d8be5013f))) (q (q (w 0x2bc43d8896b13fa 0xfb44f38b1b0f36 0x175c44c88890a4e 0x25625f2cbcf111a) (w 0x26024acc8990c8a 0x1d3435d809f0f82 0x27b43d8896b13fa 0x279c58d879b15e2)) (q (w 0x120c061852b07da 0xe9c4ac8be508b6 0x2f3c44683ff14ea 0x226c44b86451112) (w 0x20c204fc5d71132 0x118444d86450ed2 0x27c44c88891116 0x1f04528409f912e)))) (q (q (q (w 0x2cd4345476988be 0x226444b86450be2 0x27c44a8b1b13fa 0x29c41cb409f9136) (w 0x27e04f888292b3 0xe1417c84250e89 0x2e8c44283550706 0x2f3c446889902ce)) (q (w 0x18ec09289e88e8b 0x1d1455f49e98a52 0x234348872f133e 0x224a3a2cbcf111a) (w 0x16243028a519692 0x17e432787310f06 0x2c6c4fe868f0d1a 0x20c41ae8b810bae))) (q (q (w 0x221c44787450a62 0x220c444889b1132 0x27c04683cb0c3a 0x260204fcbcf111a) (w 0x15fc1ca84c705ba 0x223410b88988e8b 0x85e4448461179e 0x12ca538c0e50f99)) (q (w 0x2a5c3f64a758776 0x14340c78b4c952f 0x120a59ac57d0aee 0x105c293852b0282) (w 0x22542f8868b166a 0x225c322855507fe 0x25c1d588991136 0x222c10b89ae966b))))))) (q (q (q (q (q (q (w 0x226c5e7888d166a 0x225c58d89fd013e 0x2f645cf8894966b 0x2afc2bf8531098e) (w 0x116c5d04b499136 0x15dc2638acf0f82 0x19144f387b113da 0x13645cf47c1874a)) (q (w 0x2254442818f101e 0x14c45ec868d1452 0x2c6c4fe8b490f82 0x25da3e0c89b0c8a) (w 0x18145708483018a 0x19144448abf13e6 0x25de1d383a5112e 0x6a45d287870ed1))) (q (q (w 0x20c411683690bf2 0x25dc298868d0d12 0x1f0421d8457176a 0x22244278887111e) (w 0x279c4b587b113da 0x2bc435d8b1b13fa 0xf2c44d88970c8a 0x2afc29889688ed3)) (q (w 0x11843158267042e 0x223459a87691116 0x1ec404f8889179e 0x2c6c4fe8a1113ce) (w 0x226444d88970c8a 0x1da659f8ace842f 0x634418894d0fb5 0x26c23e0c167110a)))) (q (q (q (w 0x1cbc44c888505f2 0x2d724b4c1670d22 0x141440789690322 0x59c4448bcf111a) (w 0x25de590888492d3 0x15dc22b87ed16b2 0x226c55f816712d2 0x234348872f1112)) (q (w 0x25a65e7888d042e 0x1d664188a290eb1 0x27f43a2834d0d19 0x8bc4ba47459636) (w 0x2d8c1a28397068e 0x22545c085f1069a 0x41c21f8bc692eb 0x25d430288930776))) (q (q (w 0x1d6444287450c9e 0x15fc2638505101e 0x226c44c884f110e 0x1a44397809f1112) (w 0x1e6c3a689e713da 0x14c410b808d0c3a 0x2f3c44689690a1e 0x22140c08976813f)) (q (w 0x25620c0c7ed1062 0x22545c085f1069a 0x1e1a3a2caf10d76 0x184c5d38783081a) (w 0xeec2e085890866 0x175c302889314a2 0x10ec22b81810e8a 0x2264443888f013e))))) (q (q (q (q (w 0x1cbc4be88891136 0x1aec3cd874d0d22 0x85c046861d15e2 0x2f3c44689690a62) (w 0x6043ac8424813f 0x64454b4181910a 0x27c0b38181031e 0x22245e7888d1132)) (q (w 0x225204fc6910e5e 0x224c30c86050be2 0x10ec22b86ef129a 0x25a404f855c881b) (w 0x85c04683a7074a 0x23204fcbcf111a 0x93c1c04217881a 0x19443278ba505ee))) (q (q (w 0x2252206c68f0d1a 0x10dc1fa83bb172e 0x115c3f68079086a 0x2dc09144258876) (w 0xd2205bc3950242 0x184a091c371041e 0x1d1621f86ef8bf2 0x1d6626384f50ed1)) (q (w 0x1cbc3ac81810af5 0x2f3c446809f0d22 0x226444d8897110a 0x1d6429883c48eb3) (w 0x226c44b8645110a 0xf645db43c59132 0x1e8410b4759874e 0x6064bf8180842f)))) (q (q (q (w 0x226c44c82170afd 0x27c1e2808d09e2 0x273a10bcbcf111a 0xf043df43c5819e) (w 0x2d3c25e85830766 0xe9c44c889108ee 0x22640c082168ed3 0x18aa0c0cbcf111a)) (q (w 0xb745b9421788b6 0x19142bd84c7159e 0x14aa3dfcb1b13fa 0x178c21a495987da) (w 0x1efc0b380790e92 0x1af40c08bcf111a 0x225c44c879b0e9a 0x26ba2f1c4491136))) (q (q (w 0x1fb42f1888b172a 0x223404b8181159a 0x15cc3b247bf979e 0x25c3df8555135e) (w 0x222a3b2cbcf111a 0x1fb43a485e3025a 0x2afc0b381911062 0x1af45e7888d0302)) (q (w 0x189a2f1c7650f36 0x170424487850b0e 0x186c5678ba50d6e 0x10ec12482dd176a) (w 0x19142bf8397072a 0x1aec4f3896b0f62 0x2e923dfc5fb15e2 0x2e7c26f8449176a)))))) (q (q (q (q (q (w 0x63c0c8880f0fda 0x223c41883690f7e 0x25ac0c0884f110e 0xf2c57886bb13ce) (w 0x223404f876509e2 0x2f6444a8689179e 0x178c298868d069a 0x22643228b1b13fa)) (q (w 0x15722f1c89b112e 0x15fc1ec84bd08ee 0x13c41d383a50af6 0x223404f85e3011a) (w 0x28445d84765979e 0x12f43a4845b0db6 0x15dc44583d9025a 0x1efe04684f11732))) (q (q (w 0x58c36e8a7f0ed1 0x157423b84c1019e 0x20c43f680790f7e 0x13c43b281670322) (w 0x178c04683a5074e 0x223444d809f0302 0x2b4c407409f979e 0x1af430c894d031e)) (q (w 0x59c578879b0d76 0x101429541818fda 0x120c00480c30bc7 0xa1c16a476595c2) (w 0x1096212808c8ed3 0x1ee23dfca170869 0xb741c148998d6e 0x1b9437e8206929b)))) (q (q (q (w 0x25d64c1856e92d3 0x1cfc5034977888a 0xeec205873f87fa 0x123c2228b2f099e) (w 0x26be18f80b69307 0x15143c8c7910b95 0x15c40f383d70a82 0x272c30986190ade)) (q (w 0x26c6578879b0d76 0x275a4e7c30d0725 0x1a3a4ebc68d05ba 0x15241ae856f138a) (w 0xb641548292938b 0xb741c349f385b6 0x2a5e222856e94a3 0x12e2590c45b0a4d))) (q (q (w 0xec259ac46501be 0x15ba276c4f709da 0x10dc0ac85711306 0x27342eb83bb0472) (w 0x11143cd89cb15e2 0x203c0ba85708473 0x15aa59fc4fb098e 0xec25a4c5410992)) (q (w 0x8e2280c5090a02 0x8e64458887111e 0x2214284c31f0731 0x59c0ba817b101e) (w 0x186c1248bcd0ade 0x226c4488a930b7e 0x1e6c4e58af10d76 0x2cfc04f8b9b088a))))) (q (q (q (q (w 0x27c11c8889088a 0x1e6c4e5888b111a 0x2a4a11cc6051126 0x107c4aa4b3f894a) (w 0x173454949558942 0xfb42908aa496b3 0x2a965a5888c8a43 0x149a11cc2390a62)) (q (w 0xc7c33e4b5d97c6 0x2dce1aa838296c7 0xe123c8c1e70f21 0x1e7c5214b8186aa) (w 0x203c442831f12fa 0x27c0b3817502f6 0x11142f889b1088a 0x1984443888f0b4a))) (q (q (w 0x26c644d8895013e 0x814326826f0c51 0x213c44787010d6e 0x150432586889487) (w 0x87c2e28a430e7a 0x2c242ee86130c32 0x11142f883f907e2 0x1614443888f15ee)) (q (w 0x1ec44be87cb0f3e 0x225458d879713ce 0x225c44d89b11126 0x295a11cc239111a) (w 0xfb45ae49b185ba 0xd2406082909487 0x1c45914b95868a 0x83c10a807300f2)))) (q (q (q (w 0x33c2f6824902c6 0x276c26185ef0c36 0x16fc1ee83eb07c6 0xe9c1f18a92842b) (w 0x10cc1d38a429647 0x22241ff83bb012e 0x1fb422a80969487 0x1d34521874b1646)) (q (w 0x224430288930f36 0x15dc21d857b02ce 0x290e11c888b013e 0x184c3d5899f0e91) (w 0x1fb429585bf024a 0xeac22a84171526 0x59c4488b23012e 0x27c2bb843b0af6))) (q (q (w 0x226c52188950be2 0x1a3a3d5c2391116 0x22141b387db0c22 0x1f2c22487ed0322) (w 0x1d0a308c16712fa 0xff403d807d0d6a 0x1f6e1dd8b35086e 0x33c10a8b011105)) (q (w 0x1f6c44484c30a42 0xf740b387450c22 0x2c8c549857f0b7e 0x14c444d884f110e) (w 0x25f43cf85911062 0x1e6c599874d0d7a 0x25c5ac8893112e 0x222c3d585530aaa)))))))) (q (q (q (q (q (q (q (w 0x175c448809f0472 0x1abc3768204842b 0x290e2df8ab08b23 0x15fc30885f113b5) (w 0x226c44a8b231526 0x25f43cf88310a62 0x1eac2a98555012e 0x224404f82391116)) (q (w 0x1ec43134215842a 0x116c548461193ce 0x3640af84b5024a 0x2d744cc857d02ce) (w 0x203c2aa84fd098e 0x1e6c59986bd0a0e 0x22244458891151a 0x8e404f821509e6))) (q (q (w 0x8e658f888c842b 0x2dd23d5c2b90cb9 0x173c3a349db824a 0x2d2c5d48214963f) (w 0xeac04b4b4b911a 0x13344074097874e 0x15fc39e8b7f0f82 0x221c447843b0886)) (q (w 0x13340ad8436899b 0x16ac055801b0d6a 0x224c1dd84b30972 0x146c28c80530c0a) (w 0x1dac53f874516a6 0x1e7c35e874d1666 0x16fc4be879b13ce 0x213c44388911526)))) (q (q (q (w 0x226c5a58097013e 0x133610a889708c2 0x1f062ea81b30cb9 0x2edc1ee8605161e) (w 0x224426688891526 0x25c04f82150a1e 0x187c34444cd9696 0x2bdc3e58b5310e6)) (q (w 0x8541fa889712fa 0x226c26688950be2 0x28ec2308a74899b 0x203c2308aa88c3f) (w 0x2d2c27985071112 0x225c10a84cd098e 0x27543464215813e 0x22464a682d6899b))) (q (q (w 0x179a4a6c47d0c81 0x57a2f3c4450be2 0xa1c1a349d581ae 0x22345e68baa9477) (w 0x11145d64aa9898e 0x2ccc2a08bc695ef 0xeec3cd8bab0e9a 0x2f243c84b4b888a)) (q (w 0x2eac5a486190a8a 0x11142f88af71696 0x1d344be879f0eea 0x226a3c8c79b1666) (w 0x260c5a54aa99552 0x2bdc44a86051126 0x18744278887111e 0x25f43cf889b111a))))) (q (q (q (q (w 0x2e64444879b0e9a 0x8e44458aa50a62 0x260e2df8aa9042a 0x41c3a084cf0df5) (w 0x223c2eb8b6d07fa 0x1ada083c61d110e 0x1a2c442822706c2 0x19d433e8643063e)) (q (w 0x134c39e81e7101e 0x17c43c883d70c32 0x1114083889515ee 0x19844278887111e) (w 0x25f43e5879f0c3a 0x15043cd8b330e9a 0x2224446889b0a8a 0x27c55285311732))) (q (q (w 0x2aa410a82391116 0xc7c5a641079306 0x8e62ae8b4683cf 0xeec2d385830fbd) (w 0x279c53f82391112 0x16fc1d280970a1e 0x2342e6889307c6 0x1bee04f8215020e)) (q (w 0x22542f6820f1105 0xfb42c18ba30f52 0x169c44285ef0be2 0x29fc57286130866) (w 0x1c9c3cf86bd0e9a 0xeec4be879b13ce 0x59c418894b1112 0x226c37d888b0afe)))) (q (q (q (w 0x224c1f183dd0b7e 0x140c33c82dd0b9a 0x27c10a8107011a 0x20c42d888848df7) (w 0x1fb42bf81670322 0x19e416e86fb0892 0x2341f1889b0a06 0x16c604f8215020e)) (q (w 0x25c287855d0aed 0x2341f18503074a 0x1bee04f8215020e 0x48c10785250bd9) (w 0x160c4428883112a 0x28a41ae85ef0be2 0x29fc34686890b4e 0xeec4be89e70f96))) (q (q (w 0x15dc4a588891062 0x196c5a086fb1116 0x226c28185b10c86 0xf8c2e883dd0b7e) (w 0x41c04685cd1126 0xe4a091c09f042a 0xa1c51b420f86e2 0x22143bf87c68a4b)) (q (w 0xd1c4418355065e 0x116c319851b024a 0x140c26184bd019e 0x222c16e809f011a) (w 0x1a341a6879b0ed6 0x854321897d0f96 0xf6411c45b1820e 0x19f41d280970b62)))))) (q (q (q (q (q (w 0x23428181230cea 0x226c04f8107042a 0x12e406986b2812f 0x162440787d90f06) (w 0x16ac2d381e7002e 0xf2c4278887111e 0x59c5bf8bba81a7 0x79c212857e83cf)) (q (w 0x10dc1fb80d30c1e 0x25c4448b6d0866 0x17c444a86051126 0x29fc344868d0bf2) (w 0x1f2c35e874d1666 0x25f43cd89e70e4e 0x190c44d861d1116 0x48c33e82dd0cea))) (q (q (w 0x854083808d0a06 0x28a42664097813e 0xd7444140d3910a 0x14bc51781431062) (w 0x79e23b8b990a42 0x1ad414d80e10efd 0x171400b86e5038a 0x224c2c485a70b5a)) (q (w 0x1d0c30286f10dea 0x10dc1fe804f0e82 0x79c4448b6d0866 0x17e42fd85f1112a) (w 0x1d3453f86890d1a 0x25f43cd89e70f96 0x221c44780970a1e 0x190c44d861d109e)))) (q (q (q (w 0x48c33e82dd0cea 0x854083808d0a06 0x6440694097813e 0x11243f6857f02ce) (w 0x190c44d80970876 0x48c33e82dd0cea 0x854083808d0a06 0x2d4c4454097813e)) (q (w 0x20c2069c0971136 0x1d3420a873f0a96 0x221c447879b0302 0x15ec287889b0796) (w 0x2db42eb84570876 0x34c5cc88890aee 0x23428180970a62 0x38604f8107042a))) (q (q (w 0x38444a85f10301 0x15ec444843b08ae 0x14c40698b990aee 0x234281889b012e) (w 0x25e04f8107042a 0x282a04fc00301f1 0x1b0c38140d386ba 0x18b414e865681c3)) (q (w 0xf8c33a41078c4e 0x190c16e867a8247 0x79e0ca83988303 0x1ada10ac6450d19) (w 0x58a11cc24b049e 0xa6413c43fd81ce 0x14861868394884b 0x16c639887b70ca5))))) (q (q (q (q (w 0x147220cc419150d 0x173609d879b0ed6 0x18da2f7c8990ca5 0xb3431e460f8cb2) (w 0x1bd64fe8aee8de3 0x1eda37dc28b0695 0x80c2f047038e62 0x1d0e3de866a8e83)) (q (w 0x12ca3c8c4610969 0x170430d47a988c2 0x13cc2aa8b5c8f6f 0x1a5404b47c7951a) (w 0x1afc19b40979136 0x213e25287aa8fdb 0x1972441c679072a 0x223e33b888b8946))) (q (q (w 0x2f5a449c2b90ced 0x2e9244ac5490306 0x146a44cc6510c9e 0x27fc336489b8262) (w 0xb405f81a09307 0x28a610883489417 0x8a420984930541 0x8a60a9815103c6)) (q (w 0x1792150c4f50985 0xbe445844938a92 0x28be109834a8bcb 0x2e92543c35d0d1d) (w 0x1ad2552c5c70b92 0xe0a554c133026e 0x1a32577c2f106c2 0x2d261b083830546)))) (q (q (q (w 0x2d2e09a81390d65 0x2d361a782ef0705 0x2d4e1a482ab0695 0x22a4006800b10a9) (w 0x126c31b4b59800e 0x2d413c4b5d8946 0x2a062508a80816b 0xd125abc49b16ad)) (q (w 0x1c0c5de4b6d8506 0x2d664548b588e07 0x2dfe131831b0731 0x1e6a5cbc28b068d) (w 0x25ac3c64b998d4a 0x21544d6894c9737 0xa0c32d8638973f 0x2e8e01584c29743))) (q (q (w 0x2ea61a480c10689 0x19d25d6c12d02c1 0x1f0454f4b3f967e 0x1e2431447c19526) (w 0x2a4e57489208f13 0x2eee1d884a10a51 0x8cc5dec2ab06e9 0x2f2605e81a4978f)) (q (w 0x19025e6c47914f1 0xabc3204bcf88ee 0x19025ebc4770c6e 0x2f8e23b8bd7051a) (w 0x2eea5f2c21117bd 0x13142608a9107b6 0x2f9e22987f49777 0x247a1e0c3c10761))))))) (q (q (q (q (q (w 0x29044984be98f1a 0x2fb6529862a97d7 0x293a5f7c2730585 0x130a5f8c3a10b2e) (w 0xc8a5f9c3e707ba 0x19e40fc82b10716 0x2f4e2638bd283f3 0x18625fac6450cd9)) (q (w 0x12742954bf78876 0x1a2a5fcca0f0906 0x12742414a4b9496 0x2a3e0df8a8e97f7) (w 0x293a5fec5f10d15 0x14aa035c06b00da 0xeec21b406d867a 0x3006224861a97ff))) (q (q (w 0x1fca601c367107d 0x25a602c8d302f2 0x15242b64c078c0e 0x302e34a86129813) (w 0x2c42606c4450869 0x29ac3484b118d42 0x1acc37f4a6b86aa 0x97c46e4c0f840a)) (q (w 0x1c39a4c119006 0x1a609c92d0016 0x1f8260ac25b04ae 0x86a60bc25b04ae) (w 0x1c42c421b8462 0x76260cc8c10016 0x30620ecc2470c12 0x8440d14c19801a)))) (q (q (q (w 0x3442e4c1b8692 0x307646b80070016 0x307e0e880ef05b5 0x1b8e31c8ad70dc5) (w 0x221225fc479097d 0xeec46748858c12 0x25ac5364c2191b2 0x16f4302858a94db)) (q (w 0x308e30388ac8b17 0x30960f881ed048d 0x309e29b85391099 0x2022614c5930c71) (w 0x18da615c84b09ca 0x29e2616c4c10ce6 0xfd42194c2f8c12 0x30ce23d8a789863))) (q (q (w 0xb6a61acc2503b1 0xa441a34c3783a2 0x15244894c399492 0x24fa61dcc27107a) (w 0x19144014c3d8c8a 0x2ad42ae4c3f900e 0x16144554c418af6 0x28421180709887)) (q (w 0xdbc1ca44238132 0xfdc1f787d8988b 0x2dbe3218b6e87df 0x311e1d283a70ab9) (w 0xe62522cc3b1489 0xbc07c4c49863a 0x2041234c4b8982 0x313e12e81cb189b))))) (q (q (q (q (w 0x314622a84570761 0x19dc33c83e7162d 0x128c1d38b5498a7 0x21da5aacc530cba) (w 0x89c0f1829f081e 0x185434586890c26 0x170430a48778d2a 0x196032814498ab)) (q (w 0xf2262bc3f50a39 0x31662428bb7000a 0x1e9634a85f10f49 0xb5262dc30d041d) (w 0x263c5784c5d861a 0x1364409498f8b0a 0x13644084c5f9192 0x136439c4c619162))) (q (q (w 0xe241ca4c63901a 0x319e186867c98cb 0x31a626884d91039 0x31a441484d3123d) (w 0x23d4272881898d7 0x96c184839898db 0x18cc062829298df 0xf8c2ea4c71855e)) (q (w 0xe9c1d5845898e7 0x31ac636890098eb 0x31e61fa894298ef 0xb5a63dc2af05a9) (w 0x75c2608c7d98e2 0x1e7c3094c7f861a 0x320e11f83929903 0x321625e83dd1689)))) (q (q (w 0x321e48d84d31049 0xa4a641c2b91905 0x322616c82d5017a 0x2752645c23f05a9) (w 0xc7c59649d582d2 0x12f41ee867c991b 0x14c42948a44991f 0x9841318b589923)) (w 0x3256545857e9927 0x32413386430575 0x27f40a883350d1a 0x3261ae86d30e36)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(23,118761685926023),(31,954875282531164297),(43,126033247002113479417102347),(45,6494024117452704669832),(47,1661887643309064234),(50,111612913737874),(53,16616688715103144019930474951534026758),(54,8117553791813956362419),(59,1504258905759424519),(70,133605763907758),(74,1612355193965133894),(75,174),(79,819738705199775883),(90,282280555164959807612756787240),(91,66801121396443998319747208),(100,567622228614437842636289078378078121730074),(105,7708172398800220013494626989596701),(112,11252964273515818975266),(131,921139219441970303187357958226),(145,1121530462131069129),(151,101167352135815),(158,1040449725516931207),(164,14631256219),(165,7822338331537795268742),(192,1121523865060548665),(195,106115489857593),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,73450656126184977998282896),(222,194621209362531),(226,1324087979945549830),(227,1324114368224616454),(234,576529479565541436),(235,1121530462130938039),(236,55012618834602977764950150),(243,8265010640916843790480),(252,75264635255000071962632344),(258,1342104577746755594),(259,1342130966025822218),(263,869297544769175725),(266,114852675792889122835365948),(267,1666447868389384242),(268,1053937981860438154),(269,1053946229137170570),(276,212523165492200682788326650029407069528578917757329434),(284,15089887047994768236578),(316,282280554095039643588122443794),(317,11289920815357093109778),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,1089973376486105234),(330,1089973376620322962),(336,1013428126947156118),(342,65289816507437976279761032),(383,614054529363309102598229131288),(391,100616656593031),(452,8412584596255769239727),(465,14794739153262386675778),(480,8523422700980582056135),(482,118761684885527),(503,247615514129579596624601300998),(510,1288077325875019790),(511,8929282601297611768013),(518,4237577170420660731495846063642204999273381922),(524,1026942225639629000),(525,12802616901239220863008),(528,106114683740217),(529,53199082463660704275710088),(530,282280554205729115229634494482),(532,3506301),(564,12470404365078758055954),(565,12470512451469814947858),(566,12470512453668838203410),(585,316950432567985010340633247773),(596,11585118278274758623261),(607,8080646800015084404883),(614,316950433268979299540374323232),(630,1121521666105204940),(636,8412683683694915035271),(640,1121521666105114777),(644,1121502421899804825),(656,1121502422705299616),(658,73450729886136926427529384),(684,15034196186),(685,3023201),(707,194620672491619),(708,194621209395299),(709,1089998668676251814),(711,15705358563),(712,247605539200120032794440384522),(713,1859759),(728,2434178864865468816033824912195636),(741,13282196222757367775272),(742,576511335945814075),(745,136355080093896),(746,128108541313192),(753,8634067138824306376842),(754,9150404751430072582169),(755,4612167960768631504984),(756,8486515702034347999432),(759,2434178864865468816020628893401122),(767,4103511361706986547238525150220001306152075330),(768,576527279736946744),(769,1013428677374058641),(775,1121529913046376658),(776,576524531696156754),(779,360326455244308497),(783,4722884453457749278807),(785,940873120095320660024565923891),(792,1288077325875019802),(809,13724918087124272185396),(810,13724936101522781667380),(811,13724936103172250435636),(814,134706416484532),(815,136355885252788),(840,3539072),(851,14351864145614343323654),(852,3121521),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,3481969),(862,3514655),(863,3547451),(864,38690238395622304749600828),(865,14499591230488700059682),(866,3481873),(871,3318043),(874,3514653),(875,3547421),(876,3383583),(880,1121530462063755417),(881,1117026313418776754),(882,14647165183078376472610),(883,14794739135668052885538),(884,14499591248083033849922),(885,3186983),(886,3186987),(887,13577380167728990126157),(888,73753441132041179422449815),(890,15385688009759605489756),(892,837771247530205330),(893,1094477525197996179),(896,3350827),(897,4192714342501109059612010883309064809450373186),(899,11437526296992653131814),(900,106114953126012),(901,11326598117525976858630),(902,3383607),(903,10589007612394074669088),(904,10588949044705714552854),(905,3547447),(908,3383611),(909,3416379),(911,183631797157902),(913,3350845),(914,1035908187906162790),(919,3547457),(920,14942313105852063088706),(921,2028448957264014187361744988487686),(922,1089951383434608754),(923,80273610948636),(924,1116972981198831736),(925,2744448),(926,15052993570294320398402),(927,55497419007053436558229601451265015874),(928,13355924648406880313355),(929,15200693644017212915800),(930,1657395040005980237),(931,1121523865061089449),(932,157232310468625),(933,7969961784136524103697),(934,3514703),(936,3187027),(939,70370891841553),(940,8929206035155875668169),(941,38689205310393584393125902),(942,1012672734756945604285477224482),(943,4722911475605067718681),(946,73148646153823890047664332),(947,96718788228417419192041497),(948,1094477526137757862),(949,3514715),(951,2515266406971510306941989988876316),(953,1053922586415644778),(957,576493741612089370),(958,136355885326525),(959,576491542320398358),(960,563003285842886688),(963,122408203798455938494070850),(964,1616856045618741298),(965,4722776358269995270214),(966,1693419988130259032),(967,9187514494833447813320),(968,12618090910408166268950),(969,13318999609771288756258),(970,1053962723422060682),(971,3416427),(972,3481963),(973,3506304),(974,4722848424660730306640),(976,3022976),(978,68726658236496),(979,576529478961463344),(980,12618090910408166268998),(981,134706416484541),(982,3121523),(983,977373487780929670),(984,3449203),(987,13577380165529899761712),(989,1292566082363998234),(991,157785287901198),(992,75264561531095614666473672),(993,1585320401054597185),(995,616567287988934789903635087562),(996,930969599633468175431185702961),(998,247615514018863101733507317766),(999,38690238458685894813352001),(1004,2028466291749516060052333485178886),(1005,465561775549407417097021457150760245018658),(1006,10551947470165225160721),(1007,9003105606939157643476),(1008,8412526043962317013138),(1009,576527276448301081),(1010,1558304301049856026),(1013,1558304301049856059),(1014,1950091627960025114),(1030,684627416971264024),(1047,96718788228419618752167965),(1063,134706416558269),(1064,103366642786331),(1066,819735405792378934),(1068,837749804301860922),(1070,864771402066083904),(1072,963869287847886934),(1075,1008886590141939808),(1077,9187573047126564462797),(1079,2842752),(1081,576519582350270546),(1083,4237642504136466479389822913818292476390613026),(1085,14020102025498824892508),(1087,98967590600828),(1089,75264561490556619406639264),(1090,15503720512),(1093,134706416525492),(1095,9187568547375093317812),(1096,792336940066607245777995005984),(1097,1121523863249158325),(1098,316950433269001830182894673937),(1100,2535600817311067929355453626384418),(1101,12765561280206010277917),(1189,1094495120471548102),(1190,1094498968963268755),(1191,183624952004678),(1192,196819561537603),(1193,196819561537571),(1194,125359158403281),(1195,1116971880478679089),(1196,120960977158219),(1197,3383655),(1198,2629919),(1199,1117019166458323040),(1200,9150621011629736509529),(1201,8486186887577254764633),(1202,576496490458251296),(1203,1288079525166710806),(1204,262473513392650549699564290058),(1205,3449209),(1206,1445686270402904086),(1207,950360688727310483),(1208,3088753),(1209,1008908577555570715),(1210,576514084792041504),(1211,70375254491168),(1212,1035947773545725979),(1213,2892063),(1214,3383424),(1215,2629760),(1216,576527280542253112),(1217,62478746394127924395127306217507848288),(1218,576514084523606048),(1219,1035907085978312785),(1220,869297544769192109),(1221,2028448957264014187371642338213922),(1222,3481959),(1223,4722884455657577693222),(1224,69519986937908557633470598),(1225,3088512),(1226,576527280542376024),(1227,100617260548153),(1228,1026940026280878283),(1229,3023183),(1230,70375724154928),(1231,3547423),(1232,2351232),(1233,792347516322584215799657332768),(1234,101167352135703),(1235,133605831188693),(1236,1288079525166710798),(1237,123154966519841),(1238,1094477525801844870),(1239,75263786704774878870053000),(1240,824250001340702771),(1241,118211527385238),(1242,1121529913046130869),(1243,37783396456964790304571440),(1244,1288082823433101326),(1245,576496490458316832),(1246,8412728728488691105946),(1247,2028478672963555933725056765018140),(1248,1121523864993988761),(1249,38688024574640083901267982),(1250,316950432973853920605428252701),(1251,963850593868234838),(1252,103916332589228),(1253,3514721),(1254,3481935),(1255,1121502422705299632),(1256,576511335945879578),(1257,1121520015226888345),(1258,1288059731944095769),(1259,940909693458729988909940834361),(1260,3383643),(1261,85220741349398),(1262,2580767),(1263,3121499),(1264,80273610948732),(1265,869296995013394592),(1266,1396163716999209010),(1267,3440768),(1268,777500098112323837167787278395),(1269,1292563883072208918),(1270,3449175),(1271,2810143),(1272,3383639),(1273,8929061901822569136274),(1274,1292563883072307222),(1275,9150548936445525671993),(1276,1040432131183337622),(1277,9150593984536427307062),(1278,3416445),(1279,9150593972441799458873),(1280,11548112178695171801122),(1281,7896075762191498395706),(1282,133606032556210),(1283,14315123807345938333762),(1284,16309330098),(1285,116009685147786),(1286,3383631),(1287,986403780672577675),(1288,3416411),(1289,136352327803005),(1290,16644571265),(1291,2744607),(1292,157785287868430),(1293,16644833409),(1294,65893910491366067390218379),(1295,10201604120),(1296,4362575931),(1297,1414163272303001629),(1298,1035930175722233917),(1299,8929206021953145167936),(1300,846779546028163211),(1301,128649974521917),(1302,1612355193964904486),(1303,1058448728716075162),(1304,8634085096041432768608),(1305,123159932829723),(1306,16309330130),(1307,8486331036855090659496),(1308,126456320278555),(1309,1094478076094898330),(1310,70370891841550),(1311,869297544702107818),(1312,16711983288),(1313,1121529362619465833),(1314,15034171485),(1315,1116994424628682904),(1316,102816753819802),(1317,13909421561056567590972),(1318,1414166021082071069),(1319,2028404384168011861222355525255174),(1320,11806749443478283223072),(1321,3416435),(1322,9150639008432972570679),(1323,828762947891413043),(1324,13651153631026661179442),(1325,1116976274834137143),(1326,4722780864068645773341),(1327,3121467),(1328,114852675792886373586575389),(1329,96718788480624496352821280),(1330,13872528070709252653112),(1331,990912328639144083),(1332,11585073225236054728730),(1333,4722929468561154261034),(1334,15533261962349013303352),(1335,1612416766616289350),(1336,2028466291749552949036881277018130),(1337,14020102025498220789820),(1338,1540287703315832914),(1339,9150449786876590481433),(1340,1035946125889290374),(1341,1094495120404332698),(1342,13577380167729191452720),(1343,3449191),(1344,8412728729038447386824),(1345,1058469622188753101),(1346,864759852227338299),(1347,114852675792881974466011165),(1348,972895728220422279),(1349,1026944424662982860),(1350,1121521666642092236),(1351,100615380688935),(1352,120410617782426),(1353,13356451574512695902282),(1354,1026944424931451080),(1355,1585337444088905760),(1356,15772155968),(1357,8634112159971199967296),(1358,136903694680169),(1359,9187577553475574890696),(1360,1121515066820534441),(1361,1914089222441615402),(1362,2535600814893068716180202670424098),(1363,106115020226720),(1364,15089733922307694616582),(1365,16616688732438838669006218255830958086),(1366,157232310435857),(1367,8302007728900605739158),(1368,1121529363693240532),(1369,1094477526070509718),(1370,123709555318944),(1371,9150598488137598763160),(1372,1094477526070542490),(1373,869297544030929050),(1374,106115221528736),(1375,123709823721632),(1376,1094495120471548054),(1377,1094498968963555482),(1378,118211594494102),(1379,1288077324331466777),(1380,1094498968359362743),(1381,2842911),(1382,1013430876196315281),(1383,4722929499351238246456),(1384,576514084792107040),(1385,1288077324331458577),(1386,10551947485560401297437),(1387,133605831123122),(1388,360328654267564046),(1389,1292566082363932698),(1390,333304857480085518),(1391,1121520016703504534),(1392,1053963273782313164),(1393,2066283061724913516558),(1394,11806479192865420607517),(1395,576514084792107088),(1396,1630371791766306890),(1397,576529478961553437),(1398,14020628948305098539068),(1399,96718788498669681859010592),(1400,3473536),(1401,1558296054712582203),(1402,123709823844433),(1403,13577380167729191649377),(1404,1026944424662892697),(1405,1558304301117038621),(1406,134702725243050),(1407,38689205292379183065022486),(1408,1288061931168702486),(1409,83572547657752),(1410,12765709902292852490266),(1411,1099011914909311159),(1412,13577380158383074320457),(1413,194069171617862),(1414,38689205292379185883955232),(1415,75264635318071910108684488),(1416,202317388120161),(1417,12987084341976047886368),(1418,1035925232752582790),(1419,1049465172316979367),(1420,576509136654090262),(1421,3408000),(1422,4722929486155286315037),(1423,1121523315305275561),(1424,120960977551443),(1425,9187568545176003158217),(1426,576529479028670524),(1427,3121280),(1428,576529479565672540),(1429,9187514500331140169928),(1430,1013416031648415897),(1431,1504258906900848714),(1432,576493191252230170),(1433,3514711),(1434,1540294300318351379),(1435,576509136654090295),(1436,4722929492202868924445),(1437,62870636635062723996123271),(1438,1121530462130856089),(1439,9187568547375831818456),(1440,98967724851368),(1441,106114684551229),(1442,1035946675981140168),(1443,1121520017039089872),(1444,940931148645387662662274818080),(1445,14942272563556993163270),(1446,96718788228419618550841369),(1447,9150679560628882538706),(1448,1558314197728321565),(1449,102816485294234),(1450,75264561531095612518727847),(1451,981904030141407383),(1452,819754099772031030),(1453,1612380482799722594),(1454,133605831155925),(1455,4722929468561154244640),(1456,106113609998385),(1457,1121523865061171353),(1458,13614273655877214765116),(1459,576496490189815840),(1460,247615514129579599923404619791),(1461,12507189738243388162054),(1462,1094478076094881962),(1463,133602609111123),(1464,134156726722611),(1465,96718788498638895130804256),(1466,70370891874326),(1467,360328654267564049),(1468,1288061931168702481),(1469,40684077924369),(1470,409868250168664081),(1471,869287647553724561),(1472,96718788498638895130738720),(1473,40683675262993),(1474,100615380738099),(1475,360326455042981905),(1476,118761685827607),(1477,101167351095319),(1478,247615514129584100224161562642),(1479,1666466560019808338),(1480,576510782230208526),(1481,576510782230208529),(1482,8929070911221921120426),(1483,1094478076094660755),(1484,28723388481),(1485,1896081971361931352),(1486,70370891874321),(1487,601707171482019217629267410998),(1488,1121529913046163637),(1489,972895727079514247),(1490,2535571101611267883558907536539682),(1491,1020120928945484383241351397456),(1492,103366643761299),(1493,70375254491224),(1494,1288079523354746894),(1495,8302025743848267382928),(1496,1558314196654506013),(1497,118211594076231),(1498,113652604423940673194557481),(1499,8929206035155875692742),(1500,1000293334364091801536485982242),(1501,8412701704141543784598),(1502,105565801308332),(1503,972895730301067417),(1504,183624683593798),(1505,1012735900393173226457181380626),(1506,846853145309220565352855535686),(1507,105565801308337),(1508,98416425255046),(1509,916177787583101432530488442964),(1510,8486488680432355401862),(1511,1094498968963571890),(1512,157240296472602),(1513,118207567044679),(1514,1630361895557636173),(1515,1094498968963571893),(1516,114852675792889122835488860),(1517,136355885252797),(1518,1089975025887764626),(1519,8929066404872709161106),(1520,38689205310393581574504470),(1521,73450582456316567458594962),(1522,73146911988719982226849931),(1523,963849491604750417),(1524,113648177637705797478383704),(1525,15369437304),(1526,1878064824006098994),(1527,11437499272096421175334),(1528,245127845437653925773738852358),(1529,128107534688406),(1530,113643749973274493660758072),(1531,1657439570428264496),(1532,599229175598864247485581377675),(1533,1089992620221554834),(1534,14020102025498824892476),(1535,1504258906229702670),(1536,1657395038596235281),(1537,1008875042450710589),(1538,1008911879311458337),(1539,235),(1540,106390195055573522660458525),(1541,1657393389597687888),(1542,183624952004622),(1543,163425616233561760373040824326),(1544,8929021365024385925136),(1545,8929034874177625145458),(1546,8412584591307564245127),(1547,68915892971992665942253714),(1548,8412553066109837049914),(1549,6936818041062713081990),(1550,864790096045736000),(1551,824256600088977543),(1552,1035945574924869696),(1553,100067303047222),(1554,833262149740863630),(1555,6510321755),(1556,134156727500975),(1557,1116976276981882908),(1558,75264598406562216347639958),(1559,968389380350853254),(1560,1504261105521393734),(1561,8966153565944704819334),(1562,55919534564749182701256838),(1563,824256600088952967),(1564,73146948904731627220058258),(1565,14630527069),(1566,8929278042715825545322),(1567,1089950282781990928),(1568,1013429777423040672),(1569,8486321992267675230262),(1570,869297544769216672),(1571,14832845001),(1572,1121502421899878560),(1573,7969961829223346929810),(1574,6494042137350181625991),(1575,788223404620783751),(1576,1026944424327389329),(1577,9187577553475574628519),(1578,13577380165530235494448),(1579,1558304301117038618),(1580,599232500292505206097327055048),(1581,9187347846252058771629),(1582,1121502422369714342),(1583,9150422813659485626426),(1584,9150404799260976144438),(1585,74959009283906837427200087),(1586,68915892990009263474991264),(1587,1121523865061171383),(1588,1008889887535603799),(1589,1117015863091470423),(1590,8265105198913141022806),(1591,869295345141883040),(1592,134704335896755),(1593,128108541386920),(1594,14295900304),(1595,1117015867252736089),(1596,128651182694475),(1597,1103483076057931942),(1598,9039854957905986379926),(1599,75263602232830543892242582),(1600,1855553422469431376),(1601,9039773892012980691111),(1602,1049465171511795922),(1603,8634085116382599127127),(1604,8929061902373466046630),(1605,828762948696940719),(1606,1121520015226929305),(1607,9187451444438463226040),(1608,123159396434013),(1609,7121262966551994310710),(1610,8412728725739174199456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5a15dc4f11501 0x168458b44f18976 0x26ae4d58c048da7 0x31b2540c18b16fd) (w 0x1a645c04b1798d2 0x29f634a8a7c96af 0x8523f0c00d0fc1 0x1a5453942158d26)) (q (w 0x301607b8c369703 0x2bba3acc3e10eb1 0x67c5f84aef8d26 0x30de3508a9697e3) (w 0x2d3a27bc4f7191d 0x16742d84a35946a 0x2bde3508af68b63 0x314a5a7c19b181d))) (q (q (w 0x181c5704c0f9482 0x265634d899498a7 0x2b3a0d7c1bb035d 0x1a845d54acf8d26) (w 0x2ed634d8bb49757 0x2e92266c6990999 0x16645524ba58b36 0x2d2634c8b48954b)) (q (w 0x226244ac6971129 0x13f43e348998b36 0x2e9e34d8ba68f8f 0x2223e7c6930f9d) (w 0x3fa043c0870006 0x2c22044c0fd000a 0x1a543a240fd8d42 0x1d1634d8bd881ff)))) (q (q (q (w 0x2712584c00917c9 0x1a645af49c58d2e 0x29ae34c8a6a96bf 0x2222ffc69b0bfd) (w 0x5bc4264bd98316 0x230460c4be59242 0x2b5c32f86389833 0x31b60e889f298d3)) (q (w 0x51600180050289 0x91a266c3670999 0x14c4294421b8436 0x325e2c285a8991f) (w 0x1f142a489cb0ad9 0x32661dd85aa8f8b 0x2d0264dc7850b11 0x29e264ec3090606))) (q (q (w 0xeec49e4c9f88b6 0x328e1e484c29943 0x2e02652c02705b1 0x303a653c77713fa) (w 0x32ae16c8ca983a6 0x32b6361871505f9 0x32be49e85c11291 0xe9c1d5849d175d)) (q (w 0x32c637981c4975f 0x1fe22e5c7930b95 0xabc16b47938892 0xd7410a4cb38cee) (w 0x322e1408c8a996b 0x32de49c85c11289 0x32e649b85c11281 0x3054005800d0e49))))) (q (q (q (q (w 0xc0c65dc25b04ae 0x1ce265ec92511b2 0x24c4003800b001a 0x95c181830d197f) (w 0x19144814cc183e2 0xfd42f04cc391fe 0x5741fa87be998b 0x331e1f580428f7f)) (q (w 0xb5a664c0bb068d 0xa1c3714ccb81e6 0x333e2308626999b 0x1da2668c4511749) (w 0x24d2292c52503d6 0x334e498892d0c8a 0x1ce44f086451825 0x334c003800b001a))) (q (q (w 0x91c165834499a7 0x2c00681a699ab 0x1f8266bc59f000e 0x340d04cd984fa) (w 0x90c51f800b19b7 0x337e12b820e99bb 0x200a670c49f0cb9 0x1eb43154ce38892)) (q (w 0x212c29f89108f5b 0x28fc11d839299cb 0x8842c84ce786de 0x1c86373872099d3) (w 0x22c2675c23d0725 0x96c1c94ced8c8a 0x18242c74cef863a 0x318663088a099e3)))) (q (q (q (w 0x19b2679c4a50f81 0x17c46114cf58b82 0x38607082549847 0xba67bc4770c6d) (w 0x49c35a4cf988ee 0x35435a41278252 0x33f6229856e99f7 0x283a67fc64319ed)) (q (w 0x1aa453e4a0f8806 0x98c66c46a99702 0xa1c1a24d0184c2 0x34162638c669a07) (w 0xa1c3b4802d05ad 0x73466c82d69a0f 0x156c53e402d805a 0x342611c873c8ab7))) (q (q (w 0x3292685c2b50c71 0xf8433e4ca58052 0x141c07d4d0d87c6 0x9f432e4d0f89e6) (w 0x1e242d4465d850e 0x344605d834a8f13 0x14ba658c6c31961 0x3d416b4d1387da)) (q (w 0x345e0e982d49a2b 0x3362647c45b191d 0x346616b82d9039e 0x85268dc33b0725) (w 0x1a3268ec693164e 0x1dac3e5851b16de 0x319a5b7c79b12fa 0x222c33e488f911e)))))) (q (q (q (q (q (w 0xc742e78d1f8cee 0x15ec0f980b68b9f 0x19aa690c18f0732 0x1a4c5d28aa509aa) (w 0x34960c783989a47 0x9cc1624d278636 0x1e6c3a684389a53 0x18c0338a7a9a57)) (q (w 0x2c006880c80cf 0x203641080071042 0x3400580070ee5 0x26844d44d2d9252) (w 0x68a698c0791a5f 0xb52699c00d000e 0x4ac41e4d3584fe 0x34e62c2890a9a6f))) (q (q (w 0x34da69dc3f51209 0x35c40c4d378276 0x1a744ba4d3d81ce 0x3400388669a7f) (w 0x5fc3f34d418016 0x1a744c2417f8306 0x350e09688348307 0x351640980d91171)) (q (w 0x34f440880d91141 0x5c40ba87f89a8f 0x3e005800e9a93 0x1c926a0c9171a81) (w 0x2494005800d000e 0x304e0068c129a97 0x252a5ddc4771775 0x252a6a6c3dd07ce)))) (q (q (q (w 0x32126a7c3d907c2 0x10644d3894b0b5e 0x2a4453d8d4d0762 0x2bc220cc4770a52) (w 0x39c1634d518d2a 0x355609589d49aa7 0x355e17381730705 0xccc19a8051040d)) (q (w 0x77c15181a89ab3 0x3c40d14d5b8b3a 0x35c40e4d5d81da 0x3586095877a9abf) (w 0x24e1f280930081 0x358e2d185a10ce9 0x10d41dd83f5126d 0xba45b34d65886e))) (q (q (w 0x35a612f83969acf 0xa1c31d4d6b8322 0x35be05e84c09adb 0x8662c985eb0431) (w 0x1e9a2f5c261072d 0x19b26b8c6950892 0x150439849939326 0x1d761b0875c9ae7)) (q (w 0x1bba6bac25f1111 0x8e43dc46ef8896 0x150415185b09aef 0x2e0434583830a8a) (w 0x150439e4d798be2 0x12442d84d7b8a8a 0x25d45948ad10896 0x35e41b082391af6))))) (q (q (q (q (w 0x1c9c3cf87cb01fa 0x194a6bcc5f112fa 0x2c4a6bbc2a31aee 0x15146b94b1389c2) (w 0x35f630e8c889ae7 0x1ada00dc01b038d 0x2bca6bfc2eb05c6 0x19943454d8187da)) (q (w 0x1a0c30a46658c2a 0x11f45334d838cda 0x1abc37581c694cf 0xa244b786409b0b) (w 0x36263cc85dc9b0f 0xd345c085491075 0x363609b86a69b17 0x23f26c7c5070cf1))) (q (q (w 0x4ac41d4d918c0e 0x17c46c48d509b27 0x1fb63f686909b2b 0x35626cbc17b1375) (w 0x2d7c10f86e50dfa 0x1a44535817b0d7e 0x1a6442f88f711ea 0x94c3fa4d5986aa)) (q (w 0x192c3a984689b33 0x4ec314862d0dce 0x1dec52982010266 0xd5434c8b1b14d6) (w 0x1c9c0aa83829b37 0x1a644be877b0efe 0x23fc13988cf06aa 0x5c51e4d9d9142)))) (q (q (q (w 0x4cc5f880e30592 0x5ec38982030402 0x1a44535877b1b36 0x1a6442f88f711ea) (w 0x20ea6cdc27306aa 0x94c6004d9f82da 0x368e3218bfc9b43 0x1202215c42b0b4d)) (q (w 0xb226d2c64115ae 0x36a60678da7837e 0x176634785d90a39 0x181c6148da311f9) (w 0x36ae18d88609b47 0x1a5458d89fd1b45 0xf4c24c85b09b47 0x15bc0a8868d0822))) (q (q (w 0x36b62a4856d0d1e 0x22e46d7c35d1075 0x1dea6d1cda31b63 0x228413986951b26) (w 0x91a6d9c8b911fe 0xb240398db5837e 0x22e46d78db29b6f 0x5bc41d4da39b46)) (q (w 0x1fd40b5883a9b5f 0x20ea6dcc25f1b67 0x1dea6ddc81902d2 0x20ec480812b0d26) (w 0xe5c1a688b90a12 0x15244ba4dbb9b76 0x36fe47a84531b7b 0x19e26e0c6bb1aa1))))))) (q (q (q (q (q (q (w 0x36fa6e1c65b062e 0x25b46ab4dbf8d2a 0x20646a382e712db 0x31442bf4dc59142) (w 0x372607186a69b8f 0x372e1aa86991b89 0x36b447a818d1b31 0xe0c1c282e905be)) (q (w 0x1b544e587270f96 0x4ac19a871d0e32 0x238c0b38dcb1076 0x1a646d182671142) (w 0x22e430e88cf06aa 0x18246bc88fa9b33 0xba417282df1ab2 0x23dc4718b5f1b2e))) (q (q (w 0xd5434c88a110be 0x99c2b0861d119e 0x2bb26bcc8b91b46 0x141c2bd86790a62) (w 0x1f2c1c182dd13ee 0x4ac19a87190e4e 0x99c6bc88f51076 0x233c1aa86991b46)) (q (w 0x233c6cf8d991172 0x368c13388b91b96 0x366c6ac4aed919e 0xfac0c680409ab3) (w 0x141c08f811d0cfe 0x2e40d982af1ab2 0xb9416f8005017a 0xa3c6e282dd13ee)))) (q (q (q (w 0x2bb447f8d9d052a 0x1a646d182671142 0x2e645c88cf06aa 0x29c00a83d30e65) (w 0x1a3420980470932 0x5840af856d0ade 0x272c3e5815302a2 0x1c7438c86d50d7a)) (q (w 0xd740958549066a 0x14dc5f040478d2e 0x20ea053c6970276 0x368c1338daf008e) (w 0x238c47b885f1172 0x364c3dd815e852b 0x95c15488608827 0x12661cb839504b6))) (q (q (w 0x95c118800503b1 0xaac1b9828d0362 0x351c039818f0932 0x23d405c841302c2) (w 0xcd438e86bd052a 0x22e441d835d0256 0x36ea146cda304ce 0x99c14681671b72)) (q (w 0x23ea05cc0b91b46 0x8c3d7428d8c12 0xac415b811d0232 0x2e605c89028047) (w 0x355a08cc32f0efd 0x14e444d411d8d46 0xade2468656852b 0xa32209c6eb0d5d))))) (q (q (q (q (w 0x125c065428d8b0a 0x85e32182168197 0x15ec2be84ff18a1 0x195e18a8b2c892f) (w 0x190c33fc69b19e9 0x1ebe35e8d548dd7 0x1abc3ddc1331b19 0x356606e8dc895db)) (q (w 0x15fa6bcc3170729 0x2e44444d8d951a 0x18a415b862c8173 0x366624a8654856f) (w 0x6a42c386490c51 0xc7c6c746498f06 0x365e3528d969b37 0x13a6374876309d1))) (q (q (w 0x1ba660782af16a9 0x259c3b1cb8b0669 0xe1439386d90e32 0x16143164d9d8276) (w 0x2c6c3cb85e09b47 0x36be30388889b5b 0x36e615582b105a9 0x253205ac2990169)) (q (w 0x1f2462a494d8512 0x32223e4c69f0b82 0x33c4484dbb8392 0x22465ba872704ce) (w 0xb626e2c6091111 0x11545464dc9819e 0x125e0c684969b97 0x2e44be88911ac1)))) (q (q (q (w 0x20ec45c812b06a6 0x233c6cf88cf0d46 0x6cc01182d29123 0x191442640238556) (w 0xba44194dcd9092 0x9ee385827a9b9f 0x1c2e4a485371221 0xdd26e8c07907f9)) (q (w 0x374e1a3834b0462 0x1b3635686cd027d 0x191423087ad0429 0x1eb61338287123a) (w 0x9ee0ce80b104f5 0x27d607389f50c61 0x1a321b6c72106d9 0xb7c35747218a6e))) (q (q (w 0x1ec03e86cc9bab 0x37662e8867c9baf 0x19e2020c3eb0081 0x14dc0ea43eb909e) (w 0x296c2f2881083ab 0x296c53b88148bcb 0x296e0058d32909f 0x29de3b584af0a35)) (q (w 0x34ce006800b028d 0x2b443cd8a7716e9 0x304e4968c1294ef 0x51a6edc1a105a9) (w 0x296c1a54ddd80ba 0x150c39e4ddf8fc2 0x4ec53b45438a8e 0x29de09d8b748a8f)))))) (q (q (q (q (q (w 0x19aa6f0c2670ef5 0x228a6f1c59d0b32 0x1cca6f2c8f301ce 0x102428e4de7826a) (w 0x14d458d89751422 0xc00281469bd3 0x37b63ae8d7a9bd7 0x3e003800d001d)) (q (w 0x376a6f7c13b1139 0x1b240744ddb834a 0xc141408cca81d3 0xe6c1ce8adc860b) (w 0x2b7632e86788d93 0xc926f8c2730ef5 0xeec2d6432583e2 0x37d614183469be7))) (q (q (w 0x212a537ca6f0cf9 0xba465f4dcf9b9e 0x3439b4b5996b2 0x24326fbc00b000e) (w 0xc026fcc9430a6e 0x14c429643019402 0x19da6fdc3ed1403 0x117c3994dfd8cb6)) (q (w 0x38060b788369bff 0x147a57dc53915f5 0x296a1fdc13907f6 0x2bec41a4e03845e) (w 0x5bc41a4afb918a 0x2df61fa8b7c9c0b 0x381e49b8cf51281 0x38260b781790fd1)))) (q (q (q (w 0x332a705c9a91195 0x992706c0f3055a 0x20fa132c1b3036e 0x30da707c16716f2) (w 0x5ac41f4e118a92 0x1fc409587e89c27 0x364e6c988b89c2b 0x20522f5c3710bd5)) (q (w 0x261270bc17b02ea 0x5bc4044e1988a6 0x13944644e1b82ea 0x3e3fe800e9c3b) (w 0x5fc40481890fd1 0x20ac272894882ff 0x387670e88128313 0x240a70fc5491095))) (q (q (w 0x2522710c82b09a6 0x38444044e1f9c3e 0x41608281509c23 0x7ac0fa8769111d) (w 0x304a711c3090366 0x36e46444e25959e 0x2404661868c9c4f 0x1b6c5e84e299206)) (q (w 0x32609580c905ae 0x19aa5e8cbeb0fc1 0x279c4b58b290c1a 0x1c0e24a87029c57) (w 0x29e2716c0271565 0x38be16c84c50062 0x2612718cb5d1469 0x382c4894e33888a))))) (q (q (q (q (w 0x16ee2dd84c49c17 0x232c71ac13b1225 0x21fc7128cbe9c6f 0x23ec66189949c4b) (w 0x15c271cc90118ee 0x15246574e3b888a 0x25ac4c086711b9a 0x1e344224e3d93ce)) (q (w 0x38f470f4e3f9b9a 0x30fc3c64e3d8ada 0x24924c3c805130e 0x32fc66c8cd3132a) (w 0x329c2b64e4184fa 0x251c49f88490a92 0x2c0038cda994f 0x390e2e0860099b7))) (q (q (w 0xb5451b81eb0725 0x28de157829283d7 0x3202722c0731479 0x26545d5897d0d02) (w 0x15aa640c4450b82 0x38ae3cd89cb1c56 0x1ef4225844f0e05 0x25f40c18ad1132a)) (q (w 0x4b445d41838b82 0xae44e7444b906a 0x9241c8426584ca 0x29045aa8c888723) (w 0xe8c2fd80fc8e07 0x194417e87170dce 0x1ef43c686010c9e 0x25f43cf85c10dde)))) (q (q (q (w 0x20042f88c548e2f 0x30f62f88c3c9c8f 0x24e449b864517f9 0x98c6fb4e49927a) (w 0x2c044b3883c9c97 0x37de4218df69c9b 0x1ef44c28453130d 0x36fc481498792fa)) (q (w 0x13443fa883b1c9f 0x261e3308561130e 0x23ec32284d11129 0x24f449c88450ffe) (w 0xdbc1b88e4a912b 0x392e42183950732 0x23f2728c4530fd1 0x38644034c87990e))) (q (q (w 0x2024269883a9c33 0x26142a48e5089a7 0x386670c8e5395a2 0x1ce272ac6451329) (w 0x331a392c7251c86 0x7c0494cc783f6 0x24e2d08418803f 0x32ea20cc1991ab5)) (q (w 0x1a8c6d04cbb924a 0x32ce1838cb29ab7 0x173a664c0bd1991 0xc6c69045cf8366) (w 0x1bbe34a86ee9a43 0x3152530c69714c1 0xea45914c558d36 0x172e2cc85ca9647)))))))) (q (q (q (q (q (q (q (w 0x16425d7c49b175d 0x66c67445918336 0x8e158802299d3 0x392a5bec16b16f9) (w 0x5bc0234da18316 0x2aae0ce8aaa808f 0x124a0eac69703a9 0xc3444744938d2e)) (q (w 0x2d565208b54911f 0x1032374ca410dd1 0x1a74589440d8d46 0x1c8634b87209627) (w 0x339a591c3e11645 0x1a7c6b34ce78606 0x1e9e34a87a69acf 0x383a0c2c1850925))) (q (q (w 0x1845fc4493831e 0x37dc2f88a609c1f 0x2986696887f19a6 0x120c24e83ab0bc5) (w 0x17c448d45e38f2a 0x19ac552868a9c97 0xbcc4b589fd0a96 0x2b3c4f38b1b1a3a)) (q (w 0x334272bc64506ba 0x186c328864f05f6 0xbee33586710c2a 0x22f2668c12b107d) (w 0xb5c0b082870256 0x28f43cd80cf0d7a 0x396e26c882a9cb3 0x1af40b38cd102c1)))) (q (q (q (w 0x3645804cd18f36 0x2bd62988af49cbb 0x20d272fc6bb18a9 0x2972730c8bb0a7e) (w 0x244467288c908c2 0x218426c89809cc7 0x39964068cd3197e 0x2522392cc630e49)) (q (w 0x32ba631c84b1cc6 0x1fa2731c601159e 0x14c424b4e6782e2 0x39ae0b4884c9cd3) (w 0x389440684d910c1 0xdc41b78cbe9cdb 0x39c60b48b009cdf 0x3144739caf90afd))) (q (q (w 0x39d624b85530aaa 0xb741818e6d197d 0x2c0c0b48e669cdb 0x340d08c5c9607) (w 0x388c5e880070016 0xc34520866106de 0x7d44474e238466 0xeec4854e678366)) (q (w 0x39e625b87911cef 0x2ffa73dc5f118a9 0x257c3004e7d8892 0x15343984b17962e) (w 0x13644124e7f8352 0x343924e8191fa 0x1c9643080070016 0x24ea741c25b012d))))) (q (q (q (q (w 0x27f47148bff112a 0x15bc3ba8777141a 0x1eb44824895888a 0x225448f892111ea) (w 0x62c0428e0f148a 0x91c0398ca501f6 0xb64142833b067a 0x25c0e48c8905aa)) (q (w 0xe4c1a681b302ce 0x3ea3d6c3091d06 0xcec05e8247194a 0x25c0e482d505b2) (w 0x6cc3d68d2706e6 0xc2474183930362 0x225630480968f5b 0x25c43c647ad8f5a))) (q (q (w 0x292c3c6497198aa 0x383e14281a49497 0x201467e84530ab5 0x114e48f89491282) (w 0x25c22adc23d0689 0x156a4b8c5f10c8a 0x1e7c73d4e419c82 0x25f4490891b1232)) (q (w 0x97c1248167130e 0x114a742c0970726 0x97c742891f1c3e 0x25c0b383930492) (w 0x25f43ba8e3c88a7 0xc2c63b82dd02ce 0x2484567891c9c7b 0xc2c63b82dd1c7a)))) (q (q (q (w 0x247c70f8ad09c7b 0xc2c63b8e3d1d0b 0x25c304816708a6 0x247472a891888a7) (w 0x134445e4e3d9242 0x181c2294e879172 0x17c62a4453812e 0x20ac02fc5850be2)) (q (w 0x23ea744c823104e 0x136448188ff00be 0x39ec65d405f9d12 0x7fc51f87091d13) (w 0x3904740824900be 0x17e4be879f04ae 0x28fe3008e63196d 0x390647d84d91045))) (q (q (w 0x209c731c6451055 0x17043368cc309b2 0xb74745ca3f1c82 0x25f43de805f0726) (w 0x114c0c780970f5a 0x337c66c855a80bf 0x33522adc9310726 0x39b451e820900e6)) (q (w 0x20a406c855b071e 0x59c04b805f1202 0x17e229818f0f5a 0x231c46184d912e1) (w 0x231440988b91196 0x330c72e882a8ab7 0x25c662a89950be2 0x39b649e835d1c91)))))) (q (q (q (q (q (w 0x26544b88c3d1285 0x25c671f8e6d18aa 0x17c472dce5b1205 0x25c47408e4118aa) (w 0x1e7c3de87cb0d7a 0x156e2ad897d0f36 0xb744be87bd1d15 0x25c62ad82490726)) (q (w 0x364745c12b16e9 0x2324747c84b1d1b 0x17c4b889011052 0x17e229818f02ce) (w 0x1ef44f883bb096d 0x351426c86450f1a 0x22e446588c71186 0x3002229c8c91026))) (q (q (w 0x26544be8c3f0f3e 0x2e743ff49718b82 0x20aa4b8c9711472 0x3a464048827196a) (w 0x240c41d835d1c51 0x15dc2988e9109b2 0x1e7c3e5861b0876 0x390426385c112fa)) (q (w 0x20a24b8c45312e2 0x17a747c9011d1e 0x38aa02fc895180e 0x334c43f854909a2) (w 0xdc46a08df710c2 0x329c48e4e2b86de 0x20ac72e88ca994f 0x265465386451d27)))) (q (q (q (w 0x1ef463b8e391c7e 0x1f2c724879b0d7a 0x21dc3364ca792fa 0x17c42a589951c73) (w 0x246c4af8d1d0c8a 0x2194490891d107e 0x62c4c3891511ca 0x1ef43e58e49194e)) (q (w 0x38ac0b3897d0f3e 0x387c5924ca7869a 0x25042f88949123e 0x329e1a68ca71292) (w 0x1dd4715ce1f186d 0x181c6534e9592fa 0x17c3d680970c12 0x25ac3c68d4a994f))) (q (q (w 0x17c426c868b0fa2 0x2184669887f101a 0xd341b783711a5a 0x317c3228a4a8f1b) (w 0x232c46388c30be2 0xbf2525c8c51172 0x93436187151cba 0x78c6618c3f0546)) (q (w 0x28fc4ca8de31c7e 0x1e6c35e897d0f7a 0x279c53f85c112a6 0x1614258809485fb) (w 0x136440488271602 0x330c5fe89028d87 0x1f2c17e8e810d86 0x1af44f38a7f12fa))))) (q (q (q (q (w 0x25f43e58e490f36 0xddc3c6855b1496 0x3a2c464455b869a 0x212c41480d91cde) (w 0x2d022adc55b1202 0x1b0e1b783710c0e 0x24f449c8e571045 0x38fc17e886d11d2)) (q (w 0x2e7217ec97d0f7a 0x1c563f388090256 0x139c5d24a4b89b2 0x19b412882f309be) (w 0x240c3fa88190d16 0x292c4a989511986 0x29fc17e8e410b82 0x25f44f387bd0f96))) (q (q (w 0x114c747897108a6 0xd341bb855b0d86 0x329c0c78191112a 0x59c15e87ad00be) (w 0x13641ae880880bf 0x3892179cdb118be 0x96c1ca82dd0606 0x1e3473742fd84ae)) (q (w 0x96c17e84538c0e 0xc2471242fd98ee 0xe5c1cc837105ba 0xbf663b82fd154e) (w 0x32ec3e884d11735 0x35045308cbf19a6 0x96c1b786071406 0xc2c1cc839519be)))) (q (q (q (w 0x1824195809705fa 0x399217ec09700be 0x95c12d82dd0606 0x38f40bf898689bf) (w 0x247c0bf8e948ab7 0x5fe63b825f0ab6 0x20fc45e86bd1601 0x1fe22adc9870f36)) (q (w 0x156c361ce091c26 0x156c74a891e8ab7 0xdcc01180cf0d86 0x18240bf830b072a) (w 0x29ca011c25f04ae 0x247c4a489411c3e 0x181c4be87cb147e 0xc2c3048c77069a))) (q (q (w 0x8c1cb839905ba 0x8e02f809705fa 0x203443084d9136d 0x330465e8d2d0e12) (w 0xe5430382dd0606 0x95c12d824906ee 0x17c04b825b08a6 0x2d9462a417f912a)) (q (w 0x32ec3038d2d0be2 0xdbc12d834d0492 0x39bc66986090466 0xdbc384809704b6) (w 0x5fc18583950466 0x181c3c6417f80be 0xc2464e8cbf0c12 0xe5c1cc83710616))))))) (q (q (q (q (q (q (w 0x5fe02f817f154e 0xdcc17ec1bb0711 0x137c1c4c39504ae 0x114e02f817f012e) (w 0x5fc04b830b0711 0x3a421c4c05f08a6 0x2c9c7148c5f09b2 0x28fc263857b0a62)) (q (w 0x126c6294453869a 0x2adc2bd8abf0a1a 0x181c4a08b810a62 0x2524631897d0f96) (w 0x8c22989451202 0xe5c1a6817f012e 0xe241cc830b05ba 0x8e04b860900be))) (q (q (w 0x17e6348ce70ed1 0xa1c04b8593199a 0x1c247298d4082ff 0x25c12b825f04b6) (w 0x31dc04b8c8b0713 0x3a346fb44538046 0x322c60c8861101a 0x95c12d838f02ce)) (q (w 0x137e011817f012e 0x350443084d10711 0x322c04b825704b6 0x8c04b838f02ce) (w 0x3221c4c4df031e 0x32fc70f884b0502 0xe2448f89491192 0xe3c0b384df031e)))) (q (q (q (w 0x5fc04b825704b6 0x1f1441a40c98046 0x22f446185c10ce2 0x3221c4c1671196) (w 0xe2446440c9871a 0xe3e58e88448713 0x59c2e08b17195e 0x31dc7428c770c02)) (q (w 0x2bd45c044df82ce 0x131c179855b8f4a 0x17047408e5b05e7 0x3974422478d9c86) (w 0x1eb647d88c31046 0x20a44648e5d1095 0x1eb43c687c59202 0x25f43cd87cb0d7a))) (q (q (w 0xe4c16e830b09be 0x59c0bf80970c0e 0x20d2064c0230192 0x137e46588bd163a) (w 0x1af458e8e5d1039 0x38cc41f49718f36 0x2c7441d497192e2 0x24824b8c97111ea)) (q (w 0x114439849878306 0x59c4b884de9497 0x25c604787a489bf 0x17044a884df130d) (w 0x378c4f38a7f02ce 0x137e63b897d0f7a 0x59c49e838f1231 0x261c26f8e84930f))))) (q (q (q (q (w 0x137e0b3861d18ee 0x1e9417d808f02c5 0x204c46287f11a8a 0x211c4b882fa94c3) (w 0x36472e8a3d0fd2 0x1af44be87bd0f3e 0x23c0b049718f36 0x1fd46c987a505f6)) (q (w 0x1ef43cf897111fa 0xbee3cd86bd12fa 0x5844b8c08f18a9 0x209409585f10f4a) (w 0x298417d87e71012 0x1af44be87bd0f3e 0x17044a989510f36 0x213217dc9e714fe))) (q (q (w 0x3a02530c9031d26 0x1f142e082fb05e6 0x137c0c887ad14c2 0x25f43cd87cb0d7a) (w 0x59c0bf80970c0e 0x17c44b842f38046 0x20fc48d87a51cb2 0x38642e089210ff2)) (q (w 0x25f43cf8167130e 0x20ec6df87f485f7 0x17c44b887a489bf 0x13443fc891b19a2) (w 0x63c0c5816709be 0x1f162e0897d0f3e 0x25c649084d11205 0x137c3e284d11231)))) (q (q (q (w 0x59c17d8e8712e2 0x2e0217dc18f0316 0x247c4a489411c3e 0x63c4be87cb05f6) (w 0x3241a6838b05e6 0x8c0bf80970c0e 0xe62064c0970c12 0x2c5a179c0c908a6)) (q (w 0xbcc16e8e43071e 0xbce63b8e8518ee 0x252449081831279 0x187417988f11266) (w 0x2c5a179cc770046 0x9241cc891f05ba 0x246c4af85f10c2a 0xbee70d897d0f3e))) (q (q (w 0xbec49081751055 0xbcc04b80c90c0e 0x95c0d7837285e7 0x3241cc839504be) (w 0x6be011817f012e 0x1c94543821d1cfd 0x249446188451132 0x1944327886d11d2)) (q (w 0x19bc72185c90b8e 0xb7418183090ce2 0x1f2c3de8de3035e 0xbee011817f12fa) (w 0x2afc4f4849b0a19 0x14c467286430af6 0x17c41ae8a870d16 0xe3e46489411096)))))) (q (q (q (q (q (w 0xbec16e878d1c81 0x324303838f035e 0x2c6c38d897d0f96 0xbcc011817f012e) (w 0x6bc16e878c85f7 0x181c17d8949127a 0x5fc04b897d0f96 0x34b20d7c2f30046)) (q (w 0xbf41ca42f39d12 0x95c1b9830b0732 0x6bc1858399072a 0x5fc04b80c90c12) (w 0x2d6c16a40238046 0x5fe0b4883e8193 0x2484322895f1325 0x1efa0d7c91d123e))) (q (q (w 0x92417942fb825a 0x59c5ba42f384b6 0xdbc1a18395024a 0xb5c16a80cf0476) (w 0x25f43cf82f304fa 0x1fc123423b99be 0xe3e722824685fb 0xb5416c833b019e)) (q (w 0x34b46698bfc88a7 0xd341b784530392 0x8ec1cc839302ce 0x8ee66f897d0f96) (w 0xe641088167071d 0x305c06780f7034a 0xb5416c828504fa 0x32bc2c285a9037e)))) (q (q (q (w 0x251c49a8943127a 0x276a1c7c9e714fe 0xb5c1a18171019e 0x97c66c8e6f100a) (w 0xb52229c93104b6 0x7242988ce500da 0xe4c1a68e6f1702 0x17741f681ff08a6)) (q (w 0x25042c285f115d2 0x8ec4a2893b1052 0x25c0118cdf071e 0x2c6c3cb897d0f96) (w 0x8ee12b82f280db 0x334c33685c11a95 0x6bc2728e1085e7 0xe5c0b38a3f0eea))) (q (q (w 0xb7418482f306e2 0x1b4181823b0f7a 0xe3e04b897d0f3e 0x1741668ba30109) (w 0x8241b88abb068a 0xe5c66a838f0322 0x131c3cf80230476 0xbcc1048371147e)) (q (w 0x1b416e83030612 0xe3e04b897d0f7a 0x58c229c3b31711 0x59c03985850b4e) (w 0x251c4a1893d195e 0xe3c12b839719aa 0x131c17983710412 0x267c04b8023147e))))) (q (q (q (q (w 0x29fc4be87bd0d22 0xc2418182dd13ce 0x35435642f380da 0x1bf40b081630156) (w 0x59c02a820500e6 0xe5c57485dd19aa 0x16142f8821d0412 0x25046608cbf1cde)) (q (w 0x23bc4a4893b1052 0xc24179894510f2 0x267c3cb806d0606 0x25c19586911636) (w 0x3334143805e80db 0x25c303858f00da 0x17042c2878880bf 0x304c6698cd9124a))) (q (q (w 0x337c0e48cbf1a5a 0x6fc13e8267012e 0x332c14380f305b2 0x301c011805f0616) (w 0x1c246e0823a80bf 0x230c736884480db 0x231458088468477 0x8ec62a85f105e7)) (q (w 0x1f2c3cf8691133e 0x201a1c7c16712fa 0x33c1c78caf1802 0x325a26fc97d0f3e) (w 0x251c4a1893d195e 0x137c11f89f28cdf 0x1b412f824904fe 0xe3c33744df80be)))) (q (q (q (w 0xb5c16a80cf037e 0x279c53f809709be 0x250a1c7c05f0492 0xe3c63244df8b0a) (w 0xe3e04b806d0376 0x25244a08d711009 0x25c124825f071e 0x3145d985aa871f)) (q (w 0x322414981bf05a2 0x10bc3d242938556 0x6fc2d58a3d05e6 0xa4c16b82d5019e) (w 0x29fc348899f0b82 0x25f43e58e4913ce 0xa4c06442f3869a 0x32bc2c289e714fe))) (q (q (w 0x3264a38943127a 0x16a42e285c31315 0x2f541008e27037e 0x1a3c2ee864d0c96) (w 0x1f2c4c687990d16 0x25f46a885f10b0a 0x24bc49d88c91282 0xbcc4a2887911de)) (q (w 0xe4c0b3834d0192 0xe3c011805f0732 0xc0c03680968193 0x156c1ae8dcc8527) (w 0x24fc46384e5035e 0x131c3e58645104e 0x25f43de866d147e 0x130c0678e70835f))))))))) (q (q (q (q (q (q (q (q (w 0x161404a83b31b9a 0x251c4a1882b1196 0x8c2e0866d035e 0x1ef4348899f0616) (w 0x131c4f38a7f12fa 0x32416e805f147e 0x25f43e5823a835f 0x262a0d7c05f035e)) (q (w 0x1a2c5ea84950c9a 0x170c425835d150e 0x24bc47788790b8a 0x1f2c10e85850be2) (w 0x8ee6a8879912fa 0x176c11d842b0f49 0x17c42c2898d0f32 0x23244a08cbf1aa2))) (q (q (w 0x6bc4a289491276 0x17c06483030612 0x190c67b8e608193 0x9520d7c68b0d1e) (w 0x6a4382873108a2 0x131c72181e30dca 0xdcc522821d0ab6 0x12542e087a5081e)) (q (w 0x1a2c328859d1702 0x8ee1bb85f1069a 0x18f452284f10ab5 0x33dc11d828105ae) (w 0xd345c0868b0c86 0x17c462a82490726 0x1f7211dc5c10046 0x244c4158255819e)))) (q (q (q (w 0x2f5c182880705ae 0x163c036825f0502 0x99c6b042f39196 0x4ac3b1438f9996) (w 0xe3c415842b9ce2 0x213434886bf133e 0x232c1798393069a 0x2092179c691133e)) (q (w 0x391c16b890d04aa 0x97c1408bd7060a 0x23142c7824900da 0x1afc4cf842a80db) (w 0x11c48d438f8d22 0x2094665818f04ce 0xd344238927071e 0x231403683990726))) (q (q (w 0x254c04b82f30476 0x1e7c3e58a7f12a2 0x1a444be89e7133e 0x17c2c780230b82) (w 0x95441140478192 0xc143ff82d71216 0x32ec12f828117ae 0x2112036c99f012e)) (q (w 0x190c67b890b0a7e 0xe4c1a68b810d16 0x1a444be87cb00da 0x24f446189370be2) (w 0x17c2c78023008e 0x33fc48540478192 0xd74543853f0d16 0x8ee149804680db))))) (q (q (q (q (w 0x95645e8e1d0711 0x116c149c6f10981 0x190c67b88bb1762 0x1e8c4ec896b0cda) (w 0x26dc62a84c70f3e 0xbce2f885c105ba 0xc16327854b0d11 0x14721c4c44d1495)) (q (w 0x1cf445d812d07e6 0x190c34284e719ee 0x27644b5866d0ce2 0xe24309879f0f46) (w 0x17c41b481a90d6e 0x94442b88b7117e 0x20d418281af05e6 0xb7412a81910fe2))) (q (q (w 0xc2c40985f10b82 0xc241818c19043a 0xe5c1a681ae84ab 0x3242c7802304aa) (w 0x17c02385f10476 0x9561c481a8835f 0x15fc0c887f104a2 0x194426384e5117a)) (q (w 0x19b4338843b0c9e 0x1aec4b586150c26 0x8740d787d30fa2 0x22dc42b8c191026) (w 0xc0c16e805f117e 0x170402383090616 0x30ac41f41af8be2 0xe2604789a885e7)))) (q (q (q (w 0xbce5228a8705e5 0xd7441e83890fd1 0x59c179855b0322 0xbce26387a50be2) (w 0x15fc1a68a451701 0x190c67b82f3072e 0x131c21d86150cda 0x1aec4cf87bd0f96)) (q (w 0x1a444be8e430f4a 0x8c2f881af1aa2 0xc2c16e80c90b1e 0x6be2e0823b008e) (w 0x39341ae853f0209 0x24340b388470276 0x12a4133863c820b 0x15ec2ae884708e2))) (q (q (w 0x33dc4868105156a 0x1394336891b0c86 0x1b5c35f87bd098e 0x1a444be8e43133e) (w 0x8c0d788c5104a 0xb74064805f0b1e 0x4162e080470616 0x382c0d7c079100d)) (q (w 0xa4a11dc1670322 0x2ad42bd855d08e2 0x24843218cf70476 0x1ef426381890cda) (w 0x1a444be8e43133e 0x163c01185c1020a 0xc2c16e80c900be 0x1b44224047808e)))))) (q (q (q (q (q (w 0x24dc2f8897d0f96 0x8c023893d1186 0x11e064805f0b1e 0x2a1c3458cff19c9) (w 0x25f43e5884b06ba 0x25042f888c90046 0x163c06480471292 0x226a011cc0700be)) (q (w 0x1c644ec833516e2 0x17e0d98dba808f 0x8a036cba510ed 0x11dc2934023912a) (w 0x4161ae8a228193 0x8ee41381691091 0x11546288a8b155d 0xbce29f8cb48527))) (q (q (w 0xe62184c30900bd 0x2a3c2d6438984b6 0x130c22d83b30c5a 0x6fc64b438f8982) (w 0x10ae580884487e7 0xe3a226c2851a29 0x17045fa438f8b0a 0x25840c487bd104e)) (q (w 0x114651f897d09ca 0x2372273c44517fd 0x13c646c88e11caa 0x20ac4118e55104d) (w 0x2bf22adc4f105f2 0x333463487690486 0x16ae14385931852 0x16b614389911565)))) (q (q (q (w 0x156e2b0855b08a1 0x207c41285f110ed 0x25840c4895112a6 0x19a433384e509b6) (w 0x156c3cf87cb14fe 0x15844be89e708a2 0x25a228c023180e 0x1146228855b8b56)) (q (w 0x16ae0118e171c65 0x15945af8aef0471 0x1f2c377840d0e7a 0xd544be86bb0e4e) (w 0x202c40b88151aa2 0x38740c48963103e 0x16ac27284db09c2 0x38ca0c4c02308a2))) (q (q (w 0x8c278845182f6 0x19142f88e3889cb 0x238446e88db0b82 0x233446a885b11b2) (w 0x24e46848c5489e3 0x30f4377887511da 0x136c2ce86630c8a 0x17c43e745ab89c2)) (q (w 0x23ec47e85c10c7b 0x32dc31e893e8cc7 0x8e46bd87448c7b 0x332c16e83871c0e) (w 0x67c1d0859704ce 0x116c31e86270c56 0x16ac33180f30982 0x138426884c715de))))) (q (q (q (q (w 0x1f2c3de879f0e4e 0x16ae58d8a5312fa 0x25c44a180f3071d 0x13c42d5893d128e) (w 0x131c01185610c0e 0x1f2c3de879f09b6 0x29fc58d8a5312fa 0x5ec278438f93ce)) (q (w 0x1f2c3de879f09b6 0x8c1c7860712fa 0xe3e0c484e5012e 0x13960d38ccd1bb5) (w 0x27ca278c55b071d 0x397a2adc2db018a 0x390c6a885f103c6 0x236447088db0e2e))) (q (q (w 0x114446688d510b6 0x40415e80970c0e 0x21ca2d5c0230312 0x238446888db0a6e) (w 0xb6411c8a508c57 0x1bbc2cb81bf0e7a 0x25444a985a7145a 0x2e0231ecaef0b82)) (q (w 0x242c49b83550a6e 0x5ec31e46639186 0x1e7c3e58a7f0cc6 0x136c4be89e70e4e) (w 0x131c26183b309c2 0x8c268889101e6 0x1d342228c308c7b 0x18f44a189130f36)))) (q (q (q (w 0x116c04b86070c56 0x130423b84c30766 0x131c268889101e6 0x624278838f0b56) (w 0xa140d141898046 0xd2a1c7c349068e 0x3802278c213050a 0x5ec46c45ab82f6)) (q (w 0x18f60bd885c8c57 0x198e46d87e511a1 0x237c0bd81891d29 0x328a0c4c0230312) (w 0x19be24283a70936 0x1a160ce819f0c59 0x236a372c4611b45 0x1bc646c88dd131e))) (q (q (w 0xe3a337c66f14f1 0x3144b7438f9452 0xf6c1ef811e8e0b 0x23842a48836823f) (w 0x1c2616e8d9687b7 0x190238bc21f04f1 0x331238cc0c10186 0x11946ff47258b0a)) (q (w 0xe0c5c283348ec7 0x341a396c72d0e3a 0x8441a54789999a 0x1e8e32c8b0e8f1b) (w 0x149a3dfc4f31ac5 0x2c8c22c44018802 0x1f46167867c8f8b 0x2b823e9c0f51799))))))) (q (q (q (q (q (q (w 0x43462544018802 0x21de2c980968fbb 0x2b8245bccf3153d 0x1aa24a8c3ab08e6) (w 0xd9c5c046a984a6 0xf061e0894a92c7 0x6ec0da83231481 0x25be6ad87ee8647)) (q (w 0x232a4b8c5f10bbd 0x20d4462898792c6 0x23f44b189029317 0xf6425e49919076) (w 0x26de20b84049327 0xe641cb8a471391 0x1aa61b386a89447 0x46c09082b30199))) (q (q (w 0x213e427889e8567 0x28a64a18c571225 0x201a523cb811219 0x5b43f44a4b96fa) (w 0x35c4104a5182ee 0x4ec28d4a619152 0x2a3e22d887294e7 0x236a539c86f14e5)) (q (w 0x2342557c91b02f6 0x2d845c04ab782f6 0x25fe4bf8b7295eb 0x205258bc16d1079) (w 0x20225a0c83702d2 0x1d7c4194b5b82e6 0x2ce23afc84b1012 0x2ce634a883d0be2)))) (q (q (q (w 0x177c62b83311701 0x25f43cc876b0f96 0x17c434a8d510f36 0x1a845684b6587ea) (w 0x2e162b0855896e3 0x29f25c4c0791371 0x277c5a84af595ea 0x232c46288351316)) (q (w 0x2dbe6f08b6e9317 0x155e1d283a70aad 0x28a255bcab71209 0x2d944234b9b90de) (w 0xd740988b6e96cb 0x1a542988b651747 0x24342988b3896cb 0x115c2bf4b3996ca))) (q (q (w 0x2ce66038b3896cb 0x2ece17581c1058d 0x332a37cc0bd0df1 0x358c54f4bcd8626) (w 0x2e044ef8c56953f 0x19d42d7863693bf 0xc745508c4897eb 0x12945fa84bc9543)) (q (w 0x38d45cd4bf5893a 0x2ce435185310c0a 0x5ec20d8af29737 0x2ce45cd88e08837) (w 0x2d1422d8a5c9737 0x244c2988c47109a 0x2ce45cd88e10d46 0x267c3a4880694bb))))) (q (q (q (q (w 0x31043b681670322 0x2d1422d849d1136 0x14c4623884d1c6a 0x1a6c4a4476d9226) (w 0x297459c876c9737 0x116c539476d912a 0x155c4908b450d42 0x244c29888950eda)) (q (w 0x2e8c41b45579672 0x5b45ad476d9426 0xd5409d8b6e94bb 0x1db62798a130eda) (w 0x20f417c817d12fd 0x1db4488881b11a2 0x13cc50984f50a62 0x17043af476d8aae))) (q (q (w 0x8c5d1884b108a 0xbb4721475f8d2a 0x242c34980231146 0x22543af89111036) (w 0x14c427984f50eda 0x31223afc557098e 0x14c42e6476d84b6 0x241434a891b07ea)) (q (w 0x1736603875f170a 0x2ba21c4c31b0711 0x29b4023475f87ea 0x5f41c187270e56) (w 0x14c4510869f05f2 0x11e71a884d1226 0x28a4508869b1635 0x22ca0bece351292)))) (q (q (q (w 0x1a6c0118e4305da 0x23840be8605127a 0x13d44a4882b008e 0x155c263853109e6) (w 0x2a3c51a40478b9a 0x2eaa0bec9430b1e 0x173449084c70a62 0x180a023c557008e)) (q (w 0xf0c27c455788ae 0x213c3bf889e8787 0x234c0b6883e89f3 0x27ac0af45ab8b56) (w 0x180e4ee83388b9b 0xe1a34fc19116c9 0x98c624472b8bca 0x27ae304808c92ff))) (q (q (w 0x2d02509cc470ab2 0x21cc4234a5d94ba 0x284428d812d14db 0x163c51a845b1636) (w 0x146e2988a151426 0x13ac25e85b71689 0x311c28d849d134e 0x12742f444eb8ab2)) (q (w 0x16de303808c8a37 0x13ae623855909d6 0x17a6426816d11c1 0x291c4fe8a151635) (w 0x244c41e83670a62 0x311c2db84eb11a2 0x2ec453644eb8ab2 0x2e6a50acb1b1422)))))) (q (q (q (q (q (w 0x28540be4a6d8d2a 0x163c28d8a3508b6 0x311c2988a6d1426 0xd346b5417d8ab2) (w 0x1f2c2248a470fee 0x182c2e0897d0f4a 0x24343498a131216 0x14c40be89131222)) (q (w 0x27520bec55909d6 0x212c45884eb825a 0x311c2db451b9052 0x22d20bec17d0ab2) (w 0x1124354498b9316 0x17543e881d88d53 0xdd411981b1048e 0x17403184c3068a))) (q (q (w 0x374c6f581470792 0x196c04684f31316 0x11ec2798a9f0c66 0x40c266408d9656) (w 0x1fdc0c6881b02be 0x374c09281510d52 0xd9c3eb899f0dae 0x20f4468890d12c6)) (q (w 0x18cc04689131176 0x2a7c59586430cb6 0x11c29881671426 0x15640be84f3188e) (w 0x358c5fa87a2808f 0x1a54344408d89e6 0x54634a8a148207 0x5444268a4b1285)))) (q (q (q (w 0x17c434a8b2882a3 0x544489890d099b 0x2a7c595864308b6 0x3104023819113d6) (w 0x13cc6238531011a 0x15642db855902fa 0x8243f04047988e 0x35bc625408d8506)) (q (w 0xd24046834682a3 0x5f67258920811b 0x156634a86a311c1 0x2d122dbc5c112dd) (w 0x1d22250c49d0942 0x1a54490465b82ee 0x5ec48f46a98d42 0x246c5be87f88daf))) (q (q (w 0x340a3e8c905107e 0x3162031ca3b00c6 0x25be0238b450942 0xbce1798a5f0951) (w 0xb6c60280f50345 0x27ae34c8aea9317 0x12e24b7ca9512dd 0xeec25c49ef93de)) (q (w 0x21141ae88c29427 0x291e50b8162942b 0x292e1fa8d6511f9 0x2eb21f5c3eb0aed) (w 0x20ec45c84a913ba 0x350a254c90311e6 0x75a52fc15f12ce 0x377a539c30d18fa))))) (q (q (q (q (w 0x1a5443f4a8f9a66 0x2d0618e83171673 0x338c03c8a4717fd 0x291e40188ff1272) (w 0x201c5adc0791cf9 0x1b7c4e686950322 0x2d94556880696cb 0x182434a8903127a)) (q (w 0x59c0c8818f1a8e 0x2dbe30485d496cb 0x172a5c2cb7d1285 0x2e6e30d8619045a) (w 0x270a229c453086d 0x1cf24e1c07904a6 0x225a26ec4dd09c6 0x304444b4bab8c0e))) (q (q (w 0xc1c63d8678975b 0x9fe13f8d1497eb 0x15ba54eca9d0c29 0x2e025fec43d0a6a) (w 0xd9c4244c198a62 0x2fcc2ea4c2b928e 0x30fe0958160987b 0x1cca623c0d10d69)) (q (w 0x172a62fc48b0166 0x2a40af4c6383d2 0x2b9a054c0d10212 0x304a573c69d09a2) (w 0x2122609c31b062a 0x25540514c6582de 0x4940b24c7b8236 0x26864d0816498fb)))) (q (q (q (w 0x32261cb8257112d 0x2eb6424816b1759 0x322e1bb81670732 0x984401816b1091) (w 0x125a130c23b1826 0x21240b5880318f6 0x45c1308397046a 0x24740b3892d022a)) (q (w 0x8ec6458c1318ca 0x1dac6c08068993b 0x1e6c00f80350e6a 0x243c0a4811b018e) (w 0x314454a84a7093a 0x21240b5880308ae 0x8d411888c7051e 0x14c40b3892d06e2))) (q (q (w 0x32742bd857f1912 0xc5460989450d36 0x322c185831b063e 0x8ec632891d02ce) (w 0x26403989a0803f 0x2124095816b1006 0xe5c1b88235118e 0x4444a2869b04c2)) (q (w 0x8ec0b3831f1826 0x2eb200fc01f019e 0x59c00f839906ee 0xd6282869e803f) (w 0x7c46e816d1091 0x10e1f48042803f 0x8a034c7710a9d 0x89c35b40c793a6)))))))) (q (q (q (q (q (q (q (w 0x52654c88da8237 0x344211dca171cf9 0x2fc3ca4261850a 0x32a4123428f8282) (w 0x504278828e8617 0x129e1a68c1887d3 0xb5c0e882850341 0x191447044f185b2)) (q (w 0x266e4cd8434942f 0x76254cc6051841 0x2eb65de8bc70362 0x15b43bc86bb15ed) (w 0x19e433b84c70b7e 0x304e23089d08ef3 0x3196139812b13e9 0x2e1a644c4610a3d))) (q (q (w 0x16144a04b878892 0x2b2e565851e9917 0x286603c8a191559 0xc66190831914b5) (w 0x213a190c76b18ad 0x36450c45e58bca 0x28666428674909f 0x213a23fcc5908fd)) (q (w 0x118425c484f8776 0x393452f88ba98b3 0x18a43d889e694bf 0x329e298856e993b) (w 0x2e8a1dcc3b90b4d 0x140c2ea4ba38a7e 0x32ee0b98ac6996b 0x1a2a65ecb330971)))) (q (q (q (w 0x292c21a4cc1964e 0x2fb65f68b1a9497 0x14ec28f83fb1bcd 0xef41da8a110a7a) (w 0xfd43c58b1b10e6 0x16742cb8610876b 0x66c0cf85e0877b 0xef41cd83b487f7)) (q (w 0x1e5c1fd84610f16 0x20221dac3f51636 0x6440c787e915a6 0x10c425c43bd82ce) (w 0x25a1fdc51f02ca 0x5ac5ce4ad39952 0xc6c0b488189953 0x367c4674cd19076))) (q (q (w 0x23d4063881899ab 0x20ec05c816f02d2 0x2a9a063c9030d2a 0xe62672c1671aea) (w 0x3394430826319a2 0x31e0b380c70bd6 0x3352551caa315e1 0x224a063cdb3018e)) (q (w 0xc5c6fe48938562 0xdbc1b8886099a3 0x17c434a8cc099ab 0x98c66a83949983) (w 0xa42672c1910732 0x14142ab4cf3818a 0x155e18a8daa8a0b 0x25f2358c29b0d61))))) (q (q (q (q (w 0xde454e4cff8ab2 0x17c433c86430d16 0xb742ac8daf11fa 0x1f2c3cf88cf13ee) (w 0x20ea684c90319fe 0x131c28388f51812 0x156406389031a12 0x2284173881913ee)) (q (w 0x27de67f8775119e 0x217c0b0807b1ab1 0xd1c09280c711c6 0x1af416182c704ce) (w 0x1abc4f3879b0d72 0xd34113835f049e 0x23dc3938383070e 0x27dc41d80c710be))) (q (q (w 0x2e44508559119e 0x240a1afc55912fa 0x131c2838901159e 0x32324fbc18f0af6) (w 0x1d145c08901069a 0x1d1429889f68e8b 0x35a23a2c8fd1206 0x36fc6c587f50316)) (q (w 0x240c4fbc8f5018e 0x20ec6a387458e8a 0xd7c44488a1058e 0x1f2c47e89e70d72) (w 0x2f9c53e4cff92fa 0x362c1c9824904be 0x29f616e88fd1206 0x27545f3c8510591)))) (q (q (q (w 0x195c40c8d471076 0x228412d8a0310c2 0x342605c8cdf0656 0x14c4310895915d1) (w 0x240c2f88b810d16 0x275416488f3024a 0x20646a3883b09d6 0xe641c9818f069a)) (q (w 0xb7453e88f51a12 0x1e6435e87cb19fe 0x1e6c4be86b90d76 0x222445089e715e2) (w 0x240a310c8fd06be 0x188631089598d2a 0x29f62b080c71c9d 0xc744808c7714c9))) (q (q (w 0x494386808d0f7a 0xb746a385cd058e 0x97c6b483930316 0x23ec47c88a1018e) (w 0x2e444488ff1b8a 0x1a842b0835f0c42 0x1fd453e883a8e1b 0x2c9c6c5470d8e1a)) (q (w 0x23f4350870d1206 0x254455f83b08e1b 0x9ea4a8c191159a 0xb24094807505c2) (w 0x351c4ea8a3d058e 0x14fc47989510fea 0x1af43e58b810a62 0x279c3cd897d0d72)))))) (q (q (q (q (q (w 0x20ec69386951032 0xd345018cd51206 0x23e445080c711c6 0x2e447f88fd0656) (w 0x1c3447a835f0c42 0x2dd435c8be680eb 0x351c481869513ce 0x2e445080c7031e)) (q (w 0x1d438688f506be 0x7c46858e028253 0x12641ca8397068a 0x37142c780750252) (w 0x222447c862111fe 0x2224303835f0172 0x20ec4ac8ca880eb 0x3044e380810fea))) (q (q (w 0x4a6092805d1112 0x222409482450689 0x155c59641298172 0x351c3e5883b13ee) (w 0x240c34a8b7512fa 0x222406383450412 0xb866d788fd0172 0x3041418c17048d)) (q (w 0x222447c82e10682 0x49403a81bf0172 0x1d1441d40c18252 0x2dd43e58d470582) (w 0x30447f895912fa 0x1d444488a1018e 0x3060928daf11fa 0x155c34d8d470efd)))) (q (q (q (w 0x33bc1c9890105ba 0x23e4450808d04b6 0xd24104834704ce 0x4a605c88890182) (w 0x240c2f8828d0bb9 0x23fc4ac8af10f32 0x3041a481ff0252 0x36bc47e80b91112)) (q (w 0x1fd46a387568183 0x23d43218d9b19ca 0xd340638d8b0d16 0x23f448185f10d2a) (w 0x30466a831d1b5e 0x240c34a8b270172 0x1e9412682548253 0x23ec3fa85c118aa))) (q (q (w 0x19444798dc512a2 0x23d4298853f1986 0x362c5c0868b060a 0x2bc44be86bb0f96) (w 0x1a542f881291202 0x3354481883b03b6 0x36bc47e80c1069a 0x23e4471885f11ee)) (q (w 0x39a44c840c18172 0x15244c8412991f2 0x304467883b1206 0x4fa12ac7cb0bae) (w 0x5c0588b4b0096 0x351c0b182c516ea 0x2b941b081a90d9e 0x23dc40c82e70706))))) (q (q (q (q (w 0x228406388e310be 0x1af403a80b90656 0x156434887130f36 0x304467824b049e) (w 0x30409488ce80eb 0x206403a87668173 0x156445080c70172 0x1c9c2eb80c1119e)) (q (w 0x240c12a88f50f96 0xe141b3883a80eb 0x240c03a87f504a6 0x3044678559018e) (w 0x3042ac897d0e4e 0x1b3203ac8891b22 0xfd455140498092 0x58c07181268173))) (q (q (w 0x30c24040c182c2 0x25d2094c49d0a46 0x289c331413f8a6e 0x22b423087e484ab) (w 0x2de4419428d9146 0xb060b381910fde 0x2342170ca950af5 0x1cca182c5591346)) (q (w 0x2bcc0578489009e 0x543b58de91136 0x2dd43cd86bd02c2 0x25d456883d30256) (w 0x120604a88d886bf 0x13400a8201149d 0x1af45ba8161066e 0x126658d871b0f36)))) (q (q (q (w 0x155e26484cf0e79 0x22c434d8a651155 0x110c21f873c8c43 0x11e423b82908d9f) (w 0xe540f88e028e1b 0x1a5c6de4745872e 0x1f961dd8b188ecf 0x4c11382a5149d)) (q (w 0xe1c054810903ca 0x2c92009c1630216 0x191459440a986aa 0x149c03285288213) (w 0x2d1c279896e80cb 0x7960b6882e8217 0xe0a152c05d048d 0x1741a540138026))) (q (q (w 0x2b2240cc211184a 0x1da40e98a0b0b1e 0x29ba3b4c2110426 0x279c3f28a7f098e) (w 0x2c6a417c3bb0b0a 0x2c5c468485f8ab2 0x250c29f88469113 0x211c0b688da9137)) (q (w 0x232417488b49143 0x22ec444830491c7 0x237c0b6884a860b 0x264670b88d292b3) (w 0x2cc24d1c77d0a51 0x388c1cc49c784e6 0x4124fbc30d0a42 0x27761398d5513ba))))))) (q (q (q (q (q (w 0xe741d085db11d5 0x280e1f385d491d7 0x11b2505c45b0a3d 0x289e25b84b90912) (w 0x582329c4950ca5 0xb7c172835115da 0x2d9c4b2899f01c6 0xddc2ac8691147a)) (q (w 0xcd41a786ae94cb 0x3752537c15b1ab2 0x29bc5ba877f0f76 0x156434886bf1556) (w 0x1ec03e8a6f86ee 0xe1c532835105ca 0x15644be8727070a 0x1640384a6586ee))) (q (q (w 0x81a02cc0a10146 0x266c30c40a18dfe 0x1bfe38f84c28147 0x2fda1e1c3a50785) (w 0xaa43a2471f84a6 0x25ec0af499b872a 0x39c4f783fc92f7 0x331c639809c93df)) (q (w 0x1a8c0bb89c294fb 0x14bc25d88b68d47 0xbec4898bf90a56 0x31bc42685d102ce) (w 0x112435188e1111e 0x2f2403f8061100e 0x33c1a68073004e 0x250c19e8287017a)))) (q (q (q (w 0x347c0fa82470c0e 0x72416c8373050e 0x3ea351ca410fc2 0x28f2447c4f31b1e) (w 0x219a4d5c6951356 0x26ac03f885d08a2 0x1cc34a80cf111e 0x219a228c4c7004e)) (q (w 0x1fc64887730bce 0x223c07d81950976 0x222c2288c6f021e 0x9c30385bf098e) (w 0x3ee68f81ef05b2 0x272c0ae8a971465 0x1a343eb87d5133e 0x1a5463a85771922))) (q (q (w 0x14b41a6807300fe 0x2f2404b86a300c2 0x1f04670833b067a 0x17440b38393116e) (w 0x6c458f8aa103ea 0x9c067827d050e 0x190c63382cd1482 0x3404043410f83ae)) (q (w 0x43c3f0820f19be 0x21e1668a4104fa 0x3404041805d1575 0x1f841078cdf045e) (w 0xb34520802704fa 0xcf407d86a28107 0x173c04b8cef0676 0xa1c04380830362))))) (q (q (q (w 0x20e166827d050a 0x1740138bbd071d 0x2b7202ec1b10106 0x347c2ea83a707ce) (w 0xb34041c27d050e 0x327202ec05d0c12 0x11143d340878b0a 0x24640ba882281f7)) (q (w 0x20740b98990821f 0x28c448c415d9c2e 0x120c24d867882eb 0x323c25a419599c2) (w 0x8be4f389ed15a2 0x25c60b8d1b048d 0x9f41668ca51482 0x11461688e0f050a))) (q (q (w 0x120e4158b83100d 0x347c0fa88950105 0x126e13e82cd050e 0x23ca25dc5590f41) (w 0x49441d8795025a 0x24fc230890c8a5b 0x10b421785df0972 0x25c123879503fe)) (w 0x2dd451e81250a5a 0x279c4f6885f0f2e 0x15643098a5d0ab2 0xa5b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(9,239478555724340992991440336951216474191485872852090890),(13,1324114368224616471),(15,16241279009),(17,136352395354240),(22,68915671629080378624761991),(23,118761685926023),(26,1013420430030217361),(31,954875282531164297),(32,1049431081818857606),(33,977373488317800582),(35,133605495619799),(36,1825580289944514897476308764303366),(43,126033247002113479417102347),(44,62871669684270893737582728),(45,6494024117452704669832),(46,616550663598500932342078627979),(47,8929061902373466005673),(49,1094478076094898315),(50,990912328639135890),(51,1094495120404078731),(52,123313975794438577060413468),(53,16616688715103144019930474951534026758),(54,284383374490713565741235274140450503101979439223078946),(58,14362787926),(59,1504258905759424519),(65,75264118615558870189629608),(67,4722888963655520280626),(68,117659959230615),(70,73450656103665879947215002),(73,1094502817254269082),(74,1612355193965133894),(75,174),(79,819738705199775883),(80,1819512526527094794),(81,4722852915614832787470),(83,37782510941179011878092822),(84,4722929492202868973627),(90,282280555164973319511150526504),(91,66801121396443998319747208),(92,576520133112717354),(96,1012721392766761445256486690830),(99,14362001441),(100,1094495670428688586),(101,10183021592041931055122),(105,7708172398800220013494626989596701),(112,247607352588871973286095110160),(116,118477903405421912725274630),(125,68726658179120),(126,1657384043413250121),(127,202318528970829),(129,1711436585663037532),(130,1414199006430904349),(131,921139219441970303187357958226),(132,4722929499351238410332),(133,75264118800228997047910600),(135,1035951069798907937),(140,38687876996188294187540502),(141,123616354679158742884614178),(142,1441187618913443865),(143,7416487435122425118868),(145,1121530462131069129),(147,15089733908563463725062),(148,121510397894811),(151,101167352135815),(158,1040449725516931207),(159,4722929486155488034848),(162,12483518599),(164,12885770304),(165,7822338331537795268742),(168,7969961829223347151000),(174,123158188458017),(186,8634112177563386011744),(190,128657893728352),(191,123151745032217),(192,1121523865060548665),(193,21270163250965454466994218359836917792),(194,4612122915974116999197),(195,106115489857593),(196,1117019163707048033),(202,75264561459028672631963794),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,9664692239),(222,194621209362531),(226,1324087979945549830),(227,1324114368224616454),(234,563013731606028348),(235,1121530462130938039),(236,55012618834602977764950150),(242,11806492703664504242205),(243,8265010640916843790480),(245,69520355917831526730317998),(252,75264635255000071962632344),(258,1342104577746755594),(259,1342130966025822218),(263,869297544769175725),(266,14020088512500852293692),(267,1666466566462398514),(268,124806113878154),(269,579413066993516285054074077322),(276,212523165492200682788326650029407069528578917757329434),(279,542264285573855104046893105174),(284,15089887047994768236578),(285,1292589723742773262),(298,856727655831627952069055873050),(304,842273747041968275),(306,75264672044902129350328464),(316,282280554095039643588122443794),(317,282270278373146871828672757766),(319,968375087236817043),(326,856725237389530740534217719834),(327,8634062617628936134794),(328,1089971177462849682),(329,68917073721255861844885649),(330,12765583798204147130397),(336,1013428126947156118),(338,6494042137350181707915),(342,65289816507437976279761032),(345,65289816399337291370348680),(347,921139219441970303187357696050),(349,8412728729038447386839),(352,86446498006573949735362614),(368,8412728727938734293152),(377,37783396492986988307562525),(381,32342123342418309883805710),(382,6494042137350181625995),(383,614054529363309102598229131288),(384,2434136759790973803798492227059736),(386,11806898097458479054904),(388,8929093428670369226921),(389,616567890828341943905113424014),(391,100616656593031),(396,9187505471138766872729),(400,1932103070188789786),(401,1121522214183026840),(402,9150449853405433594033),(431,21269676413707195406322908919482286109),(438,2515266397298923014271456770277404),(452,869290946692645017),(455,6936818045462168944774),(456,869298094524858417),(465,14794739153262386675778),(474,4722929496052166516823),(476,13208337187768711700553),(478,10552551026191699206172),(480,601708682971479263127449272524),(481,1026938926030594183),(482,118761684885527),(493,105559626588224),(500,66195588530439463898341514),(501,75264561508571018922795192),(503,247615514129579596624601300998),(505,13208620921142909927527),(509,856757880895007686586844528662),(510,1288077325875019790),(511,8929282601297611768013),(512,1053963273782313099),(518,517282369375258673271751436169384236122146),(521,10884029392041627942946),(524,1819518574713471015),(525,316941969902793786245742338107),(528,106114683740217),(529,53199082463660704275710088),(530,282280554205729115229634494482),(532,3506301),(533,10552573494155211440150),(549,119859250151451),(550,968376736571383955),(552,75262753556496865658331274),(553,12323397936960361390094),(564,12470404365078758055954),(565,12470512451469814947858),(566,12470512453668838203410),(575,73148498570862451714842824),(576,108207347222540873015803968),(577,684626316519620634),(585,86445317270822096967524369),(587,1026944424863801489),(588,1427393350175690777636576004053539818221813778),(589,9187320822455002865815),(592,1035949424760234184),(595,1711489367120257131),(596,65894353213177650756190222),(605,3023040),(607,8080646800015084404883),(614,68727262240860),(617,963853889651286044),(622,123314123386405014953541657),(623,1053910490243981411),(626,74962366776000577105117318),(627,1504258906900848654),(628,2434136767347830231678982132613144),(629,1288079524898250777),(630,1121521666105204940),(632,6899911046515867697290),(635,1121514518809747640),(636,614076294640189578897028169750),(640,1121521666105114777),(642,123708548259985),(644,1121502421899804825),(653,10552654602935211065435),(656,1121502422705299616),(658,73450729886136926427553966),(662,275392400321082538973200090861582344639966879975014422),(673,123314123386407213708361757),(675,38689205310399632579715104),(683,123314123386405015691821122),(684,1572993),(685,8929174493463661822102),(707,194620672491619),(708,194621209395299),(709,1089998668676251814),(711,15705358563),(712,30225285546889652440727562),(713,1859759),(725,15033958433),(726,73450729886136376067539078),(728,297140974714950986839901093940),(731,111227890667973588057333814),(733,8523418197380820164758),(741,297137347494716228791800496162),(742,2066283055127843782678),(745,136355080093896),(746,128108541313192),(748,63145347830456800377835441619514777626),(753,73148646149317537614151818),(754,1116998272919207993),(756,12885917729),(757,869297544030847121),(759,2434178864865468816020628893401122),(767,500916249595990120877827675837286534676546),(768,576527279736946744),(769,1292565532004139034),(775,1121529913046376658),(776,576524531696156754),(779,360326455244308497),(783,4722884453457749278807),(784,113648177664763678119362614),(785,940873120095320660024565923891),(789,1035933474257379361),(792,1288077325875019802),(798,7084207325725359611937),(804,549957784193497929607120731413282958934050),(809,13724918087124272259124),(810,13724936101522781667380),(811,1013416031648391321),(813,157234525061137),(814,1103498469489172659),(815,136355885252788),(817,104580717454782197068726298),(818,7708226811946787259663774789345328),(823,73148498570861897797746822),(831,1693419988130259000),(834,203417369329699),(840,3539072),(847,1013428676904624273),(851,14351864145614343323654),(852,1835137),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442301262406305528384630046738),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,3481969),(862,3514655),(863,3547451),(864,38690238395622304749600828),(865,15033565217),(866,3481873),(868,36835787227150),(870,1825580289944514897476308764278790),(871,1837523629186359362),(873,128108541313191),(874,3514653),(875,1117015860943790113),(876,3383583),(880,1121530462063755417),(881,1117026313418776754),(882,111829881547431942942285874),(883,14794739135668052885538),(884,9187568546273367056551),(885,1693488158186725432),(886,3186987),(887,1657393389329195085),(888,599233709660938544266187636774),(890,15385688009759605489756),(892,102266997989527),(893,1094477525197996179),(895,12323397936965059477518),(896,3350827),(897,75264561531072522774569140),(898,116010826260627),(899,11437526296992653131814),(900,101711335661628),(901,1117012562409168989),(902,8080642294215360282803),(903,10589007612394074669088),(904,10588949044705714552854),(905,3547447),(906,5608458787126748905496),(907,2312442299146564760276648040136722),(908,133605830647955),(909,3416379),(911,13577744960948342890513),(912,14020088509750865256508),(913,3350845),(914,13355960682153648021546),(917,792356585258758943291015036960),(918,8681324441756734285428465414176794),(919,3547457),(920,14942313105852063088706),(921,2028448957264014187361744988487686),(922,1089951383434608754),(923,80273610948636),(924,1116972981198831736),(925,2744448),(926,15052993570294320398402),(927,55497419007053436558229601451265015874),(928,13355924648406880313355),(929,15200693644017212915800),(930,8412584595705812050080),(931,1121523865061089449),(932,157232310468625),(933,7969961784136524103697),(934,3514703),(936,3187027),(939,70370891841553),(940,1089990971021205705),(941,38689205310393584393125902),(942,123617277192009961460531234),(943,1630371791766306907),(945,19109680895795185690677187267669344262),(946,73148646153823890047664332),(947,563003285104230429),(948,73449143452635238231269527),(949,3514715),(950,1121502421832769696),(951,2515266406971510306941989988876316),(953,1053922586415644778),(956,5050924161663747832901611828248608),(957,576493741612089370),(958,136355885326525),(959,576491542320398358),(960,563003285842886688),(963,122408203798455938494070850),(964,9150679559526753427591),(965,4722776358269995270214),(966,842270998598467723),(967,9187514494833447813320),(968,12618090910408166268950),(969,123154966773841),(970,1053962723422060682),(971,3416427),(972,3481963),(973,3506304),(974,4722848424660730306640),(977,616567590294190183953049755848),(978,68726658236496),(979,68726658039856),(980,12618090910408166268998),(981,134706416484541),(982,86446682568592477425287200),(983,1932076679426187289),(984,3449203),(987,13577380165529899761712),(989,14351864159359312551942),(991,136904567431383),(992,75264561531095614666473672),(993,1585320401054597185),(994,1121529362149638288),(995,75264561522086766345658570),(996,931042135182645055383241498685),(998,247615514018863101733507317766),(999,4612231017761222754369),(1000,1053965472737919072),(1001,8486488680434569994374),(1004,2028466291749516060052333485178886),(1005,465561775549407417097021457150760245018658),(1006,534855084482554342030001234066),(1007,9003105606939157643476),(1008,1026919683100868776),(1009,576527276448301081),(1010,576517383058546710),(1013,1558304301049856059),(1014,576493741612023834),(1030,810742502202212376),(1036,6899915547366716153995),(1047,616549754874706105499378180118),(1063,3800421136334361665553),(1064,103366642786331),(1066,819735405792378934),(1068,837749804301860922),(1070,864771402066083904),(1071,3408064),(1072,963869287847886934),(1075,1008886590141939808),(1077,9187573047126564462797),(1079,2842752),(1081,576519582350270546),(1083,227),(1085,14020102025498824892508),(1087,98967590600828),(1089,75264561490556619406639264),(1090,15503720512),(1092,119859653066785),(1096,117660630597718),(1097,136904768463029),(1098,231),(1100,309521584144417456451582492706),(1101,128649974751323),(1104,128655746220065),(1115,75264561531095615002050760),(1137,9150449853946866901047),(1141,199027308986435),(1189,1094495120471548102),(1190,1094498968963309715),(1191,183624952004678),(1192,601709589665870997896386060433),(1193,196819561537571),(1194,125359158403281),(1195,1116971880478679089),(1196,136352327729185),(1197,3383655),(1198,2629919),(1199,1117019166458323040),(1200,9150621011629736509529),(1201,14020088504802727174173),(1202,576496490458251296),(1203,1288079525166710806),(1204,262473513392650549699564290058),(1205,3449209),(1206,316932297315487608762469130262),(1207,69521647356570215791648968),(1208,1630371791766110250),(1209,1008908577555570715),(1210,576514084792041504),(1211,70375254491168),(1212,1035947773545725979),(1213,194065949999126),(1214,3383424),(1215,1121502421430042769),(1216,576527280542253112),(1217,62478746394127924395127306217507848288),(1218,576514084523606048),(1219,114854815534120933576359965),(1220,869297544769192109),(1221,64986515114354248252702858),(1222,3481959),(1223,4722884455657577693222),(1225,972895731106586825),(1226,66528238952536),(1227,100617260548153),(1228,1026940026280878283),(1229,8412584595705744941216),(1230,70375724154928),(1231,3547423),(1232,70370489188366),(1233,9150688562879261024410),(1234,101167352135703),(1235,133605831188693),(1236,1288079525166710798),(1238,1094477525801844870),(1239,75263786704774878870053000),(1240,824250001340702771),(1241,118211527385238),(1242,1121529913046130869),(1243,128656887865482),(1244,1288082823433101326),(1245,576496490458316832),(1246,8412728728488691105946),(1247,2028478672963555933725056765018140),(1248,1121523864993988761),(1250,37782916796570231252451357),(1251,4722884429266077171738),(1252,103916332589228),(1253,3514721),(1254,3481935),(1255,1121502422705299632),(1256,576511335945879578),(1257,1121520015226888345),(1258,1288059731944095769),(1259,940909693458729988909940834361),(1260,3383643),(1261,85220741349398),(1262,4612203964823819755545),(1263,4612167954171158822938),(1264,80273610948732),(1265,869296995013394592),(1266,1396163716999209010),(1267,3440768),(1268,777500098112323837167787278395),(1269,563008783400837149),(1270,3449175),(1271,3210102802481504583694),(1272,3383639),(1273,8929061901822569136274),(1274,3209985700644520198170),(1275,1121502422638190752),(1276,1040432131183337622),(1277,9150593984536427307062),(1278,3416445),(1279,9150593972441799458873),(1280,986403780672307293),(1281,128108541452456),(1282,133606032556210),(1283,14315123807345938333762),(1284,16309330098),(1285,1558361475654434842),(1286,3383631),(1287,1058466323049701515),(1288,3416411),(1289,1540287703248683030),(1290,1035930177266040893),(1291,864757656761294912),(1292,9187577553474769576146),(1293,16644833409),(1294,65893910491366067390218379),(1295,10201604120),(1296,4362575931),(1297,74960522097089058780217496),(1298,1035930175722233917),(1299,846853145309220564801958363154),(1300,12766200861174904094746),(1301,128649974521917),(1302,1612355193964904486),(1303,1058448728716075162),(1305,123159932829723),(1306,1117026313418997970),(1307,1103514962096447634),(1308,126456320278555),(1309,1094478076094898330),(1310,70370891841550),(1311,74962330076136975415050296),(1312,16711983288),(1313,1121529362619465833),(1314,15034171485),(1315,73148498552808464208625686),(1316,102816753819802),(1317,100953940049993600305070094),(1318,1414166021082071069),(1319,2028404384168011861222355525255174),(1320,9664208929),(1321,3416435),(1322,9150639008432972570679),(1323,828762947891413043),(1324,13651153631026661179442),(1325,1026919682631098536),(1326,12886147105),(1327,1288149352677900310),(1328,125906296438807),(1329,96718788480624496352821280),(1330,247607957531442168561255333920),(1331,1094495670428459155),(1332,11585073225236054728730),(1333,562985691509047338),(1334,2031745),(1335,1115127105272572548936901141727482351823437830),(1336,2028466291749552949036881277018130),(1337,75263602214816145382760598),(1338,1540287703315832914),(1339,576510784042172438),(1340,1035946125889290374),(1341,1094495120404332698),(1342,4726370943267845337385480727134342),(1343,3449191),(1344,106114214731921),(1345,1058469622188753101),(1346,864759852227338299),(1347,114852675792881974466011165),(1348,972895728220422279),(1349,1026944424662982860),(1350,1121521666642092236),(1351,8412697185146740506792),(1352,120410617782426),(1353,13356451574512695902282),(1354,1026944424931451080),(1356,1058463573061722176),(1357,8634112159971199967296),(1358,111230362855973274602274864),(1359,1121530463070650568),(1360,1121515067424448672),(1362,309521583849251543470790049826),(1363,106115020226720),(1364,15089733922307694616582),(1365,2028404386284037923462673126735878),(1366,157232310435857),(1367,1053965470992777249),(1368,1121529363693240532),(1369,1094477526070509718),(1370,123709555318944),(1371,1008926176184057889),(1372,1094477526070542490),(1373,869297544030929050),(1374,106115221528736),(1375,123709823721632),(1376,1094495120471548054),(1377,1094498968963555482),(1378,118211594494102),(1379,1288077324331466777),(1380,1094498968359362743),(1381,1292583126337929242),(1382,1013430876196315281),(1383,563016481593032760),(1384,576514084792107040),(1385,1121530459983372455),(1386,10551947485560401297437),(1387,133605831123122),(1388,360328654267564046),(1389,1292566082363932698),(1391,1121520016703504534),(1392,1053963273782313164),(1393,2066283061724913516558),(1394,11806479192865420607517),(1395,544988887400505424),(1396,1630371791766306890),(1397,576529478961553437),(1399,11806479223652350337056),(1400,3473536),(1402,940945658153457411926331719760),(1403,1657393389530579041),(1404,1026944424662892697),(1405,12766200843580906102842),(1406,134702725243050),(1407,38689205292379183065022486),(1408,1288061931168702486),(1409,10201727009),(1410,12765709902292852490266),(1411,1099011914909311159),(1412,8929066404873044705419),(1413,194069171617862),(1414,38689205292379185883955232),(1415,75264635318071910108684488),(1416,202317388120161),(1417,1585333595798052896),(1418,1035925232752582790),(1420,576509136654090262),(1421,3408000),(1422,4722929486155286315037),(1424,120960977551443),(1425,136905439715529),(1428,576529479565672540),(1429,9187514500331140169928),(1431,1504258906900848714),(1433,3514711),(1434,1540294300318351379),(1435,576509136654090295),(1436,98967590600833),(1437,62870636635062723996123271),(1438,1121530462130856089),(1439,9187568547375831818456),(1440,1121502422503882881),(1441,106114684551229),(1442,1035946675981140168),(1443,1121520017039089872),(1444,114859759342597481028821024),(1445,14942272563556993163270),(1446,96718788228419618550841369),(1447,19949416044135956002979846),(1448,1558314197728321565),(1449,102816485294234),(1450,9187568546273367064743),(1451,11806479192865622065184),(1452,74960116241692341310070841),(1453,183625354764305),(1454,133605831155925),(1455,562985691509030944),(1456,106113609998385),(1457,1121523865061171353),(1458,68009973429081234151317633),(1459,576496490189815840),(1460,247615514129579599923404619791),(1461,12507189738243388162054),(1462,1094478076094881962),(1463,128106527842472),(1464,53332488683552),(1465,96718788498638895130804256),(1466,70370891874326),(1467,360328654267564049),(1469,40684077924369),(1470,58829979230225),(1471,869287647553724561),(1472,1711436585058926652),(1474,1053910488632762385),(1475,38484853342225),(1476,1288082823433101329),(1477,101167351095319),(1478,247615514129584100224161562642),(1479,1666466560019808338),(1480,576510782230208526),(1481,576510782230208529),(1482,8929070911221921120426),(1483,1094478076094660755),(1484,28723388481),(1485,500916914189695693259441549689642331471906),(1486,70370891874321),(1487,601707171482019217629267410998),(1488,1121529913046163637),(1489,8965694149300729634845),(1490,309517956149306867213540851746),(1491,124526480584161724694462544),(1492,103366643761299),(1493,16242270322),(1494,475426103545983900172021776518),(1495,123709354041488),(1496,1558314196654506013),(1497,11437526317883373985814),(1498,13873608934620693921833),(1499,8929206035155875692742),(1500,1000293334364091801536485982242),(1501,8966144560948835467414),(1503,972895730301067417),(1504,183624683593798),(1505,1012735900393173226457181380626),(1506,846853145309220565352855535686),(1507,105565801308337),(1508,98416425255046),(1509,916177787583101432530488442964),(1510,1121514516997619865),(1511,1094498968963571890),(1512,6789212565475876470904),(1513,118207567044679),(1514,1630361895557636173),(1515,1094498968963571893),(1516,7896075758342134489233),(1517,136355885252797),(1518,1089975025887764626),(1519,8929066404872709161106),(1520,38689205310393581574504470),(1521,73450582456316567458594962),(1522,15033401377),(1524,113648177637705797478383704),(1525,15369437304),(1526,576524531696025650),(1527,11437499272096421175334),(1528,29922832695026112912244742),(1529,128107534688406),(1530,1121515066753458342),(1533,1089992620221554834),(1534,12987084341976249245728),(1535,1504258906229702670),(1536,1657395038596235281),(1537,1008875042450710589),(1538,968374537145409671),(1539,235),(1540,106390195055573522660458525),(1541,1657393389597687888),(1542,183624952004622),(1543,1121530463070388391),(1544,8929021365024385925136),(1545,4722884447410435317786),(1546,8412584591307564245127),(1547,68915892971992665942253714),(1548,1711489362825142332),(1549,6936818041062713081990),(1550,864790096045736000),(1551,824256600088977543),(1552,1035945574924869696),(1553,819751347838361654),(1554,833262149740863630),(1555,6510321755),(1556,134156727500975),(1557,133048557903933),(1558,75264598406562216347639958),(1559,968389380350853254),(1560,1504261105521393734),(1561,8966153565944704819334),(1562,55919534564749182701256838),(1563,193520556802080),(1564,73146948904731627220058258),(1565,14630527069),(1566,1049465171444301974),(1567,1288061931168702478),(1568,1013429777423040672),(1569,8486321992267675230262),(1570,869297544769216672),(1571,123615100178949695544049670),(1572,1121502421899878560),(1573,7969961829223346929810),(1574,6494042137350181625991),(1575,788223404620783751),(1576,1026944424327389329),(1577,990912328639283375),(1578,1657391190574424112),(1579,1558304301117038618),(1580,12618090910408099020822),(1581,9187347846252058771629),(1582,1121502422369714342),(1583,16617236416925606785221221818539524102),(1584,9150548930945954291766),(1585,297137347494716231541116469282),(1586,34759827313132582266470429),(1587,1121523865061171383),(1588,1117026313418735794),(1589,1117015863091470423),(1590,73146875099735434166681735),(1591,869295345141883040),(1592,134704335896755),(1593,128108541386920),(1594,14295900304),(1595,1117015867252736089),(1596,128651182694475),(1597,37887480728195765903539943364824760456),(1598,157240564826126),(1599,75263602232830543892242582),(1600,4722929499350433013848),(1601,9039773892012980691111),(1602,1049465171511795922),(1603,8634085150470546735193),(1604,12765664862997775466522),(1605,9150638968851158327395),(1606,1121520015226929305),(1609,7121262966551994310710),(1610,8412728725739174199456),(1611,13208386729564038815782),(1612,1612345848116207654),(1613,224308023345251),(1615,1035946121862627411),(1616,126452159406151),(1617,8486475169636828758150),(1618,101167351849095),(1619,12987503193784427610144),(1620,70370690547729),(1621,9187577528183787217046),(1622,2028399433919380983149711151349784),(1623,136354877898857),(1624,247604330274300416515931127814),(1625,1121523862846480534),(1626,9187528013879472496808),(1627,1117025763930816617),(1628,1117021365884239977),(1629,1288077326546059289),(1630,1932092074401251350),(1631,1116991675178483832),(1632,68727262240828),(1634,1630361895557619754),(1636,103366643605651),(1637,968375087236792473),(1638,9150679559526753444023),(1639,13651113095330339184727),(1640,1121529913448865973),(1641,9150675030637351862389),(1643,124806650757288),(1644,8412557571359201657000),(1645,1026919682631073959),(1646,4624867291011779376985480034050182),(1647,869297544769167533),(1648,134706416476340),(1649,133050571571281),(1651,7121285486199667286183),(1652,30225396254380090508771338),(1653,869298094524981419),(1654,9150404784419448447030),(1655,1121502422705234089),(1656,15705333935),(1657,1089987120515678387),(1658,13872528070710125191224),(1659,1099011914909573335),(1660,1094495120471548039),(1661,123615100178949695544115210),(1662,12987084341976315985937),(1665,1094478076094898346),(1666,1121523863517585497),(1667,1094477526137757831),(1670,136903225057464),(1671,9187491977930661314694),(1673,120410617364555),(1674,968375087236792467),(1675,1040432681274720431),(1676,69823878640316744065187990),(1678,563016481593065532),(1679,1121529363692978356),(1680,1013428676367556761),(1681,511805451490984385436834557390216818393122),(1682,1013416031379914905),(1683,1013416030842986649),(1684,11437499272096421175318),(1685,70373710807054),(1687,576510784042172430),(1688,576510784042172433),(1690,828762948898177171),(1691,14630215707),(1692,8486484121854260568154),(1693,1008926170479853643),(1694,117657945169943),(1695,544988887400448032),(1696,1008905284121591904),(1698,963872585039691799),(1699,117659959230487),(1700,123154966257689),(1701,1035926881885814886),(1702,1094502817254269129),(1703,1094495120404390089),(1704,3473533),(1705,1396163716999208998),(1706,1288061932712206361),(1707,11806492703664571342873),(1708,14351864157160289263626),(1709,202317119365137),(1710,968367938397724810),(1711,1008889885857603607),(1713,16711983320),(1715,544971292731113504),(1716,869298093920878737),(1718,1099011913835569335),(1720,68726657777681),(1721,122408351372412926619615298),(1723,2434178864865468816027776591470626),(1724,1121502422705283232),(1725,123315045737123898500644930),(1726,6863017558368784269427),(1727,123617129618052973334986786),(1729,7627097173532180577965786828046384),(1730,252569993078367505851036745734),(1731,1094498966614499475),(1732,1914089222441812010),(1734,9187505493131415617696),(1735,1121530462734844057),(1737,117660227125275),(1738,68726658187306),(1740,13724936101522781741108),(1741,1121530462734917785),(1742,3732416491815269635043421132816416),(1744,7121285486747543805980),(1746,8966135553199758000274),(1747,1396207697397170198),(1748,1396207703839662130),(1750,576519582752784426),(1754,792729753094307879),(1755,767576023550124882096065527823),(1756,103916131229862),(1761,1121529912375124149),(1763,8412728726289198088337),(1764,101167352037399),(1765,9187505493132019638417),(1767,1116992767508553756),(1768,1288077325875019793),(1769,864793944873386138),(1771,222849156487367541195838472207),(1772,1121515067961442473),(1773,828762946549137542),(1774,119857170497679),(1777,1693423836756484184),(1778,981902378725490711),(1780,4722803382066446860314),(1781,14631002247),(1782,20771215915288153484462613428554760226),(1783,837769592356388891),(1784,4722884429816101527578),(1785,1612345298024849446),(1786,1094478076094881946),(1787,98967590600732),(1788,1053962166686457949),(1789,986403777450582091),(1793,1026919682966642856),(1794,102261091418145),(1796,9664471073),(1798,65289927314005958895804552),(1799,842273747645841542),(1802,102264245280784),(1805,10201341985),(1808,963853891463290969),(1812,940909392186893088302765359164),(1813,1585403416330117152),(1814,8965959893569615552647),(1815,8486470663287348846742),(1816,1117026313419038930),(1817,70375254458400),(1819,119859250692123),(1821,1585337444088872992),(1824,8486466127797655748697),(1825,576527279669837880),(1832,79171347423260),(1838,10551929455767185498137),(1841,684613671666475032),(1843,9187568525932334817449),(1845,8321769497),(1847,9150454359204419666040),(1848,1288061930967343126),(1849,8412728721890614706329),(1850,8412728727934975811729),(1851,1035947767103152199),(1852,103371644061172647422779414),(1853,13577366654731286274096),(1854,1504258906229186574),(1857,12953460905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24342e7c3bb18b1 0x4943048795126e 0x236c4128cbb012e 0x14b42f8893f11fa) (w 0x1a444f3899f13da 0x24f225dc4bb0ab2 0x250c04b8609105e 0x33c25d89471206)) (q (w 0x15640778ca505a2 0x383c07b819508a2 0xa1c68f85bf050a 0x301c24d827d059a) (w 0x91c0fa8082832b 0xa1c68f805d0c12 0x84416882cd04fa 0x234a02ec097032a))) (q (q (w 0x11143c944519806 0x12ee0a18a448937 0xc4416c8d190dd1 0x17413e82870fc2) (w 0x14b60678a3c84fb 0x151a2f3cd631b8d 0x96404b46a38a6e 0x1f5622484368f43)) (q (w 0x1f5e0f68a4914b5 0x20be0c8825f0731 0xf361e683d10c25 0x3362445ca8d0cf9) (w 0xb6416b8cdf0392 0x8c2798c7e911f 0x26ae0e480969323 0x25a4e1c25f012d)))) (q (q (q (w 0xf9c3694a3199de 0xa046e18cd118ba 0xc0c6dc839487cf 0x292634a89468607) (w 0x2a5e5ba8b8b0ef5 0x7ac2928e670105 0x3372041c30d139e 0x17416a81c903a2)) (q (w 0xc345208cdf111e 0x14962da86d283d7 0x31742dac05d05b1 0xa471646d3861a) (w 0x9841188cc88053 0x1f5c66b8a04911f 0x7b41438ab90462 0x86456441ed8562))) (q (q (w 0x2413080bf111e 0xb6c0f68a3a8433 0x16b20f6c28705ae 0x7b438c85930b72) (w 0xa1c002821905b6 0x16b610880968433 0x21c46e45b98346 0x21e2ac88db11b2)) (q (w 0x1223ebc0390139 0x24405580e5029a 0x1263a48079155a 0xc44048c5b505a9) (w 0x11bc570414d839a 0x11dc2dd858e839b 0x5ac3f945b5979e 0x39722ddca51106e))))) (q (q (q (q (w 0x1a5c604488f82d2 0x1f4e00287d2940b 0x1562551c69916e5 0x1a8467e4add9682) (w 0x2bce3508e3a95db 0xa3a34ec69d0311 0x358c59f428f8012 0x1e8e1d387a2962f)) (q (w 0x1b0220dc6a50835 0xe9c25046a58d2a 0x1b062ac81888943 0x1562427c171109d) (w 0x66c4b44b1f96ca 0xfa600483e892d3 0x317a58ec6971639 0xe7c3b14b25873e))) (q (q (w 0x1d8e6b187c0873f 0x13e23e0c6a11901 0x358c45b44f98ab2 0x2c9e34d8d82916f) (w 0xe1251fc69b147d 0x29b2596c3770ab2 0x198434e4add95ba 0xf0e1d483c28d3b)) (q (w 0x1bc2598c69b1c85 0xebc3d146f18ab2 0x42634981088f47 0x38ca054c6990151) (w 0x198451f46938d42 0x28fe27d8cf88d33 0x2cfe1dd807913dd 0x1e325a0c389012d)))) (q (q (q (w 0x39c509478d8286 0x27be1dd89ee9427 0x24f2011ca6d0045 0x39dc4794b65912a) (w 0x3a525ca4b086e 0x118452c4b7380f2 0x2e0e637809696f3 0x20ac4038449109d)) (q (w 0x8c49089d30322 0xc0a427c6950d42 0x14844f182b9181e 0xc342d2884f13ee) (w 0x336c16a484f8046 0xc343308beb17a2 0x213c5b24b8b8046 0x7ac04b484f8d2a))) (q (q (w 0xf742924b658046 0x244c2f68b848a4b 0x8dc3d5894b0c5e 0x8de15c83730462) (w 0x8dc1c9823f012d 0x12f45d78c7105aa 0x120c30b83ed0766 0x13cc095844903ae)) (q (w 0x64448188071196 0x59c5b286a913a6 0x213c34a8023061a 0x13cc15c81d6846f) (w 0xc34490890313c6 0x8dc011852113ee 0x8de34a86a1109e 0x17b64908191035d)))))) (q (q (q (q (q (w 0x18be18182b915a5 0x2132427c257012d 0x8de11b89f78d2a 0xe64119862f1715) (w 0x2e0c0118521061a 0x18be3ab87f48a43 0x21143ff8a391951 0x59c11b862f0fca)) (q (w 0x8c27984c70322 0x1e4254462f8a42 0x32a43f344a98fea 0x12a469b80d91012) (w 0x303c144863300ca 0xb5c16c82670dd2 0x13cc2b9862f019e 0x8c4e98237061a))) (q (q (w 0x12a6290819102ce 0x6c40fa8373139d 0x4ac1de41f58046 0xc343cd8a970d7a) (w 0xef61a681670046 0x2e2c1de884f0725 0x19f411b83e703ea 0x12a42908023061a)) (q (w 0x33c64c842a83eb 0xb5c0df86bd131a 0xabc5fa879b15e2 0x16fc0eb82370e06) (w 0x7d4011830d0cfa 0x75e254852102ce 0x25a437e826d0d59 0xcd40cd8055040e)))) (q (q (q (w 0x17c44e7834d066e 0x924128824d0b36 0x1c6c35d8c010c26 0x185c36d86df077e) (w 0x8c3a48b7b0d92 0x26420fac0790892 0x59c6c982078a5a 0x9360b38079173a)) (q (w 0x201c095835d152d 0x75c186824d0fd2 0x8dc29081670322 0x8dc10341d78046) (w 0x2ab2103c52102ce 0x81c6a288b90476 0x75c3f888c300f2 0x6440b3802313a6))) (q (q (w 0x2e2a0ebc8950a42 0x128c132865d1312 0x74c0e7867718ce 0x73e011830d0122) (w 0x316c4e7836f1715 0x16cc0e741d38046 0x75c04885210322 0x20a0e7c023061a)) (q (w 0x73c0eb802303d6 0xb5c10c8d0e8107 0x9f45aa81ef0e8e 0xdc41b781d3005a) (w 0x2440e78083071a 0x19845f5852103ae 0x19da041c023061a 0xc241578bf51406))))) (q (q (q (q (w 0x25c304830d0e06 0x73e01186d318ba 0x301c60a821b139d 0xc343308beb194a) (w 0x18240e783e70da6 0x2f46ed8023012e 0x8c1868c5d05b2 0x8c1868d86839f)) (q (w 0x7ae2f889c483af 0x216439b8207888a 0x75c43389e10ee6 0x2e2c66f89e302ce) (w 0x724011830d07ce 0x18242c781cf03a2 0x303a0ebc0970106 0x18240eb8b551906))) (q (q (w 0x8c18681cf012e 0x134a0e7c0970c0e 0x75e4c28e210ece 0x32ca10dc73b1cf9) (w 0x6cc51e80cf187a 0x8dc011830d0e06 0x4ec04989048367 0x24842df81f5024a)) (q (w 0x8dc03c821b11ea 0x4ec5bb41f58106 0xa9211dc9051a76 0x29e454882d1182e) (w 0x8ec23b8067179e 0x22340fa8c6709da 0xf9c603858f1236 0x1e410d88f50366)))) (q (q (q (w 0x1fe445e89190f26 0x8c186866117d6 0x240018083046e 0x3cc0f34067839e) (w 0x11dc5e78a79182e 0xc343308beb07ce 0x2400180830046 0x6ce0d9858f039e)) (q (w 0x21120f3c079012e 0x20ea0fac93d03d6 0x7d410d890303d6 0x8dc033844503ce) (w 0x6cc47e41e780f2 0x25c0f389370436 0x25c3038079046e 0x79e39d8a4a8367))) (q (q (w 0x33c2638a7314f1 0x267c3ba8aad15e6 0x7ae011874f141a 0xb5c53c8c711955) (w 0x73c0018023061a 0x16fc57b891283eb 0x131c6fc867d07ea 0x1aec3ba8af315da)) (q (w 0x33c0b186df0db2 0x79c0f58c0d03ea 0x8c18681b3180e 0x25c22281cf0006) (w 0x6ce03c823700ce 0x1e944c285bf1a09 0x19c22288010046 0x25c3038807046e))))))) (q (q (q (q (q (q (w 0x152441a41b38366 0x1de437a877683d7 0x23142f881eb0ade 0x25c0d988cb0c0e) (w 0x8c1868067088a 0x339c5c54067846e 0x24404b8cdf0392 0x19e011830d00ce)) (q (w 0x25c0e4825f03a5 0x19c011830d0122 0x142c0648a1c8367 0x2741f089551332) (w 0x1bc53e8c670086 0x1c0c5c586590486 0x2fac60781c90572 0x6cc00180830cc2))) (q (q (w 0x62c4e781cf00fe 0x8c186825f0732 0x82c1b9404380ce 0x273c0218db9048e) (w 0x73c011825f00fe 0x10e04b81b300ce 0x19e001823f1629 0x31741818c17012d)) (q (w 0x10c0b3839900ce 0x8c186866117d6 0x8e44a81cf0012 0x2072021c6f90c75) (w 0x228a033ce1b02fe 0x247a037c81b01ae 0x20e452881d0fc6 0x23220bfce371451)))) (q (q (q (w 0x19020d9c81305f2 0x20ca0e7c47b0516 0x31e448941d3825a 0x207406b8b7483d7) (w 0x5f405c41f5914a 0x82e35489051236 0x9ea10dc1570869 0x257c4c142378532)) (q (w 0x237a11dca1b123e 0x238c44e423f8dae 0x94629c835e849b 0x2a8a132c2df0471) (w 0x9f6488826d85d2 0xa9621a8c0d0f25 0x23443f98d311169 0x94c4b242af8ab2))) (q (q (w 0x352455687f88607 0xc3622d8bb08613 0x288441a83671195 0xef6222861a86bf) (w 0xf862958bfb0a5d 0x2d8a1f3c0e71155 0x8c03a442b8a02 0x12c00944a39122)) (q (w 0x2ec0d386408027 0x100c26085291792 0x100e0648477005e 0x10cc205839d0e7d) (w 0x12cc1dd83e68953 0x11046bd44b3896a 0x1aba25ac56d0ae2 0x78c3478b490456))))) (q (q (q (q (w 0x35ea1c2c3850706 0x87c4b444d387ae 0xcce19a833300a2 0x15f2114c3d30451) (w 0xbca280c505152a 0xc4c6c742f384e6 0x14860b58df68a17 0x20cc3f78b7d1159)) (q (w 0x22b453189408a5b 0x1edc46f453991b6 0x10d22b8c55911b2 0x161404a45b387ea) (w 0x17c4605462f8776 0x1b1435e80488cbb 0x126578879b12ca 0x211a225cd370895))) (q (q (w 0x16233bc80102d6 0x1faa01fc263007e 0x21bc12a405988c2 0x1d243f742558ab2) (w 0x2dd43cd80e70d7a 0x34a42108a6884c7 0x1b7435c86db0e36 0x1ab603e87d88843)) (q (w 0x1c4473846c580f6 0x1b5e6f788a28da7 0x1bd646e8d5b1005 0x2434479862f1215) (w 0x8c41b46fd9222 0x1c0e17682f91066 0x150a388c693123d 0x1cde2b787c3099e)))) (q (q (q (w 0x1f9239fc0051865 0x1c0c404474781b6 0x1d3e1e7873c8e07 0xd1c1a482830e89) (w 0x1dde18b8c448ee7 0x176a3bcc69515d5 0x16a2204c4090822 0x1302208c1e903be)) (q (w 0x230a277c47109de 0x22b22d4c8c50b0a 0x13444c247939886 0x1f8e4d68a2e8f6f) (w 0x37d241dc5051529 0xdbc5b6486f86de 0x1060fd8040911b 0x147a448c53715cd))) (q (q (w 0x24f245cc4610276 0x2fa448c48e38be2 0x23ce4be87bd130a 0x260e48d81751525) (w 0x262647e8cbb1049 0x264649e83671089 0x241c4958ccf11ed 0x201a47bc59d0b2e)) (q (w 0x26663fb880516f2 0x25144a38e7b127d 0x5cc41449c59272 0x2a8c4ae8966939f) (w 0x278e0028c6c93a7 0x369406180bf03d9 0x210a0f6c2871592 0xa4c46bc8d702da)))))) (q (q (q (q (q (w 0x13d42dd81670afe 0x297407985ab14ba 0x141417042938046 0x86e10d851c85c3) (w 0xfd4501cc07108d 0x2bc450889cd0436 0x14c41bb855910be 0x59c24b857f0876)) (q (w 0x22245288a5d11ae 0x12250dc3770b56 0x199c0ea404984a6 0xba0eac9bb15a2) (w 0x123c3444a1d9c62 0x1d7439e864f1302 0x25f43e587270702 0x25f43cf86150b8e))) (q (q (w 0xbdc334806c8d13 0x1834084406d85e2 0x15ae4be87750ad6 0x1adc6d0835b1069) (w 0x1a2c3ae829f106e 0x20b44208e510c1a 0x46a334c1e905ba 0x46e3458619053e)) (q (w 0x17ec55282990c91 0x35cc334811b0be2 0x19ac0f485c71af6 0x20e44168841132a) (w 0x1e7c38185410c8a 0x1ec44be87cb0f7a 0x20ca334c69b13ce 0x17ec510c0231afe)))) (q (q (q (w 0x1b45da811b106e 0x19a427085631af6 0x25f43cf87bd0f96 0x1a6c41c882d1082) (w 0x20da08dc5410c8a 0x20d41af835b1442 0x212a334c82d1082 0x2bc2344a21959e)) (q (w 0xa6c4198a59058a 0x89c41b86b70046 0x161c66087a70eba 0x279c38987b11796) (w 0x19b467a85c90d22 0x1e0c3a8897d0f7a 0x158c6bd8d73140e 0x46c51084d109c2))) (q (q (w 0x210461385410a8a 0x191434d8839105a 0x192208dc83f1096 0x33d42e48aa50536) (w 0x17ec322869b0cda 0x19a4195836a8c93 0x1c8c324806d053e 0x17ec2fc873d0e62)) (q (w 0x4243cf87cb0f62 0x21044be89e71a3a 0x133434d8839105a 0x13844be87bd0c8a) (w 0x20fc425869b09b6 0x15ac3a141098236 0x20fc08d810912fa 0x42642586450d36))))) (q (q (q (q (w 0x212c32284cd1405 0x1f2430488448237 0x94c41889650d0e 0x6340c787e9106e) (w 0x25f43de879f02ce 0x1c7c3f4436b8d36 0x1a1c42184970afa 0x1a6c4be879f0a62)) (q (w 0x14ec552456b86d6 0x19ac1ff82f1107a 0x131c57c84f5159e 0x330434588470af6) (w 0x20e441688430ad6 0x1f2c3de85310c3a 0x46c1b5869b12fa 0x15ae42586450212))) (q (q (w 0x211c29d83ff1079 0x20e441685f1154a 0x18641a683908c93 0xb7417186490d16) (w 0x13d421d8acf0cd6 0x15ec2be84c715f2 0x1e7c298861d1086 0x1a6c4be87cb0f7a)) (q (w 0x8c419864506d6 0x46c084856b106e 0x182441841099096 0x4243818cf5108a) (w 0x191434d897d0f7a 0x12c451641099096 0xbac5d981c10c02 0x1a6c34887130b82)))) (q (q (q (w 0x10ec5a3849a8237 0x200412988da86d7 0x15ae279857e8723 0x211a324c9931689) (w 0x1de43f44295852a 0x10c33d46698fee 0x19623b80648087 0x1e0c32585870c21)) (q (w 0xfdc1fa86b30f9a 0x1a1e30489188b0f 0x21c2381c609126d 0x1c7e0cd819f198a) (w 0x212a09fc697027d 0x67c2ee46978256 0x117443947238336 0x2b3454647438a76))) (q (q (w 0x35e43a247798af6 0x61e1a681868f93 0x261429984410e79 0x272c5fe84dd15a2) (w 0x2bc28f48318f36 0x1e6c3b5813516ea 0xeec26884b690e7 0xfb4298875a9327)) (q (w 0x149a3adc52f0a52 0x1b641f68775194e 0x1d6c092816115b2 0x26ec36a82288eb7) (w 0x15243cd8b1d0ece 0x1b5630488968453 0x35c5ba832f0589 0x622501c6910e26)))))))) (q (q (q (q (q (q (q (w 0x18245ef834b00ba 0x1a8400f89da9443 0x225c00482111442 0x31da004c6a1019e) (w 0x2f7407b80ef032a 0xd2c1a48bc9017a 0x2dd43ba812515e6 0x1a842b080cf12fa)) (q (w 0x11041db8c3093b7 0x1e0c6d68a07037a 0x2d2c29985150d4e 0x21d448781350a6a) (w 0x1d3449f892b11da 0x2720dec6a10f36 0x1016202841d082e 0x49401081bd0a56))) (q (q (w 0x28f403e8b750096 0x7c35087571006 0x6f220ec531019e 0x1f420e8735051e) (w 0x28f43ba804b186e 0x8f4122897d16ea 0x7c44b89db03fe 0x181c00486a1019e)) (q (w 0x29245ba4009912e 0x6f6067801f024a 0x1e7c12482fd0de9 0x237465b897d12ca) (w 0x174168834d0ab2 0x2c241a583490046 0x6f444b82110c12 0x13ac41341bd803e)))) (q (q (q (w 0x57c09688488423 0xa3c487879b0d7a 0x29245d580cf003e 0x108a0dec1bd0e6a) (w 0x200c60881910bd6 0x1d5a168c377112e 0x9c168801f019e 0x24740de80030042)) (q (w 0x209a013ca490012 0xba417c88af01de 0x19742378a4285a3 0x10b42f187950f8e) (w 0x2e42ef890f07da 0x17c44be879f125a 0xd2a17ec93f128e 0xbf40ff8bdf032a))) (q (q (w 0x1e5c51e80050006 0x15645ba812510be 0x24740de80cf004e 0x2600f8bab0012) (w 0x1f3c11c84910d9d 0x2bbc16886990f4a 0x244a289c5196e 0x1e7c4a386090be2)) (q (w 0x156446e897d0e4e 0x2eac49f81bd004e 0x225c49588ed10ea 0x1b3c3d24009803e) (w 0x1f424c86b50b8a 0x2e0461f829d0a96 0x1f2c05682031982 0x1fb45ba893f133e))))) (q (q (q (q (w 0x181c348897d0ef6 0x23b443a86d51272 0x29240b388971256 0x2124095894706ba) (w 0x11143b34027918e 0x6f6303893e832b 0x2aaa168c31305ad 0xfea17ec3f90382)) (q (w 0x10da1fdc46301be 0x107634984450962 0x1ec03e88730d69 0x2bc44e683f50b66) (w 0x2bc44e68c310e9e 0x123c49588ed10ea 0x7c4ba8535130a 0x13ae5d5893f0d42))) (q (q (w 0x137237ac1ff048d 0xa8c4dd4735988e 0x1d3e11c875d1982 0x2ac41d5849f18a5) (w 0x14c426388970cea 0x26142df84eb121e 0x24fc4a387a512ea 0x32da1d5c01f0d42)) (q (w 0x251c3d283ab0c12 0x11145d58897127e 0x2dd408c89ba8757 0x259208cc3770ab2) (w 0xddc2ac84eb9856 0x1e9c4a346a1803e 0x1d7621d893f0492 0x29243c1c01f0ead)))) (q (q (q (w 0x644413880301ae 0x1f1e1d5891d031e 0x13cc413874711fd 0x131c34c89450a12) (w 0xe6416e86d51272 0x1d1e52483ab123a 0x1f2c3a38c190af5 0xd344a38a4912fa)) (q (w 0xeac48e87c7072e 0x17ba3a3c75d127e 0x121c2fb82e905ca 0x2d24346868f1376) (w 0x2ad42988c2b0762 0x24b449588750af6 0x24fc1d5891d003e 0x25f43e5872711ba))) (q (q (w 0x372c40145ef8ab2 0x1e9c32e8253196e 0x1b541d5891d125a 0x237449f85ef0876) (w 0x1d1c2ac897d0f3e 0x200c12986a08bdf 0x17be2f789468d43 0x24744968c510d41)) (q (w 0x1d1c46e8c750756 0x231c1a688508d43 0xb9c6aa8d570efe 0x212441380d713aa) (w 0x1c9c1d5891d031a 0x1a84348899f12fa 0x1d1c2ac88dd0bde 0x251428388268bdf)))))) (q (q (q (q (q (w 0x7c5b38d6705ce 0xddc2ac83ab123a 0x23740c7821086ef 0x25f435e87cb12c6) (w 0x251c524890f0852 0x15dc2988a951092 0xeac48e892d0afe 0x2bd2108c5ef127e)) (q (w 0xd3446e8d6919c6 0x1e7c3e58b8112c6 0x251c524884912fa 0x247444b85310ae6) (w 0x15ce108893f0756 0x1a6c4a284f3148d 0x209c40180d70f06 0x1b5400f818f0322))) (q (q (w 0x17bc2b9857d0422 0x4a350c3ab123a 0x35c4ea816305ce 0x200c424818d104e) (w 0x1c9c365899f04a6 0x23744be869106ee 0x15cc2be86a10ab2 0x23b443a8211098e)) (q (w 0xeac48e801f1256 0x2b9442440138bde 0x209c1738947031b 0xeac48e801f0a0a) (w 0x8464be87270026 0x844401825309d5 0x35c3c14211803e 0x2cc4263869f1006)))) (q (q (q (w 0x24e41d5891d05da 0x84446e80130daa 0x13ae0c78e7286ef 0x13ac41383771289) (w 0x4c1d2821111ba 0xdde49683ab123a 0x245f980d7148d 0x15fc34f80271562)) (q (w 0x13ac4138377151a 0x23741d383a5003e 0x247436a80130422 0x32da013c92d0756) (w 0x9c21d87a51646 0x4c49f86d5128e 0x209a009cbab1492 0x94c17c8803092e))) (q (q (w 0x24b44a289c50d32 0x131c46e83ab123a 0x156436a897d0f3e 0x9e00988af0046) (w 0x1ee45c086531981 0x24ac43a874f06f2 0x1f2c4a388dd003e 0x22bc011855912fa)) (q (w 0x32cc68f42118026 0x185446385bf0012 0xbbc17a821116be 0x1e7c46e801f05ba) (w 0x22bc011855912fa 0x19844a385f10026 0x9c2838827031a 0x25f45d58727127e))))) (q (q (q (q (w 0x15641d5891d003e 0x4c457802311ba 0x2e040de4009928e 0x14c44be87cb1856) (w 0x23742ac88970012 0x251c00988af0046 0x27142f88a9c8013 0x2d9c16e8607127e)) (q (w 0x251c46e801f112e 0x1b544be879f0012 0x4c45780230ab2 0x14c44b18848804f) (w 0x251c1d5891d0aee 0x15644be87cb0012 0x4c457802311ba 0x2644b8607127e))) (q (q (w 0x212439e854d12c5 0x31443d284870b86 0x24fc3a780090876 0x94c12786071006) (w 0x251c4be87cb004e 0x22bc011855911ba 0x247436a89390026 0x24b444b801f0756)) (q (w 0x2643a88ed1256 0x2ab2009c0231109 0x129c1a4401f82e2 0x17741f681ff0a56) (w 0x203a013c5f115d2 0x182440741718c0e 0x6f623b89e8831b 0x6f400442118c86)))) (q (q (q (w 0x8461088008837b 0x330217ac35d1a39 0x2b3440a43778c8a 0x315467b8239008e) (w 0x190c32787e70e7a 0x1124221879f0546 0x1e944be8601132a 0x207c40b880b0be2)) (q (w 0x20845458407098e 0x1a6c0b8858f104a 0x208c27988290b82 0x2652151c82b031a) (w 0x13cc41484c71cc6 0x63441182a30012 0xa8e39d8c30831b 0x26ea1d5cd4f1529))) (q (q (w 0x121e40a85590bca 0x129e1aa89d71545 0x2b045e786f90cf9 0x15364b780471a9a) (w 0x2e042b9cc071049 0x20ac298885f13fa 0x194e2c2875e8bdf 0x20ac2f783671011)) (q (w 0x181441145ef902a 0x1e9c2b946058b82 0x73440d457384a6 0x25c303882513d6) (w 0x1f9c62884551012 0x20ac40a88210ae6 0x17bc0c685770876 0xc36186881a839b))))))) (q (q (q (q (q (q (w 0x1e9c30d86051049 0x1e9441545738d36 0x182441185c10892 0x20a40b88825012e) (w 0x34745b0857282e3 0x20ac4be80090f3e 0x2a54298843b008e 0x64434f857b0afe)) (q (w 0x73434d818d1042 0x15cc0b887e68ae7 0x2e4c40d41719052 0x20240b3882b0d2a) (w 0x15ce0e681910fce 0x2a545f980cf1559 0x2c5c348899f0ae6 0x1a540c681711042))) (q (q (w 0x6443f381671056 0xe2c6644573839a 0x11dc5608c4b09ee 0x8c0c68821152a) (w 0x11c2b981cd02e2 0xeac02345738ae6 0xc5c2f5880c8757 0x2a841d588830f8a)) (q (w 0x20842b9857f156a 0x5c60b881cd031a 0x114e03c84531559 0x59c41586950e95) (w 0x6443f385770876 0x7340c681710af6 0x12f44a5830c82e3 0x185c36d83b31422)))) (q (q (q (w 0x20ac3f3812b0e92 0x15ec0b381911012 0x7340c688210756 0xc3621d81711026) (w 0x2fc295814501f1 0xfb426184bd176e 0x4ac30b8b770766 0x64440487e718ea)) (q (w 0x10ec0c6857b02ce 0x204c0e68023061a 0x107c3e240bf82e2 0xd740988df0828b) (w 0x202440d882b0d2a 0x2fc0a2869f152a 0x634410830d0012 0x204c0e680231022))) (q (q (w 0x1a544d040bf82e2 0xecc26180cf1056 0x112403c812b0c2e 0x59c0c888090fce) (w 0x7340c680bf0afe 0x20aa05fc1711026 0x15ec54a881b05e6 0xe9c63a81911012)) (q (w 0x8c408818d1042 0x20a40b88813039a 0x36a42c542f3817e 0x15ce1ec83e31366) (w 0x116455a816708a5 0xbcc62887e70ae6 0x1e6c4cf87130e9a 0x208400482730d22))))) (q (q (q (q (w 0x1a6c0b88813031a 0x8c40880bf1052 0x1f9a179c43b039a 0x1d340b3819108a6) (w 0x1a443cd857b133e 0x63441082f30756 0x73405f88290d36 0x296441542f38876)) (q (w 0x24139864908b6 0xc344f387b11026 0x1a6c011881102e2 0x63417980bf1052) (w 0x64438a42f3839a 0x1a6c179857f02ce 0x5c440980bf1052 0x10ca05fc18d039a))) (q (q (w 0x12e4267856907de 0x2ccc3a683bb0fca 0x2c431641718f36 0x14cc29a8a06831b) (w 0xc365e7800885e7 0x2012299c0790fdd 0x5e448f457380f2 0x1364488458b900a)) (q (w 0x12dc25c84611036 0x181644185588bdf 0x22ca30bc695100d 0x1a6e2ac80230d2a) (w 0x287a350c6951265 0x2fa365c9f702d2 0x1a5449e46d581ae 0x1c5632080088df3)))) (q (q (q (w 0x250a02bc3f900ad 0x36c50f473b8d2a 0x1ebc05f40db8d36 0x27d419c80750e3a) (w 0xce62ac80230256 0x2ce2301c12b0c05 0x1c760dd81b50372 0x244a3a3c6951195)) (q (w 0x353454a46958d2a 0xdbc1c9474b808e 0x39c03a475d8ab2 0x1ebe09584208f07) (w 0x30a236ac6d51a79 0x1ebc6aa47c584ce 0xae433c8a6c8f5f 0x293a3e3c559072a))) (q (q (w 0x7040e182030d92 0x181c03986f90e76 0x91c13482710c12 0x6fc0cc8337066a) (w 0x4ac36d85cd0e36 0x27dc36587471aaa 0x287c36a821d06e2 0x142416e8add069a)) (q (w 0x156404b8399072e 0x1a8434d86a914da 0x1ac10180568d97 0x9a413886c91556) (w 0x7040e187470256 0x67413382c7068a 0x1b6c36e8ae30d72 0x181c39d801f00f2)))))) (q (q (q (q (q (w 0xb7456e838b043a 0x287c0b386a1012e 0x27dc34d818f0daa 0x156436581910c2e) (w 0x1d202bc6f90d52 0x1fac59f8695179e 0x24133864108b6 0x8c0958421066a)) (q (w 0xd3437c89f702ce 0x1cec2c980570726 0x1b6c508871b0c0e 0x1a6c36a8097003e) (w 0x63c50f81910c2e 0x1ae2ac86a90d96 0x91c5e78ddd0695 0x7bc670863308f6))) (q (q (w 0x2ce40fc867d190a 0x2c7c107875d09e6 0x8c2c9806b0e8e 0x1aa4365818f14da) (w 0x156404b80570726 0x1a6a02bc0970c12 0x32d46e1406b8da6 0x2ce43548a6d19a2)) (q (w 0x156402b825b04ae 0x2ce20f7c895012e 0x140c2ea82571126 0x15c12d8a6d0d52) (w 0x7e644a80970ab2 0x13cc0fc8b1f0729 0x2b743548a6d0046 0x25c2ac805704ae)))) (q (q (q (w 0x2b7433e8a6c83f3 0x25c2ac805704ae 0x181c4a1420f83f2 0x1adc3dc82b70b0a) (w 0x1c6c5298a6906b2 0x277436d81990382 0x9cc738812b00d6 0xa5c3508a6d0cc2)) (q (w 0x2437c89f71672 0x95c44a825b03de 0x287c2ac809700ae 0x1ae34d86a90daa) (w 0x1ac3a38afd0cf1 0x2b743548a6d191a 0x96c0fc82571672 0x1ae04b855900ae))) (q (q (w 0x1ac1c686050b01 0x7bc0fc820f18e6 0x96c12b8add112a 0x156404b86a900ae) (w 0x15ec354405794da 0x1d1c3d7800880d7 0x29b42ac875d1b86 0x1a520e0c69b01ae)) (q (w 0x1eac03c82fb0126 0x19e433e843b18ea 0xcfc58f873b168e 0x35c0e083730426) (w 0xe340c789f7143e 0x29b4011806b02ce 0x2b7441786170d36 0x25c35480570462))))) (q (q (q (q (w 0x1d2c1f5406b8ab2 0x8c2ba8b1f0cfa 0x1aa45368559012e 0x15c1188add0e3a) (w 0x1f1c701406b80d6 0x2b74035839904b6 0x15c2ac80970462 0x180c738406b8e3a)) (q (w 0x70602b81ff04e6 0x25c0358ceb00ad 0x1dc17e41ef8ab2 0x10ec30484830df2) (w 0x64430b86a10aee 0xb742e68339043a 0x23c436f89cd02ce 0x1b6c38d833706ba))) (q (q (w 0x323436a8a1f1ce2 0x83439d812b0d36 0x1ac3e489f703fe 0x1aa42ac8a6d0e3a) (w 0x7bc56e82090e8e 0x1d203bc09700ae 0x1824650858f0a9a 0x2430b8023170e)) (q (w 0xcdc1ae80770382 0x287c73886db0e36 0x4ac0ff869b0daa 0x8344fb82090e8e) (w 0x1f240c881ef15ba 0x1ac64680570e3a 0x156404b8a6d0d52 0x25c58f839880d7)))) (q (q (q (w 0x1de35485590046 0x296c2818b6f19a1 0x96c12b86a90e3a 0x15c5368559012e) (w 0x1f1416241ef80d6 0x1c4c03b82dd0ce6 0x141c06d84b70ec2 0x1be4354869b0776)) (q (w 0x8c03a81ef0c12 0x131c53680970ab2 0x13cc35441ef80d6 0x7be0358a6d03de) (w 0x1d1c0b38c6513ed 0xc5c11882090e8a 0x1d403b82dd15ba 0x1aa434d871d09e6))) (q (q (w 0x29b42ac80970046 0x7bc004806b00ae 0x240e089f680ef 0x36c50f869b03de) (w 0x1aa427980750a0e 0x15640118a6d00d6 0x2c7c3e440db8e8e 0x296c27980db06de)) (q (w 0x96c12b86a90e3a 0x29b402b806b00ee 0x15e2ac8023012e 0x268a035c0f30651) (w 0x23ca03bccf70e1a 0x3e432184c709ea 0x164c6178637097a 0x4b442540db80ae))))))))) (q (q (q (q (q (q (q (q (w 0xecc06d845b0a3e 0x24444a083f50546 0x15c303879b0ed6 0x201424b851a81b7) (w 0x36c2228449123e 0x2444023879b0d7a 0x15c2c9893100ee 0x110c21f86ac80ef)) (q (w 0x1e743c58a3d01b7 0x21e4497891107ea 0x70602b83bb1282 0x28d43cd845b1979) (w 0xeec0e08ac300ae 0x24ec03b890101ce 0x22c45a9834b0df6 0x11400183491572))) (q (q (w 0x39ba03bc6070b26 0x7060b389590712 0x70441481691095 0x28f203bc34900ee) (w 0x212c62781690ae6 0x25b20e0c0571cde 0x35c0e088df0bca 0x15c458834d1052)) (q (w 0x1c4c6db8a3c8383 0x255a0f7c0570d22 0x7e612482470102 0x130c15084c70e21) (w 0x39c48081f90062 0x259412481ef019e 0x704458834d00ae 0x2ae41a4834b04ce)))) (q (q (q (w 0x1d9a018c8df12b2 0x313c48f849b0b16 0x39bc693884b1292 0x24c40e08031182a) (w 0x99c55c834916a6 0xd2c03b89ad0696 0x259418789ce8063 0xd341238233197e)) (q (w 0x8c46f81d103f2 0x5dc4b2407780ae 0x7e403b8081100a 0xaac01181d111be) (w 0x14018834d17ba 0x240203bc34900ae 0x3145e486e5185e 0x2449d80770e72))) (q (q (w 0x99c4f387b10062 0x1e54488417780ae 0x1ce4062894102ee 0x2e4203bc60700ee) (w 0x119c5a7895900fa 0x331431685db044a 0x181c4a0858507ea 0x2bc43d887991096)) (q (w 0xcac477891113ce 0x99c5848023008a 0x1dc018893b0012 0x37ec574407780ae) (w 0x18b422d89491702 0x2bc43d887cb0f32 0x25042c289e712fa 0xd241a680770c0e))))) (q (q (q (q (w 0xc4004893b04ce 0x22018c34b00ae 0x1cfc00440778df6 0x23841bb88da82ef) (w 0x7be28382e08383 0x16ec46b81671ce9 0x8362d581f994ba 0x23841068ba311a1)) (q (w 0x188a106c057106e 0x25f43bd89d10f96 0x10ec5da420f80ae 0x152c57c8d230af2) (w 0x8541ff868b0a62 0x7bc46f81c10c8a 0x34c14988890946 0x1c6c508826f113e))) (q (q (w 0x37c44b5879f0f96 0x279c4be8b1b0ef6 0x216c0b3832b0012 0x23841ae812b119a) (w 0x16ac52e85bb11ae 0x34e1068057106e 0x2c6c5088b510291 0x20dc0f785e91112)) (q (w 0x16ac2dd8a5d11ae 0x286a106c05702ce 0x235c106816d03de 0x16ac2dd8a5d0a0e) (w 0xfd410d41ef82ce 0x2c6c4e68a111142 0x10ec603805715e2 0x222424b857f0a62)))) (q (q (q (w 0x16ec46b8a5d05c2 0x1802106c1670b56 0x171c221861b06fe 0x85602b897d0f3e) (w 0x26042e486830d11 0x25ac1be837b164e 0x15c4be879f13ce 0xbdc5d286648437)) (q (w 0x9a602b838105e2 0xdfc11c86511301 0x103429d873d04d2 0x1e7c3e582150436) (w 0x20e4420897d0e4e 0x85602b816d105a 0x35b454c8b37113d 0x1a345c0864311b6))) (q (q (w 0x13c3ec421b80ae 0x2cdc4d083cd0032 0x1a0c6b6889f01ce 0x116c46a885b0c86) (w 0x2a94335426980ae 0x86c1b482691652 0x1e7c3e58a110a3a 0x2c6c22d845d12d6)) (q (w 0x22d44e889e712fa 0x2334069812d0a7e 0x222410a883710b6 0x31442f484070a02) (w 0x13d4063895915f2 0x59c10684c709fe 0x16ac52e85bb11ae 0x14220f7c05703de)))))) (q (q (q (q (q (w 0x34c45a420d84be 0x85602b879a81a7 0x12210dc0571339 0x1914308404980ae) (w 0xcd2134c05708c2 0xfea138c13b06aa 0x2544614293826a 0xbee5c684348557)) (q (w 0x78c13982df0665 0x111c3878aac85fb 0x11dc004432980ae 0xa0614080088667) (w 0x22141c2830011 0x18dc00443398c72 0xda631d800886b3 0x221b9c63f0011))) (q (q (w 0x26b4004437f8b1a 0xe2e31a80088703 0xa421c3c057070d 0x187424242918c3a) (w 0xfae02b856c871b 0x19aa1fdc0570ce1 0x15c33643ff80ae 0x10362388008880f)) (q (w 0x22210c4730011 0x18cc004444788fa 0x119e02b861888bb 0x1a3a238c0570c25) (w 0x15c30a447380ae 0x11ee02b868a88ef 0x1a3223ec0570add 0xa1c004448380ae)))) (q (q (q (w 0x121632c8008850f 0x22145c28b0011 0x15c1c142898512 0x12f602b861a8707) (w 0x2227fc0571479 0x1874558450194f6 0x152e56480088a13 0x222a6cac30011)) (q (w 0x15c5864559946a 0x15be02b877e8adb 0x2bfa2bacab30011 0x15c59b457980ae) (w 0x163643580088b17 0x1e2a2e3c61d176d 0x15c4be45c980ae 0x175602b86908b9b))) (q (q (w 0x2c6a301c05713cd 0x15c578460580ae 0x18564d380088c27 0x2dd230bcad70011) (w 0x252c004461980ae 0x188e30e87648c37 0x1d62319c61d1645 0x1f7c00446358c3a)) (q (w 0x187e02b861e8c6f 0x2d3231ccb5d0011 0x2f8c004463b80ae 0x19065eb80088c7f) (w 0x2612328c61d13e5 0x18743b1465980ae 0x19ae5d080088ccb 0x22336c61d1611))))) (q (q (q (q (w 0x187458b4671973e 0x1a2661680088d07 0x22345c057131d 0x187461c468d972e) (w 0x184602b86108d1f 0x22348c6e30011 0x333400446959852 0x1a8663480088d37)) (q (w 0x22354ccf90011 0x15c4ba46ad99ee 0x1b2e02b8be08d93 0x334a369cd070011) (w 0x2c1c00446dd8c3a 0x1b8e68180088dbf 0x22372c0570ef5 0x353c00440938126))) (q (q (w 0x1bee5dd80088df3 0x1762386c0571a55 0x15c6ce45d980ae 0x1c4602b89648e1f) (w 0x2238ec9b50011 0x1874374473b9b4a 0x1cfe53380088dd3 0x151a3a3c0571739)) (q (w 0x15c6f1454780ae 0x1d6602b8de88e97 0x1d5a3aec0570fd9 0x15c714475780ae) (w 0x15c6f847618c3a 0x60e02b81828ec7 0x180234cc61d0d31 0x15c543460180ae)))) (q (q (q (w 0x17e30e805e8ecb 0x22378c61d0de1 0x15c0c4477b8f46 0x1dfe4a680088313) (w 0x29da396c0570e59 0x18742ad478b80ae 0x19be30e866e8ab7 0x223c4c7890011)) (q (w 0x1c6400444e589ca 0x11e02380088e33 0x22395c0570e55 0x18c00440c98192) (w 0x236046800880c7 0x223cdc61d17b9 0x15c4e843c18782 0x1eae30e88b68f47))) (q (q (w 0x304a3d7c05717f9 0x15c5cd47c580ae 0x1f7e55c80088f8f 0x2e522f1c61d0bc5) (w 0x15c5b347e78c3a 0x11fe30e847e8fdb 0x220f2c05703c9 0x1da4004480392a2)) (q (w 0x202e02b89c68ed3 0x1f9224cc0570931 0x15c05147e580ae 0xed602b83b48147) (w 0x22406c0571721 0x15c6d6480f99a2 0x206e51d8008902f 0x94205cc0570171))))))) (q (q (q (q (q (q (w 0x15c3ce425180ae 0x8be02b822e8f3b 0x2c6240fc0571341 0x15c351482780ae) (w 0x20a602b8a968d47 0xf32043c61d010d 0x15c0eb43cd80ae 0x20e630e8bde83af)) (q (w 0x222dac5b50011 0x8640044849947e 0x214602b8bec8433 0x22014c0290011) (w 0x183c004486b9412 0xf8630e83e08c1f 0x98a0f3c05703cd 0x187412a426380ae))) (q (q (w 0x21d602b897684ab 0x22201c4030011 0x15c18147738ee6 0x220e02b89ba8607) (w 0x20a43dc05710f5 0x15c697408380ae 0x12d602b84b4910b 0x7d239bc0570e6d)) (q (w 0x73c00441f580ae 0xef602b83bc839f 0x14e21c2c0570709 0x194004453980ae) (w 0x21be437800880cb 0x752444c88d0011 0x187447b41d580ae 0x20c602b8830911b)))) (q (q (q (w 0x22449c61d13c5 0x1f8c00440438086 0x225e56080088fc7 0x161a277c4ef0011) (w 0x187451b458780ae 0x22de02b88f2915f 0x22463c61d19e5 0x15c11448cd943a)) (q (w 0x7b60f680088453 0x280a3a1c0570e85 0x15c3ad48dd80ae 0x21ce02b88728eb7) (w 0x1eda3a7c0570e9d 0x15c15147b780ae 0x129e02b84a68547 0x5121d5c3ab0011))) (q (q (w 0x15c0b841458c3a 0x260f7800880af 0xe320b8c83b092d 0x1c9446841ef975e) (w 0x1a3460d438d91b2 0x1a3669d89828c3b 0x85241dc5cd0f95 0x1e52190c53f0642)) (q (w 0x191420348ed8666 0x23c6173888291df 0xcda33dc4c70cf5 0x4c429f835d0bb2) (w 0x97412c800a8263 0x176623c879486bb 0x23ce30985851b11 0x1e6405c8d390bb9))))) (q (q (q (q (w 0x2e445648f78c26 0x231434588c291ff 0x24762e6879e921f 0x325a495c18f0da9) (w 0x9cc043492d8b82 0x11142b64939913e 0x24fe34988bc8adb 0x211a4a2c2730add)) (q (w 0x63c6a3494782de 0x25364f686029297 0xddc45949518f22 0x229424b87ee92af) (w 0x5a40b7816b1022 0x22924acc8331152 0x22b24b2c83302de 0x228c0968321180e))) (q (q (w 0x59c454895505c2 0x20440b587ef1166 0x25944ac857f02d2 0x2202170c83302ce) (w 0x20cc0b587ef105e 0x324c63d495592ca 0xc540898115022e 0xb8457c842712aa)) (q (w 0x5a40b588110fde 0x59c454895912ca 0x5b444f41139066 0x28a089c8330226) (w 0x114a051c5f107ea 0x45639386d9141a 0x22d208bc6810d91 0x6c16142e19106)))) (q (q (q (w 0x5bc421401b858a 0x204638985d48587 0xc3438c80bd0df5 0x13b42ac40bd8c7e) (w 0x2a442c7854d1152 0x2c2c23e463f8666 0x36324aac113088a 0x22942ac888b0fba)) (q (w 0x18fc30d83b312aa 0xec429883ed0df2 0x153429485011522 0xc3414583330126) (w 0x24e454858f017a 0x18e419984f30ab1 0x22cc4bd8a048763 0x44c2948833024a))) (q (q (w 0x131c19984c5019e 0x140630d83b1114a 0xf0442a8a0f0125 0x1bec54884ed0d52) (w 0x2f4186828b0666 0x324c0cb40939152 0x94299809b013a 0x5840678073098a)) (q (w 0x1dd436c811302be 0x1aa442484c707d6 0x157c338841f084e 0x156404981250286) (w 0x2f432083330226 0x185429885611152 0x19c435483b1114a 0x26e45480bd0286)))))) (q (q (q (q (q (w 0xccc30a80930ab1 0x15b445240938136 0x19c435484c70762 0x14041f681430766) (w 0x2f404980c90a52 0x24e19988a90226 0x24e04985931101 0x26e22f84950c21)) (q (w 0x2292064c3d50771 0x247a0cbc1130d26 0xba41c143b18e16 0xf5615483928773) (w 0x237a20fc37710fd 0x2a1447044278382 0x20ec5c0445f86be 0x59c57288428a03))) (q (q (w 0x15b64a889088a9b 0x24d2308c5f111e5 0x1b7c460463986aa 0x1b644f889670f22) (w 0x1b7a31fc5a30b3e 0xe0c31c88c10ada 0x5cc06c863f0e4e 0x208426382dd10c2)) (q (w 0x142c6b18a410f7e 0x242460e85a30b3e 0x15b60dd81b9036a 0x24a443f858504d1) (w 0x6e40da81bb0c0e 0x25c2cf85a30dbe 0x352c2b689311212 0x6d40dd81b910c2)))) (q (q (q (w 0x181c3f5892884d3 0x23043028a11012e 0x6ec0dc886108c2 0x2ec4421463f836a) (w 0x99c1b9887f08b6 0x1814372863f1422 0x9a446086390276 0x242460e85a30b3e)) (q (w 0x9a60dd81b50372 0x1b941b9c2670671 0x18fe09d85a30b3e 0x18e4603841f1251) (w 0x6ec0da8c1d1182 0x18e4498863f0372 0x6e40dd81b5183a 0xddc494441f9182))) (q (q (w 0x15b420f89088c7f 0xfec17c8820883f 0xecc2e384c709ea 0x301c4948585012a) (w 0x24c460e83af0b82 0x29fc4b582690ada 0x168c20f86df0c06 0x6d40dc8d4b0b3e)) (q (w 0x2982134c8950376 0x2d6416380cf0542 0x6ec0da8c1d0f7e 0x2d621fdc8a90372) (w 0x6d40dd82dd1482 0x141c6b1441f8372 0x225449243238646 0x180c53f8a2d0adb))))) (q (q (q (q (w 0x354c47c83fb0766 0x6d460e841f1022 0xc8c49881b90376 0x352a1fdc2691152) (w 0x12e41d985bd0776 0x6d42cf81bb08c2 0x27b40df85a10372 0xebc2d1859f0c6e)) (q (w 0x6e443080e71212 0x22a430181b50376 0x15ea1fdc3fb04d2 0x298427a854d008e) (w 0x107c1fd85cd0e4e 0x6e40dd81b5183a 0xdcc16243fb84d2 0x107c2d1859f07f6))) (q (q (w 0x6e40dd81b5183a 0x15b21b9c2691152 0x21fc1b986dd0cfe 0x6ec0da8c1d083e) (w 0x24c4301896b0372 0x180c35c82690646 0xc8e16e882884d3 0x24c404b86070c7d)) (q (w 0x168c356887f0f7e 0x6d40dd859f04d2 0xd9c42143738372 0x307443f837307f7) (w 0xdce0dc81bb036a 0x6e40da88831839 0x107c43f83fb0376 0x6ec0dc8c1d057a)))) (q (q (q (w 0x301c31143fb836a 0x168c36f83af075a 0x1404494441f8b3e 0x107c29880970c0e) (w 0x307443f884306ce 0x6ec0dc837304d2 0x107e1fd88a9036a 0x6fc5f583bb1459)) (q (w 0x180c16e8a7f1afa 0x22a43048d4b1106 0x3074460863907f6 0x6ec0dc837310c2) (w 0xdce04b841f036a 0x307446086390e21 0x6d420f81bb0372 0x103c327854e87f7))) (q (q (w 0x19742808cc10ee2 0x170449481050472 0x1aec5f5860705e2 0x181430982dd0e36) (w 0x25c3048d4b1106 0x21ac43f826707f6 0x107c460863906e6 0x6d460e88690b2a)) (q (w 0x143c2b081b90376 0x99c4f2426984d2 0x22a430186b910d6 0x9a646b826886e7) (w 0x134a1fdc0f71125 0x30dc57b824f0e9e 0x21a42ca80fb0d26 0x6ec0da8c1d11ce)))))))) (q (q (q (q (q (q (w 0x1e7c13489170372 0x2e644e5887f0b9a 0x6d460e86071252 0x9a448b81b90376) (w 0x24c2134c09711ae 0x1524421441f812a 0x6d443f82c310ea 0x108a161c1bb0372)) (q (w 0x9a404b81b904be 0x28342638ba689a7 0x116422487d50afe 0xac01284d30ffa) (w 0xea41d983c90006 0x24c42e08269075a 0x352c16189170f7e 0x6ec0da81b9112a))) (q (q (w 0x131c2e68ba68057 0x1ff422c84490afe 0x24c413483ad0752 0x134e16189170f7e) (w 0x52c03f805b03b1 0xa8407680f10222 0x134c417825f064e 0xeb41d485c10056)) (q (w 0x9a404b8023075e 0xb0c48b87bf1262 0x6d40dc88951a96 0x1b5427f402b8376) (w 0x22a40158167031e 0xb0c48b82690046 0xd34280887e8057 0x2dcc2bd8d690a62)))) (q (q (q (w 0x6e40da81bb09ea 0xb0c48b809704d2 0x16e60389290056 0x16c193882f16e5) (w 0x8c0dc81b50376 0x245c3df8269012e 0x2dca02dc02b0586 0xac02d80ed8322)) (q (w 0x9a40dc81b50376 0x162a015c2c3122e 0x3c0c8857f098e 0x10ec1dd88a91cfa) (w 0x218444a8d4b17fe 0x27340da81bb0372 0x8c16189170c26 0xdca02dc02b04d2))) (q (q (w 0xb0c48b882f05ba 0x218413480970046 0xac0da81bb0372 0x6e40da81bb16e6) (w 0x6ec07640f180b6 0x245c13481b9036a 0x2dca076c05b0586 0x16c0dd81b50372)) (q (w 0x18942f3841e80b7 0x162c4f284b9098e 0x16c41782dd01ce 0x352c1dd80ed01e2) (w 0x1c4c4f68a7f112a 0xac43085d50c06 0x22a41618917012e 0x6e41d782690046))))) (q (q (q (q (w 0x31f2015c1bb036a 0x2c0a02dc073019e 0x3b601585bb09d6 0x2b2a078c63d10cd) (w 0x852088c9670276 0xd7c45a414b997a 0x8d404e41b588be 0x6ee16e82d48373)) (q (w 0x26f211ac247012d 0xac54542478056 0xb0e0158b0e84d3 0x2be21afc02b1519) (w 0xac00643738056 0x2e015800a801b 0x13b2003c02b000d 0xac3f043a98056))) (q (q (w 0xebe0158c16875b 0x314220fc02b1829 0xac66c445f8056 0xb6015802c89a7) (w 0x125a275c02b0df5 0xac52d44978056 0x236015808c89db 0x2a521e0c02b0781)) (q (w 0xac18c454d8056 0x153e0158a8e8633 0x32522b6c02b12dd 0xac40145958056) (w 0x168601587448b3f 0x10aa085c02b0215 0xac3b9442b8056 0x16f6015888a8b47)))) (q (q (q (w 0x1f22312c02b1335 0xac3bc46398056 0x5c601581708c7b 0xeaa31fc02b1b19) (w 0xac1ae43ab8056 0x2f601580bc86bb 0x7d2015c02b0575 0xdc445e82bb8256)) (q (w 0x95c0338397107e 0xc5c18f831d1a82 0x4ac3b143178046 0xdbc4078671917a) (w 0x20fc23b8d410b7e 0x92412d8257069a 0x247418b8399072a 0x96e01188a502fa))) (q (q (w 0x2b3c33f860912c1 0x25ac49086950c8a 0xc5415a82a90c06 0xaa616e825b123e) (w 0x20fc13381051179 0x164c1cb86a106e2 0x175435f892104ae 0x41612d82a91a82)) (q (w 0x24840828b4306ed 0x246c1548d4104ae 0x13fa082c25b123e 0x108c184425780ce) (w 0x22f440c825700e6 0x20c4cf826704e6 0x7c40d8825b0baa 0xc6c40e80d703ee)))))) (q (q (q (q (q (w 0x95e01188a5020a 0x99c48c86eb0671 0x20c304859312d6 0x41418d82570c06) (w 0x96c48f802305ba 0x92462a86868107 0x1e7c0be8399123e 0x20e12d80830b9a)) (q (w 0x4163fc80790549 0x8c0c582bb107d 0x124c6af425782ce 0x1af412b87f90eae) (w 0x59c45288bd042a 0x35c27f42578046 0x22940418167103a 0x96e3fc80790046))) (q (q (w 0x1cf445b8647123d 0xfc41db84c709f6 0x4143ea845309d6 0x33c0718125024e) (w 0x1d5c3a386bd0e9a 0x96c41f87d1042a 0x21943fc849b00f2 0x59c452891511ca)) (q (w 0x182448c891b0106 0x9c49041058046 0x1f2c041825702ea 0x182430287970b9a) (w 0x27c47641279236 0x28cc09381cf09d6 0x164c0b381f5024a 0x4140c5802304ae)))) (q (q (q (w 0x49c236409f8106 0x20fc519875315aa 0x1ec03e81250002 0x186424480b30d7a) (w 0x1f940a5842909fe 0x1d407383bb1242 0x59c3048919013e 0x219401188a50106)) (q (w 0x2dac236408391ca 0x1f940a584890166 0x1864025807d0776 0x12546bb409f89fe) (w 0x330428088830e22 0x49e17d8436820b 0x6dc183802d0121 0x183430388ea805b))) (q (q (w 0x27343cc85a70866 0xe6c301861314fe 0x23a444383a1073a 0x13b20dbc8870c12) (w 0x2b820fac02d029a 0x4e40b042578abe 0x34467d425b80f6 0x2a6c40b42a5836e)) (q (w 0x117c5a342a98bae 0x207406b86188577 0x5360a6800685f7 0xc260af895d0705) (w 0x313212ac255119d 0x196c3ff425984b2 0x11bc2508528862f 0xe7656d815e8737))))) (q (q (q (q (w 0xb246a9804b046d 0x267c389863107fa 0x1db404b4237836e 0xede22889208743) (w 0xccc2018a8304d1 0xb6016814c8853 0x147c0258bc10e65 0x132c3e6870d0a32)) (q (w 0x5360db846109aa 0x6640cf8df310d9 0x8360c5820c88a3 0x110412d8d5905e5) (w 0x85432c8b710d7a 0xf3c1514453836e 0x11b60db856305e6 0x1962244cd351af9))) (q (q (w 0x1aca249c827085e 0x279416484190386 0x1b2224ac1b701ce 0x71c21e83bb1782) (w 0x1acc35a86f70aae 0x13fc09b807d0926 0x6dc10a874d0c32 0x27e416881888943)) (q (w 0x164e4e5872c8a33 0x10ec10a874d024d 0x1836603858e824f 0x3434242845f08b1) (w 0xc7c6cd857f156a 0x1e1a323c18f0a0e 0x6dc000465b836e 0x1a1e0db86b28003)))) (q (q (w 0x17fa359c1b70d69 0x6dc3b745ff836e 0xe8e0db83a28d6b 0x281a36ec1b70e61) (w 0x6dc39e46eb836e 0x1a9e0db86a68df3 0x2f0a355c1b70d55 0x6dc2d846fb836e)) (q (w 0x1c2e0db87da8b63 0x2d2a398c1b7137d 0x6dc44c4733836e 0x1d160db8aa88e7b) (w 0x348a3abc1b7169d 0x6dc6bd476d836e 0x1dce0db8d588edf 0x3bcc1b70f75))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,12885835809),(5,98967590600843),(6,98967590600851),(7,810742502202146832),(9,15503646784),(13,93702598165047054264844328),(15,157231840673809),(17,1581239),(19,940943845724080294949532033122),(20,842273745229897842),(21,1013431426891849943),(22,1121499123834781831),(23,118761685926023),(24,74961887160650264221007992),(26,1013420430030217361),(31,524949448326762068645235654801),(32,128102769434758),(33,616567892599378012461369319538),(35,121510666362994),(36,1825632290076437649599262116544529),(43,2089335806503787954629580826001414),(44,12765664871794137030715),(45,157240565883023),(46,1121499123834839191),(47,6863017558368448749683),(49,846779546564911218),(50,8117553798960580280434),(51,15033630753),(52,123313975794438577060413468),(53,614083246332735893521032347799),(54,34714767393886764328908164866588571771221077073954),(55,981884784526180375),(58,14362787926),(59,842266599142613106),(65,1053965471060451424),(67,70730646814484620961644594),(68,117659959230615),(70,6936818041063652671602),(72,1121499123901980838),(73,986406528108871734),(74,1612355193965133894),(75,174),(77,517967839459205205),(79,282281462117727562099715211286),(80,1819512526527094794),(81,4612167953620664713230),(83,37782510941179011878092822),(84,563009333223759931),(90,282280555164973319511150526504),(91,66801121396443998319747208),(92,59380809293866),(94,8338914727845095194738),(95,123709487775768),(96,1012721392766761445256486690830),(99,14362001441),(100,13208332681419567013961),(101,10183021592041931055122),(105,105565599039521),(109,247615514129579599920585891850),(112,247607352588871973286095110160),(116,118477903405421912725274630),(118,1013424279059038241),(120,8265006116423945207841),(125,68726658179120),(126,1657384043413250121),(127,202318528970829),(129,1711436585663037532),(130,2535598340524221206903788415500320),(131,921139219441970303187357958226),(132,136347831394332),(133,9187514500331140153544),(135,1035951069798907937),(136,3357676757270472687638),(137,12214255649),(138,11843782591043913121809),(139,4612212999513684181024),(140,2398342472750273396758),(141,13208413748961638539305),(142,1441187618913443865),(143,7416487435122425118868),(145,1121530462131069129),(147,517489162924478601401691422734),(148,121510397894811),(151,101167352135815),(152,940939013525403961419945697309),(158,1040449725516931207),(159,563003285842821152),(162,1121517817277055091),(164,12885770304),(165,47834259308566),(166,3858483556694910338239653052797115670122872838),(168,7969961829223347151000),(174,123158188458017),(184,123709756219537),(186,8634112177563386011744),(187,1035946121862733938),(190,128657893728352),(191,12766200861179065106524),(192,1121523865060548665),(193,2515318406800500533305395351404576),(194,4612122915974116999197),(195,106113609998393),(196,136354878382177),(198,13651108582383788711955),(202,68725986557981),(203,123157516845110),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,9664692239),(217,9150422813657874776121),(218,12886425661),(219,67),(220,62871116281949231200190600),(221,100617260679225),(222,777500097263769103972054827067),(224,8633940984152696815676),(226,1324087979945549830),(227,1324114368224616454),(230,1013428126544494616),(231,1017931725836279922),(233,100061665476635),(234,309521583406471142754828648480),(235,963853889651212320),(236,55012618834602977764950150),(242,1441187618846343197),(243,8634112174271494750222),(245,128657491198027),(246,8338910223695779127410),(247,8302016733896340799603),(250,9187320822454533054599),(252,123709756538913),(258,1342104577746755594),(259,4612167956917790179357),(261,1053965472737525802),(262,1121502421832638609),(263,37783175028475312430604314),(264,777492843671939859775008243771),(266,428),(267,1666466566462398514),(268,102816619323506),(269,6979977264),(276,170157800777973702466754701344952490893338),(279,66194370657973198062354454),(282,96768433111182),(283,8782565635006407006921444038983686),(284,15089887047994768236578),(285,931005871429933259521228963936),(287,1117015865776078881),(291,1013430877135569050),(294,9150449853955188408377),(296,247617327665806401165731299357),(298,70730204191747825176412186),(299,8634085153223353188556),(300,6457139642003507781767),(301,157236269940747),(304,842273747041968275),(305,819734302857363482),(306,123616354697175890575892514),(308,123709622509772),(310,96718677800160054364004384),(312,11585118278275161350194),(316,282280554095039643588122443794),(317,282270278373146871828672757766),(318,6490985157319089344654892337651744),(319,968375087236817043),(320,100617462112370),(321,102816485367922),(323,102816619585650),(324,100617327632498),(325,102816350888050),(326,856725237389530740534217719834),(327,1053962721878532243),(328,819754100241612915),(329,12766687287315840819219),(330,104580716950326812605038651),(336,1013428126947156118),(337,58829979648070),(338,1841990940970115082),(340,69520318695538267999698986),(341,108207347195519275251580986),(342,65289816507437976279761032),(343,8043645209530065223712),(345,65289816399337291370348680),(347,921139219441970303187357696050),(349,9187491979584224264337),(352,86446498006573949735362614),(353,9187577553475373555912),(360,1121496924475826326),(368,7084387426824400338976),(377,117269494288334069109948482),(378,4612231017210392829981),(381,8264825944945488822298),(382,52174531574135881825911143057186021425),(383,614054529363309102598229131288),(384,2434136759790973803798492227059736),(385,35738154696721),(386,11806898097458479054904),(388,2398346976348357214230),(389,616567890828341943905113424014),(390,1017933926738837618),(391,100616656593031),(395,10552573517247841574938),(396,1121498023584948377),(400,563008783400542234),(401,6751778579394756608026),(402,9150449853405433594033),(404,436899743537479697),(409,120410953375858),(412,134155586650226),(428,134155586912370),(430,810745251450986635),(431,136904298930380),(436,134154512908402),(437,1121517267923894353),(438,2515266397298923014271456770277404),(441,123709622419609),(443,563016481593188412),(447,129208120270962),(448,842271545871089778),(449,1441187618913452064),(450,64475265903537215234865257122017591328),(451,1441187618644951072),(452,869290946692645017),(453,124808731189362),(454,896338109720888330699430953002),(455,6936818045462168944774),(456,1053947875585507377),(461,1035948325248606362),(462,2213875024315052933142),(463,2332724718724998253256490438705158),(464,136902151053472),(465,1805998431794724936),(468,136903762043084),(469,1013431426623348850),(470,98968060395688),(471,7121253958802984001682),(472,1117015867520909405),(474,563013182521303127),(475,123158187999293),(476,11806461178467179749408),(478,202317119627312),(480,69823546729544850863652978),(481,118210990121095),(482,118761684885527),(486,202317387866183),(490,869298094323687600),(493,105559626588224),(496,8080637785666051260531),(499,1035927976699158551),(500,8080516178032161120403),(501,1585320401323098144),(503,247615514129579596624601300998),(505,13208620921142909927527),(509,7932937721842857205875),(510,1288077325875019790),(511,1693419988130267224),(512,1053963273782313099),(513,8670960626972531286130),(514,70729650618262991339077768),(515,1693419988130267192),(516,1630361895557537869),(518,118211795902578),(520,1612345298024603689),(521,10884029392041627942946),(524,1819518574713471015),(525,29319845736435871566536763),(526,12322861938232738897934),(527,869293696008708231),(528,120410819158130),(529,53199082463660704275710088),(530,282280554205729115229634494482),(531,9150639008433576607804),(532,8670983145520625279090),(533,1121523864255864985),(547,120410684416114),(549,14631256091),(550,968376736571383955),(552,196828017123363),(553,247617327665905478158510194711),(558,134704335839346),(559,123709286916241),(563,202317387923504),(564,12470404365078758055954),(565,12470512451469814947858),(566,117269752556264099083411545),(568,202317388120144),(569,1711436585126035516),(571,202317388120112),(573,1711436585663037500),(574,1585320401323032608),(575,69521278381151396816289907),(576,108207347222540873015803968),(577,1711436585662906428),(578,136905641074802),(579,74960485185570012391538712),(580,6863017558367844589683),(585,3579064714897765089295),(586,51509958133631061579194132508990128138),(587,123709823328401),(588,145657469730896578290034604044681839067154),(589,15033565265),(592,16617317556462402590739379725730496530),(593,14362820694),(595,7708108006276379231926934898696224),(596,6774587281134563412350251209130054),(601,12618608874393092939858),(602,1010265462141132823407404531744),(605,1008909131271200861),(606,202317119488048),(607,8080646800015084404883),(614,68727262240860),(617,842273747646120104),(622,123314123386405014953541657),(623,1053910490243981411),(626,74960300722629581623836786),(627,1504258906900848654),(628,2434136767347830231678982132613144),(629,986406526230118514),(630,98967590625448),(631,968391028141899890),(632,6899911046515867697290),(635,1121514518809747640),(636,74960485185570012660121622),(639,2147663886),(640,68726658138172),(642,123708548259985),(644,1121523865061326963),(645,1121530462734835865),(652,6752310067928904155233),(653,10552654602935211065435),(656,810742502201237521),(658,15637995687),(662,1053942378027245622),(665,100065222246415),(668,792356587177400500631468638240),(673,123314123386407213708361757),(675,3579082731498989117472),(677,1017928977057505394),(678,123709890977992),(679,981887535184969896),(683,123314123386405015691821122),(684,1117016966630621298),(685,7785363769252576936051),(693,1121520016703488160),(694,8486515705333084250312),(695,30790016974870),(696,111230326025539916791283760),(697,136349106503695),(698,842273746773524594),(700,3579064711049474424854),(707,1393953121746632990587090987503092396695109638),(708,194621209395299),(709,48384350666807),(710,9187491979034468393074),(711,15705358563),(712,30225285546889652440727562),(713,874040981626041832441477595162),(714,1013428127618662560),(719,70730462473201303516487794),(720,869298094256513184),(721,7121289991996908454002),(724,8634112156672665083962),(725,15033958433),(726,12550758539),(728,36272091640008665385730100),(729,1504261105521393678),(730,70730241089731879131857010),(731,111227890667973588057333814),(732,102815814008966),(733,12886081569),(734,1121523865665241272),(739,8043753311868605218931),(740,409875400350056518),(741,297137347494716228791800496162),(742,413),(743,12618090917005437362198),(745,136355080093896),(746,432),(748,8634062633022300250250),(753,70730241085215083955568755),(754,1116998272919207993),(755,9187491977384999256209),(756,12885917729),(757,869297544030847121),(758,869283247090827279),(759,846825948315481241548315213846),(767,61147003124510512802469198710606266440),(768,66527433523256),(769,420),(770,416),(774,1884387),(775,1121520566325100658),(776,563013182521401386),(777,424),(778,124259646742642),(779,124259109585010),(780,2147696662),(781,986407080079966322),(782,6936818041062712983666),(783,517970588104065111),(784,113648177664763678119362614),(785,70730278001254219290083443),(786,869298094189404320),(789,1035933474257379361),(791,13208413755560050876503),(792,1288077325875019802),(793,136903225057395),(794,981902930294153331),(795,9003029041347177382002),(796,1121502422705201312),(797,11806208973589042167833),(798,9187491979582747443345),(799,1121520016233693344),(800,1017933926738862194),(803,1121520015226642546),(804,1035946675981140177),(808,6863013045421294633075),(809,13356005722548236771419),(810,13724936101522781667380),(811,1013416031648391321),(812,53332220182560),(813,14942407690241203429452),(814,1657393389530579024),(815,136355885252788),(817,104580717454782197068726298),(818,9187514495383136436339),(820,981863891993452560),(821,1121520564580032626),(822,6899902034917157068915),(823,69521278376613707965841523),(824,67706708605181391469469725),(827,128652524994593),(829,1121530463204606041),(831,1693419988130259000),(833,1121523865396904051),(834,203417369329699),(835,1823976541990764550),(836,75263971167721363864731762),(837,517972787932479526),(838,896339319089573974911096807520),(839,56826413437437135541125235),(840,1117016964818419826),(841,6510280736),(842,134152365400178),(843,136347495391259),(844,1035894442466934840),(845,9150602976892477169778),(846,126456119107681),(847,1013428676904624273),(848,1117016964482875506),(849,4612122917624860860448),(850,4612167954171159003196),(851,1751918947952836614),(852,986407080079450226),(853,1769933346462318598),(854,1099002568590942322),(855,14315123789751604543522),(856,2312442301262406305528384630046738),(857,1841990940500246534),(858,307039356319764441765379637276),(859,15089887040847405711394),(860,3449143),(861,3481969),(862,3514655),(863,3547451),(864,1117019164311478369),(865,15033565217),(866,247615514129579597174357114895),(868,53332488618016),(869,3579082725447983906838),(870,1825580289944514897476308764278790),(871,1837523629186359362),(873,842274297670066290),(874,123705259122711),(875,981886985562406939),(876,3383583),(878,1824012830304206920),(879,1099002566443196530),(880,1121530462063755417),(881,846779546565165170),(882,32989308665882),(883,14794739135668052885538),(884,9187514477788735529075),(885,1747451636638908488),(886,3186987),(887,1657393389329195085),(888,70730646814484068185931814),(890,792729752825872427),(892,1837523629186318408),(893,123624987840963526472687634),(894,886440030163260558108099764314),(895,12323397936965059477518),(896,3350827),(897,128654605369446),(898,116010826260627),(899,11437526296992653131814),(900,101711335661628),(901,56831271429371022594851252093598662690),(902,4966629390),(903,455617246170867498827846647840),(904,35738154827808),(905,3547447),(906,124258908258418),(907,2312442299146564760276648040136722),(908,124255217016946),(909,3416379),(910,1121520564311597170),(911,199027308847139),(912,14020088509750865256508),(913,199018853261347),(914,13355960682153648021546),(917,96723215973969593341706272),(918,1059731987518848873676346228762),(919,3547457),(920,247617025508246573941046968348),(921,1824007879146037254),(922,16617317561419301641822431885672923142),(923,67797767440828522424378892327959396381),(924,1116972981198831736),(925,8338910223695174844530),(926,37783396502004084039286818),(927,990912327095312498),(928,13355924648406880313355),(929,563008783401017429),(930,1842004685469474822),(931,2147696657),(932,157232310468625),(933,206716307021912),(934,3514703),(935,8295815045245809864730139389345824),(936,3187027),(939,2140020494574620327942),(940,436899196801646618),(941,8080619713538214330382),(942,32989308600346),(943,1630371791766306907),(944,114857103412283879885291580),(945,517946946456313882),(946,14020088505352482938909),(947,563003285104230429),(948,56524071293057989585592434),(949,3514715),(950,62476251402708054862894843430483329058),(951,15053106169082507141192),(953,1751930493898776586),(955,1121502422638174368),(956,1751932692922064902),(957,9187514500331140194418),(958,136355885326525),(959,1017933924591100018),(960,563003285842886688),(961,117659958435863),(964,9150602976892342558834),(965,50031738748950),(966,986391134678147211),(967,9187514494833447813320),(969,8634112154473641828406),(970,1053962723422060682),(971,3416427),(972,3481963),(973,851280397144834163),(974,481941791085092944),(976,11879686289),(977,50583642456090),(978,68726658236496),(979,68726658039856),(980,12618090910408166268998),(981,9187514498132183941235),(982,86446682568592477425287200),(983,1585320401255899168),(984,3449203),(987,544988887064903712),(992,563016480787800152),(993,1585320401054597185),(994,517964540790104090),(995,61146921947822517541241761887934545954),(999,4612231017761222754369),(1001,1035948325248360595),(1002,183623139598350),(1003,62871559003791606865297543),(1004,2028466291749516060052333485178886),(1007,842273747041992818),(1009,71031291772857637833588850),(1010,56630755123222),(1011,6936818044912748806259),(1013,1558304301049856059),(1014,35737886392352),(1029,517946396431958042),(1030,50029926785038),(1035,58830449360938),(1037,846779546565034098),(1039,1745010702),(1047,1013416031379906705),(1048,123314123386406113793802265),(1052,6899902032168378056819),(1060,9187464955233519591538),(1063,12953460909),(1064,63779392602162),(1068,837749804301860922),(1070,864771402066083904),(1071,3408064),(1075,1008886590141939808),(1079,869297544567668850),(1081,50032745381907),(1082,6510313504),(1083,227),(1085,1711436585663029340),(1087,98967590600828),(1089,35738154893344),(1090,50031738748942),(1092,869297544567799922),(1094,1666451723256750181),(1095,1288077326143430681),(1096,4612231007314721300560),(1097,6863013050369096867955),(1098,231),(1099,986407080079573106),(1101,128649974751323),(1104,128655746220065),(1111,1103484175300837491),(1116,12765664862997775466555),(1123,950359589014364275),(1126,9150602992287317287026),(1134,2250768520160596983833),(1137,126451152937062),(1142,8634062633022300176498),(1143,13872514559911175979064),(1144,292766964819165209),(1145,517973337956999210),(1147,8486484121854327742506),(1151,8633895941007986835498),(1159,70730646787462470421659686),(1166,369),(1173,1013416029835419671),(1174,13208413755560050876454),(1180,579425458704555253046377447483),(1183,1008908577018429472),(1186,517946396499173398),(1187,128649974784033),(1189,8301998709604642725911),(1190,343),(1191,183624952004678),(1193,196819561537571),(1195,6715159841614288355382),(1197,3383655),(1199,1117019166458323040),(1201,14020088504802727174173),(1203,1288079525166710806),(1204,32040223802813787805122570),(1208,1630371791766110250),(1209,1008908577555570715),(1212,1035947773545725979),(1215,1121502421430042769),(1217,109416420787301503696896074),(1219,114854815534120933576359965),(1220,86446830142526372316717082),(1221,64986515114354248252702858),(1222,3481959),(1224,126450682830909),(1225,12618117938603604238358),(1226,66528238952536),(1227,100617260548153),(1228,916150590515426508145647042576),(1231,3547423),(1234,101167352135703),(1236,1288079525166710798),(1237,12282306727),(1239,75263786704774878870053000),(1240,824250001340702771),(1241,118211527385238),(1243,128656887865482),(1244,1288082823433101326),(1248,1121523864993988761),(1249,12953460881),(1252,103916332589228),(1253,3514721),(1254,3481935),(1257,37782289463144991978422294),(1258,1288059731944095769),(1260,3383643),(1263,4612167954171158822938),(1264,80273610948732),(1266,1396163716999209010),(1270,3449175),(1271,3800421137435416854542),(1272,3383639),(1276,1040432131183337622),(1277,9150593984536427307062),(1278,3416445),(1279,9150593972441799458873),(1280,986403780672307293),(1285,1558361475654434842),(1287,1058466323049701515),(1288,3416411),(1289,1540287703248683063),(1290,1035930177266040893),(1291,864757656761294912),(1292,9187577553474769576146),(1297,74960522097089058780217496),(1298,1035930175722233917),(1299,846853145309220564801958363154),(1300,12766200861174904094746),(1301,128649974521917),(1302,1612355193964904486),(1304,136902151209129),(1308,126456320278555),(1314,15034171485),(1317,100953940049995807582715918),(1318,1414166021082071069),(1321,3416435),(1322,9150639008432972570679),(1323,828762947891413043),(1324,13651153631026661179442),(1326,12886147105),(1327,1288149352677900310),(1330,247607957531442168561255333920),(1333,562985691509047338),(1335,1115127105272572548936901141727482351823437830),(1336,2028466291749552949036881277018130),(1338,1540287703315832914),(1340,1035946125889290374),(1343,3449191),(1344,106114214731921),(1348,972895728220422279),(1352,120410617782426),(1357,8634112159971199967296),(1359,1121530463070650568),(1361,11806479192865622130720),(1363,106115020226720),(1366,157232310435857),(1367,1053965470992777249),(1370,123709555318944),(1371,1008926176184057889),(1373,869297544030929050),(1374,106115221528736),(1375,123709823721632),(1378,118211594494102),(1379,1288077324331466777),(1382,1013430876196315281),(1386,10551947485560401297437),(1388,360328654267564046),(1391,1121520016703504534),(1394,11806479192865420607517),(1395,544988887400505424),(1396,1630371791766306890),(1399,11806479223652350337056),(1401,193520556769312),(1402,940945658153457411926331719760),(1405,12766200843580906102842),(1408,1288061931168702486),(1409,10201727009),(1410,12765709902292852490266),(1416,202317388120161),(1417,1585333595798052896),(1424,120960977551443),(1426,2028471242300489109506482273075206),(1429,9187514500331140169928),(1430,1441187618913386528),(1431,1504258906900848714),(1432,66527366414392),(1433,3514711),(1434,1540294300318351379),(1437,62870636635062723996123271),(1438,1121530462130856089),(1440,106114214789273),(1442,1035946675981140168),(1443,1121520017039089872),(1444,114859759342597481028821024),(1448,1558314197728321565),(1449,102816485294234),(1451,11806479192865622065184),(1453,183625354764305),(1455,562985691509030944),(1457,1121523865061171353),(1460,247615514129579599923404619791),(1464,53332488683552),(1465,810742502202146831),(1467,360328654267564049),(1471,869287647553724561),(1472,1711436585058926652),(1476,1288082823433101329),(1479,1666466560019808338),(1492,103366643761299),(1494,475426103545983900172021776518),(1497,11437526317883373985814),(1498,13873608934620693921833),(1500,1000293334364091801536485982242),(1503,972895730301067417),(1504,183624683593798),(1506,846853145309220565352855535686),(1507,105565801308337),(1508,98416425255046),(1510,1121514516997619865),(1513,118207567044679),(1514,1630361895557636173),(1516,7896075758342134489233),(1517,136355885252797),(1522,15033401377),(1527,11437499272096421175334),(1528,29922832695026112912244742),(1535,1504258906229702670),(1538,968374537145409671),(1539,235),(1542,183624952004622),(1543,1121530463070388391),(1551,824256600088977543),(1552,1035945574924869696),(1553,819751347838361654),(1554,833262149740863630),(1562,55919534564749182701256838),(1563,193520556802080),(1565,14630527069),(1566,1049465171444301974),(1567,1288061931168702478),(1568,1013429777423040672),(1572,1121502421899878560),(1578,1657391190574424112),(1579,1558304301117038618),(1584,9150548930945954291766),(1585,297137347494716231541116469282),(1589,1117015863091470423),(1594,14295900304),(1602,1049465171511795922),(1603,8634085150470546735193),(1604,12765664862997775466522),(1605,9150638968851158327395),(1613,224308023345251),(1615,1035946121862627411),(1616,126452159406151),(1617,8486475169636828758150),(1622,2028399433919380983149711151349784),(1623,136354877898857),(1624,247604330274300416515931127814),(1628,1117021365884239977),(1632,68727262240828),(1634,1630361895557619754),(1637,968375087236792473),(1652,30225396254380090508771338),(1654,9150404784419448447030),(1656,15705333935),(1673,120410617364555),(1674,968375087236792467),(1675,1040432681274720431),(1678,563016481593065532),(1680,1013428676367556761),(1682,1013416031379914905),(1683,1013416030842986649),(1684,11437499272096421175318),(1690,828762948898177171),(1691,14630215707),(1693,1008926170479853643),(1695,544988887400448032),(1696,1008905284121591904),(1698,963872585039691799),(1699,117659959230487),(1704,3473533),(1705,1396163716999208998),(1709,202317119365137),(1710,968367938397724810),(1715,544971292731113504),(1716,869298093920878737),(1720,68726657777681),(1727,123617129618052973334986786),(1730,252569993078367505851036745734),(1738,68726658187306),(1740,13724936101522781741108),(1747,1396207697397170198),(1754,792729753094307879),(1756,103916131229862),(1764,101167352037399),(1767,1116992767508553756),(1768,1288077325875019793),(1769,864793944873386138),(1771,222849156487367541195838472207),(1772,1121515067961442473),(1773,828762946549137542),(1778,981902378725490711),(1781,14631002247),(1782,20771215915288153484462613428554760226),(1787,98967590600732),(1788,1053962166686457949),(1794,102261091418145),(1796,9664471073),(1798,65289927314005958895804552),(1799,842273747645841542),(1802,102264245280784),(1805,10201341985),(1813,1585403416330117152),(1815,8486470663287348846742),(1819,119859250692123),(1824,8486466127797655748697),(1845,8321769497),(1852,103371644061172647422779414),(1853,13577366654731286274096),(1857,12953460905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b322a1c1b70a85 0x6dc13d46cd836e 0x1e1e0db8dd684f7 0x13720c1c1b70305) (w 0x6dc24c44dd836e 0x1e460db8a6e8933 0x2992060c1b70181 0x6dc27447bb836e)) (q (w 0x155e0db855689d3 0x942367c1b70d9d 0x6dc25a4251836e 0x1cde0db8736896b) (w 0x20c2036c1b700d9 0x6dc2c347bf836e 0x8a60db82288b0f 0xbca3e4c1b71bd9))) (q (q (w 0x6dc39a42f3836e 0x1260db80488e6b 0x25a04fc1b7013d 0x8c5ec41b78c3a) (w 0x5e60bc83288c3b 0xb02194c0231295 0x5bc12842c18046 0xfe0d8803e84a3)) (q (w 0xe1a0d8c0231445 0x4ac3ae47cd85ba 0x231413689408fa3 0x9b64a188ad11b6) (w 0xfca3edcd1d1281 0xfce33e84890b7e 0x2f0426784c90d69 0x184c4e686c90f86)))) (q (q (q (w 0x14a23e1c5cd0eea 0x73c05e47dd8666 0x20604080968fc3 0x11c23fecbd3086d) (w 0x10ec1d186e70bfa 0xa7432a857f0f6a 0x20ac33f811b031e 0x132c3cf87bd131a)) (q (w 0x15bc26384d909aa 0x32bc59885cd0c26 0x22cc49e887d1266 0x8943ab411b8cc2) (w 0xfd466285db044b 0x163c1c5813c853b 0xe2e0118008827b 0x25a109c213012d))) (q (q (w 0x33c404b43a383a2 0x17f660388cb0d36 0x163c0f58a0b0e29 0x1b6c4898a110c0e) (w 0x4944f0815f0f1a 0x33c3b487df04c2 0xa1c36982d71a2e 0x7ac5054261812e)) (q (w 0x7442da8a791226 0x27642ba89f91206 0xc2439380cf01b2 0x1f7c1a681250706) (w 0x20ac1048c07068a 0xc1c189831110fe 0xcac13082dd0bfa 0x25c01188e1050e))))) (q (q (q (q (w 0x2f042ab41d18716 0x7a41a787c684c3 0x86c3f687110f3e 0x1dd457941e98b9a) (w 0x86e24981630db2 0xe2e0f1821f0849 0x109646c8b5b0fe5 0x124e1c189b10669)) (q (w 0x173c1dd8b350f0d 0x16d61fc87408aeb 0xafe37282bf0c31 0x1aba2fec04d12d1) (w 0x59c55346558d4e 0xc5418d800e8d37 0x1b4e0bd88b4801f 0x1f12373c17b11c1))) (q (q (w 0x11143ad47418a62 0xd9c11487108eb7 0x1da61dd870c8453 0x2bcc14f83d718c5) (w 0x1c9c3ba8b2d070e 0x2c4c3b982f28f6b 0x24cc35e89cb04b6 0x1b223e3c53710fa)) (q (w 0x1d3421e84350816 0x4d4353440b842a 0xa9427f861900fa 0x200e10a86bd04b6) (w 0x12f4233822d0f69 0x3460688686845b 0x10e603e83bf0871 0x203e468813b1169)))) (q (q (q (w 0xf3c408c6a705e5 0x145421984350032 0x3a221ac25b026a 0x259c03e80e98d56) (w 0x1baa28ac25b1352 0x96c3b9845309b6 0x1f9a229c2150d7a 0x1a5404b48198b42)) (q (w 0x1d8c0c3856e8d2b 0x35a404b418784e6 0x207605f881c9043 0x25c413c6070105) (w 0x11c27981089053 0x15f42bf884d0aaa 0x14fc08445958b2a 0x15b229fc6611a3a))) (q (q (w 0x13cc31e869f0c12 0x1922418c25f0362 0x115422f8269081a 0x25fc30485950212) (w 0x20c42f581691bee 0xac470d881d1cd6 0x2c0c41781671ad2 0x5a604b8e1b104e)) (q (w 0x2062084c1091099 0x34743f8834d0cae 0x5ac402880705ea 0x4240b5c02302ce) (w 0x15ec298857f028a 0x5160b3816909ea 0x13d42bf83ab0af5 0x5160b38169028a)))))) (q (q (q (q (q (w 0x15ec134c8950ad9 0x51401ac03509ea 0x25a0a2c16702d2 0x2dfc0b4407f80fe) (w 0x83404b42f582ce 0x37dc0b78d4088ab 0x165604180968adb 0x15b22f5c1671041)) (q (w 0x246a17ac14505ea 0x19c441f4609928e 0x5bc22a81088caf 0xbd41b8865702d2) (w 0xd340a280230226 0x51441442f58bd6 0x14c41088a448caf 0x17542808cc10d7e))) (q (q (w 0x5145f28c070c12 0x17ac32b8e05069a 0x2a042b6421185ea 0x5a4108837105eb) (w 0x270c34d85eb028a 0x25a0a2c1450d86 0x940204169883e 0x1a82012c1210986)) (q (w 0x16aa020c1a7034a 0x4860a281670afe 0x22f20d3c62b1231 0x13d42d542118da6) (w 0x51452e8121028a 0x97612e80968243 0x25a20fc6e71241 0x5142d5435d86ba)))) (q (q (q (w 0x17ae0b688348adb 0xdee3b1837b1289 0xc4c33e85250ca1 0x2972292c0f3177e) (w 0x9a2315c1450202 0x73427a812108ae 0x125c0a2856d0c56 0x15b40a2862b039a)) (q (w 0x25a090c1450b76 0x12442d841458cda 0x83c0ea8b490882 0x14dc09f87810e42) (w 0x18144fe875906aa 0x11ca0eac5cd0e4e 0x11dc0d48567044e 0x1bbc39e86dd08e2))) (q (q (w 0x1a04238420f8c9e 0xffc107844f15ce 0x1e7c3de82eb05c6 0x18142e6860113fa) (w 0x35fc203420f89a2 0x11c408b876f0bf6 0x250465c84e10bfe 0x24dc4a3892710e2)) (q (w 0xf143d14117891e 0x9241de42278c32 0x1524241834d0726 0x1e7c2df86431286) (w 0x1b8442385cd0f96 0x9a627d8b63063e 0x1a4a050c6870141 0x45c61b42eb928e))))) (q (q (q (q (w 0x22b44a382eb088a 0x17343de879f0eea 0x45e44a82690046 0x14d421a84530c31) (w 0x138469f86bd0e9a 0x21c43498445042a 0x211a134c947124e 0x20021e2c9430a92)) (q (w 0x250404b820d02f2 0xeec381417989a2 0xfac3ba89f1096e 0x22b407383c5128e) (w 0x25c08b88fd0046 0x23f407383c502f2 0x45e01188ad022e 0x3e400180210809))) (q (q (w 0x11e44a783b30986 0x97c295852907da 0x18640398801024a 0x14c406b89b91712) (w 0x85436486bd0e9a 0x8c4568947088a 0x20942b08c87098e 0x1f43a24021822e)) (q (w 0x8601082ea81f3 0x1efc364880305e5 0x251c4938871088a 0x45c41284e3121a) (w 0x8604b802105d6 0x45e00b80190d15 0x1460288053102d 0x1bea0bcc2730591)))) (q (q (q (w 0x1cb2175c0df0962 0x82404b42f3819e 0x23604680968413 0x23421e2c2dd1105) (w 0x242a1f5c80f0f8a 0x23c21ffc863013e 0xd44596440586aa 0x11ce3f288d888a7)) (q (w 0x11e645181d30c31 0xfbc3598c9b0191 0xfbe210860e8193 0x12c63f2821b1231) (w 0x1baa2a4c7c911e1 0x15042208bc50ea2 0x19644f689cd1782 0x159e301861316e2))) (q (q (w 0x1da2010c0211235 0xe7c03d816100a6 0x27345e0844114ea 0x1964072899f13da) (w 0x1754301861316e2 0x1bda220c3bb0fca 0x24122b6c1c70d0e 0xde417e45b192e6)) (q (w 0x5e6073817885fb 0x11141dd8bc10e15 0x37443ff4379986e 0x214c22045ff9156) (w 0x180607388a701ce 0x9861758261186d 0x1baa300c6010961 0x1f42d386a70b32))))))) (q (q (q (q (q (q (w 0x2cd41fc8bff0b0a 0x2cbc22283791782 0xde62288c370776 0x1221fcc44f0cb1) (w 0xbf455140498892 0x1c6c2e6872716be 0x1d042c042fd8c0a 0x1ea40a584c702aa)) (q (w 0x118410a8b3302ce 0x183e4fd81968b03 0x60a146c6310519 0xd54082418389a2) (w 0x193e490891b0c57 0x1e72107c5c1041d 0x244449d8941088a 0x195e12487108ca3))) (q (q (w 0x227441982071159 0x19b66608390840f 0x6a338c09f1275 0xbac2ab401b8826) (w 0x24ba340c74d0827 0x2d6c3f4469b8e96 0x1b24216851c8da7 0x1b860da88828dbb)) (q (w 0x10b6582842d1121 0x12f2373c7730d5d 0x11da377c4450f6a 0x11f223bc5990b36) (w 0x12d223ec43d0a8a 0x11f417786b709ba 0x1e7c37742ef85fe 0x1d1423e85568a8b)))) (q (q (q (w 0x173430c807d0eea 0x1e4210dc4ff0436 0x92c127807b00fa 0x1512377c7bb09fe) (w 0x2c42229c72708a6 0x12d22a2c5990b36 0x11f458986f909b6 0x674535887c896b)) (q (w 0xd4c15f81e48e07 0x1c2e2e687270256 0x8ba390c0e302c5 0x1862117c619024a) (w 0x1aca07cc4ff01f2 0x1cf607c80e301ba 0x214c14c80ad0931 0x1c2c5268b01114e))) (q (q (w 0x1c446e781e30256 0x85435e81b51106 0x13e23a0c5d50d7e 0x128a27cc89f0daa) (w 0x6f4251474b8fba 0x330431885310c86 0x20dc0da812b0eca 0x6f647085f1116a)) (q (w 0x22f23a8cb01106d 0x246a3b2c8bb15f6 0xc1214ac90d052a 0x1dac2e687270fd6) (w 0x1c143374305842a 0xc1416e80971126 0x33c260845b052a 0x1dac3b286bd14be))))) (q (q (q (q (w 0x34ec6444295842a 0xd4c3e84305920a 0x1d9637a80968e0b 0x1eda3d4cdb5012d) (w 0x241c35747b5888a 0x5823dbc13b0ef2 0xd3c6c247d180f6 0x1c1c125824f01c6)) (q (w 0x9cc6b386ef0772 0x1c9c491886d1156 0x1c1e30186b90b9a 0x12f42f082490de9) (w 0x1e7c2178431012e 0x1aba217c0730b9a 0x17dc2ee45e18ef2 0x3f43b745dd8402))) (q (q (w 0x5402786868bef 0xcb430c8161102e 0x1ee415b8277065e 0xd3c1a886b70352) (w 0x180c3d882150d7a 0x1c142fe8c3e865b 0x2822fec2150d7a 0x87c026801504ee)) (q (w 0x2c0461f8a4d0336 0x1afc10a86bd0e0a 0x131c59840a18baa 0x286050810884ef) (w 0x232c2eb81b50e22 0xba417b8cb08baf 0xd3c00e887d1266 0x11c235bc8cb06a2)))) (q (q (q (w 0x1be2204c4090be6 0x19fc11c8491079e 0xd3c35b87ed0d32 0x24cc46585cd0f7a) (w 0x161404a892d10fa 0x180c53f893d1286 0xbdc1258cb08923 0x220c38883b905e2)) (q (w 0x25400e84090922 0x175c4a18585125a 0x24f4499887d195e 0x1c9c3cf8a7f0f2e) (w 0x22542e6860310be 0x13d425144099292 0x170c1e685a68923 0x1d3c5ea864b0df2))) (q (q (w 0x17c42c285011982 0x1e640f18c071282 0x2d7c44186bb131a 0x24ec46483551aa2) (w 0x295a1e6c92f10f2 0x116c5168a59037e 0x3cc5df84c10766 0x17ec0d4865b0946)) (q (w 0x9340d982f70bf2 0x101c3e78aef05ba 0x1c9c3de8a7f0f62 0x173430185c1098e) (w 0x22fc42b88c3132a 0x2845af44078c8a 0x17343e5847b0be2 0xf3420383550c8a)))))) (q (q (q (q (q (w 0x32b2050c409112a 0xcc411086190dce 0x10442ed88f300aa 0xf3614f860314fe) (w 0x18640d480d501a1 0xf3402a83310442 0x29fc20885db11e6 0x1262068c29f0c06)) (q (w 0x186437280ad04de 0x9be095883681ab 0x284470429f916a 0x19fc2f880d08663) (w 0x301c54d88db084e 0x173442f87bd0f2e 0x236445a88d510b6 0x237c1988645112a))) (q (q (w 0x10d461b40a18142 0x39c08c40d1888a 0x27a08ccdcf1066 0x2132198c76902b6) (w 0x1e421e6c8cb0256 0x1eec03d824f0496 0x102644280e3080f 0xeec17b81c51459)) (q (w 0x1acc3aa41c58cfe 0x21cc245849988d6 0x250c0bf81eb0fd6 0x21f404b807b0c0e) (w 0x1dac4898885002a 0x232c2558619042a 0x315a0bfc0a1079a 0x16240e2834f1b32)))) (q (q (q (w 0x1e143dc86f30926 0x25435986ab037e 0x21f4650807b145a 0x37c15e893d1226) (w 0x54050817f0946 0x1c9c4658913110a 0x8543b585cd0f7a 0x175435f860314fe)) (q (w 0x252444a8619019e 0x1c2c426417f879a 0x232c0bf81c59166 0x131c16e8b3082ff) (w 0x124e19988971c5e 0x162638a84010349 0x60c41581711241 0x6bc24984a301b2))) (q (q (w 0x584067893d1266 0x252410a86190d7a 0x5fc1e680a1112a 0x5fc0e288ca82ff) (w 0x131c298840282ff 0x220a0c1caf3186e 0xe2a0e2c8b1057e 0xcdc5518b57015a)) (q (w 0x1b6438d872704e2 0xcde09d83550db6 0x9ea191c3231105 0x354c4f281390386) (w 0x22ec44e824d0c62 0x9ee05088951186 0x21cc28f853b0931 0x1dac03d83f518ae))))) (q (q (q (q (w 0x85435e8161002a 0x22ec462844b0c32 0x284603817f10ae 0x112c191438b8956) (w 0xf360bf838b06aa 0x1f4201c6b30d9d 0x1e741fa87430ed2 0x4d409c8857117e)) (q (w 0x1d0c20141359176 0x215c45f879d04b6 0x4d430c80df01ca 0x128c46188bb118a) (w 0x1eda09ac2150d7a 0x78c04f80e50496 0x2bbc431890b16be 0x4ec2e687271546))) (q (q (w 0xd54191813b1222 0x22541e684a3026a 0x4d6603817f0142 0x14dc3c084c7044d) (w 0x1b5c09d827c8273 0x2b428a88a2844f 0x186437282bf033a 0x2a8c2f28101044e)) (q (w 0x1af4255838b06aa 0x5fc2e68727042a 0x2bbc13d4227826a 0x89c25187411192) (w 0x1c9c35e86b904da 0x4d42e682150c06 0x1b8209ac17f180e 0x6ce27580f30366)))) (q (q (q (w 0x1b3429883670709 0x2ac072852b0d4e 0xcc404f83ed00a6 0x17343e587270a1e) (w 0x6cc2518227824a 0x28409a817f024a 0x22544618857117e 0xf2430688cc8367)) (q (w 0xccc136cac5098a 0x23c0b887f084f7 0x17c42e08c550f4a 0x301c462869d117a) (w 0x584067827b1a8a 0x1e7c35e81b30c32 0x2840bf85cd042a 0x225446188c9026a))) (q (q (w 0x207417c8882811f 0x13ac079884b0d3a 0x166c23d41b3824a 0x27c51c427b8b3a) (w 0x180c53f84510a1e 0x1abc10e83ac84fb 0xb5c3bc81c90502 0x9f406780e505b2)) (q (w 0x2d7c0f18451012e 0xbc416e860314fe 0x17343e5827b1106 0x6cc251869706aa) (w 0x4d405088950256 0x6ce0bf808f06aa 0xa640f1821f05dd 0x1c9c3ba833516ae)))))))) (q (q (q (q (q (q (q (w 0xe7436d86d90e36 0x24bc1aa815f0612 0x33c13641c990f2 0x72619982bd0392) (w 0x190c21485310905 0x99c18683690b1e 0xccc38d89fd066a 0xb740678e2e843b)) (q (w 0x1ca436d8aa302be 0xd540e4891f043a 0x9ec13c41c98666 0xbc4056821d843e) (w 0x1b943ae81e30f96 0x2d7c2e688830c32 0x7261aa82bd0392 0x1f2c06f82990439))) (q (q (w 0x1864372875d03c6 0x128c5af85cd1106 0x23c1aa81b30392 0x5fc0508895057a) (w 0x2c43c3408f826a 0xaaa0d9c56f09fe 0xee41d9872712b6 0x157c01581b50c36)) (q (w 0x1f7454885830736 0x4d444a8333017a 0x23c44e88c90142 0x2ecc35841c9824a) (w 0x15bc35c83650162 0x128c07386031106 0x22fc050817f0392 0x225446188c910ae)))) (q (q (q (w 0x2c6047824d113a 0x61441a41c98c32 0x204c26384f5117a 0x72406780d7112e) (w 0x227409a817f0142 0x18620c2c08f049a 0x2c40c284a301ce 0x373a058c08f113a)) (q (w 0xd5444180930e16 0x128c0958118830b 0x4d404780b1030a 0x1c5a08cc0a102fe) (w 0x1d7430c82f1015a 0x4640e282bf0dca 0x220c0f187cb04f6 0x2c41aa8b5f0b9a))) (q (q (w 0x23e050817f011e 0x221410a876b0db9 0x2c4c05788108163 0x216c33180b100f6) (w 0x1e2c442801511aa 0x1dac2e6877511a2 0x22d440788df042a 0x205208cc08f180e)) (q (w 0x11ac06c8135892e 0x122c29886b30eaa 0x198c62b807b015e 0x236c407885b055e) (w 0x23443c58885002a 0x5fe10a876b116a 0x284603811911a6 0x1b0444f4119811e))))) (q (q (q (q (w 0x1ec47084b50e7a 0x235442d829f02c2 0x17343ba88df116a 0x225404782150d7a) (w 0x18640678492830b 0x236445a80bd04de 0x1d240b887f2838b 0x27c06c881504de)) (q (w 0x22d442d81c50946 0x85435e850f11b2 0x301c2c7818511a6 0x28404788df0232) (w 0x3940a6408f912a 0x187c1dd82930b9e 0x1dac599874d0d7a 0x22540d380a1842a))) (q (q (w 0x5ec48a8865047e 0x2adc0478121018e 0x173c48840d9811e 0x56409341199276) (w 0xa4c30f8581091e 0x24441dd87c50b9e 0x1af406388791276 0x223410a876b1666)) (q (w 0x49e09086030f62 0x2254047816d1089 0x1354265806c829b 0x244c32289950cfe) (w 0x31c228814d0142 0x17343e587bd0f3e 0x180c3d8888d14fe 0x36422581270242)))) (q (q (q (w 0x1f62036c895011e 0x1f403d87e509aa 0x31c28f876902b2 0x135453840d98242) (w 0x3642888a750296 0x2ccc149853d0a76 0xeec10a876b0d7a 0x3620a6c121018e)) (q (w 0xeec62b83f51782 0x11c206cc121018e 0x28b20c2c5f3081e 0x12b40b287d9002e) (w 0x10ca0e2c4af09aa 0xeec28f876916d2 0x3940648bfe8393 0x3643f283f702b2))) (q (q (w 0x8543b5874d08a2 0x31c231860314fe 0x3fc1fb81c50242 0x17343cf8121018e) (w 0x29fc2e089530d7a 0x1dac28e87a30c06 0x1b400440c9842a 0x61437c406d811e)) (q (w 0x7e42d5808e81b3 0x1202036c06d011e 0x34c04740ff9536 0xa8c3fb406d80da) (w 0x1e7c25e82530722 0x102c2a8408f8b9a 0x24742a240d38ee2 0x7161278386830b)))))) (q (q (q (q (q (w 0x22ec10ec13f1195 0x71617281c4849b 0x128a136c07d0e41 0x9fa137c893193e) (w 0x33c2c94279860e 0x9fe2b184a684fb 0x29a07ac0f502ed 0x29e2228c3704fa)) (q (w 0xefc439825b0d4d 0x1b241fa86bd08da 0x231410a86590546 0x22fc42b88c3088a) (w 0x1fac49387be82ef 0x29422d85150d66 0x1ec38f866f14f2 0x1dac3cb80cf002a))) (q (q (w 0x217c3c588850d7a 0x5dc15e84ab042a 0x2254603809707f6 0x1acc2ab869284fb) (w 0x1d64027801501be 0x4ec45c878b110a 0x22343428c0702ee 0x854301876b0f62)) (q (w 0x225413e84a308c2 0x2a8c2df818084fb 0x6061aa87a51982 0xaae25184cf06f1) (w 0x2ccc53f8c07052a 0x1dd4263848f0e9a 0x196436482150c06 0x9f448584450b9a)))) (q (q (q (w 0x1a04349427d912a 0x21f422282150f16 0x151c29a86a31266 0x876222821c852b) (w 0x21cc35e87350a29 0x1f410a878b0d26 0x106c56c853500f6 0x7ac499887d088a)) (q (w 0x29a157c4ab0276 0xaf415783550a6e 0x128a053c21d0276 0x301c10e80a7052a) (w 0x19843158912814f 0x243443189071176 0x9f4053806d180e 0xc1413787ea814f))) (q (q (w 0x18643b580cf012e 0x16c448288bd042a 0x93c05a421d9236 0x80438d870f04e2) (w 0xe7408886db05ba 0xd5415e896713a6 0x1fac0578498816b 0x26a412d876b00fa)) (q (w 0x2d406783370e5a 0x24841aa89df0a76 0x12ac48a8865057a 0x36a088cd3b120a) (w 0x1da43ce85c900f6 0x87408884a30776 0x16c4603891b1a76 0x24644328915120a))))) (q (q (q (q (w 0x29e44a80a7117a 0x101a06dc4450499 0x54459893310fa 0x4ec3c5888503aa) (w 0x101c37f411181b6 0x131c3a680cf1bca 0x196410a86ef01c6 0x218c48384451146)) (q (w 0x44605380db0222 0x241445284090f15 0x44445e8865122a 0x11bc3c740a7814e) (w 0x86c0ad83228223 0x1144491893d06aa 0x11020eac60314fe 0x634359421d8aae))) (q (q (w 0x58c30c807d164a 0x16a45ea84dd054a 0x11430384e3118a 0xfec29288591026) (w 0x1b2442b88bf0fa6 0x1af42228659098e 0xaac30187b1042a 0x1d345998a7f0f2e)) (q (w 0x217c04b848f0eea 0x19642e682150c06 0x1b446184450d92 0xc4402f40458a1e) (w 0x8e42e580d880bf 0x181c31d84e3126e 0x92c04b85251046 0x30dc263848f049e)))) (q (q (q (w 0x248c436869308a6 0x1dd439387d30cc2 0x1a4a06cc5cd0f3e 0x13fc06784450ffa) (w 0x1dba0c6c2150e9a 0x18ec2718b5f0472 0x8e643888251286 0x20ac39a80f909b9)) (q (w 0x16140c08bd510fa 0x151426385250472 0x1e7c39384450d26 0x1ec30388750b9a) (w 0x1e5c3e9818d00fa 0x225402280d910be 0x36604b806d014e 0x8543a6841d09fd))) (q (q (w 0x1f0a11cc1d5031b 0x1dd422285450e6e 0x9361dd85cd0f3e 0xd5423e827b0439) (w 0x1f403d86b3049a 0x1dd41dd8b35031a 0x85459985cd0f96 0x180c53f84510472)) (q (w 0x143c02280d90946 0xb5a022c895014e 0x18b4133832f078a 0x5840678a7908b6) (w 0x1ec410a86bd09fe 0x1aa42c440d98c06 0x60c26385310b1e 0x60e1998693186e))))))) (q (q (q (q (q (q (w 0x29c022889501ea 0x155a11cc5cd0eea 0x37e5e080df0df6 0xeec04f82610d25) (w 0x1dd445f88c3088a 0x114410a874d0b9a 0x27a126c60314fe 0x15140ea83bb01be)) (q (w 0x6342228693186e 0x8e42518451049a 0x1dd43cf874d14fe 0x143c2e682150c06) (w 0x1160538045112a 0xb740ff86430615 0x2a8c308847b0492 0x24840be835516be))) (q (q (w 0x246c0ba80d900e6 0x1c9c04b83fb0c0e 0x246445e85cd0f96 0x3660368045112a) (w 0xfc404d85c30e61 0x5d44c18b810b4e 0xc8c09586071236 0xeec04b892106aa)) (q (w 0x29fc3cb80d90946 0x17343e5860310be 0x29c28788951232 0x26e0228915117a) (w 0x26c04b86070c9d 0x11445e8865122a 0x1862022c06d0cc2 0x10f439b409b8366)))) (q (q (q (w 0x1ec2ba86b3073e 0x9b42678b350296 0xeec07383fd0c62 0x215c461889d0c02) (w 0x1af42e68775117e 0xada06cc2151666 0xb7c3dc84a10b2e 0x279407c813303be)) (q (w 0x9cc073863102f2 0x1ec435c82150d7a 0xbf44a140df8c06 0x9ec10d418d924e) (w 0x1f2c07380df06aa 0x1f4435940df8b9a 0x155c59a80e50e8a 0x18041dd847d0436))) (q (q (w 0x37c45588a71166 0x1af42e6877508a2 0x180c53f82151666 0x1e7c116871081bf) (w 0x1d140b041b38b9a 0x85435e826d080e 0x2a7c22d8b8e83ab 0x123c069422d968a)) (q (w 0x1a4c61b840703aa 0x1c2c2e68775030a 0x21f410a86bd04da 0x21c46ca887c81a7) (w 0x104a11cc19b033e 0x65c222821b08fa 0x229c44e88531166 0x8543a685cd0eea))))) (q (q (q (q (w 0x26c13285568437 0x11140ca847d0366 0x1dd445f88571196 0x20ca04dc0e70b9a) (w 0x13a20d9c8b3032a 0x1992130c48f0a92 0x30dc13083cb0222 0x24fc23e84c7038a)) (q (w 0x198445f88571196 0x12ac2e687750e4e 0x60417e41118366 0x131c06985cd0e4e) (w 0x44422281850d26 0x362069c1b30a1e 0x225406984a301be 0x114053806d0cc2))) (q (q (w 0x1b2c298806481b3 0xf0454881250176 0x33c2d78043090a 0x2f419988970c36) (w 0x35c09285788087 0x13ec1d488131522 0xccc2228043098e 0x151420340438126)) (q (w 0x1af4136875b0472 0xccc2e682150f3e 0x24c05e804306fe 0x1b406c8045014e) (w 0x19610d84a28087 0x1514203819b0e05 0x39c27f807d0136 0x39c11785cd0f3e)))) (q (q (q (w 0x169402184a300ca 0x114053850f0cc2 0x9fc175404380da 0x11f42b38557098e) (w 0x2274453850f1166 0x1c9c04984a310a6 0x1d342e687cb0eea 0x128c1dd809f042a)) (q (w 0x143c45588530126 0x15ec4958a5e80cb 0x2ad424e855c8137 0x33c49584c10af6) (w 0x77c0cc856c8177 0x15ec34f854c81bf 0x134411741118322 0x4cc06f82c88303))) (q (q (w 0x1b5206fc2731a52 0x1b0a05dc0bb09ea 0x6160b3839904be 0x44431e85030a99) (w 0x15f455f84588437 0x98622d8a00845f 0x8c04b82070105 0x2702103c0231166)) (q (w 0xc7c10684fb004a 0x99644a8a38804b 0x18b4314848d08d1 0x1d54132858504df) (w 0x1ec407380e30e8a 0x9cc099813b0c06 0x80447942718472 0x161431484190bea)))))) (q (q (q (q (q (w 0xb2400b868701be 0x8e413884ff1a52 0x4dc30187b10d72 0x27a100c2730266) (w 0x994073813b0472 0x8c10080bd0946 0x225410380210b1e 0x9c63b78c368403)) (q (w 0x9ee48385cd0eea 0x9ec3a280e314bd 0x38dc43185f101fa 0x8409d820112f2) (w 0x17343cf80970106 0x225410382150d7a 0x161450a893c8403 0x80c000875304de))) (q (q (w 0x1d8c139880b0336 0x1ec4011850f017a 0x24f2000c4a30c06 0x9c2101c90b0272) (w 0x1342ef426f8d66 0x3f4483826f009e 0x1e7c3ba85f10272 0x58430287970b9a)) (q (w 0x2132027c2150d7a 0x13c489893304a2 0x37404180210472 0x4101861901c6) (w 0x186425180dd01c6 0x842c782010c62 0x85435e80970106 0x289a000c895040e)))) (q (q (q (w 0x70c3a287550776 0x354c694819d04ca 0x4cc0c282dd13ca 0x31c07380970276) (w 0x1ae410a8b330226 0x8c00081210c06 0x4ce07381868107 0x4e60c2831f00cd)) (q (w 0xb744f282670d22 0x44c09080c7030a 0x180c35c858f0046 0x8c08980830266) (w 0x40b38121018e 0x28b2000c895012e 0x38c0e184ff0032 0x2041c60314fe))) (q (q (w 0x13841fc40018c0e 0x600080968267 0x616090820f018d 0x1b3421b83cf0a85) (w 0x5dc222893f186e 0x17343ba88bd117e 0x1acc0ad82150e9a 0x14444e80dd01c6)) (q (w 0x61e42b88c50b52 0x205c2ed82750449 0x14ac22d83ed0c5a 0x30dc45d85310a52) (w 0x1dd445e889d02ee 0x1e5c30187b10b9a 0x13fc08b85a90c0a 0x446188c50046))))) (q (q (q (q (w 0x16a40288187112a 0x444a8023118a 0x9343a54117824a 0x30dc06885311176) (w 0x1dd442b88bf0d26 0x8543a686bd0b9a 0x225445e8117024a 0x2c4c46440d18002)) (q (w 0x2f543b9820d0dd6 0x30dc03d87f1091e 0x215c45f893f0e8e 0x17343ba88c5117a) (w 0x1af40b086050f2e 0x186406b8813042a 0x16a4011889d01a2 0x36a08bc001112a))) (q (q (w 0x18c42518117017a 0x163c45e889d01a2 0x225401182150d7a 0x22f470280970002) (w 0x3032000cc070002 0x14e03d816100a6 0xf941ec84bf0565 0x15fc55a8c7508b2)) (q (w 0x24ac251817109ea 0x33c00080e70daa 0x131c08887f080f7 0x446187e516b6) (w 0x1d3408980c701ce 0x22540118121042a 0x230c2e788ba817b 0xc54290800e81a3)))) (q (q (q (w 0xf9458180b70712 0x15fc2bd8ab508b2 0x97c0d8400f82ce 0x64405bc1710436) (w 0x186427f80791c2a 0x2254603860b0002 0x131c16e862081b7 0x14cc088821b105e)) (q (w 0x227441982c1187e 0x85435e80db00f6 0x8c00085cd0f7a 0x1ee44a8c070c16) (w 0x301c30580b70001 0x2de03d8167112a 0x131c20b8b210965 0x8c2bd857d045e))) (q (q (w 0x2524694811a81b7 0x2af457a842b05ba 0x3b4007843b07c6 0x14c42aa854d06e6) (w 0x2dc33b8b0301b6 0x31c08980bd01ce 0x182c03d81670242 0x2ccc389879f0f96)) (q (w 0x410a85d50b9a 0x3e44a8023180e 0x1af430c8aad1c29 0x39c248407b842a) (w 0xd425140b78daa 0x430c86d501ce 0x22ca01ac00f0896 0x20cc01180bd8642))))))))) (q (q (q (q (q (q (q (q (w 0x8c01a88ad1146 0xd6007844b180e 0x15fc55a8c750ab9 0x186435e80b70136) (w 0x3c2258001042a 0x14b4451409b806a 0x8c01a809b016f 0x186201ac00f180e)) (q (w 0x64405b80011256 0x301c0008023006a 0x36d201ac00f0896 0xb744e482c70462) (w 0x25c4178d6904be 0x1cc2ea871302ce 0x112c06380e7103e 0x401181130242))) (q (q (w 0x6ba000c035001e 0x433b80790cd2 0x31c08980e7103e 0x301c22580350242) (w 0x12a2000c00f0046 0x111461b83bb0a8a 0xec2007c4cf0992 0x25a01acc370f6a)) (q (w 0x4fc451409b8482 0x116c6898816816f 0x3b630187b10c5a 0x25a08bc1cb012d) (w 0x90c04b411b848a 0x61e11e809682ef 0x25a0d8c3af012d 0x30d404b41cb83b2)))) (q (q (q (w 0x80660f809683b3 0x25a103cc25012d 0x308c04b420d980a 0x8961c78096841f) (w 0x25a117c98b012d 0x2eb404b423189e2 0x9061f48096847b 0x25a121c78d012d)) (q (w 0x1f8c04b4245905e 0xc60188096849b 0x25a128c259012d 0x9404b42598a32) (w 0x17e02f8096804b 0x31a04bc139012d 0xdc21140c78242 0x19e410b8c848273))) (q (q (w 0x165c31442178cfa 0x6642f0425f8b3a 0xff40bc8631002e 0x85e279821684cb) (w 0x15ac2bd86330f55 0x39c1bd427189e6 0x16ea13ac0c71c6e 0x17ac45a427b88be)) (q (w 0x1f402b427d8002 0x235446984e701ce 0x15e10a874d018e 0x203c47085370161) (w 0x446980b191a2 0xa56073809e84ff 0x20ac17388dd0239 0x234a08ec5cd0e4e))))) (q (q (q (q (w 0x6a152c8df0f6a 0xd441a781dd0332 0x1c4c44187ed17de 0x180c3d8825f0baa) (w 0x36445e401b84e6 0x41088001116a 0x267c029873c83bb 0xaae10a874d0baa)) (q (w 0xada157c00100d9 0x1ecc3c885850bba 0x1de409b80df05be 0x39c1fe863113ca) (w 0x1e5c2ea8713133e 0x1ec4139825f0c0a 0x17dc61b40df8c06 0x238446d85f10556))) (q (q (w 0x1dd442d88d911a6 0x1a2155c5cd0f3e 0x75431683f10916 0x24840ba89830152) (w 0x34c385886502fa 0x143c3028797057a 0x180c3d8827304be 0x97c15582af180e)) (q (w 0x77430187b104e6 0x1bba034c001180e 0x406c80e710ca 0x180c3d8827304be) (w 0xaac0c6806900ea 0x40ee827304be 0x301c30187b1057a 0x774053827e80d3)))) (q (q (q (w 0xdea034c00100d2 0x77c24a8301026e 0x39c0bc89e50332 0x97c06385d50e26) (w 0x193430187b104e6 0x18143cb86450bba 0x161431684650c52 0x31c13986030f62)) (q (w 0x42d580688153 0x34e383893a80d3 0x30dc31683ed04c1 0x238446d8a9b15d2) (w 0x1ec42e6877511a6 0x4de30287970c06 0x16420eac36119d1 0xb8438882df0496))) (q (q (w 0x1844574805503aa 0x231445a81c51196 0x445f88c30b52 0x18143cb85cd0e4e) (w 0x99403a4055980e 0x10142ee864d039a 0x1c4c4cf82bd023a 0x97c30287970baa)) (q (w 0x9cc30187b10c52 0x1b3c2e187a4823b 0x192c1f8873d0df2 0x2a6c49c8ae90b6a) (w 0x216c46c88e111b6 0x97c3028797057a 0x73630187b104e6 0xb7437782170f05)))))) (q (q (q (q (q (w 0x67c2c2801b01a6 0x1ec4139825f057a 0x5c06f401b8c06 0x286403a83fd02f2) (w 0x8e40e2811d0a0e 0x267c2e68727057a 0x18b422d85d50e26 0x63400d86290c86)) (q (w 0x9cc30187b1039a 0x301c00082af0cc2 0x236a00dc05500d2 0x236447088d10ca6) (w 0x34e13e801a80ab 0x11940f081c30ca9 0x18b4326868b0b4e 0x24e461085dd0b6a))) (q (q (w 0x236447088db1536 0x1e5c53f82bd10b6 0x1ec4139825f0c0a 0x7e403440df8c06) (w 0x242a034c0010036 0x22840b983b50152 0x406380df04ea 0x6c034812101a6)) (q (w 0x41200dc895180e 0x215c1578661036a 0x301c462801b117e 0x9f400088b51196) (w 0xd5c1ad80e080d3 0x1e943d385010b8a 0x2342054c5690aca 0x6c41b81bd0262)))) (q (q (q (w 0x1f2c47088db00d2 0x175435f899f0b9a 0x460382150ed6 0x2104416862a81a7) (w 0x6c385884d108e 0xabc33080d300d2 0x7ac5bb4069980e 0x2132069ce37100e)) (q (w 0x37e42388410c56 0x400d800900d1 0x237c50b80868037 0x405888b480d3) (w 0x2c620880d4810f 0x21e000808711a5 0x87c12782990bf9 0x1c1438886e51106))) (q (q (w 0xc8a06ac12b06a6 0x36445240e18256 0x36600d8001113e 0x1b4053804300c9) (w 0x6c000889f114a 0x9641f988ae8087 0x1cd440a8313167a 0x18640b080cf002a)) (q (w 0x1b446a885b053e 0x23643018a7f098e 0x2f5402980010026 0x1b2435e874d0f2e) (w 0x2a6c10a865910be 0x422288db0026 0x23441fa8ad880cb 0x234a053c001101e))))) (q (q (q (q (w 0x301c06c800100ca 0x19606c8001008a 0x1dbc25182eb01f1 0x272c3bf83d70306) (w 0x1b2404387a50e9a 0x216c45a82150d26 0x234c22288db11aa 0x301c02288e10b1e)) (q (w 0x4c03280430002 0x1940218001008a 0x10e05b88b28027 0x1a24603813d0419) (w 0x1161998e2f14f2 0x196309898d0c5d 0xeec08c8e411cf1 0x161405840878bde))) (q (q (w 0x4ac0f28353131a 0x20cc309872701aa 0x214c45388ab0b9a 0x6c000889f113a) (w 0x30f423785088163 0x22d205bc4f315be 0x17544cf80010ea2 0x2d1c298898681b3)) (q (w 0x16a4116883508ae 0x2ab460387f1118a 0x1f2c2ea899f09e6 0x36430187b10b9a) (w 0x2c402f80b7019e 0x211a07cc013055e 0x213208cc92701aa 0x2d1c29884a71602)))) (q (q (q (w 0x4642c2822d08ae 0x17544cf872f09e6 0x180c3d885cd0f96 0x4c65568800823b) (w 0x36407c811d00f5 0x301c02f80b7019e 0x1ee15780130162 0x33c03d8a390c31)) (q (w 0xabc058805f016e 0x1a2c08c405f8026 0x6fc60386f1121e 0x2b7c261855b0766) (w 0xabc05884f30002 0x33c52f407b8026 0x17c2ea899f00f6 0x2364512832280f7))) (q (q (w 0x1ec4bc88c30002 0x20da02fc0b100be 0x10940b88815111e 0x232a03dc001116a) (w 0x1a9c5e081b5070a 0x12c03e84d7073e 0x186427f87e50296 0x2cd40b88d451026)) (q (w 0x22fc02483bb0fe2 0x2734251800110ae 0x1f2c2ea872f0c26 0x143c10a8b330b9a) (w 0xb6416e86e0816f 0x2a8c19640d98002 0x131c33e82dd1106 0x171406c80cf0fca))))))) (q (q (q (q (q (q (w 0x169c0df85990b7e 0x161422883bb0d16 0x184c4c686610232 0x2c460385d50e5e) (w 0x2734251807b016e 0x17c2ea899f0c26 0x1eb205bc013055e 0xf440f440d982e2)) (q (w 0x1e42248d5b0faa 0x21b406c87ff04a6 0x405b88d91186 0x273435d86610026) (w 0x17c2ea899f0c26 0x1ba416c40b7855e 0x33c6a2831305a2 0x85459984a301a2))) (q (q (w 0x2b1c298813481a3 0x366000880f07d6 0x469b81b50645 0x4c05880d901f3) (w 0x17c2ea899f0946 0x16440040d9816e 0x27346038b5b0fee 0x36410a876b0c26)) (q (w 0x17c25180b101a2 0x230a02cc0b7055e 0x2dc02c88d901f2 0x351a02cc0010162) (w 0x27c131805f82e2 0x24c41984a30256 0x143c00d889d10a6 0x321416685bc8163)))) (q (q (q (w 0x114199858d061a 0x27a022c87709e6 0x37a04fc4a31a8a 0x114404f81b501c2) (w 0x2c4287800102e2 0x128c03d898d0cc2 0x17544cf8613139a 0x1243f8409f8026)) (q (w 0x18ac403404990ae 0x2d6c33087fb1002 0x1242288613139a 0x26344cf807b013e) (w 0x143c30985d5139a 0x301c02284a30026 0x4c02c80b1055e 0x126315893c808b))) (q (q (w 0x248c43688c311b2 0x24dc000806d0cc2 0x11602c8045180e 0x1ee3bd80470575) (w 0x1b5c41980bd01a9 0x227c44e88a71146 0x27e022801b0002 0x1fcc46d8079014d)) (q (w 0x1e405140a78002 0x22ec3f888c504a6 0x1dac17980b48147 0x200409d87eb07ea) (w 0x2c61aa87f70ff6 0x2c4129811516ad 0x192422d80a70146 0x1ec5a3836b01a6))))) (q (q (q (q (w 0x4c60384f3008e 0x28e04f804500b2 0x722053c00102fd 0xfd43ce844b087e) (w 0x215c45f88bb118a 0x8543b58613139a 0x27c02280f88163 0x28c25180a70162)) (q (w 0x16402282af180e 0x12449b40138026 0x248c0368661180e 0x4c46c88c310da) (w 0x2d1a009c0590002 0x11627983330c92 0x522009c8950025 0x5643f2841f0152))) (q (q (w 0x22c46a88d309ce 0x263422889cd0422 0x31c00081a70c26 0x22bc33d87e48093) (w 0xb5424485bf019e 0x16140df85a705b2 0xc4c6038aaf0d16 0x184c4c683bb02ba)) (q (w 0xabc0638001034e 0x16600d80130226 0x1b607783a305b1 0xa04535835d0ec9) (w 0x303c03f82d504ce 0x107c1aa8cc10c86 0xc4c036821101e2 0x44c6038aaf02ba)))) (q (q (q (w 0x22e00080130036 0x22c075828905ad 0x574189804900b2 0x6c00981130002) (w 0x12942f34049855e 0x2974283850b092e 0xabc0b380010092 0x6e00d80130226)) (q (w 0x600980010b75 0x600088950035 0x39e2009c69d10cd 0x1a2a00dc2151666) (w 0x12649e89431942 0x150a02cc32b0001 0x22e61b84310182 0xaa441b84811626))) (q (q (w 0x216c46a88d31536 0x17343ba88df113e 0x184c4c685d5133e 0x8ac3808204813f) (w 0x30dc2b884710a86 0x20dc02981330b82 0x234c46c8445013e 0x1e7c3ba88df11aa)) (q (w 0x27342ea899f0b9a 0x27e02c85ab0c26 0x28e49d86111291 0x250c65c8a5511dd) (w 0x17343de88ad1282 0x22cc43e808a814f 0x184440b80950b36 0x17343ba858511e6)))))) (q (q (q (q (q (w 0x184c4c685d5133e 0x65449e408b8266 0x5bc058c08b0153 0x842ca81090146) (w 0x2c408440b583fe 0x2f605380b78146 0x30648c817d11e5 0x346063862f034d)) (q (w 0x29c05180c1017a 0x184c4c681ff016a 0x2ac0288756816b 0x8d4039816109fe) (w 0x6fc00e8249043e 0x17044968095077a 0x267c2e6879f0b0a 0x164309898d0baa))) (q (q (w 0x38ac054c0b10152 0x842ca810902de 0x301c05a85cd0eea 0x7041dc88b2817b) (w 0x14c2c840d386ee 0x22cc490808b038a 0x97c1b183671322 0x99c14b8109013e)) (q (w 0x34c1a683450fce 0x17544cf85cd0e4e 0x180c3d88613139a 0x402c80a7016a) (w 0x29c309898d01a2 0x25240ca81088117 0x2f4045823f123e 0x62c415408b980e)))) (q (q (q (w 0x5844ea8639035e 0xfb42958125067e 0x30dc2c28531102e 0x1dd4459893d109a) (w 0x7fc2ea899f0b9a 0x654422409f8002 0x7fc04f80b58c22 0x301c2ca80970042)) (q (w 0x1dcc3d9409f8116 0x49422d8619020e 0x205c1f6852b0a4e 0x14c2c28531091e) (w 0x21f449e8693186e 0x267c2e687751166 0x1ec430989cd0baa 0x1e5205ac0b50c06))) (q (q (w 0x2d4c1a58145118e 0x115441540bd8002 0x34645980d7035e 0x20cc42080dd04dd) (w 0x211206ac195002a 0x35407e844f0ece 0x2d40cd804d0be2 0x3442e6879f0eea)) (q (w 0x2f409281610c32 0x842ca8097013e 0x198460385d5133e 0x161449e409f8116) (w 0x306060891a81a3 0x206ac2830001 0x84c00040d786de 0x37e1c0800081b3))))) (q (q (q (q (w 0x2070c1430001 0xd0400040eb8282 0x3c619e800081df 0x207cc3450001) (w 0xd1c00041078692 0x4661a58000822b 0x81208ec3430001 0xa1c000412b80b2)) (q (w 0x4ee1048000826b 0x209ec5ad0001 0xa2c000414186e2 0x52614280008287) (w 0x20aec33b0001 0x152c0004179867e 0x5fe55d800082fb 0x203bc0770001))) (q (q (w 0x19ac00041839752 0x5160a280008317 0x20c6c0590ead 0x134c000419f8d1e) (w 0x6f65078000836b 0x20e0c6df0001 0x1cfc00041c38dc6 0x73602c836c8393)) (q (w 0x20eec0590f0d 0x1e2400041e1889a 0x7a6272800083cb 0x2102c2250001) (w 0x234000406380c6 0x8266e98000811b 0x2108c7df0001 0x153c00042138462)))) (q (q (q (w 0x8963f38000842f 0x2115c28f0001 0x206c00042318482 0x8fe12180008473) (w 0x2048c0910001 0x20e4000405d80ba 0x90e25d80008483 0x2014c0290001)) (q (w 0x73c000424f8b46 0x9664378000839f 0x2130c8890001 0x7b4000424d849a) (w 0x9e013800083db 0x2132c7770001 0x2d4c00040318062 0x9ce2dc800084df))) (q (q (w 0x20dbc1b70001 0x7d400042759c1e 0xb6016800083eb 0x211bc059046d) (w 0x74400042198432 0x74602c829c8003 0x752113c059044d 0x1d9c423405980b2)) (q (w 0x246c0eac4451286 0x2d4060427d980e 0x22c3308c0704fa 0x9f604f85ab03fe) (w 0x9fe44f83030fdd 0x17d410f844508cd 0x18b2140c5cd0f3e 0x37405680af0f26)))))))) (q (q (q (q (q (q (w 0x134140818c815b 0x13ec1e1822c815f 0x219c17d863100ea 0x17544cf88a502ea) (w 0x2d2116c6030f62 0x198411681d5015e 0x58400a80eb01c2 0x186405685d5133e)) (q (w 0x180c3d880bd024a 0x16ac603808b04fa 0x111c38a408b813e 0x252204fc27301be) (w 0x23b2057c94112e2 0x27ba05ac30d01de 0x66433841d58ae6 0x143c07382370302))) (q (q (w 0x7240d180110baa 0x17343ba8c370a62 0x248411386308303 0x246448a88d310ca) (w 0x267c0c085950393 0x2d403a85d50c1e 0x301c045858f027a 0x126c32e8ca08303)) (q (w 0xcc067861d0296 0x16fc2e881fb078e 0x12cc0d184c70cfa 0x57438a845b088e) (w 0x28c41d0811b02ee 0x13b403a8021063a 0x17343cf813b0316 0x4f405a82151666)))) (q (q (q (w 0x3c49b41a38b1e 0x17c421885de801f 0x116c0a58ca1001e 0xff425881250f2a) (w 0x1dd428780e70c62 0x17544cf85cd0f3e 0x3e3098799139a 0x41461b84cf0f91)) (q (w 0x229c45988ad032e 0x1dd4007889f10a6 0x724452400f8b9a 0x17544cf81a3001e) (w 0x4f405a807503fe 0x62c27681db0cc2 0x301c0c0858f0276 0x2334020400f8116))) (q (q (w 0x10619987e10c82 0x10020c0c0730f51 0xccc020865f0c2a 0x95a020c6410d5a) (w 0xbea0cbc3331522 0x1aa442484c70d26 0x65c09280e101be 0x24c186804107de)) (q (w 0x65e0458c070b1e 0x165426880e70961 0x41c1a683b9054a 0x68e2e687270062) (w 0x267c0d181250c61 0x68e03a85d50c1e 0x39c1fe81810591 0x6cc0c0c713133e))))) (q (q (q (q (w 0x227a0d9c2670362 0x229c45988ad020a 0x6cc5e3818110a6 0x46403b834d04ce) (w 0x351a0d9c661020e 0x1d40af826308aa 0x20ca0afc5d5133e 0x229c459889f0452)) (q (w 0x4940af863110a6 0x17544cf80750366 0x2464432829482bf 0x1d4287815f114a) (w 0x3c0cb81a30316 0x3e0458c070b1e 0x211441688410309 0x16540b78be51096))) (q (q (w 0x301c089808b0012 0x25c004415f801e 0x3e045800f02be 0x17544cf807302c1) (w 0x9241c380688117 0x1734393808b046a 0x130c17c827682bf 0x2ac02880cf01d2)) (q (w 0xecc217816109fe 0x2540df801d11ea 0x234c0ba892d0c5e 0x2464432891b12be) (w 0x26343cc8189123e 0xaf42ea8613133e 0x804635401d8046 0x246443388f514ea)))) (q (q (q (w 0x116c10a8b330312 0x1dfc0be823f061a 0x3c2c7801d026a 0x26ac048401d980e) (w 0xae460740518622 0x81427683071a6a 0x4ec0fa827301d6 0x256007801d00a2)) (q (w 0x8c42e87091bb5 0x94424d81d68157 0xb41d1820d0402 0x8fc075834d0156) (w 0x7404a80f90232 0x1ba404840ab801e 0x4dc44182dd0123 0x99c0118107069a))) (q (q (w 0x9241c383da81d3 0x126c04586c9046a 0x84c1d1825105ba 0x3a409280e104ea) (w 0x301c01185cd0e4e 0x2ac0da805d012a 0x2ae007801d00a2 0xb4074c3a304a1)) (q (w 0x3ac3a388670ff2 0xb608c823f024a 0x1fe2013c0271241 0x3843a3827501d2) (w 0xb40da8027024a 0x173430987cb0f32 0x301c055891b02ea 0x3c00e809500a2)))))) (w 0x4f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12281938034),(3,98967590600839),(4,12885835809),(5,98967590600843),(6,98967590600851),(7,126458871374006),(9,69521499593425204844478585),(13,8486484121852985401366),(14,1117019166459256864),(15,157231840673809),(16,128657894416490),(17,1581239),(18,9187446928740852113558),(19,1035951074295308320),(20,100614911615090),(21,1013431426891849943),(23,118761685926023),(24,1117019162834845816),(26,106394622720074097120436256),(31,64080743203950447631270033),(32,74962034910267431640809586),(33,8043600124601229033504),(34,75264118786715449655222386),(35,121510666362994),(36,8634112122587804524582),(39,296761949493011210512431498434463901302790),(40,16711606441),(41,1504359512214339595),(42,109416420787298210329550912),(43,554655169839631007293515251745),(44,37782621504539417389629450),(45,157240565883023),(46,136901480046743),(47,8302021239147651538967),(49,103366375071858),(50,544998784011919447),(51,15033630753),(52,74962034928266980031463474),(53,614083246332735893521032347799),(54,101167351931015),(55,981884784526180375),(58,14362787926),(59,93468824330354),(61,75264118786714349874585714),(63,9731956875),(64,9731956871),(65,544992183451910151),(67,6937198172229635205717515674771478),(68,117659959230615),(69,9596829722),(70,103365368561778),(71,579421831926925265773594722369),(72,9187514477789004062835),(73,986406528108871734),(74,1035951074295767072),(75,136904231624737),(77,1450127),(79,8338914703652617764978),(80,36574249258405229039902754),(81,9150620954452648878122),(83,74962034928266984528175210),(84,4665404870397996039588296243019805),(86,111834272426507672301527059),(87,13356559730724217372714),(88,4665404855588433352345906070159389),(90,70730499362183650808512626),(91,614087779435309273145317605408),(92,59380809293866),(93,8302016736098517442583),(94,8634062614881432191091),(95,123709487775768),(96,8634112177563385987114),(99,704545),(100,38217840479632735498188179577084583962),(101,10183021592041931055122),(104,1035896091734532195),(105,6490950487142074594975587875913760),(106,12148170866),(107,12953559221),(108,1925291),(109,6937153604877137467026168821710935),(111,98415552807026),(112,14698111115),(117,14698111123),(118,66194370739048437453832234),(119,12013887643),(120,12685041819),(122,1035946124077326450),(124,12617924778),(125,68726658179120),(126,1657384043413250121),(127,886435798775146764197513707584),(129,1711436585663037532),(130,2535598340524221206903788415500320),(131,12617859226),(132,16643940380),(133,9187514500331140153544),(135,1035951069798907937),(136,1013430327178698897),(137,12214255649),(138,12617924762),(139,11342766215),(140,11946770586),(141,1400975),(142,103366039781530),(143,7416487435122425118868),(144,1761313),(145,1121530462131069129),(147,614087781022193141393991671834),(148,121510397894811),(149,163830185680906),(151,101167352135815),(152,10552591531646619222038),(153,66526963638304),(154,12282388594),(156,435806883874417438397335421063),(157,1417387),(158,1400971),(159,563003285842821152),(160,12953559213),(161,12013690994),(162,100065894031475),(164,12282388627),(165,47834259308566),(166,2535600813079495487796170564313114),(168,7969961829223347151000),(174,12685041835),(175,337598992569877293745392001061214650368026),(180,106114953126023),(181,5030594713059608834936610161434653),(184,123709756219537),(186,8634112177563386011744),(187,1400999),(188,12684976283),(190,124258908299378),(191,106114483306650),(192,130872713992857323024302112),(193,12617859219),(194,309521583627868103734225813537),(195,1450155),(196,136354878382177),(197,136904365744242),(198,198182024312340486),(202,68725986557981),(207,6936809037711749038195),(208,91819019944070),(210,98416089710726),(211,1035951072483262497),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,9664692239),(216,869293696142942354),(218,100617327837352),(219,103364428873842),(220,62871116281949231200190600),(221,100617260679225),(222,129207314825355),(224,134155586691186),(225,103366375325810),(226,1441187618577784864),(227,1324114368224616454),(229,6715407569834457809030),(230,307039355139001662269479469084),(231,124259243548786),(232,109411734719758506624368646),(233,100061665476635),(234,614061785242737239286425772064),(236,6826115059173148442758),(238,3320567071050024763407),(240,118209849516179),(242,1117016964683849842),(243,8634112174271494750222),(244,9150409299565357351026),(245,128657491198027),(246,1017933376915955826),(247,8302016733896340799603),(250,1121496924073320583),(252,123709756538913),(257,69521278376587316397604890),(258,103366375194758),(259,101716235460750),(260,105565197320346),(261,1053965472737525802),(262,118209782366343),(263,100063947628598),(264,100616723710066),(265,101167351906442),(266,428),(267,119858848432296),(268,12282126450),(269,9187491979032991629457),(270,8275507875632446811222146193571872),(274,846776797584769139),(277,128657558528147),(279,7932924208294927843466),(280,120408805400723),(282,96768433111182),(283,1072090531616979522691956654086),(284,103366375194738),(285,931005871429933259521228963936),(286,58035413030515612478193798),(287,14698299531),(288,819748601005752435),(289,123155705323613),(290,123708011643025),(291,1013430877135569050),(294,1058430584089526386),(295,869298092914196594),(296,779216205164716167),(298,70730204191747825176412186),(300,106115020046450),(301,157236269940747),(302,11879653521),(303,203417369485362),(304,106115020177522),(305,819734302857363482),(306,136902151151776),(308,8633621220331608563767),(310,157233854021639),(311,12148097178),(312,9187514500331139760243),(313,11476811910),(314,100617327558790),(316,1121514516997644435),(317,1013426478418231329),(319,7084369458605513424928),(326,7018421895296153251793295267594266),(328,819754100241612915),(329,12766687287315840819219),(336,1013428126947156118),(337,58829979648070),(342,65289816507437976279761032),(353,9187577553475373555912),(378,67706967152374186865991713),(383,614054529363309102598229131288),(390,1017933926738837618),(391,100616656593031),(395,10552573517247841574938),(396,1121498023584948377),(400,563008783400542234),(402,9150449853405433594033),(404,1013427576855863319),(409,120410953375858),(412,134155586650226),(428,134155586912370),(431,136904298930380),(436,134154512908402),(443,563016481593188412),(449,1441187618913452064),(451,1441187618644951072),(454,896338109720888330699430953002),(461,1035948325248606362),(464,136902151053472),(465,12282290311),(469,1013431426623348850),(470,98968060395688),(474,563013182521303127),(475,123158187999293),(476,11806461178467179749408),(481,118210990121095),(490,869298094323687600),(496,8080637785666051260531),(499,1035927976699158551),(503,1121520566727778418),(510,1288077325875019790),(511,69521277921717156292329494),(518,118211795902578),(527,123158188228641),(528,120410819158130),(530,12323460974715056349248),(531,9150639008433576607804),(534,856692290581895072427087708175),(538,454664764135704246773196207125195944886299),(540,183625354657799),(558,134704335839346),(559,123709286916241),(566,117269752556264099083411545),(569,8486367013419199496214),(571,24696889392),(572,981884777949036566),(573,1711436585663037500),(574,1585335794821341216),(575,69521278381151396816289907),(578,136905641074802),(579,74960485185570012391538712),(587,123709823328401),(601,12618608874393092939858),(614,68727262240860),(623,1053910490243981411),(629,986406526230118514),(630,98967590625448),(631,968391028141899890),(635,1121514518809747640),(636,74961702715731372344344626),(639,2147663886),(640,68726658138172),(642,123708548259985),(644,1121523865061326963),(653,10552654602935211065435),(662,1053942378027245622),(665,100065222246415),(668,792356587177400500631468638240),(671,563016481593057340),(674,24696889441),(678,123709890977992),(684,1117016966630621298),(695,30790016974870),(697,136349106503695),(707,170160293181962034983775755310433935966214),(709,48384350666807),(710,9187491979034468393074),(711,15705358563),(714,128657894416480),(719,70730462473201303516487794),(720,869298094256513184),(725,15033958433),(729,1504261105521393678),(731,111227890667973588057333814),(739,8043753311868605218931),(740,409875400350056518),(742,413),(743,12618090917005437362198),(745,136355080093896),(746,432),(748,8634062633022300250250),(753,70730241085215083955568755),(754,1116998272919207993),(756,12885917729),(758,869283247090827279),(767,86446682424454196249681952),(769,420),(772,128657893703713),(776,563013182521401386),(777,424),(778,124259646742642),(779,124259109585010),(780,2147696662),(785,70730278001254219290083443),(786,869298094189404320),(791,13208413755560050876503),(792,1288077325875019802),(793,136903225057395),(794,981902930294153331),(795,9003029041347177382002),(799,1121520016233693344),(803,1121520015226642546),(804,1035946675981140177),(808,74962034928281274018439255),(811,97311141625888),(817,104580717454782197068726298),(818,9187514495383136436339),(822,70729244645767184791339057),(823,69521278376613707965841523),(833,1121523865396904051),(834,203417369329699),(838,896339319089573974911096807520),(841,6510280736),(842,16376021106),(844,1035894442466934840),(845,206724829847640),(848,1117016964482875506),(850,4612167954171159003196),(851,1751918947952836614),(852,986407080079450226),(857,1841990940500246534),(858,307039356319764441765379637276),(862,3514655),(866,247615514129579597174357114895),(873,1504281447291871260),(874,123705259122711),(884,9187514477788735529075),(885,1747451636638908488),(886,3186987),(893,123624987840963526472687634),(894,886440030163260558108099764314),(902,4966629390),(904,35738154827808),(905,3547447),(906,124258908258418),(908,124255217016946),(910,1121520564311597170),(911,199027308847139),(913,199018853261347),(914,13355960682153648021546),(917,96723215973969593341706272),(919,3547457),(921,1824007879146037254),(924,1116972981198831736),(925,8338910223695174844530),(932,157232310468625),(934,3514703),(943,1630371791766306907),(944,114857103412283879885291580),(948,56630687907854),(949,3514715),(950,62476251402708054862894843430483329058),(958,136355885326525),(959,1017933924591100018),(969,8634112154473641828406),(970,1053962723422060682),(971,3416427),(972,3481963),(973,851280397144834163),(974,481941791085092944),(976,11879686289),(979,68726658039856),(983,1585320401255899168),(984,3449203),(992,563016480787800152),(994,517964540790104090),(995,1062189127291986853492452229143),(998,1441253589946597408),(1003,62871559003791606865297543),(1005,74962034455346687356141628),(1006,990912328974418034),(1010,56630755123222),(1014,35737886392352),(1030,50029926785038),(1038,118207701319704),(1039,1745010702),(1040,106115489857681),(1063,12953460909),(1064,63779392602162),(1071,3408064),(1081,50032745381907),(1082,6510313504),(1083,227),(1085,1711436585663029340),(1089,35738154893344),(1094,1666451723256750181),(1098,231),(1101,128649974751323),(1104,128655746220065),(1126,9150602992287317287026),(1137,126451152937062),(1147,8486484121854327742506),(1151,8633895941007986835498),(1173,1013416029835419671),(1190,343),(1193,196819561537571),(1195,6715159841614288355382),(1201,14020088504802727174173),(1220,86446830142526372316717082),(1222,3481959),(1224,126450682830909),(1225,12618117938603604238358),(1227,100617260548153),(1228,916150590515426508145647042576),(1231,3547423),(1234,101167352135703),(1237,12282306727),(1239,75263786704774878870053000),(1241,118211527385238),(1243,128656887865482),(1249,12953460881),(1258,1288059731944095769),(1266,1396163716999209010),(1277,9150593984536427307062),(1278,3416445),(1279,9150593972441799458873),(1288,3416411),(1289,1540287703248683063),(1299,846853145309220564801958363154),(1300,12766200861174904094746),(1301,128649974521917),(1304,136902151209129),(1317,100953940049995807582715918),(1321,3416435),(1324,13651153631026661179442),(1326,12886147105),(1340,1035946125889290374),(1344,106114214731921),(1348,972895728220422279),(1352,120410617782426),(1359,1121530463070650568),(1363,106115020226720),(1366,157232310435857),(1370,123709555318944),(1371,1008926176184057889),(1382,1013430876196315281),(1386,10551947485560401297437),(1394,11806479192865420607517),(1402,940945658153457411926331719760),(1409,10201727009),(1429,9187514500331140169928),(1430,1441187618913386528),(1433,3514711),(1437,62870636635062723996123271),(1440,106114214789273),(1443,1121520017039089872),(1448,1558314197728321565),(1453,183625354764305),(1465,810742502202146831),(1497,11437526317883373985814),(1498,13873608934620693921833),(1500,1000293334364091801536485982242),(1507,105565801308337),(1508,98416425255046),(1510,1121514516997619865),(1517,136355885252797),(1528,29922832695026112912244742),(1539,235),(1552,1035945574924869696),(1563,193520556802080),(1565,14630527069),(1566,1049465171444301974),(1568,1013429777423040672),(1572,1121502421899878560),(1578,1657391190574424112),(1584,9150548930945954291766),(1594,14295900304),(1604,12765664862997775466522),(1605,9150638968851158327395),(1616,126452159406151),(1617,8486475169636828758150),(1632,68727262240828),(1637,968375087236792473),(1654,9150404784419448447030),(1674,968375087236792467),(1680,1013428676367556761),(1682,1013416031379914905),(1683,1013416030842986649),(1693,1008926170479853643),(1696,1008905284121591904),(1699,117659959230487),(1710,968367938397724810),(1715,544971292731113504),(1720,68726657777681),(1747,1396207697397170198),(1756,103916131229862),(1764,101167352037399),(1772,1121515067961442473),(1773,828762946549137542),(1778,981902378725490711),(1781,14631002247),(1788,1053962166686457949),(1796,9664471073),(1798,65289927314005958895804552),(1853,13577366654731286274096),(1857,12953460905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8cc1d180290469 0x8fc1ba8029835a 0x4d43bf81c30e3a 0x163c00e8095004e) (w 0x16ac0078023180e 0x234a007c00f0046 0x762ca89ff1106 0x27ec2688a131275)) (q (w 0x189a013c0750966 0xb63c988b319da 0x24f204acc8b1275 0x25604a864509be) (w 0x3e2009c0130e71 0xc6c27640ab869a 0x184445940e9862a 0x1c9449e41379156))) (q (q (w 0x136c20a85f10d6a 0x1a4c61b813311ee 0x1e642e6877504be 0x28c30187b10c26) (w 0x11846f2801a8267 0x484063802709a2 0x8405180b7004f 0x301c06082151666)) (q (w 0x22cc0e281cc816f 0xa6c0ce85f10bea 0x1cbc05880d30266 0x184c3cc80550baa) (w 0x29c47b859b0146 0x30405b805502f6 0x301c309879903fe 0x2a408440b1801e)))) (q (q (q (w 0x842ca80270062 0xc460382151666 0x9e1a681068043 0x175439780a981a6) (w 0x5ec60380a70062 0x184c3cc802100aa 0x84053868d180e 0x301c30987990162)) (q (w 0xa9c5f84021801e 0x20c12d8873038a 0x246448f88a5003a 0x267c397859511a6) (w 0x30ec43a40b18baa 0x5745ed8694816f 0x10e22280428183 0x264a05bc00f016d))) (q (q (w 0x31c090810f1a8e 0x9645a084ec821f 0x1f040d341338276 0x43c099816f883e) (w 0x59c063865109a2 0x36410a8b33016e 0x19a010c021001e 0x9bc0bf8e0905ea)) (q (w 0x2dc06384d102de 0x82a010c0210062 0x72033c1ff01b2 0x76083834d180e) (w 0x199c265876d08f5 0x27945d987e505c6 0x99c00e80c701ce 0x19c0838119069a))))) (q (q (q (q (w 0x173438987bd0f96 0x246443289210baa 0x3c01088a5123e 0x22ac39288a2803b) (w 0x19e26384c08043 0x13c48987c71451 0x8543b585c112a6 0x38c06e8613131a)) (q (w 0x13c4a4410f8c32 0x38c06e810f10f2 0x9a4486404f8c32 0x1d4101804f1282) (w 0x17343ba8043006a 0x74092800f180e 0x118460386fc806b 0x614216890a809f))) (q (q (w 0x207c65085f10e46 0x8543b580e70b16 0x31c26886130f32 0x182432884d10d36) (w 0x4942e687bd180e 0x3c01a8113018e 0x2c40e84035803a 0xe1c12d823b0496)) (q (w 0x1cbc4cf87bd0f32 0x20c4ff88d310e6 0x34ec2ea85cd0c26 0x247c452891b0b2a) (w 0x2c660389051232 0x24840a680a10191 0x219448280b1018e 0xd448f8919122a)))) (q (q (q (w 0x76007801d024a 0xd627f80e704fd 0x1a4c61b871f0869 0x1dd42ea899f088a) (w 0x1e6410a874d0b9a 0x17343cf85450c26 0x32643981d08163 0x87c37586ed0255)) (q (w 0x17c407d854101fa 0x11f461b80530c22 0x267c483890b121a 0x17343cf87750baa) (w 0x4fa029c2150e9a 0x65441e40dd888a 0x1a9c23640e39226 0x96c1368c3710e6))) (q (q (w 0x21f44a181eb0d26 0x15143ba85d5133e 0x38c06e85cd0f3e 0x10e0078c070086) (w 0x69c55b885b00ad 0x10c089809702f6 0x412021c01d001e 0x5d4490820b00b2)) (q (w 0x96c136887303a2 0x267c3cc81c51a76 0x175430988d30e5e 0x1984603891b0b2a) (w 0x219448a88a5003a 0x760078043120a 0x17241e9843f0d89 0xeec3ce87e50ed2)))))) (q (q (q (q (q (w 0x39c603891b1a76 0x2194482801d018e 0x10c4528919122a 0x1614064401d801e) (w 0x1e6449e894303d6 0x17544cf825b0c26 0x15e6fc8c368087 0x1c3202cc1890039)) (q (w 0x96c0e8807d077e 0x34ec05080c710e6 0x241448d891f02ea 0x16448c891510ca) (w 0x1754309899f0f32 0x18a02cc00f180e 0x83407a801317b6 0x4d40f681c10c2e))) (q (q (w 0x3c603858f00b2 0x7d41394013803a 0x49408c40598276 0x18e067805d0c32) (w 0x173c10e82930df5 0x23f422287af0776 0x267c4388937121a 0x2ccc3a687750baa)) (q (w 0x1e7c2a282150ed6 0x14c48940978b9a 0xa8c1df804280a7 0x1e642c284450ebe) (w 0x1dd402b80530c26 0x2c410140578b9a 0x1a9a02bc05300ae 0x11b4439871f0032)))) (q (q (q (w 0xa8c12d8c370b66 0x1514222869307ea 0x1dd43cf874d0f32 0x15c04b8053133e) (w 0x17542e682150c26 0x74200ccc07001e 0x14e1fa85850872 0xeec23083f50b91)) (q (w 0x31c30481a7156e 0x25e12d805280af 0x184c35e874d0f32 0x246c69d821510e6) (w 0x15c00c8919120a 0x74011800f180e 0x84412186a48033 0x116c09d81ad076e))) (q (q (w 0x350400080f5041a 0x246c0c581ed02fa 0x2dc4828c070b1e 0x4d40288023001e) (w 0x16ac00e80130032 0x9ca000c01d0046 0x2f2007c0d90bb2 0x5140078013980e)) (q (w 0x15cc31788008033 0x4441fe85ff16b6 0x263410a874d0d7a 0xee4051401d8c26) (w 0xb400e8427014e 0x12cc08a84c7069a 0x3143938b330f62 0x173410a860308b6))))) (q (q (q (q (w 0x7fc06c82730f2a 0x400c8075028a 0x296406840138026 0xd3408a826701da) (w 0x1c9c05380a301a6 0x6630187b10b9a 0x4c44028377100d 0x740c88138803b)) (q (w 0x349c05f86d5003e 0x1e1a680d7000e 0x61c003819f0725 0x1ec401680190236) (w 0x854301845b0d7a 0x36409d87950bc6 0x4c002824103fe 0x14a2003c001028a))) (q (q (w 0x932009c5530842 0xbc2ac858f037a 0x4c19987dd0056 0x4f404f40198002) (w 0x60463084b2803b 0x1d410a85d51666 0x2e005801f9a4e 0x9bc00c817f0362)) (q (w 0x1dc0d2845b04ce 0x301c2c7801d0232 0x46411e8001000e 0x6dc603858f003a) (w 0x5fc005402b800e 0x1cc04d807f006a 0x6403a845b0056 0x99c13781b7069a)))) (q (q (q (w 0x7408c8077034a 0x40038c070b1e 0x4c0db8bdb06b2 0x1c603858f0002) (w 0x14ac4db85768017 0xf9c2db889e8057 0x17343cf816307fa 0x52a016c2150d7a)) (q (w 0x351c0fb80330766 0x1d469383930112 0x52c1748c20805f 0xb4299815b13ca) (w 0x1d413185d50e26 0x24ec0ea88b0805b 0x272016c075005a 0x1c401e802d08be))) (q (q (w 0x131c01585550a9a 0x4c10a8b330966 0xc3ca845b00ea 0x23408a8267005e) (w 0x30408d818702ee 0x6400080130276 0x2c001879508b6 0xeb2017c007180e)) (q (w 0x9bc0bf8169003e 0x121a00fc11904ce 0x2ccc0b884b309b2 0x7c03a8215005a) (w 0x4640838267069a 0x1e5422d802f0062 0x64603800b0006 0x236a003c001000e))))))) (q (q (q (q (q (q (w 0x2034037400b871a 0x7e10a86bd02c6 0x242c48986111219 0x146c29f8042805b) (w 0x13b44068d2700fa 0x4541a680d70212 0xb410a86bd0276 0x29e2017cc0703fe)) (q (w 0x4f401780c51792 0x61c003800104e6 0xd636a88328067 0x1d4146812d0211) (w 0x8543b586bd0066 0x1c60381ff005a 0x23dc39288e28067 0xb4019803d814e))) (q (q (w 0x301c309879903fe 0xf541484033800e 0x61c002802f0f36 0x1e640ff802d007a) (w 0xd2017cc070c26 0x85435e8163003e 0x1c0178032803f 0x24ac164402f8002)) (q (w 0x46400f82670a66 0x9141cc8d25037e 0x175438981d9046a 0x904137800c8067) (w 0xce019884f1d06 0x2140068a81003d 0x5fc0a2824104de 0x90200fc03300e6)))) (q (q (q (w 0xbc00fc01f000a 0x29a019c0070002 0x173439380330152 0xbe0178031180e) (w 0x15ba019cd6711c1 0x83c47f40359256 0xd401ec8a31166 0x574312839305ba)) (q (w 0x13b474186a104ce 0xbc003800104b2 0x3642c7813b03fe 0xff42968de4806b) (w 0x1d410a86bd09fe 0x2794174842480af 0x1d3402b85330ae6 0x1d42ea8713042a))) (q (q (w 0x2bc2f8803280af 0x1d5451385170bbe 0x12c0cc80b30d66 0x18c41fe82370296) (w 0x2ccc35e85d501ce 0xce3098799042a 0x20cc45983671659 0xcc29c404b913e)) (q (w 0x8da019c5cd0e4e 0x302037c0e704da 0x6dc06f807d8c2e 0x2f6c19c4085827a) (w 0x10da04dc15d0113 0xa842bb83b30876 0x13fc06786d509ea 0x23a04ec2150e9a))))) (q (q (q (q (w 0x56c33183170b82 0x7f421d82dd0ade 0x174c2bb85730766 0x125c6ae82a10076) (w 0x1dac35e83c309ea 0x1b542b7403b842a 0x404e803b0bca 0xf408b80d9027a)) (q (w 0x26c046811504ce 0x11c466845b081a 0x163c01a808503fe 0xee003802f01b2) (w 0x17940fe85050ba5 0x2794276803705ba 0x1cec13380d500ae 0x163c09d806f037e))) (q (q (w 0x175438982150d7a 0xf403a800501b2 0xbc00080850076 0x1c01a858f03fe) (w 0x39ec470403781b2 0xd3438888df11b2 0xee2e6879f036e 0xf627a8d5d0559)) (q (w 0x99c01e872b09f1 0x23408a81f303e2 0x4f4466840d0136 0xb7c5dc403d8492) (w 0x1ccc0e28b2d0fda 0xffc0cc8c211942 0x18c4037803308ee 0x4401e807501ce)))) (q (q (q (w 0x92429c804b0076 0x1c9c3cf86bd006e 0xd42e682150baa 0x7fc01780070002) (w 0x3792019c0d90b1e 0x13fc0b083fd03a6 0xd610a86bd00ea 0xde05d82ed0add)) (q (w 0x22b44198b511165 0x2fc01b803b9146 0x9bc0bf82171a4e 0x8543b5811904ce) (w 0x21cc10f818c806f 0x17c41fa80b918aa 0x238446d825b0106 0x1c9c1dc88d111b2))) (q (q (w 0x85435e85cd0f3e 0x60403a8037007b 0x8543b5803b0baa 0x4641338107069a) (w 0xdc0d8803c806f 0x9bc03b80010076 0x41c1a682150ed6 0xc40038c070232)) (q (w 0x22b2003c02f0066 0x18443ff402f826e 0x5c4019c1af1002 0x58430c87490daa) (w 0xde01782150d7a 0x1c0ff81250002 0x84456403d81b2 0x14146f58ca28043)))))) (q (q (q (q (q (w 0x1d24019804b89ea 0x1af4146807502c2 0x1b5406782150ed6 0x1e6409286190042) (w 0x7fc06c803d0c26 0x2dca010c0070002 0xee42138d2101ae 0x5c401ec34d0ae6)) (q (w 0x18c436a807509ea 0x255c456405782c2 0x2a2411a406f9162 0x1d427a81ad0466) (w 0x1bc31886d500ae 0x33c0b08073069a 0x53c4ea80ca80af 0x884111806f02a6))) (q (q (w 0x134353818d0d8e 0x89414b80370336 0x1864056801500ae 0x384092800102c2) (w 0x1734368872701d6 0x180c3d882150d7a 0x1c0848021180e 0xee40a08426806f)) (q (w 0xf62b9834d007a 0xf40c181ef0981 0x33c36a84f50096 0xec30c816100ea) (w 0x1c0928001051a 0x1af42e687270042 0xdc60382150ed6 0x98c02f86188043)))) (q (q (q (w 0xf603a8125006f 0xf201bc03700e9 0x84603858f0082 0x51a01ec001000e) (w 0xea020c13d039e 0x8543b586bd0c62 0x163c020804b80ea 0x494603803d0042)) (q (w 0x22407c4041800e 0x47c19281d8809b 0x3546f580cd0792 0x1b5415084ef009a) (w 0x33c039803b0176 0x1af4000861902c2 0x1c09282150ed6 0x163c0e7803d0082))) (q (q (w 0xf40258021180e 0x1e0038125180e 0x3a40fb80991605 0x1c41cc8aa7001a) (w 0x155408d81870bc6 0x2f412381450276 0x1f12006c12102ce 0x10ec52586fd02ae)) (q (w 0x131c2bd857f0a62 0x4073800d0036 0x48408980c702ce 0x263410a874d000e) (w 0x15fa006cc070c26 0x131c010c16704f6 0x1e5422d84750966 0x48400081450bc6))))) (q (q (q (q (w 0x8545998007018e 0x24f201ec00d180e 0xb43928041876a 0x1e6400380c7014e) (w 0xf40068c070c26 0x194020890a80af 0x301c02fc0c7014e 0x15c0ff8031007a)) (q (w 0xe5a006c007001a 0xc9a01ec179030e 0x20840b882b1040e 0x14c406d4057848a) (w 0xf402b8b0302d6 0x1cc10a8b330212 0x44c06380e7103e 0x494000800702ce))) (q (q (w 0x9ac3b6403d801a 0x14c421d8103176a 0x15ec2bf864514b2 0x52c26384cb1942) (w 0x49c027801b0d0a 0x59c00080e7007a 0x1c08980c70242 0x17343e587bd0f3e)) (q (w 0x180c3d88613131a 0x3fa01ec00d024a 0x17c09340579842 0x34092803d03f2) (w 0x3660380070002 0xf60b380c1049d 0x2d04581845f007d 0x155401e8119075a)))) (q (q (q (w 0x50412c8013048e 0x462009c167049e 0xb742b7826700fa 0x85c74180e70732) (w 0x96412781410026 0x163c06381670002 0x301c00381130012 0x3c41b44013801a)) (q (w 0x167c41081290efa 0x154c0948558807b 0x31c10a8b3301b6 0x301c006803d0b1e) (w 0x1c00081670242 0xad419c403d8026 0x3bc0bc85a1072a 0x37ac0ec403f82ce))) (q (q (w 0x72a02fc2451386 0x2c0c5a08217109e 0xfc130805f1bd6 0x1af4073816500e6) (w 0x59c000803d042a 0x163c0038113018e 0x4c092800d180e 0x1e003800d0012)) (q (w 0x4ec13283a109d9 0x13fc5568032801b 0xbc00681911256 0x40ff82150d7a) (w 0x301c05e8c07000e 0x211430888468027 0x24ac30c812d109a 0x7fc006802d005e)))))))) (q (q (q (q (q (q (q (w 0x4c00f80070002 0x4c2009c001180e 0x52c35e8ca11982 0x2d403a8329042a) (w 0x17b200fc45b0322 0x1b5427f81311982 0x85435e876b0076 0x190c00f81910ac2)) (q (w 0xd340ae87150672 0x4f400684ed1462 0x21dc60382590276 0x33c2758328803f) (w 0x14cc6d38234807b 0x175438984ff00e6 0xccc27b8b2a807f 0x464133803e80bf))) (q (q (w 0xc741228c49007a 0x46412c817f075a 0xec36a803e807b 0x91401e82150ed6) (w 0x99c0d883ad063a 0x7c03b811902fe 0x4c12c8c070c8e 0xda009c001000e)) (q (w 0x1c092800104e2 0x1b54299401f8026 0x85435e861902c2 0x7c0c8818f007b) (w 0x7e00981250002 0x33c36a892b0049 0x1dac01d86190096 0x301c0928001042a)))) (q (q (q (w 0x7e0038013003e 0x186401b86d50125 0xfe27986a8804b 0x4c09286470049) (w 0x960008007003e 0x494025807b0079 0x9400980010c8e 0x4e003801f180e)) (q (w 0x17fa00fc3c3001d 0xbc00f80751426 0x141c0b8802b0a9a 0x116c10a8b330d7a) (w 0x2f40ff81450f2a 0x1d200fc001180e 0x9626384f30966 0xf600781870fad))) (q (q (w 0xeec0ee8963126d 0x12e40528c211942 0x117c01e80750bc6 0x58c55680730066) (w 0x143c00f86d50c32 0x294c34286bd13fa 0x1534298801310be 0x1c40ff802f0aa6)) (q (w 0xac2aa80bd0276 0x2ccc3ca845b004a 0x1c6038145042a 0x18cc332401f8002) (w 0x1304291846f168e 0xdc30c84f3019e 0x7c0038001024a 0x18d423f8648803f))))) (q (q (q (q (w 0xbc24f82c2805f 0xbe27986350c92 0xe9c34183dd0b8d 0x13cc017810b168e) (w 0x173c0208936805f 0x195c0c04033805a 0x4640838267069a 0x39c01981ff0baa)) (q (w 0x8545998a110076 0xbc03a879700aa 0x301c42f8001000e 0x12a01dc01f0026) (w 0x301c01d8125005e 0x7e00f80070002 0xeac31f810d02a1 0xccc275830d00be))) (q (q (w 0xee02284f30b1a 0x8fc22c845d0245 0x14a4295802b082e 0x8f40db403d980e) (w 0x1e54001813d00c2 0xf8c33a845d0a5e 0x117c01e854d0412 0x21dc1f7818b180e)) (q (w 0x13b40388b3a8007 0x4ec09e801d030e 0xe40dc403d90ee 0x41c11e8375178e) (w 0x37a01cc209007a 0x82401c807f0102 0xc646ec84ec8073 0x60413f403d8276)))) (q (q (q (w 0x2f1c1a682670baa 0xe40c9803d020e 0x15fc2aa854d0412 0x62c00980030aee) (w 0x7c43b803b00ea 0x92001c001000e 0xd7c548845b129a 0xe00080070006)) (q (w 0x15dc03a845f04c5 0xfc01b4039808a 0xe4291871501be 0x38443b83ef024a) (w 0x4003801f0006 0xe427980368073 0x1c0008003024a 0xde09182c28007))) (q (q (w 0x192401b845d0411 0x2a7a01bc047168e 0xe622f8457090a 0x3084650866d0e21) (w 0x45422d834d0296 0x1b4c0e3403b8e2a 0x77c00b87330dee 0x99c16482c50332)) (q (w 0x31d431b86430076 0x1c4c3a685770072 0x1af41ff8ad50baa 0x12c0ad8479042a) (w 0x301c01b8075006a 0x7c43b818b0006 0x5e00080070026 0x190c426887b108d)))))) (q (q (q (q (q (w 0x5c29886150c6e 0x1af423c83ff15aa 0x217c10a815b13fa 0xdc03a80350096) (w 0x301c43b818b0026 0x4003801f0006 0x13341738824802f 0xffc1338513058a)) (q (w 0x328438a804b08f2 0x1c4c01284b708b6 0x175432184731666 0x1d431b8d47042a) (w 0x131c27984fd0a0e 0x26cc6f583c8806b 0x11c0678b470986 0x5c092804b0c32))) (q (q (w 0x301c43b8003006a 0x40038013003e 0x844d78b028007 0x15342a983e508ae) (w 0x4e0b3857f0af6 0x153452e8acd1605 0x4c281850706be 0x340bf82168027)) (q (w 0x1402006c2650742 0x22842f487a706fa 0x5e309879900aa 0x1f145148af51219) (w 0x31c00b800d024a 0x15ec298857f0876 0x1e7c10a876b02ce 0x301c006c5cd0f96)))) (q (q (q (w 0x400380030026 0x141c6a3801a802f 0x1c00b8013098e 0xc09080c70002) (w 0x86c3238b02802f 0x1572004c1670012 0x59c2bd8ab50c2a 0x6e00088770012)) (q (w 0x50c52e81b10731 0x18dc22d86730e2a 0x6c27e8507004a 0x62c00482151666) (w 0x59c090801710ee 0xe00080070006 0x1f1464483f51135 0xbe4665881c800f))) (q (q (w 0xd34213888305ba 0x1ba2004c023023a 0x25442840178596 0x83422d82670c5a) (w 0x1ec409e800f0f2a 0x3e00180190c06 0xa841e483df1c19 0x207403680f309ea)) (q (w 0x1a444182dd05f2 0x41c08c834d04ce 0x641cd800f0062 0x8c00085610242) (w 0xddc400400f8006 0x4040b882ff100e 0x1534286802a8033 0x1244b187da8037))))) (q (q (q (q (w 0xe9431185310ec2 0x42414b80190036 0xb4c0df89ab09da 0xb740f1824b04a6) (w 0xaf400088830e22 0x4ec00785cd0f96 0x9cc23a822b04ea 0xd34213813d0f2a)) (q (w 0x740018023040a 0x8c00081f90b1e 0x79200dcc070006 0x4f400d80050bc6) (w 0x301c007858f0006 0x20ac1bb8824800b 0xbc412582530032 0x220c38882f705f2))) (q (q (w 0x41c1a6842703f2 0x400282110062 0xc6038023057a 0x3e0dd8882800b) (w 0x84c16e8ae50211 0x48400880f70086 0x301c2ea872f005a 0x14c4c840198006)) (q (w 0x78416e88831456 0x2c00c8273014a 0x1af43a6879904b6 0x8c01682150c26) (w 0x4f40ff8005180e 0x8e200cc0030242 0xc00c813500fa 0x161a00ccc070b1e)))) (q (q (q (w 0x49c22181eb0142 0x55407281e70a3e 0x31c019846102b2 0x1c7c10a876b1666) (w 0x223401686130f32 0x3a00dc6030f62 0x1e64005801b02ee 0x7b401181ff0c26)) (q (w 0x3a00ec34d0b1e 0xa4c13980c70746 0x4541a6801d014a 0x2ccc35e802d0002) (w 0x1e6400582150ed6 0x7b401181ff0c26 0x1fd2007c58f0006 0x11240f3401d9332))) (q (q (w 0xddc480401f80f2 0x84c067808711fa 0x163c0f6888305ba 0x8600182151666) (w 0x1ccc4c485f111ed 0x841b083650352 0x2c10a86bd0086 0x184c3cc871f0046)) (q (w 0x7b430187b1111a 0x86603858f0006 0xb406382930035 0x8543b58b330d7a) (w 0x961d181a08037 0x301c0028019001d 0x441878020801f 0x3c0da827503b6))))))) (q (q (q (q (q (w 0x640f6802d0036 0x40ff813b027a 0x140018c070b1e 0x1b4079866e801f) (w 0x4616e82f9103a 0x4400cc0271105 0xc409080090292 0x844309879900aa)) (q (w 0x12448140098046 0xd3410881bf0a7e 0x1e840da4011820e 0x1fc13a402184ba) (w 0x8400882350102 0x464133801f003a 0x26343d880090dfa 0x84401886130c06))) (q (q (w 0x42b08005001e 0x23ea002c003180e 0xb406388fd012e 0x1d3459987990066) (w 0x184c06782310d7a 0xc1c13c82d7042a 0x13b40da80a50432 0x301c0ff813b00b2)) (q (w 0x1422004c00300a2 0x3e279839b187a 0x178c03080170469 0x6d4119800f07c2) (w 0x41c08c814900ba 0x2022007c21100a2 0x340b9816d0a0e 0x62006cc070002)))) (q (q (q (w 0x3408c809105ba 0x3c309879900aa 0x400280090422 0x1660380030046) (w 0xb5416d8db900d5 0x34546ed400f8046 0x5430c4011841a 0x5610a86bd02c2)) (q (w 0xb6a00bc05711bd 0xe8c0fc8619019e 0x8c00080eb04e6 0xc00280ef024a) (w 0x7605189408033 0xb3c06180670d31 0x8bc008827305ba 0x3bc09e8003041a))) (q (q (w 0x9243e64011800a 0x4241b3853e803f 0x2c00d80150086 0x64016801d0022) (w 0x8c00086130f32 0xc00281ff024a 0x1c640f4400b980e 0x163c001800b03ca)) (q (w 0x2e002813d180e 0x8340d081ab001d 0xb740978dda801f 0xd3400780170706) (w 0x1cbc005802301f2 0xc309898d0baa 0x1407080eb180e 0xc011800103f2))))) (q (q (q (q (w 0xb744d28618801f 0x2ac2ea872f0706 0x1540058005024a 0x301c3098799001e) (w 0x422008c0030046 0x3c02a801102da 0xc30987990046 0x372430c400f980e)) (q (w 0xe8c0af82dd0023 0x7c11a40178046 0x1cc2ea872f0022 0x4610a86bd02c2) (w 0x10c003832111f9 0x384084866f0dfa 0x54067801704ea 0x1dac00581250c32))) (q (q (w 0x524309898d042a 0x301c0078267000a 0x29640f540078006 0x1bf40278c89024e) (w 0x1c09080c703f2 0x26343d8800f04ce 0x85430986030ed6 0x49400180230002)) (q (w 0x132003cc07000a 0xc00381350c2e 0x1e0058c070b1e 0x8cc11a40098012) (w 0x36e416d837500b6 0x8c07580e1004a 0x220c03189968017 0x8c1a6800b00aa)))) (q (q (q (w 0x1af40038009000a 0xc3098799042a 0x2e00480f9180e 0x484009800d04a9) (w 0xc01180010016 0x1c0028125180e 0x3e01481c28017 0x2f3403d81931881)) (q (w 0x3c11f81ed09e6 0x62c30b871906ea 0x163c011800b0386 0x1c0008005180e) (w 0x1fca005c0090006 0x92446d88e11ae2 0x94404582350022 0x8c070801304ea))) (q (q (w 0x140048c07024a 0x1440da80910596 0xc0008007026a 0x34008400f8016) (w 0xb2c007802f04aa 0x2400581350122 0x140928c070046 0x225400180070002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h39 h56 h59 h61 h78 h79 h95 h97 h119 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3913,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z1887,Z2789⟩,⟨⟨Z332,(R Z4017 u23 23),Z332,Z332⟩,Z1265,(R Z2112 u97 97),Z3194⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,Z1420,Z2265,Z3525⟩,⟨Z791,(R Z1628 u31 31),(R Z2487 u128 128),Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z2921⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u18 Z1302 18),(R u98 Z2154 98),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z616,(R Z4140 u126 126),Z616,Z616⟩,Z1440,Z2307,Z3602⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3953 u78 78),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1165 119),(R u39 Z2016 39),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,Z1490,Z2341,Z3665⟩,⟨Z926,Z1780,(R u56 Z2652 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,Z2076,Z3071⟩,⟨⟨Z528,(R Z4078 u126 126),Z528,Z528⟩,Z1397,Z2240,Z3465⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1513,Z2435,Z3724⟩,⟨(R u18 Z974 18),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3918 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R u34 Z1906 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4023 u23 23),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1277,(R u34 Z2119 34),(R Z3198 u61 61)⟩,⟨⟨Z588,Z4126,Z588,Z588⟩,Z1425,Z2269,Z3559⟩,⟨Z795,Z1643,Z2512,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1088 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4043,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3318⟩,⟨⟨(R u15 Z620 15),Z4144,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1446,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3958 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1182,(R u56 (R u39 Z2021 39) 56),Z2969⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3424⟩,⟨⟨(R (R Z667 u78 78) u79 79),(R Z4167 u126 126),(R (R Z667 u78 78) u79 79),(R (R Z667 u78 78) u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2345,Z3683⟩,⟨Z948,(R (R Z1795 u97 97) u103 103),(R u56 Z2665 56),Z3868⟩⟩,⟨⟨⟨Z244,Z4002,Z244,Z244⟩,Z1236,Z2086,Z3091⟩,⟨⟨Z536,Z4091,Z536,Z536⟩,Z1401,Z2247,Z3491⟩,⟨(R u15 Z778 15),Z1519,Z2453,Z3737⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R u119 Z2738 119),(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z1063,(R u34 Z1917 34),(R u56 Z2875 56)⟩,⟨⟨Z377,(R Z4027 u23 23),Z377,Z377⟩,Z1285,(R u34 Z2131 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,Z1429,Z2281,Z3578⟩,⟨Z823,(R Z1653 u95 95),(R Z2538 u97 97),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3943 u23 23) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u39 Z1971 39),Z2947⟩,⟨⟨(R u1 Z423 1),Z4048,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),Z2179,Z3324⟩,⟨⟨Z628,Z4150,Z628,Z628⟩,Z1455,Z2329,Z3620⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2626 119),Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3982 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 Z1201 56),(R u56 Z2030 56),Z2978⟩,⟨⟨(R u15 Z513 15),Z4069,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1381,Z2229,Z3451⟩,⟨Z694,Z1502,Z2354,Z3697⟩,⟨Z960,(R u34 Z1802 34),Z2693,Z3876⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4007,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1247,Z2093,(R Z3096 u59 59)⟩,⟨⟨Z547,(R Z4101 u126 126),Z547,Z547⟩,Z1407,Z2254,Z3498⟩,⟨(R u15 Z782 15),Z1528,(R Z2460 u47 47),Z3749⟩,⟨(R u82 Z1007 82),(R u39 Z1855 39),(R u56 Z2755 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3929,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,(R u98 Z1936 98),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨Z400,(R Z4032 u23 23),Z400,Z400⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R u63 Z3268 63)⟩,⟨⟨Z612,Z4135,Z612,Z612⟩,Z1436,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3806⟩⟩,⟨⟨⟨Z174,(R Z3947 u78 78),Z174,Z174⟩,(R u82 Z1121 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨⟨(R u15 Z633 15),Z4155,(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R Z1473 u31 31) u61 61),Z2333,Z3637⟩,⟨(R u82 Z912 82),Z1754,(R u119 Z2633 119),Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1211,(R (R Z2060 u103 103) u120 120),Z2994⟩,⟨⟨(R u15 Z519 15),Z4073,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1392 u95 95) u123 123),Z2233,Z3460⟩,⟨(R u15 Z729 15),Z1508,(R (R Z2378 u78 78) u126 126),Z3718⟩,⟨Z967,(R u98 Z1826 98),Z2710,Z3880⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4013,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1259,Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4117,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1413,Z2258,Z3506⟩,⟨(R u15 Z786 15),Z1617,(R Z2483 u111 111),Z3761⟩,⟨(R u82 Z1011 82),(R u39 Z1868 39),(R u56 Z2767 56),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z1898,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R Z347 u79 79),(R Z4018 u23 23),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1268,(R Z2114 u97 97),Z3195⟩,⟨⟨Z568,(R Z4123 u126 126),Z568,Z568⟩,Z1421,Z2266,Z3546⟩,⟨Z792,(R Z1629 u31 31),Z2488,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),(R u98 Z1944 98),Z2922⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u18 Z1303 18),(R u98 Z2157 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z617,Z4141,Z617,Z617⟩,Z1441,Z2309,Z3604⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3954 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1168 119),(R u56 (R u39 Z2017 39) 56),Z2965⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3363⟩,⟨⟨Z664,(R Z4161 u126 126),Z664,Z664⟩,(R Z1494 u95 95),Z2342,Z3670⟩,⟨Z937,Z1781,(R u56 Z2653 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,Z2077,Z3085⟩,⟨⟨(R u15 Z529 15),Z4081,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1398,Z2241,Z3467⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1514,Z2446,Z3726⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R u119 Z2727 119),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3920,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1052,(R u34 Z1910 34),(R (R u119 (R Z2855 u103 103) 119) u120 120)⟩,⟨⟨Z353,(R Z4024 u23 23),Z353,Z353⟩,Z1280,(R u34 Z2122 34),(R Z3199 u61 61)⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,Z1426,Z2271,Z3560⟩,⟨Z820,Z1644,Z2513,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3939 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),(R u39 Z1959 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2170,Z3319⟩,⟨⟨(R u15 Z621 15),Z4147,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1447,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3959 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1197 56),(R u56 Z2025 56),Z2971⟩,⟨⟨(R Z483 u2 2),(R Z4064 u126 126),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1369,Z2226,Z3432⟩,⟨(R (R Z668 u78 78) u79 79),(R (R Z1499 u95 95) u125 125),Z2348,Z3684⟩,⟨Z949,Z1799,Z2671,Z3873⟩⟩,⟨⟨⟨Z249,Z4004,Z249,Z249⟩,Z1239,Z2088,(R Z3092 u59 59)⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,Z1403,Z2250,Z3493⟩,⟨(R u15 Z779 15),Z1521,(R Z2456 u47 47),Z3739⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R u119 Z2739 119),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3924,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R u34 Z1918 34),(R u56 (R Z2880 u55 55) 56)⟩,⟨⟨Z386,(R Z4028 u23 23),Z386,Z386⟩,Z1286,(R u34 Z2132 34),(R u63 Z3265 63)⟩,⟨⟨Z601,(R Z4132 u126 126),Z601,Z601⟩,Z1430,Z2283,Z3579⟩,⟨(R (R Z824 u78 78) u79 79),(R (R Z1654 u95 95) u128 128),(R Z2539 u97 97),Z3800⟩⟩,⟨⟨⟨Z139,(R Z3944 u78 78),Z139,Z139⟩,(R u82 Z1113 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2948⟩,⟨⟨(R u1 Z424 1),(R Z4049 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨⟨(R u15 Z630 15),(R Z4151 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R Z1469 u31 31) u61 61),Z2330,Z3632⟩,⟨(R u82 Z907 82),Z1746,(R u119 Z2627 119),Z3842⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 Z1202 56),(R u56 Z2031 56),Z2989⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,(R Z1388 u95 95),Z2230,Z3452⟩,⟨Z695,Z1503,Z2356,Z3703⟩,⟨Z961,(R u34 Z1810 34),(R Z2694 u120 120),Z3877⟩⟩,⟨⟨⟨Z300,Z4008,Z300,Z300⟩,Z1248,Z2096,Z3113⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,Z1410,Z2255,Z3500⟩,⟨(R u15 Z783 15),(R (R Z1551 u78 78) u126 126),Z2474,Z3756⟩,⟨(R u82 Z1008 82),Z1860,(R u56 Z2756 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,(R u98 Z1937 98),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨Z401,(R (R Z4033 u23 23) u126 126),Z401,Z401⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1437,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3813⟩⟩,⟨⟨⟨Z175,(R Z3950 u78 78),Z175,Z175⟩,Z1156,Z2011,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1337,Z2200,Z3335⟩,⟨⟨(R u15 Z634 15),Z4156,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1478,Z2335,Z3639⟩,⟨(R u82 Z914 82),(R u39 Z1763 39),Z2636,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3987,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1213,Z2064,Z2995⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,(R (R Z1393 u95 95) u123 123),Z2235,Z3462⟩,⟨(R u15 Z735 15),Z1509,(R (R Z2379 u78 78) u126 126),Z3719⟩,⟨Z970,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4014,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1260,Z2106,(R Z3121 u123 123)⟩,⟨⟨(R Z560 u79 79),Z4118,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1414,Z2259,Z3517⟩,⟨(R u15 Z787 15),Z1618,(R (R Z2484 u111 111) u128 128),Z3762⟩,⟨(R u82 Z1012 82),Z1872,(R u56 Z2768 56),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u23 23),(R (R Z1901 u97 97) u103 103),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4019 u23 23),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1273,(R Z2115 u97 97),Z3196⟩,⟨⟨Z569,Z4124,Z569,Z569⟩,Z1423,Z2267,Z3547⟩,⟨Z793,(R Z1630 u31 31),Z2499,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u98 Z1948 98),Z2932⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u18 Z1305 18),(R u98 Z2160 98),(R u63 Z3274 63)⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1442,Z2311,Z3613⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),Z2594,Z3829⟩⟩,⟨⟨⟨Z194,(R Z3955 u78 78),Z194,Z194⟩,(R u119 Z1171 119),(R u56 (R u39 Z2019 39) 56),Z2966⟩,⟨⟨(R u65 Z452 65),Z4060,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3395⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4165,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2343,Z3680⟩,⟨(R Z938 u23 23),Z1792,(R u56 Z2654 56),Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3999,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1231 u120 120),Z2080,Z3086⟩,⟨⟨(R u15 Z530 15),Z4085,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1399,Z2242,Z3488⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1515,Z2448,Z3733⟩,⟨(R u18 Z982 18),(R u98 Z1838 98),(R u119 Z2729 119),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u34 Z1911 34),(R u56 Z2871 56)⟩,⟨⟨Z361,(R Z4025 u23 23),Z361,Z361⟩,Z1282,(R u34 Z2125 34),(R Z3200 u61 61)⟩,⟨⟨Z597,Z4128,Z597,Z597⟩,Z1427,Z2273,Z3572⟩,⟨Z821,Z1646,Z2525,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3941 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),(R u39 Z1962 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),Z2172,Z3321⟩,⟨⟨(R u15 Z622 15),Z4148,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1452,(R Z2327 u125 125),Z3618⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3960 u78 78) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1198 56),(R u56 Z2027 56),Z2972⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4065,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1370,Z2227,Z3445⟩,⟨Z679,Z1500,Z2349,Z3686⟩,⟨Z951,(R u34 Z1800 34),Z2681,Z3874⟩⟩,⟨⟨⟨Z261,Z4005,Z261,Z261⟩,Z1241,Z2089,(R Z3093 u59 59)⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,Z1404,Z2252,Z3495⟩,⟨(R u15 Z780 15),Z1525,(R Z2458 u47 47),Z3741⟩,⟨(R u82 Z998 82),Z1852,(R Z2751 u125 125),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R u34 Z1922 34),(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨Z388,(R Z4029 u23 23),Z388,Z388⟩,Z1287,(R u34 Z2134 34),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z607,Z4133,Z607,Z607⟩,Z1432,Z2285,Z3582⟩,⟨(R (R Z825 u78 78) u79 79),(R (R Z1655 u95 95) u128 128),Z2541,Z3801⟩⟩,⟨⟨⟨Z172,(R Z3945 u78 78),Z172,Z172⟩,(R u82 Z1119 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2958⟩,⟨⟨(R u1 Z426 1),Z4050,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨⟨(R u15 Z631 15),(R Z4152 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,(R (R Z1470 u31 31) u61 61),Z2331,Z3633⟩,⟨(R u82 Z909 82),(R u39 Z1751 39),Z2630,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1203 u23 23),Z2052,Z2990⟩,⟨⟨(R u15 Z517 15),Z4071,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1389 u95 95) u123 123),Z2231,Z3456⟩,⟨(R u15 Z725 15),Z1504,Z2357,Z3706⟩,⟨Z963,(R u34 Z1811 34),(R Z2696 u120 120),Z3878⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4011,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1251,Z2097,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z554,Z4115,Z554,Z554⟩,Z1411,Z2256,Z3501⟩,⟨(R u15 Z784 15),(R (R Z1552 u78 78) u126 126),Z2476,Z3758⟩,⟨(R u82 Z1009 82),(R u39 Z1866 39),(R u56 Z2757 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u98 Z1938 98),Z2912⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨⟨Z614,Z4138,Z614,Z614⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3823⟩⟩,⟨⟨⟨Z177,(R Z3951 u78 78),Z177,Z177⟩,(R u119 Z1159 119),(R u39 Z2013 39),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨⟨Z637,(R Z4157 u126 126),Z637,Z637⟩,Z1479,Z2337,Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1764 39),(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,Z2065,(R Z3016 u126 126)⟩,⟨⟨(R u15 Z524 15),Z4076,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1394,Z2236,Z3463⟩,⟨(R (R u15 Z746 15) u47 47),Z1510,(R (R Z2380 u78 78) u126 126),Z3721⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4015 u126 126),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1262,Z2109,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4119,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1415,Z2261,Z3521⟩,⟨Z789,Z1620,(R (R Z2485 u111 111) u128 128),Z3763⟩,⟨Z1021,Z1877,(R u56 Z2769 56),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3917 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u23 23),Z1905,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4020 u23 23),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1274,Z2117,Z3197⟩,⟨⟨Z571,Z4125,Z571,Z571⟩,Z1424,Z2268,Z3553⟩,⟨Z794,(R Z1631 u31 31),Z2511,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3317⟩,⟨⟨(R u15 Z619 15),Z4143,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1444,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3956 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1176 u95 95),(R u39 Z2020 39),Z2968⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3412⟩,⟨⟨(R (R Z666 u78 78) u79 79),(R Z4166 u126 126),(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2344,Z3682⟩,⟨(R Z940 u23 23),(R (R Z1793 u97 97) u103 103),(R u56 Z2664 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4000,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2083,Z3087⟩,⟨⟨(R u15 Z531 15),Z4088,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1400,Z2243,Z3489⟩,⟨Z777,Z1516,Z2450,Z3735⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R u119 Z2730 119),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3922 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,(R u34 Z1916 34),(R u56 Z2872 56)⟩,⟨⟨Z363,(R Z4026 u23 23),Z363,Z363⟩,Z1283,(R u34 Z2128 34),(R Z3201 u61 61)⟩,⟨⟨Z598,Z4130,Z598,Z598⟩,Z1428,Z2276,Z3575⟩,⟨Z822,Z1649,(R Z2537 u97 97),Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3942 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R u39 Z1965 39),Z2946⟩,⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),Z2174,Z3323⟩,⟨⟨Z625,Z4149,Z625,Z625⟩,Z1453,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2623,Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3981 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 Z1200 56),(R u56 Z2028 56),Z2977⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1375,Z2228,Z3447⟩,⟨Z692,Z1501,Z2351,Z3688⟩,⟨Z952,(R u34 Z1801 34),Z2682,Z3875⟩⟩,⟨⟨⟨Z276,Z4006,Z276,Z276⟩,Z1242,Z2091,(R Z3094 u59 59)⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,Z1406,Z2253,Z3496⟩,⟨(R u15 Z781 15),Z1527,(R Z2459 u47 47),Z3745⟩,⟨(R u82 Z1000 82),(R u39 Z1854 39),Z2753,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1070,(R u98 Z1932 98),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨Z398,(R Z4031 u23 23),Z398,Z398⟩,Z1288,(R u34 Z2135 34),(R u63 Z3267 63)⟩,⟨⟨Z611,Z4134,Z611,Z611⟩,Z1433,Z2294,Z3585⟩,⟨(R (R Z826 u78 78) u79 79),(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨Z173,(R Z3946 u78 78),Z173,Z173⟩,(R u82 Z1120 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨⟨(R u15 Z632 15),Z4153,(R u15 Z632 15),(R u15 Z632 15)⟩,(R (R Z1471 u31 31) u61 61),Z2332,Z3635⟩,⟨(R u82 Z910 82),(R u39 Z1752 39),(R u119 Z2632 119),Z3848⟩⟩,⟨⟨⟨Z218,Z3985,Z218,Z218⟩,Z1210,Z2055,Z2991⟩,⟨⟨(R u15 Z518 15),Z4072,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1390 u95 95) u123 123),Z2232,Z3458⟩,⟨(R u15 Z726 15),Z1507,(R Z2376 u126 126),Z3716⟩,⟨Z966,(R u34 Z1813 34),Z2700,Z3879⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4012,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1254,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z558,Z4116,Z558,Z558⟩,Z1412,Z2257,Z3505⟩,⟨(R u15 Z785 15),Z1606,(R (R Z2482 u111 111) u128 128),Z3759⟩,⟨(R u82 Z1010 82),(R u39 Z1867 39),Z2762,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2920⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R u63 Z3271 63)⟩,⟨⟨Z615,Z4139,Z615,Z615⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3826⟩⟩,⟨⟨⟨Z186,(R Z3952 u78 78),Z186,Z186⟩,(R u119 Z1162 119),(R u56 (R u39 Z2014 39) 56),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,(R Z2218 u111 111),Z3339⟩,⟨⟨Z643,Z4159,Z643,Z643⟩,Z1481,Z2339,Z3661⟩,⟨Z917,(R u39 Z1765 39),Z2647,Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3995,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1216,Z2067,(R Z3017 u126 126)⟩,⟨⟨(R u15 Z525 15),Z4077,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1395,Z2239,Z3464⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1512,(R (R Z2381 u78 78) u126 126),Z3722⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z329,(R Z4016 u126 126),Z329,Z329⟩,Z1264,(R Z2111 u97 97),(R Z3123 u128 128)⟩,⟨⟨(R Z563 u79 79),Z4121,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1418,Z2262,Z3524⟩,⟨Z790,Z1623,(R (R Z2486 u111 111) u128 128),Z3764⟩,⟨Z1023,Z1886,Z2778,Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
