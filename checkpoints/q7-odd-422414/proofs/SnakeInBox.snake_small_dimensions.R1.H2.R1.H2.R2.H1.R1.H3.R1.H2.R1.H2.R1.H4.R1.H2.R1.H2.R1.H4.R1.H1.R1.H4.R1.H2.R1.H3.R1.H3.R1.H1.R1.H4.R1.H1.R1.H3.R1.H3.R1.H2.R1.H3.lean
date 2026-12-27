import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2554812 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103916399648939) (lf 3359007) (lf 9518817198302440800262)) (node (lf 99516339658901) (lf 183623811121166) (lf 117657408552976) (lf 99516339658901)) (node (lf 1466531) (lf 123709622395033) (lf 126456320278586) (lf 1466531)) (node (lf 62125695688749) (lf 1941677) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 11208417415) (lf 12684992669) (lf 3375425) (lf 11208417415)) (node (lf 828746454143238280) (lf 1728595) (lf 131951596797976) (lf 828746454143238280)) (node (lf 127005338443943) (lf 15101321431) (lf 15369764960) (lf 127005338443943)) (node (lf 133602945179827) (lf 1085498367919390896) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13624369291) (lf 5839069255) (lf 3244381) (lf 13624369291)) (node (lf 837755303000948874) (lf 14295916693) (lf 14362001438) (lf 837755303000948874)) (node (lf 15637881001) (lf 1612345848116297798) (lf 15637881001) (lf 15637881001)) (node (lf 12685090997) (lf 16443662549) (lf 12685090997) (lf 12685090997))) (node (node (lf 936828446616682632) (lf 15638012041) (lf 3252619) (lf 936828446616682632)) (node (lf 6509813789) (lf 1777753) (lf 11677466670) (lf 6509813789)) (node (lf 15906218155) (lf 136904835670185) (lf 15906218155) (lf 15906218155)) (node (lf 66524279136281) (lf 16443613373) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1335435) (lf 103366643826858) (lf 3522847) (lf 1335435)) (node (lf 47830836387863) (lf 6510223377) (lf 131951059927056) (lf 47830836387863)) (node (lf 1417379) (lf 8265118743802991411352) (lf 14362001472) (lf 1417379)) (node (lf 62125695688721) (lf 1974511) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 110510650499207) (lf 1441187618913452080) (lf 3244363) (lf 110510650499207)) (node (lf 972878684850667656) (lf 118211795902611) (lf 102265050841116) (lf 972878684850667656)) (node (lf 127005338427527) (lf 123709958062288) (lf 136354475212896) (lf 127005338427527)) (node (lf 102816619585683) (lf 134706483716307) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 95118293082253) (lf 127008023044231) (lf 3359079) (lf 95118293082253)) (node (lf 846763051944411276) (lf 1098997070630109332) (lf 15435874334) (lf 846763051944411276)) (node (lf 11745468587) (lf 128108608413863) (lf 11745468587) (lf 11745468587)) (node (lf 1499191) (lf 9150688575524852891828) (lf 1499191) (lf 1499191))) (node (node (lf 936845489248239752) (lf 1679563) (lf 3473785) (lf 936845489248239752)) (node (lf 4362330129) (lf 136903762043093) (lf 126455514972206) (lf 4362330129)) (node (lf 1433647) (lf 15906660555) (lf 1433647) (lf 1433647)) (node (lf 101717107875993) (lf 1933500) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1543626759) (lf 102816283967642) (lf 3457327) (lf 1543626759)) (node (lf 100615582834823) (lf 132505178579089) (lf 95667712540696) (lf 100615582834823)) (node (lf 1482925) (lf 14161633435) (lf 15435874368) (lf 1482925)) (node (lf 97318524493969) (lf 1657386792527921232) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 5033287691) (lf 11953940565911115726914) (lf 3457359) (lf 5033287691)) (node (lf 32437673615371) (lf 16309182611) (lf 131951865233436) (lf 32437673615371)) (node (lf 8486322021408760414342) (lf 16309346531) (lf 133057014022256) (lf 8486322021408760414342)) (node (lf 6863008549520194945170) (lf 134156727894226) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 3154255887) (lf 14027399367) (lf 3539303) (lf 3154255887)) (node (lf 103364630315148) (lf 1540279456911474710) (lf 11678277678) (lf 103364630315148)) (node (lf 102816082649227) (lf 1071983720075411622) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396146124410372118) (lf 1693419987324829752) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403111059) (lf 14027432139) (lf 83572547584016) (lf 10403111059)) (node (lf 4362313745) (lf 123709622509721) (lf 12214337590) (lf 4362313745)) (node (lf 1360113478899384334) (lf 130857723248842) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 833265998702641304) (lf 3227907) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 13355786375) (lf 103916399599773) (lf 3424567) (lf 13355786375)) (node (lf 118209782145159) (lf 132506252353681) (lf 10201096216) (lf 118209782145159)) (node (lf 1368103) (lf 14094516378) (lf 15033172035) (lf 1368103)) (node (lf 132503030800529) (lf 132507057856721) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10403045515) (lf 1745101) (lf 3359063) (lf 10403045515)) (node (lf 10537361547) (lf 6241820755) (lf 12214255646) (lf 10537361547)) (node (lf 15637749927) (lf 1908965) (lf 15637749927) (lf 15637749927)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771))) (node (node (lf 95667109314694) (lf 14564335817) (lf 3482023) (lf 95667109314694)) (node (lf 1288046537603203086) (lf 999917878962176150) (lf 15033172003) (lf 1288046537603203086)) (node (lf 6862972516324592599178) (lf 132506789404841) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101167352037526) (lf 136905574121656) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14161436819) (lf 14027432077) (lf 100065222246416) (lf 14161436819)) (node (lf 6510092313) (lf 136904298930389) (lf 12482773050) (lf 6510092313)) (node (lf 1071953480082866318) (lf 130857051963562) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 4094124059) (lf 3482023) (lf 4094124059) (lf 4094124059))))) (node (node (node (node (lf 1138823) (lf 103916399648923) (lf 3440927) (lf 1138823)) (node (lf 117108525703317) (lf 183623408467982) (lf 123154966773776) (lf 117108525703317)) (node (lf 1859747) (lf 136904298930329) (lf 131953878499386) (lf 1859747)) (node (lf 62125695688745) (lf 16175177933) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 13355901063) (lf 851282596235411612) (lf 3522881) (lf 13355901063)) (node (lf 972861642219094152) (lf 47834460741651) (lf 133051108442136) (lf 972861642219094152)) (node (lf 100616656707719) (lf 1827031) (lf 126458870415456) (lf 100616656707719)) (node (lf 102816485367955) (lf 1085498367650955440) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 13624500363) (lf 6912925767) (lf 3375457) (lf 13624500363)) (node (lf 86322065875085) (lf 16443449557) (lf 15033171998) (lf 86322065875085)) (node (lf 15637749897) (lf 1612345848116068390) (lf 15637749897) (lf 15637749897)) (node (lf 12416622741) (lf 16443662517) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638247921714299016) (lf 8560262142083443769480) (lf 3375481) (lf 7674638247921714299016)) (node (lf 2080579601) (lf 66526963769431) (lf 117659421818926) (lf 2080579601)) (node (lf 12685025453) (lf 8855486620552901755048) (lf 12685025453) (lf 12685025453)) (node (lf 66524816023577) (lf 1999084) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1335443) (lf 103366643826842) (lf 3326245) (lf 1335443)) (node (lf 47832447049751) (lf 7583965201) (lf 133050571571216) (lf 47832447049751)) (node (lf 1417385) (lf 14967005387) (lf 15033172032) (lf 1417385)) (node (lf 62126769446929) (lf 1958119) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 92919001325703) (lf 614467) (lf 3342667) (lf 92919001325703)) (node (lf 972878684850651272) (lf 16309199059) (lf 10469507100) (lf 972878684850651272)) (node (lf 127005875298439) (lf 15101313240) (lf 16108003440) (lf 127005875298439)) (node (lf 133603213631667) (lf 134706483716275) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112710479126669) (lf 117661167575174) (lf 3424615) (lf 112710479126669)) (node (lf 86321998758028) (lf 1761367) (lf 16107044894) (lf 86321998758028)) (node (lf 102815948431499) (lf 1071984270166999238) (lf 102815948431499) (lf 102815948431499)) (node (lf 1396146674501828646) (lf 1693419988130267224) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 5570224147) (lf 1663115) (lf 3506553) (lf 5570224147)) (node (lf 6509813777) (lf 119311441764505) (lf 131953073193006) (lf 6509813777)) (node (lf 26941189316623) (lf 15906463915) (lf 26941189316623) (lf 26941189316623)) (node (lf 136901614297241) (lf 16376496316) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 9597689991) (lf 1548349) (lf 3506479) (lf 9597689991)) (node (lf 118207768879239) (lf 132506252353737) (lf 100065759117336) (lf 118207768879239)) (node (lf 1876141) (lf 14899888330) (lf 16107044928) (lf 1876141)) (node (lf 132503030849705) (lf 1657386792527921200) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 5033385995) (lf 1679561) (lf 3490127) (lf 5033385995)) (node (lf 102814874558611) (lf 1089988771796639890) (lf 286750) (lf 102814874558611)) (node (lf 11879653543) (lf 1089997568963535010) (lf 136355683172466) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 134156727894194) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 3154370575) (lf 14564270279) (lf 3375473) (lf 3154370575)) (node (lf 2080595991) (lf 1540279456911376406) (lf 12483584058) (lf 2080595991)) (node (lf 12550791339) (lf 1908841) (lf 12550791339) (lf 12550791339)) (node (lf 100617327796375) (lf 136905641238745) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013723795) (lf 15906480331) (lf 85771570872336) (lf 12013723795)) (node (lf 6509797393) (lf 136903762043081) (lf 123157516910646) (lf 6509797393)) (node (lf 1360112928808026126) (lf 130857723248810) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1116994424628740264) (lf 3326211) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 10134610055) (lf 12685107373) (lf 3473719) (lf 10134610055)) (node (lf 963870385950048390) (lf 1080987069898653896) (lf 117657945423896) (lf 963870385950048390)) (node (lf 56628540203047) (lf 122059885199514) (lf 123159664394326) (lf 56628540203047)) (node (lf 1080961229026328744) (lf 132507057660081) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 11476787339) (lf 1876181) (lf 3424599) (lf 11476787339)) (node (lf 12550643867) (lf 7852433491) (lf 12482723870) (lf 12550643867)) (node (lf 12416589993) (lf 1941733) (lf 12416589993) (lf 12416589993)) (node (lf 12685058227) (lf 13724904574675183108148) (lf 12685058227) (lf 12685058227))) (node (node (lf 114908697059469) (lf 15638077641) (lf 3506545) (lf 114908697059469)) (node (lf 2080612377) (lf 972895731106496662) (lf 15033720928) (lf 2080612377)) (node (lf 11879686315) (lf 136904835915977) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 136905573990584) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7748434236364146507923) (lf 15906480269) (lf 102264245534736) (lf 7748434236364146507923)) (node (lf 6510092305) (lf 123709622493337) (lf 117660227125306) (lf 6510092305)) (node (lf 1071953480082833550) (lf 1941613) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 3959840811) (lf 3514795) (lf 3959840811) (lf 3959840811))))) (node (node (node (node (lf 1204359) (lf 103916399583387) (lf 3473695) (lf 1204359)) (node (lf 954862087519248530) (lf 1712209) (lf 15369109520) (lf 954862087519248530)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 136351925076026) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 16175177901) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13356032135) (lf 4362575921) (lf 3547567) (lf 13356032135)) (node (lf 972878684850667668) (lf 12470512450370236071954) (lf 136349643374616) (lf 972878684850667668)) (node (lf 127005875314855) (lf 1843297) (lf 131956428636256) (lf 127005875314855)) (node (lf 133603213615283) (lf 1990771) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 86321394720907) (lf 118210990497927) (lf 3490145) (lf 86321394720907)) (node (lf 103914386186389) (lf 14564368533) (lf 827422) (lf 103914386186389)) (node (lf 1400875) (lf 1612345298024710182) (lf 1400875) (lf 1400875)) (node (lf 16443187381) (lf 16712114389) (lf 16443187381) (lf 16443187381))) (node (node (lf 936845489248256140) (lf 1663051) (lf 3424633) (lf 936845489248256140)) (node (lf 4362330137) (lf 66526426865689) (lf 123156980039726) (lf 4362330137)) (node (lf 12684992653) (lf 9150666052578913616040) (lf 12684992653) (lf 12684992653)) (node (lf 101717107974297) (lf 16376496316) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 89070240874630) (lf 103366643761306) (lf 3359023) (lf 89070240874630)) (node (lf 100615582834835) (lf 132506252353741) (lf 85772107743256) (lf 100615582834835)) (node (lf 1482921) (lf 14967005339) (lf 827456) (lf 1482921)) (node (lf 97318524526737) (lf 1958063) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 92919001391241) (lf 680003) (lf 3359055) (lf 92919001391241)) (node (lf 1269787) (lf 16309215443) (lf 123155772080156) (lf 1269787)) (node (lf 6715398561535624495238) (lf 15101313232) (lf 16242221170) (lf 6715398561535624495238)) (node (lf 133602945163411) (lf 134706483585203) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1171471) (lf 126457260597382) (lf 3457383) (lf 1171471)) (node (lf 103364630364308) (lf 47834326425623) (lf 16241279006) (lf 103364630364308)) (node (lf 12550774955) (lf 1071984270166999206) (lf 12550774955) (lf 12550774955)) (node (lf 1396146674501828630) (lf 1693419988130267192) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10134659219) (lf 5436448843) (lf 3539321) (lf 10134659219)) (node (lf 6510092319) (lf 123709622509769) (lf 136351119769646) (lf 6510092319)) (node (lf 1360113478899417126) (lf 16040681643) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 136901614280857) (lf 1958111) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10134560903) (lf 103916399665309) (lf 3522863) (lf 10134560903)) (node (lf 118209782161559) (lf 123709085524113) (lf 102264782405656) (lf 118209782161559)) (node (lf 1876149) (lf 14899888282) (lf 16241279040) (lf 1876149)) (node (lf 132503030849681) (lf 1657386792527724592) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 11476770955) (lf 1745097) (lf 3539279) (lf 11476770955)) (node (lf 10537361555) (lf 1744981) (lf 1335326) (lf 10537361555)) (node (lf 12416524455) (lf 958565) (lf 12416524455) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 134156727763122) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 96216999387275) (lf 15638012103) (lf 3441009) (lf 96216999387275)) (node (lf 2080595983) (lf 1540278906820018198) (lf 524323) (lf 2080595983)) (node (lf 11745452171) (lf 66528037642343) (lf 11745452171) (lf 11745452171)) (node (lf 101167352135846) (lf 136905641238713) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 12013756563) (lf 13758980237) (lf 9663922192) (lf 12013756563)) (node (lf 6510092317) (lf 119311441666201) (lf 15369420854) (lf 6510092317)) (node (lf 96218744414351) (lf 130857723052202) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963)))) (node (node (node (lf 11208351879) (lf 12685107357) (lf 3522871) (lf 11208351879)) (node (lf 119307280507029) (lf 1008921229187940496) (lf 123155503644696) (lf 119307280507029)) (node (lf 100617059377319) (lf 1567303803253391388) (lf 15369683030) (lf 100617059377319)) (node (lf 1466419) (lf 1085498367919587536) (lf 1466419) (lf 1466419))) (node (node (lf 13624270987) (lf 125358554317000) (lf 3473751) (lf 13624270987)) (node (lf 12550627475) (lf 14564368595) (lf 524318) (lf 12550627475)) (node (lf 11879653513) (lf 2007269) (lf 11879653513) (lf 11879653513)) (node (lf 12148170901) (lf 16712114419) (lf 12148170901) (lf 12148170901))) (node (node (lf 97316510998665) (lf 14027399305) (lf 3539313) (lf 97316510998665)) (node (lf 2080612369) (lf 999917878962077846) (lf 16107462768) (lf 2080612369)) (node (lf 12684992683) (lf 136904835915945) (lf 12684992683) (lf 12684992683)) (node (lf 1515577) (lf 136904768684216) (lf 1515577) (lf 1515577))) (node (node (lf 86321931657363) (lf 183623811153990) (lf 9664200720) (lf 86321931657363)) (node (lf 1368227) (lf 136903762026649) (lf 123157785346106) (lf 1368227)) (node (lf 1071952929991475342) (lf 1974509) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 3959840795) (lf 3547567) (lf 3959840795) (lf 3959840795))))) (node (node (node (node (lf 1335431) (lf 102816351084699) (lf 3490079) (lf 1335431)) (node (lf 1237015) (lf 7584096337) (lf 126453501706256) (lf 1237015)) (node (lf 1384611) (lf 9150593986187843240136) (lf 548928) (lf 1384611)) (node (lf 62126769446959) (lf 15906480301) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 4362543153) (lf 3227973) (lf 84122371432583)) (node (lf 7969822186296669536392) (lf 14430150867) (lf 10469228572) (lf 7969822186296669536392)) (node (lf 127004935774343) (lf 1585320401323098192) (lf 133055940280416) (lf 127004935774343)) (node (lf 133602810945683) (lf 7718330419) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 112710479093899) (lf 127007083520135) (lf 3514795) (lf 112710479093899)) (node (lf 103914386186381) (lf 16443416725) (lf 1875998) (lf 103914386186381)) (node (lf 102816082665643) (lf 128108608643239) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443220149) (lf 16712114357) (lf 16443220149) (lf 16443220149))) (node (node (lf 936845489248256136) (lf 1486229663507824650) (lf 3449251) (lf 936845489248256136)) (node (lf 6509813785) (lf 123709622509781) (lf 15369355310) (lf 6509813785)) (node (lf 15906349229) (lf 16040960203) (lf 15906349229) (lf 15906349229)) (node (lf 136901614297269) (lf 1999036) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 1105927) (lf 846779546229620890) (lf 3440943) (lf 1105927)) (node (lf 118207768879251) (lf 123709085556881) (lf 10200793112) (lf 118207768879251)) (node (lf 1876137) (lf 14966939803) (lf 1876032) (lf 1876137)) (node (lf 132503030849709) (lf 16040911023) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 110511187435657) (lf 696397) (lf 3440975) (lf 110511187435657)) (node (lf 32437673615379) (lf 14430134419) (lf 15369207836) (lf 32437673615379)) (node (lf 8486285992611741450374) (lf 1859683) (lf 133056342933606) (lf 8486285992611741450374)) (node (lf 133603213598867) (lf 133605898215603) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 2080514063) (lf 126458200121478) (lf 3506535) (lf 2080514063)) (node (lf 103364630364300) (lf 1540279456911474758) (lf 16643981342) (lf 103364630364300)) (node (lf 11611234443) (lf 1071984270166769830) (lf 11611234443) (lf 11611234443)) (node (lf 1396146674501730326) (lf 1693419988130136120) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 12013707411) (lf 6241755211) (lf 3383707) (lf 12013707411)) (node (lf 4362313753) (lf 136904298930391) (lf 102266795671606) (lf 4362313753)) (node (lf 1360113478899417102) (lf 15235375275) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 136901614182553) (lf 1949918) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11208302727) (lf 12685107381) (lf 3359031) (lf 11208302727)) (node (lf 118209782145171) (lf 132505178546321) (lf 10201071640) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 14899822746) (lf 16643981376) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 1657386792259289136) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13624254603) (lf 1876169) (lf 3342675) (lf 13624254603)) (node (lf 102814874558603) (lf 5973385299) (lf 11677319198) (lf 102814874558603)) (node (lf 11342766217) (lf 1876195) (lf 11342766217) (lf 11342766217)) (node (lf 1482805) (lf 133605831098546) (lf 1482805) (lf 1482805))) (node (node (lf 96216999387271) (lf 13490512009) (lf 3457393) (lf 96216999387271)) (node (lf 2080563215) (lf 999917878962176198) (lf 1335360) (lf 2080563215)) (node (lf 12550758539) (lf 66528037642281) (lf 12550758539) (lf 12550758539)) (node (lf 101167352135830) (lf 136905574121688) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 14161240211) (lf 15906513101) (lf 95667175669776) (lf 14161240211)) (node (lf 4362280977) (lf 136903762043033) (lf 133053121708086) (lf 4362280977)) (node (lf 1071953480082866342) (lf 129757540335786) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 4094124075) (lf 3449251) (lf 4094124075) (lf 4094124075)))) (node (node (node (lf 13355835527) (lf 12685058205) (lf 3350935) (lf 13355835527)) (node (lf 119309428007061) (lf 1080978823225868432) (lf 126454038577176) (lf 119309428007061)) (node (lf 96218610196615) (lf 1843423) (lf 133055269191766) (lf 96218610196615)) (node (lf 102816619602099) (lf 1085498367919587504) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 11476885643) (lf 1630279) (lf 3539287) (lf 11476885643)) (node (lf 12550627467) (lf 16443416787) (lf 548894) (lf 12550627467)) (node (lf 15637815465) (lf 1892455) (lf 15637815465) (lf 15637815465)) (node (lf 16443154611) (lf 136905641320629) (lf 16443154611) (lf 16443154611))) (node (node (lf 792713258540826760) (lf 15638143177) (lf 3342709) (lf 792713258540826760)) (node (lf 4362330141) (lf 999917328870719638) (lf 16241680498) (lf 4362330141)) (node (lf 11611234445) (lf 136905372803241) (lf 11611234445) (lf 11611234445)) (node (lf 66524816023607) (lf 942139) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 117108257235091) (lf 183623811153934) (lf 9664225296) (lf 117108257235091)) (node (lf 1400995) (lf 136904298930377) (lf 15369453626) (lf 1400995)) (node (lf 1450033) (lf 1941709) (lf 1450033) (lf 1450033)) (node (lf 3959775259) (lf 3383707) (lf 3959775259) (lf 3959775259))))))
set_option maxRecDepth 65536 in
private def p2554812 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138229ac2ad05ad 0x11f20c5c1890316 0x62e0c58477030e 0x8f229bc28704f9) (w 0x62c1cb453984b2 0x112623784488a77 0x103a200c46f0801 0x14fe225853d88ce)) (q (w 0x150629183550a51 0x108a2a1c46f0841 0x119c232442387fa 0x119423384548a8b) (w 0x151e198834a88cb 0x103217ac2f50479 0xd541e5454988de 0x153623784628a97))) (q (q (w 0x118a2a7c5450a95 0xfe422644498892 0x10362a1840c8aa3 0xd922a1c54d082d) (w 0xab418945538272 0x14e613885388aab 0x10222abc46f08a5 0xea41b8440987fa)) (q (w 0x156e2a484528ab3 0x157620884590809 0x157e25b81530975 0x14ea2b0c09305b9) (w 0x3a4241453b86aa 0x6bc006456381da 0xd5c1c941af8202 0x6e40d841838306)))) (q (q (q (w 0x5740b083e486af 0x159e1be839c8acb 0xcac19682bd0a71 0x15a618f8317062a) (w 0xdc22b5c2f707b9 0x87427c456d86fa 0x15c60f480a08adf 0x10c2222c4470889)) (q (w 0x111c219443188b2 0x322b9c41308b3 0x13f22bac0b50172 0x134c2ba4577843a) (w 0x135c00645758176 0x136e26d800c89af 0xbd2269c4d30019 0xfe420842f585d6))) (q (q (w 0x15e623784168823 0xf8a2a1c543039d 0x14e42bdc33b067a 0xcb42bec3130a73) (w 0x119c21d457f863e 0x160623784388877 0xff422e458388c6 0xff420a445d872e)) (q (w 0x161621d842e87fb 0x110a2c3c28105a6 0xfec20345898b02 0x142c0ef852887f7) (w 0xcf41f2440789e6 0xfd4205458b8676 0xef41ed4105820a 0x2fe05f820c87eb))))) (q (q (q (q (w 0xeca205c2af05b1 0xcc41b9458d877a 0x1646237842c8b1f 0xfde1fb844b0685) (w 0x10622c9c3830741 0x134400644198a7a 0x14f62c3850889a3 0x5e22c3c1bd0109)) (q (w 0x3f4097459582a2 0xce419e83d8825f 0x2340d481d68b2f 0x115e1fc84568b33) (w 0x166e0ae816706e9 0x7ca2adc55b0725 0x98a0f9c10b0222 0x10640b942638282))) (q (q (w 0xffc20b81cc8833 0xffe08d8344839b 0xcce08183370665 0xde21fcc3f90835) (w 0xdca01dc03b007a 0x155c216441786fa 0x16761dc83e28aaf 0x12f22cfc37d07c5)) (q (w 0x156c0b745a183be 0x168e1bd859c8ab7 0x16961f481c707c5 0xaca1fcc3f90899) (w 0xdec1f4444d857e 0x16a61a983408b4f 0x61c27581850911 0x94c12645ab82d2)))) (q (q (q (w 0x16be156831a8b5b 0xf32225c4670895 0x153421644678a86 0xb9c176823c885b) (w 0x15360b182228a87 0xcca2d8c2ff0479 0x73a2d9c3770716 0xd8a1fcc34307f2)) (q (w 0x16d61eb83db0282 0x3220ac45d0829 0xa4c11e4107820e 0x76e0d581da88bb) (w 0xcaa2dbc1ab0421 0xf8a2dcc32d04b2 0x16f611e85bb8586 0x10cc29d844708b5))) (q (q (w 0x111e13483168867 0xc5222dc2f50ac1 0x5041ed453b8556 0xe2c2c7456187ae) (w 0x16fe19883b08b1f 0x17060df83ad0791 0x170e18082fb0479 0x117217cc2f90b61)) (q (w 0xdfc1b8445d851a 0x171613583788b63 0xe422e3c0ed09c1 0xc7c27245c9850e) (w 0x17361e083b08b97 0x7a40ec45cf86d2 0x171c25b41238246 0xde22e5c5cb0b8f)))))) (q (q (q (q (q (w 0x78c27045d1865e 0x174e2e5831283c7 0xb6220ec4250839 0x174a212c2d70046) (w 0x93416b45cf8b9e 0xa1c1ca424d884a 0x75c010812e8ba7 0xdfc11e45d583aa)) (q (w 0x173e27385cf0baf 0x139c2e782ab0bad 0x118c0f183d08b9f 0x1766155823c83c7) (w 0xcbc1a0c3550681 0xd3409a83dc8bb7 0x4941a645dd86ba 0x109c11845df86ba))) (q (q (w 0xd34012824a8463 0x154c1a844278696 0xef41f145538696 0x178e13483128bc3) (w 0x179616980890921 0x16261698589064d 0x179e1dc832f0761 0x17a627385e30479)) (q (w 0x17a22f5c5c709c9 0xf041f145e98b96 0xf042e783e28bdb 0x90c29b45e98bd2) (w 0x17c6134823c8bdf 0x173c2f9c3a907c5 0x160c16745f58bd2 0x17de1d683e28b07)))) (q (q (q (w 0x17e60eb802103a9 0x13b22fdc15d07d1 0x11bc231854b077a 0xcac17082cf0872) (w 0x90c2fb83b30772 0xa842e782ad09c6 0x13ac1f684e90bd2 0x161a21cc5f50712)) (q (w 0x4040da446f80de 0x4b607e812c836b 0x6ca1e4c33d0791 0x3fc0ac41b38202) (w 0x4c607e813082b3 0xd8a0d8c1010361 0xce41b243638672 0xd5e080835686cb))) (q (q (w 0x17022c3c3230b5d 0xcd41dd45af867a 0x8ae1158266866b 0x48a116c22d0549) (w 0xfcc00041238122 0x11841f8800084cf 0x8c623082308003 0x32133c41f04cd)) (q (w 0x40c00640fd81fa 0x3fe07f800c8207 0x32080c1010019 0x12d400641098212) (w 0xeee26f800c854b 0x45a006c4dd0019 0x2408b4007800e 0x2e00581168013))))) (q (q (q (q (w 0x176208bc2bf0b5d 0x152a1f8c5e909ce 0x17cc1b843f38b06 0x17a42e7843904d2) (w 0x4ac0d843f187e2 0x139c13485d8883f 0x173c19883710bd2 0x17321f8c3f10716)) (q (w 0x118611e84398556 0x12d600480070201 0x13761d982bf076d 0x12da26fc28f0659) (w 0xa8418a458381ca 0xe442ab827c8b5f 0x173600e80fc8b83 0xb64212807109a1))) (q (q (w 0x134618983150082 0x13822e7c31f0655 0x173c17d84910b06 0xc5a2c1c4e7047a) (w 0xf8a056c265015a 0x99418945d9878a 0x71c1f445e98542 0x17d60e383c88be7)) (q (w 0xfa22fbc01f05bd 0x16ec2fac3e30bea 0xe8412d839e8bfb 0x151e1c585468bff) (w 0x18061c5833106e1 0x99a301c3c30765 0xa0413e80310022 0xb4c035822d086e)))) (q (q (q (w 0x110418e406b859e 0x9d403042318462 0xc761c4856684eb 0x110619182ad09a1) (w 0xfba268c0b90b0d 0x9ac18b45678716 0x18161c483ee8b0f 0x181e1a882550699)) (q (w 0x167a2d4c5a90639 0x15661c4837d0ab2 0xc72304c24505b9 0x832305c25904be) (w 0x183e0ab860d816e 0x184618b80770565 0xc7c11c82690bc6 0x185622e832c8c27))) (q (q (w 0x179617083010bc9 0x181230bc243059d 0x5341064619863e 0xa4c14685828c37) (w 0x8e42fa42938652 0x16e4196858304ee 0x17d22c1c5c709ca 0xc7c2c145f586fe)) (q (w 0xa4a2c1c5c709ca 0x160c1f885cb0c16 0xa02149c5c709ca 0x90c25b804f0866) (w 0x13ac276854709d2 0x94412d82850526 0x160c1f8829508ee 0xc7c19485c709ca))))))) (q (q (q (q (q (q (w 0x138a027c5c709ca 0x13e2c1804f0882 0x90c2f2858103c5 0x13ac17084b706aa) (w 0xbb427184ed0526 0xfc402783010922 0x78e2e384e50b06 0x97c0f1854709d1)) (q (w 0x160c1f8804f04a6 0xe52027c5c709ca 0x9409641e38aae 0x8f2012c34d0696) (w 0x562149c2f305d2 0x94c2134301807e 0xbf411e43958696 0x184418942fd860a))) (q (q (w 0xe042cd83e88867 0x11de05a83148883 0x79e1e381e707b1 0xfa2248c2690b61) (w 0xf9a271c3810436 0xdda272c3c7042e 0x111c1bf83e9040a 0x1d40d9420584d2)) (q (w 0x13ae10484e9841a 0x81624883ed0409 0x17aa215c2670855 0xbbc30944ed8b9e) (w 0x139c2f584ed05f2 0xd2416d44e7809e 0xf741ed81d9057e 0xfa215fc1eb012a)))) (q (q (q (w 0x160e1c084ed8442 0xd7c1cf813b07b9 0x2a22d8c37d0712 0x177401245c7805a) (w 0x179615883b68bbb 0x8aa308c16707cd 0x4411782a30856 0xa0403582cf0062)) (q (w 0x110c2c885810a6e 0x4614383270b12 0xca2018c04900bd 0xbfc1de83d704b6) (w 0x13c27385eb07e2 0xf142da404f8b96 0xf1411e422f846a 0xf740f585dc8547))) (q (q (w 0xfc62ec823c85ff 0xc1a215c5f50479 0x139e1be860b0b76 0x16f203dc07f00f5) (w 0xc1a03fc37d0c16 0x11da183c2330472 0x97c2a944778562 0x7bc1ee45898696)) (q (w 0x59c11145b586ba 0x16ee1aa839682cf 0xe0c1f183d30739 0x16f613285ee873b) (w 0x8422e5c4070799 0xcc41bc45d982a6 0x2bc05882668bbb 0x99e14885928163))))) (q (q (q (q (w 0xec22c9c0bb0419 0x5ea2f5c2c3057a 0x54c10645f580ae 0x187619885ea8c27) (w 0xd0a30fc1bb07cd 0x8f2224c3d10892 0xe2c30e839504be 0x1d410446218662)) (q (w 0x3cc2534623841a 0x105620a817081e7 0x40214ec2710539 0x3f40be462580e6) (w 0x4e4096462781fe 0x5b2096c34b06a2 0x15e40e5434b881a 0x7c2d646298842))) (q (q (w 0xd4216fc2df05b2 0x148a2d6c01d003e 0xe1c1f4462b8236 0xd261a4812e8c5b) (w 0xc5a317c37f07c5 0xfba318c37907da 0x18c2319c3670616 0xf9a101c3e70406)) (q (w 0xf8c31982030402 0x8f412f83d906ae 0xecc1d880790c5e 0xf8a100c5eb077a) (w 0x8061de82010676 0x12d41c0821b07c9 0xf5c1ab81b90672 0x1e410083db0ac2)))) (q (q (q (w 0x8061de83b30762 0x80e1b9827306f1 0x11d2139c1870ab5 0xa021abc05100a6) (w 0xa2c1cb455b8486 0x18ae31584f28bd7 0x142c25e80eb08f9 0x18ce143827e8c63)) (q (w 0x10ba31ac0f5094d 0xfde12185ef07ee 0x14da31bc0530979 0xdcc132837b03c6) (w 0xeea0f1c28706f2 0xeee2968009000e 0x13fc004800709a5 0x5dc01c85cc89a7))) (q (q (w 0x2c269453782f2 0x834311853689a7 0x1c00482a48b9b 0x18e6263800b098e) (w 0x1c004800b09ad 0x574105463b8a1e 0x181c125463d8422 0x190619883508c7f)) (q (w 0x190e28882430a11 0x822322c3310699 0x4d40bb46478382 0x18441f146498276) (w 0x192e1c083728c23 0xd3a326c38d0292 0x6e4323464f8716 0x19461be839e8c8f)))))) (q (q (q (q (q (w 0x5ea329c3bd07c9 0x17d232ac5ad0252 0x15415245f5823e 0x18a4114465780ae) (w 0xa3c14a823c8c53 0x96c1cc829a851f 0x63c31c429584ee 0x2e418b418f8326)) (q (w 0xd541c9439984d6 0x66431c4659830e 0xeac199465b832e 0xbe01780a28757) (w 0x1616167858504f9 0x167a2c9c21d0b25 0x17fa2f9c37d0be6 0xe141f4465d8712))) (q (q (w 0x197c0b1865c8cbf 0xe24220465d870a 0x133214ec65d053a 0xf8c1e0865d87be) (w 0x86c25d829d08ba 0xa76263838507d2 0xc4c18a80410181 0xa6407a84c28083)) (q (w 0x88425384bd053a 0xf92060c38507d2 0x85e1be83c7042e 0x18d214ec0f9091d) (w 0xdf41f4865f843a 0xfb41964661897a 0x130c17c828d073a 0x18e42d884c70cc2)))) (q (q (q (w 0xef432e4217842e 0xa362b082170976 0xe761e381c107cd 0xf6a1f2c37d07c9) (w 0x16c61e3839d873a 0x167a146c28d0c72 0x19721e9c28d07a6 0xc7425d839b0bc2)) (q (w 0x130c07c84bc8737 0xe0c17e82f9091e 0xe24263839b073e 0x85e1e9828d042e) (w 0xc52146c2970479 0x87c1f342978176 0x97c12985468737 0x92c191831484a7))) (q (q (w 0x5640908607073f 0x10c198838b0c72 0x9412a839e87a7 0x1d41e9810b0292) (w 0x1403c81a7035a 0x11820d3c3310716 0x69c152824704d2 0x69e0218331098e)) (q (w 0x29c14ec29d0979 0xec418f82c70986 0x8f431082ab0a76 0x50419884c704d2) (w 0x640118639084e 0x81c0a68249048e 0xe2c0d381a5035e 0xa92011c0430662))))) (q (q (q (q (w 0x13742f882470562 0x131c0218023076e 0x9ac15240238662 0x5c2103c2b1034f) (w 0x62c14182c78ae6 0xec01b806306ae 0x61c0f1403784ca 0xc5418f84c3097a)) (q (w 0x12dc01b82a500ea 0x132c31c81330242 0xedc0df837d0702 0x181c08c82070762) (w 0x8fc128824704ae 0xcc41c5802306e6 0xe2c011820308c2 0x175a011c331098e))) (q (q (w 0x8c30084c70872 0x5fc03140378662 0x78e0b9816d06ae 0xa0414583a30995) (w 0x80e031847506ae 0x941cfc1a10c05 0x116410181330c72 0xd425b81e30826)) (q (w 0x58411f803b02aa 0x8c1bc81450c02 0x46412b825504a2 0xcc41c580370c0e) (w 0xedc03a8318806b 0x91c01a82a50562 0x8e1988023006e 0x18e41c085650b1d)))) (q (q (q (w 0x8041d981a10bbe 0xd6198838b077a 0x53c096839f0c71 0xd4409c800302aa) (w 0x8c2a383310716 0xa940948158806f 0xec41d98079034a 0x58431c81338786)) (q (w 0xcc41c583510272 0x53e01b80230a8e 0x78e2a285a10799 0xcc41a881110265) (w 0x4ce1c580370046 0x4b2101c41f0549 0xd441018005035a 0xdc0a485e5035b))) (q (q (w 0x4e40998639029a 0x151c198838b06a2 0x3041d042038046 0x5b40f1840e8183) (w 0x18c25c84750312 0x98415285ad0256 0x132c1b2820304b6 0xee41de84cf0182)) (q (w 0x53425b81ad0766 0x18e40ad815f0292 0x51401b814f0266 0xd4409c811906a6) (w 0x8c2a383310716 0xb9422f8334806f 0xf441e68181020a 0x115c23183930306)))))))) (q (q (q (q (q (q (q (w 0x7840e5841b0af2 0x4b401080a7091e 0x46426284b302d2 0x81a031c4b906a2) (w 0x6f403184b70252 0xecc0ce81a10372 0x9840db83c30762 0x132c1b285890c72)) (q (w 0xd41be8381099e 0x4e41a983a5098e 0xde4011854706a2 0xcc401b837306f6) (w 0x1e40da40238716 0xa7a01ac1bf075a 0x93201bc2350472 0x6d2031c2d704aa))) (q (q (w 0x29e0ec81d500e6 0x1332082c38d07dd 0x4e40bd41338046 0x3ec261414f827e) (w 0x14d207dc56308ea 0x3ec318415b8646 0x5b600584b482bf 0x8ba0c0c3890ca1)) (q (w 0xba415f41838476 0x67618f85e28313 0x17da0d6c4ff09a5 0x1409741b78036) (w 0x181c1b2412f836a 0x10c0ac41b9869a 0xf62021c37306e2 0xd5426741bd838e)))) (q (q (q (w 0x2c31341e18992 0x80e31f835083c7 0x75a060c3850181 0x5841044207812a) (w 0x240058102845f 0x5b211dc337000e 0x2c07e4247833e 0x54c1c685cc849b)) (q (w 0x95e156842484ab 0x91a15fc0bb062d 0xb96108820d0432 0xdd20bec05702f9) (w 0x6ac10442e98b66 0x7640928246866b 0x494101424783ae 0x2f605e8536866f))) (q (q (w 0x1952035c24300d5 0x4740ec437587da 0x51c311439383d2 0x5bc20682288747) (w 0x2c00380fe875b 0x103629f817087a7 0xfe21ecc3bd07b1 0x1c26d43f98236)) (q (w 0x104e29080090016 0xc521ddc00b0775 0x56a20fc323055a 0xa0a0adc25104b2) (w 0x966121825180a6 0x8a2213c08b039d 0x534325434b8696 0xcd60a683348873))))) (q (q (q (q (w 0x117e1ef83c30a4d 0x109a230c3df0a4d 0x37c2564427883a 0x142c05d84b58986) (w 0x13f40df81c70416 0xce41eb445f88be 0x62c2894339867a 0x4f40cd418b8b56)) (q (w 0xc02032c06500c2 0xdc41bb8205071a 0x66e0a98592827b 0x4ae095809103b1) (w 0x8161a6814f0371 0x5e205fc157017d 0xf7c28f430182aa 0xdde02a8594867b))) (q (q (w 0xcaa25bc5ad0405 0x134e26f84c58b86 0x3b4074851b0902 0x1206072849b0a3a) (w 0xf9a1acc3590301 0xdf41f4449b877a 0x147613b85c289bb 0x146a28fc33d09f5)) (q (w 0x13040768481063e 0x1f406644818a12 0xbf41bf85e08a6b 0x14ee19882008a6f) (w 0x6c229fc17f02e1 0xe241d041b180f2 0x14742fe454786fa 0x5ba28ec32d0656)))) (q (q (q (w 0xcc4101455d8aba 0xa36148828c8ac7 0xfa2148c3810bc1 0xcc41cf456582c6) (w 0x15961c08564873f 0x7ac1ad830507b9 0x5460a8860c860b 0x13a172c0b705c9)) (q (w 0x13408c816b02f6 0x90c1ff416b82fe 0x54e0a9817c87ff 0x5f611e836107b9) (w 0x17422b9c1910be9 0x5cc1a28265028a 0x96608d824304b2 0x5e22bcc35d069d))) (q (q (w 0x16560a38589831a 0x16ae0c8811d02f5 0xf6a1e9c00907a5 0x8ea2d9c3c703da) (w 0x86c11745cd8ac2 0x4440b084e8845f 0x174610d861a89d3 0xdca1ddc52d0775)) (q (w 0x175e1f6823b07a6 0x45c1b5c36b0631 0x2ec1f3820b07d2 0xdaa08bc593043a) (w 0xf9c24d83e9089a 0xdae2c9821d0176 0x752226c1870ba5 0x1c004859381fa)))))) (q (q (q (q (q (w 0xd0e20683428ba7 0xb1e08d82c70ab5 0x61c26580c1042d 0x8f2206c3ed02fe) (w 0x14dc1fa45e38bda 0x82411783d28a6f 0x824274816c8413 0x53427542098b16)) (q (w 0x82629d82090bae 0xdaa117c13f00cd 0x9dc03244e98a6a 0x17841c3827b0706) (w 0x33a032c3f505fa 0xb14237427b8092 0x76400b80a90142 0xe6a162c0910bf2))) (q (q (w 0x88413d4383878e 0xd7e1af83dc84f7 0xc141b0816d0ba9 0x2821c3c1eb0b2e) (w 0x74c054446f8102 0x8f418282610baa 0xbf41ee83db078a 0x18b20e9c1eb0b2e)) (q (w 0x74c05344eb8442 0x42c11084eb0936 0xa8a29ac1eb0222 0x16cc1ee83db070e) (w 0xa8e0f5859705fa 0xf741fa8139014d 0x2400380fc870f 0x165c1fa8387014e)))) (q (q (q (w 0xe1e0b685d281fb 0x7640da813907b1 0x11c065809d03ae 0x3f41c38123020e) (w 0x282023c1eb0b2e 0x23400581d9026e 0x11ba023c04700fa 0x48c0ec8007002e)) (q (w 0x4042c9409d8122 0x11a07ec0b9016a 0x3f41c181eb0b2e 0x165c29a82a3013a) (w 0x7a42e3404783d6 0x5c1a482da813b 0x76405480350272 0x7ac2b5820707b6))) (q (q (w 0xe041108652806b 0x25417b80348273 0x6d61f68266806b 0x7942ea4207847a) (w 0x7420cfc10d033e 0x2ec27441d18832 0x12b40fa8577022e 0x362133c0ed01be)) (q (w 0x7e40fb82250aba 0x10840fd81cc83ef 0x101a0e6c229075a 0x7e629081dd0a6e) (w 0x6d41be85ff0bc5 0x5fc0c38525036b 0x3ec0fb81f9039a 0x14841f684f30116))))) (q (q (q (q (w 0x73602983df0a4e 0x61429281b50905 0x14841f6817f030e 0x11403e84da83ef) (w 0x48c07e80cf019a 0xf9c22f841303d2 0xfb4198833683f3 0x112c2ed8042844b)) (q (w 0x5bc139840f06f6 0xebc18c427387da 0x754312826b06f2 0xd0a16dc3ed03b2) (w 0x9cc0a282db0232 0x9ce29185290a82 0x6642ff85ed040d 0x90c139852506fa))) (q (q (w 0x48c07e82250a46 0x7e410f841303d2 0x3ec25680470b06 0x14c0e681f701be) (w 0x99c27e83df0a4e 0x148402783ed0a36 0x12da07dc32301da 0x2ec31a419987da)) (q (w 0x7de08b8634839b 0x6cc03780730141 0x18e40f7802d00ca 0x13940e6820b0ba2) (w 0x162c027835703ee 0x1132037c0fb009a 0x132c2a484530b4e 0x17440a2821702de)))) (q (q (q (w 0x1bc0fb81cd041a 0x1732037c0fb009e 0xe041bf82fd0b66 0x5be1de86530402) (w 0x1be07d806f0975 0xdac16280bf0549 0x3ec0fb81eb0b32 0xc8c07d806f0976)) (q (w 0x2fe0f7835e80df 0x7360f683bf07b5 0x7b62c8858100d5 0x61c0fbc4dd0995) (w 0x3ec027806f03f3 0xd5c14482c680df 0x85431c420788ea 0x3ec32f42178432))) (q (q (w 0x1be03780fb0976 0x896110821f0359 0x131c1ef816f0999 0xf3c232844c82df) (w 0xf9c1f483b906f6 0x12e40fb82e303be 0x13c0b784cf0902 0x320b7c06f01f6)) (q (w 0x99e00480070016 0x11e0fa80470c69 0x16040f682b9059d 0xd54008839708a6) (w 0x4612182e3050e 0x132425f84b303ee 0xf7c0fc84cd0046 0x3ec0278047099e))))))) (q (q (q (q (q (q (w 0x11e0b7806f0902 0x5c40ee804d00c9 0x114421183fd0452 0xcbc08d820707fe) (w 0x133401182010992 0x131c10984b907be 0x10340378481008e 0x1332032c0fb009e)) (q (w 0x1940f583df0a6e 0x19607d806f098e 0x5fc1a581fb0c51 0xd4c1aa84cb0302) (w 0x132408d82430892 0x77c1ef84cd0046 0x5be26782e30972 0x75c18c808d034d))) (q (q (w 0x48c1d583a901fa 0x10c31c859f03d2 0x8c1f68221043e 0x58c06040fd86fa) (w 0x132c07e85f30446 0x12cc0fa83ed0022 0x133401184c9097e 0x132c0da84748023)) (q (w 0x440bf8187030a 0x133c0b783df099a 0x13c1f684c700ca 0x84c037848101f6) (w 0x5740214011808e 0xeca023c3ed06e6 0x42032c3b10362 0x3ec26140118646)))) (q (q (q (w 0x86c10440118022 0xfb431b825880df 0xfb421c40c1897a 0x994319851281f7) (w 0x3f61f68379082e 0x2fc0f7818302f9 0xf7c27c80fb0c76 0x80417e85150b66)) (q (w 0x154406040bf8a1e 0x10fc21e83fd0862 0xfb424880be8183 0x11440ee8426817f) (w 0xcbc19983ff07ea 0xb841718517017e 0x142c32180c105a6 0x22c16585110236))) (q (q (w 0x142205fc4f1097a 0x138405f80c18646 0x65c23e40bf8022 0xfb414282890742) (w 0x46429f806682df 0x4b41a885ad002e 0xa14144847d07da 0x1384141827f047e)) (q (w 0xfb41ca82fe802f 0x139407d863a825b 0x14520bec3df09f2 0x4b41ae817d0a76) (w 0x4b600880bf0646 0x1be287806f0c75 0x15bc0bec0e10955 0x16d417e837f07d2))))) (q (q (q (q (w 0xf7c27c84e500de 0x143c09683310a2a 0x4405f84bd0a16 0x13e408b817c80df) (w 0xfa2096c3df022f 0xcc41be8047808e 0xa540a1822e8307 0xd340cc81b90086)) (q (w 0x12ac0e881190b06 0x3840af81ff03fa 0x18dc28583ed01b2 0xc8c284808b09c2) (w 0x8c2021c1f5097a 0x90407082b904de 0xb441698017064e 0x10ec20884310886))) (q (q (w 0x10c20184050802 0x7d40c18513050e 0x22c19885070a1a 0x1454191850905c6) (w 0x12f42708637025a 0x45c285851709e2 0x4403784bd0a16 0x55c2e24017817e)) (q (w 0x7a4091859909ae 0x13e40cf84e30c76 0xccc28a83ed07be 0x14da021c011002e) (w 0x5c00881eb0a1e 0x9ac2b6851280df 0x23429e84d7050e 0x2fe1f680870122)))) (q (q (q (w 0x10c40b9814501f9 0x97405440fd8822 0x144c1a9860b063a 0xf042a583cb047a) (w 0xb3c15083b10772 0x46407e8469087a 0xfb424880bf03b2 0x144412182cb0a1e)) (q (w 0x16a428940bf85c6 0x10f414282870aa2 0x90c16582d30a7a 0x151c28940fd8a22) (w 0x156c0bf8285050e 0x113c1fe845902e2 0x76408c834508a2 0x2fc19780fd010e))) (q (q (w 0x2fe17185110486 0x156c1a0816f0a25 0x3f612184310aa2 0x3f4234859d079d) (w 0x7d41c08047065e 0x84207ec2e30a22 0xcd40a6859b061e 0x18ec07e84f90356)) (q (w 0x2fc0ee81e903ca 0x18dc28b850b07da 0x138400b804300de 0x10e00880c10022) (w 0x91c2cc84eb0109 0xd411e85b3014a 0x7ac0c482f7012a 0x74c1014035860a)))))) (q (q (q (q (q (w 0x4ac1f684910bbe 0x6ec1f4406f83d6 0x1104151863b06fe 0x7541ae862504d6) (w 0x4ac1f6834f03b2 0x110431d408583d6 0x74c1a3826903ce 0xfb40378085024a)) (q (w 0xc1428780350496 0x10c00881eb0256 0x4b428a4035802e 0x4425e850b006a) (w 0x1be1ef84f8806b 0x18ec07d8381008d 0xcdc023c331073e 0x5c00883ed0256))) (q (q (w 0x21602180350662 0x5c04281e9008d 0xc8c02180350022 0x5e05b84d68023) (w 0xd607080eb08e5 0x10e0dd81c70765 0xd601a80f308e9 0x125a023c0dd0959)) (q (w 0x18ea042c0ed01ce 0x14ac1334095843e 0x2fe0b6858c814b 0x30600480070499) (w 0x29e2ea812f014d 0x62a079c32304ad 0xe2c2ee40fb82d2 0x45e10e822481fb)))) (q (q (q (w 0x54a08cc31f0a39 0xdfc09e4125871a 0xf601e83168257 0x1322096c16107a5) (w 0xf7c23d412f8486 0xf7c24a413d8916 0xbec30a41458946 0x17f4195414d8656)) (q (w 0x13ec17184fc82a7 0x5be171854e82c3 0xd424180470985 0x11e32e84ba806b) (w 0x5c60d683df0775 0x5ce29783df0a01 0x140a0c1c46109f9 0x626298818587be))) (q (q (w 0x62e29983df0a09 0x62c171833d02c1 0x15418041618306 0x25e04b840a8317) (w 0x12520cbc0850539 0x4020cfc4f901f2 0x87410581a90c1e 0x12f407084ab0203)) (q (w 0x12ac0598016834f 0x5e0d384bd01c2 0x3b407a8101094d 0x2dc2534101802e) (w 0x129c05982a4834f 0x3d40768101034e 0xf7c28a4017802e 0x9ec04a80cc8203))))) (q (q (q (q (w 0x8840644095805a 0x7940f4800b0092 0x12ac03e80950142 0x57c25e808d01c2) (w 0xc9428784d7032e 0x1f405040958b0e 0x6a61588314834f 0xa942538477008d)) (q (w 0x161c04a80f501da 0x2e42554017802e 0x12f204ac4bd01c2 0x135c05a80e182fa) (w 0x2e42534095812a 0xa9405a84a68173 0x25407a80ed0172 0x5542e24017802e))) (q (q (w 0x3b42534095871a 0x38607080b981ea 0x3d628880ed0991 0x55626b80ed0549) (w 0x133a0bec38d0315 0x6fc30f418b81da 0x1d403b83b6835b 0x1de076863a80eb)) (q (w 0x11a080c10109f1 0x6720d8c10101da 0x15ec2158543055a 0x57417441b585ce) (w 0x3bc25441bb8256 0x6c16e41c7892a 0x37c23941d1803e 0x36c25e41d381d2)))) (q (q (q (w 0x123206dc4ab092e 0x116a0eac0df01ca 0x12d428541d9848a 0x23c05141e781c2) (w 0xa1c26541e980fa 0x26604c860883d7 0x129a0fbc1870451 0x36c0ea848f01de)) (q (w 0x6940a3816c81b7 0x15e2077c20d0416 0x10520eac38f0242 0x11f407d828b00a2) (w 0x3c423a40518a26 0x62c29440f1894e 0x13cc07684b881f7 0x2fe11d80be8317))) (q (q (w 0x4c2078c1d301e1 0x7140f84131803a 0x7c60768514838b 0x7e628a80ed0999) (w 0x7e4293852d09a5 0x122c07484cc83f3 0x13320fcc51503f2 0x7e40fdc4a301ca)) (q (w 0x6ec1f441f98a2a 0xc5c153823d06fe 0x6ee29683230626 0x149a0fec0bb0c25) (w 0x7c6266831f03e2 0x125a0ffc0550b29 0x7940eb420181c6 0x2400381e2840f))))))))) (q (q (q (q (q (q (q (q (w 0x78e321853c8013 0xd32104c38509d9 0xfb40dc8199029e 0x6660a48588829f) (w 0x116406c82cd0505 0x84602980d88373 0x86e02b802700cd 0xae01580910ae1)) (q (w 0x19c061801b0145 0x32a034c02700d2 0x7040de40c380fa 0x8960088308837b) (w 0x7161eb81c507b9 0x10c105830d076d 0x4c40bb41a5834a 0xc7c269413182f2))) (q (q (w 0x8be1ef84f682f3 0x6d202ec05d01a1 0x3b428941b585da 0x21428542318a4a) (w 0xb5415b822c810b 0x9c413a422d85a6 0x2d415783148483 0x936195829a848f)) (q (w 0x95e2a3813f0639 0x11c12cc0ed09f1 0x99e0fc83df04bb 0xb0c1be824d0651) (w 0x99c0c183e707d2 0xdfc1f4424d8472 0xf7c12684ff047a 0x154c280424d83f2)))) (q (q (q (w 0xa1c2c2823f0486 0x158428f81610306 0xcac132836906ce 0xc5c15082bd054e) (w 0xdf428184ff062a 0x170c072814482c3 0xc4416482590306 0x584023823909fe)) (q (w 0xcac076818284b3 0x11c12c8313057a 0x15bc1f08161018a 0x54c0c14161822e) (w 0xfc42b7804701da 0x93411c84ff02c2 0x2820a9c1f907be 0x5140a181410126))) (q (q (w 0xccc07282490c9e 0x5641c6811f0922 0x31421982e9008e 0xdfc22382690aea) (w 0x15bc08b8153047a 0xf7c27f824d0442 0x9740c1411783f2 0x45c0fc83df0b72)) (q (w 0x11c0738144822f 0x47e11981d881cf 0x212064c0b30191 0x65c24e84c301ca) (w 0x57a0a9c31f010b 0x9dc1f4416180be 0x6860d0820683b3 0xfb414283a103d5))))) (q (q (q (q (w 0x8861458280840f 0xf9a124c2e30a95 0xa402f424d878a 0x74421282a7047a) (w 0x4b619d812c8053 0x11f2056c0ad0505 0x3c425584bd01ba 0x25e191809681bb)) (q (w 0x1912078c3230aa9 0xc7c19642598716 0x4ae134812a84bb 0x6d208fc237023d) (w 0x1b404d41b585de 0x26e2d084b880db 0x4c207ac0f50a45 0x8c426541318292))) (q (q (w 0x14a42a085ca8293 0x3ec28b42318a4a 0x26e04d84ce81f7 0x8de0c883ed0be9) (w 0xb40f4c2f503d1 0xf0c1cd4267832e 0xdc4096837884df 0x8be11784ee825b)) (q (w 0x454087811302e1 0xbf40738182821f 0x5c2073c10f05f2 0x8942d2844103aa) (w 0x8cc11c826906fe 0x6ea089c31f0716 0xa4c179833304d2 0x10ca08ac3230ace)))) (q (q (q (w 0x6ee11c826903e2 0xbf40c180f90289 0x45428a81bb05f2 0x45c11140f9821e) (w 0xfa42d2803f02ba 0x9a41bf844705d2 0xfc17e819e807f 0x60c08780f907be)) (q (w 0x456087803f05f2 0x4f208bc399022d 0x44c125823701d6 0x11042d2833302e2) (w 0x9a41bf8491044a 0x60c07382330472 0xfb4191831f0976 0x39e07c83df022a))) (q (q (w 0xc00f817b02b1 0x4d409d864f0496 0x1244199835d07ba 0x5c401f83ed0646) (w 0xfa417485a502ba 0x39c119826906fe 0xc7c0d881828007 0xf1c073839c807f)) (q (w 0xfc40b3824c81d7 0xca412d80f9847a 0x45c00180e7021e 0x3e2089c0eb007e) (w 0xfc08b8003021e 0x74c02340f981d6 0x58c0b2802900a2 0x18c15783e90212)))))) (q (q (q (q (q (w 0x8bc08d83f70902 0xba4132826b014e 0xd4c0c48117021e 0x13c1c081730306) (w 0x17ec19981710c9a 0x5c41c0861107aa 0x44c07c835b06c2 0x3ac01f800301ce)) (q (w 0x1461c085fa8053 0x159a031c0eb02e2 0x45c02040a7807e 0x93c00282b3007e) (w 0xe041f88235014e 0x43c00180eb02e2 0x106c21882508083 0xb6404381cf008e))) (q (q (w 0x1041228109055e 0xfc401f80e7047e 0x9ac132810f0006 0x46c1c0806305d2) (w 0x5c4199864d009e 0x29c0b9822f01d6 0x42404981c48083 0x3e616e82d7055e)) (q (w 0x9f40c182850651 0x44e12182650bde 0x72c1ff83a703f1 0x10d4217841d0896) (w 0x10407c851f0226 0x5cc326804f0236 0x39c11780a70666 0x9ac0148189007e)))) (q (q (q (w 0x5c41c0806305d2 0x7da020c1dd01d6 0x29e08083e90426 0x147c04b80990211) (w 0x16442b381730226 0x41402780a70842 0x62401f80e70082 0x9ac087800307e2)) (q (w 0x5c41c0806305d2 0x39c1ee81dd01d6 0xf7c0e340418052 0x7bc080811703f2) (w 0xa41ee803f0082 0x15341f4402981ce 0xe241be83f10bfe 0xfc08b80eb0052))) (q (q (w 0x14ea001c10f0006 0x4340de8363073e 0xfe14385128053 0x57a020c26b09a1) (w 0x17a430b40638322 0x40c1db40978bde 0xb6418a862500e2 0x3c4156842504d6)) (q (w 0xdf401440998646 0x17842d881bd04be 0xbf404240298936 0x15842f0837f05f2) (w 0x15ec1488029017e 0xed2001c003077a 0xeda014c3c3035a 0xcec014816d0476))))) (q (q (q (q (w 0x8c0f040298702 0x1202053c0470006 0x39e17082e301e6 0x29c265818f0301) (w 0x11740af40a786a6 0x131c0c78547051a 0x25c0ad848081d7 0x18e413c8237047a)) (q (w 0x9c10d858300be 0x16442c0819701c2 0xf2c07584630996 0x133c26380e700ae) (w 0xee401184c90006 0x11c1e180a70782 0x12042de8318812f 0xac405a82670b22))) (q (q (w 0xf3426582a508c6 0x26c146804504f2 0x131c2d5806700be 0x132400184cf071a) (w 0x29c1e083b90046 0xb407080470786 0x10b41e54023832e 0x994171820704fe)) (q (w 0x33418c84c107c2 0x11dc03e80b50646 0x13402a82a50562 0x3842c186390046) (w 0xee400184cf032e 0x25c02383c3014e 0x6340c886388047 0x11c1e18023012f)))) (q (q (q (w 0x69c03983b50047 0xec2039c0470562 0xc64324802306de 0xa9415880b500e6) (w 0xe34023817d0bea 0x25c04281e7005a 0xc7c08240238986 0x36a011c02300e7)) (q (w 0x25c12a80a7843a 0x8740bc81e681c3 0x8c04b84c704aa 0x15a2011c02301c2) (w 0x43401140e18176 0x36c05381fc8047 0xc7c26384d2814f 0x322073c0a703ce))) (q (q (w 0x8409240c980fa 0x188c32382a50142 0x1740fa81690abe 0x954040821702a2) (w 0x9c0184021842e 0x18e41d182a500ae 0x85c0a88021012e 0x86053802301ce)) (q (w 0x131c25780df0a1d 0x90c04583f88047 0x14442dd85168063 0x70c051405d8a26) (w 0xef42b040a78152 0x3ae1fd81b881cf 0x3e627880e908f1 0xd62080c0e7017d))))))) (q (q (q (q (q (q (w 0x37c25841038326 0x70405f41098996 0x126c1fa80e70672 0x1d61988074817f) (w 0x135a073c38b0c81 0xab40db410f8352 0x2b406c41138646 0x10fc21e84090862)) (q (w 0xee431740ad85a6 0x145c28982a107e6 0x170c1818615033a 0x2b4044849705f6) (w 0xc7c321832b05c2 0x144428484bd0a1e 0x139c01f408981ce 0x10f4218855b0006))) (q (q (w 0xd0208ac50b0a12 0x1fc28982490bce 0xbf4235844f0a2e 0xc4c132826901d6) (w 0x76c08a86170542 0x2b404580d309e2 0x1444284850f05c2 0xfa208ac6430a16)) (q (w 0xc5404e80c50052 0x185c04582a109e2 0x2fa014c2e3015a 0x142401485170272) (w 0x190c0f3850b0a22 0x15c00881150146 0x22404284bd02be 0x4c00f80e70226)))) (q (q (q (w 0x4e026801b003a 0xfc13285590625 0x10f4218855b0506 0x142c28885090026) (w 0x57c02b80110c86 0x39c0898089010a 0x4e026801d003e 0x6e01c80b509ad)) (q (w 0xc5200ec1af0bb1 0x135a00fc0130036 0x4c00f82b10732 0x4c01e810e803f) (w 0x36c0ce84c48053 0x135c158850f03ce 0x4c00f80290072 0x7c18f81e6803f))) (q (q (w 0x22c1c984f08053 0x95c01f81e3010e 0x9bc065863b00b6 0xc28b82e30b06) (w 0x15426b801d00fa 0x6c0af80850022 0x7c18f850b0052 0x12f4009804d067e)) (q (w 0xe0431d401b8596 0x6fc0ba81210b1e 0x16fc1db820300b2 0xcc401d84d70562) (w 0xb2c00d85110716 0x1d420f401b8026 0xe2c198803b09ae 0x7e00d85090026))))) (q (q (q (q (w 0xe426b807105bd 0x142415683230026 0x142420f801f0036 0x3a426540138036) (w 0x12e200dc5130912 0x534100401f81f2 0x532014c50f08fa 0x3940748471090a)) (q (w 0x94c11e40298052 0x39426740398c3a 0x794237403b894a 0x16b40948204807b) (w 0x9840a1836480ab 0x16e2ab85ea80b3 0x1452038c31f0021 0xc7c0fc407583f6))) (q (q (w 0x22400881f88113 0x7c41f7407580ea 0x88203ac075071a 0xe2c2b1405b80b6) (w 0xf3411383968113 0x6d4190832a815b 0x32e1db8074817f 0x5e201dc03b0a2d)) (q (w 0x79c06d80dd0046 0xd940a080aa8047 0x1dc04b40dd80b2 0x11c203bc18d0322) (w 0x123a04bc47501ca 0x25e04b80f701d2 0x1d2073c2150475 0xf0c03a40f7855a)))) (q (q (q (w 0x43e198807481f3 0x1d208ac3a50791 0xea403a4125835e 0x4f61d281b28253) (w 0xaca0a0c2ab00e9 0xac403a4143874a 0x5460d58074828b 0x1d20acc5e100e9)) (q (w 0x17b403a415d83b6 0x59e23b807482cb 0x1d2079c0f300e9 0xe9408c415b82b6) (w 0x3f607e80748233 0x1d2032c06500e9 0x16fc03a40438086 0x11e1d2804682e3))) (q (q (w 0x1d2078c0f100e9 0x4e403a40ef81de 0x5ce2db80748273 0x1d20bac1a500e9) (w 0x40403a417b84b2 0x26604c80748203 0x45a0c0c26f00e9 0x10403a4117874a)) (q (w 0xe601c80748083 0x1d2009c01300e9 0x44c03a401d803a 0x22604480748227) (w 0x1d20c1c1cd00e9 0x1fc14d40758342 0x9c411e809905ce 0x13c203fc0f102b6)))))) (q (q (q (q (q (w 0x56e27a81790316 0x124c25c80e509e1 0xcaa00fc01f02b6 0x764196415b85e2) (w 0x185a0c4c31f043a 0x160414381ed0576 0x63e15c86168317 0x136a0bcc57b02f1)) (q (w 0x15ec11e415582aa 0x65e2bd82f48327 0xbe20cfc57b0ad1 0x15ec00541a18af6) (w 0x1e2bd80068017 0x5b20d2c57b05f9 0x15ec147416d8af6 0x4662bd8118834f))) (q (q (w 0x3ba0d4c57b09a5 0x15ec14640ef8af6 0x262bd80088357 0xb920a6c57b0299) (w 0x15ec06041ad8af6 0x4062bd81008183 0xe2070c57b01c1 0x15ec03f40398af6)) (q (w 0x6be2bd81e880ff 0x11fc28c81790931 0x12fc07480ed01ca 0x53414f41b18a0e) (w 0x16e40bc8189065a 0x39c077414d863e 0x6260d583a081cf 0x4c203dc2a900f5)))) (q (q (q (w 0x38c25e41318216 0x25e04b849708fa 0xd2071c0f902e1 0x2d40114035863e) (w 0x426084851282e3 0x6ce0a281710629 0x6ce0d9831f0291 0x5c418d836d07dd)) (q (w 0x394289407980f2 0x1e403884cb0942 0x5c43098171041a 0x422038c1710416) (w 0x6cc0c28071043a 0x60d8800080e3 0x1aa03cc1b10161 0x6c40f6406b8362))) (q (q (w 0x4260d8818a8163 0x16e20b8c0bb02e5 0xe340cc4173863e 0x4c61c68130830b) (w 0x57a02ac38f00a9 0x3dc18a40298052 0x66601382408317 0x39429281a90941)) (q (w 0x144c265801b01da 0x13e407684ba8037 0x4b611d812c8353 0x29a0d8c4530721) (w 0x64a0d9c093004e 0xc8c0ad41b78106 0x19c13c805e8373 0x6d60da80f280bf))))) (q (q (q (q (w 0x2140af8199032d 0x44c07980f1036a 0xc8c05d811681e3 0x3ce12e81e701e2) (w 0x33c08b821d03cd 0xc8c0cb804b01e6 0x2140af81e701e2 0x91413140f184ba)) (q (w 0x12c0248193000e 0x3cc0e8806081e7 0x6cc05180a90106 0x57c049802701e2) (w 0xc8c12e808503ce 0x3c60d484fc80c3 0xc8c04b815b02bd 0x69c17382dc81e7))) (q (q (w 0x540798027010a 0x5603083230032 0x69c17382a70849 0x6e40308323012e) (w 0x1c0b181d88033 0x17c0d980a90276 0x20c0e8811f0326 0x21400a80930146)) (q (w 0x57c191806103ce 0x45c03f40838032 0xc8c04f80d1043a 0x1840cb827903ce) (w 0x1fe00c80850106 0x79c05080c5062d 0x45407b409f810a 0x284040809f07d6)))) (q (q (q (w 0x79c00a832300fe 0x65c13b85390126 0x20c17b806105d6 0xc8c2be8019010a) (w 0x64042808305d6 0xc8c123401580c2 0x37c25d401983ce 0x196428540618952)) (q (w 0x1ba03fc3550b92 0x18608b83df00c2 0x2fc00c804102a9 0x5419180610046) (w 0xc8c05d818a8033 0x83a020c01903ce 0x2dc0a581ad027a 0x12410c80c902aa))) (q (q (w 0x6400a81110216 0x1040af81e7010a 0x2dc10e80ce8083 0x30a024c01903ce) (w 0x5402481550166 0x1260f380850032 0x64c00581a300f5 0x23c03e802f005a)) (q (w 0x5540cb81af0166 0x10402480450096 0x5404281e702be 0x17a005c0bf0032) (w 0xdfc0ac4015827e 0x4214822a8033 0x39c10c80ee8003 0xf7c0cd80f0805b)))))))) (q (q (q (q (q (q (w 0x15cc006402f83ce 0x361f68071014a 0xc7c0a9802f0021 0x1c0608202805f) (w 0xf9a003c32307da 0xf92020c04301f2 0x622021c0f9043e 0x5d2022c3ed032a)) (q (w 0xb6017810d005a 0x3fc02a819506e9 0x254185814501fa 0x44017810f01c6) (w 0x126001803502a6 0xbc087864d000d 0x112003c1530022 0x8dc044404582ca))) (q (q (w 0x4401783230242 0x12401a800702a6 0xd40178180806b 0x40c0a74007800e) (w 0x4840178323021e 0xc00381530022 0x4b418580ca800f 0xbc1f6823b02da)) (q (w 0x8c0c08583006b 0x3fc0bb4049805e 0x441f6819102fa 0x474046815f02a6) (w 0x4402483930246 0x22c00f404982a6 0xbc1be80448097 0x4c2022c1530022)))) (q (q (q (w 0x1560a980110aca 0xbc01a81810045 0xd6003804900aa 0xbc1f0836900c9) (w 0x92421685ee80bf 0xc8c24080fb01ea 0x1140038055001a 0x17c1f183b904ca)) (q (w 0x1f406681450632 0x6440be8107016a 0x440af8237005e 0x12401a810d02a6) (w 0x5ac14140658046 0x119c21185910452 0x11b4231804b0486 0x14a427984070a82))) (q (q (w 0x8c428584c30a46 0x17c1f183b900ca 0x33418c821304ca 0x51401180b500fa) (w 0x8dc0be800d020e 0x15401a810d0322 0x441f6815f008a 0x1c191848102a6)) (q (w 0x692003c02f0092 0xc003400d8032 0x2f4092863c800f 0x7fc2ca818d00ae) (w 0x4401783ed028e 0x8dc00e401982a6 0x1dc31d801d86ee 0x6401083ed01da))))) (q (q (q (q (w 0x8c05d802d02be 0x54c0088007005e 0x104c0c8801c8043 0x2ec00c802d0042) (w 0xfb4003802302be 0xc7c0a98011005e 0x460278105000f 0x5ec30381b701b9)) (q (w 0x159a00cc039021e 0xa6412e401d800e 0xcb2010c0070052 0xc52014c007034e) (w 0x5e4243402d800e 0x2017c523093e 0x156c141826d0066 0x6e003801a8003))) (q (q (w 0xdf412b81650355 0x10bc21d822c8067 0x2bc03c8001086e 0x120412180d301aa) (w 0x24431540018016 0x13c05480530686 0x1a40bf81910276 0xb5417082a1062a)) (q (w 0x57c042802705a6 0x2c24080f50486 0x18c0334035800e 0x364108804d009e) (w 0x9c01a843f0812 0x152a01ac15f010a 0xf9c07583b908d6 0xc5418980c504ca)))) (q (q (q (w 0x1c00584810542 0xf8c1bd807e808b 0xfcc21e83b908ae 0x13c17080450c2e) (w 0x12c0158105013a 0x57c042808701ae 0x8c0b3839902aa 0x1c00584810486)) (q (w 0xf8c1dc80ac8057 0x16441bd854508a6 0x11613e85c1085e 0x118c1c885a30159) (w 0xb5421e858108ae 0x11413283130542 0x40158035050a 0x3d400584810486))) (q (q (w 0x3c27e84d901f6 0x15040b3839902aa 0x160c20980330a4a 0x1840af80230302) (w 0x6003801d01da 0x3e31781290255 0x160c01b81930afe 0x9740b9819f0656)) (q (w 0xae00380610046 0x90c18982650089 0xa1401d814106aa 0x9740bc80290036) (w 0x6e003800b0902 0xbc03080210056 0x3a407280ed0002 0x18ea000c007003a)))))) (q (q (q (q (q (w 0xa610481810066 0x114c22a810902dd 0x16bc1f9402b85c6 0xf8c1f483b9018e) (w 0x584003800b0902 0x1741c8817f06f6 0x144c01f83550056 0xe6426b80270052)) (q (w 0x190c030801302ce 0x74288802309aa 0x142c171815f010a 0x2c24080010a2e) (w 0x3c0ce4013800e 0x2c41bd81b0801f 0x3c0c982b502ca 0xcac2c1828505c2))) (q (q (w 0x18412e8173033e 0x1204010851306aa 0x144428b84d50016 0x4c0008023003a) (w 0x16ac0044001800e 0xe2004c38d030a 0x1c26f4013860e 0xbe00386048043)) (q (w 0x5a019c007052d 0x1c15f4017800e 0x1e0038060806b 0x13a012c1690049) (w 0x1cc02740378cae 0x26004804e8073 0x1aa01dc00b0901 0x1114193803b031e)))) (q (q (q (w 0x118c23585910b02 0x1302022c35507a2 0x11417082e30132 0x12cc265804703d6) (w 0x26c26484cf0986 0x11a022c1c90002 0x196c0c440478002 0x130c05c815f0086)) (q (w 0x5941be8389097a 0x4022804706fa 0x46c12184488087 0x3c14f404586aa) (w 0x67c2c181730036 0x1c011861904ba 0x10c00084c9097a 0x4e40c18100801f))) (q (q (w 0x8404b400d801a 0x862e783030342 0x3e00e8003001d 0x1640bd81370049) (w 0x302012c10f0716 0x29c0f98043826a 0x1f40a140478152 0xb601680cd0582)) (q (w 0x22024c05b08e9 0x9c01e8005006e 0x16007801f0122 0x61c1cb80070055) (w 0x57c0f58017000a 0xec261808503ce 0x12f4259800f003e 0x426784c906aa))))) (q (q (q (q (w 0x12f2004c039000b 0x1400084c90036 0xd5c0244005800e 0xd540048187000a) (w 0x133c01d812f0992 0x4ca002c001097a 0x160028001000e 0xc00280010995)) (q (w 0xe0ab8001805e 0x2002c0bb0001 0x5440004007843a 0x3e0ae80008013) (w 0x200bc0330001 0x384000401b8872 0xae0a68000804f 0x2017c1710001))) (q (q (w 0x1c0164001806a 0x840f38085005b 0x140f340338016 0xb2010c0210066) (w 0x9c06d4005800a 0x212016c119004f 0x2c01681e7000a 0x9c04240058042)) (q (w 0x84002800c8043 0xfc3218584801b 0x401482a104ca 0xb8c0af800b002e) (w 0x3407d803b0a16 0x600e80050046 0x5ec25b80150031 0xe2c002810f0042)))) (q (q (q (w 0x11c03680aa802b 0x104c00a8127026a 0x4c012801b0082 0x84008810f0716) (w 0x1374006815f0016 0x2e0028023000e 0x2c07a85410061 0x7c00080ed03be)) (q (w 0x52400680fb0076 0x44011800709ba 0x26c17180448003 0x409984c30992) (w 0x3407d84dd0292 0x140118011000e 0x3fa000c03b003e 0x1e010808d0122))) (q (w 0x3c0eb80750085 0xbc0018051000e 0xe01080050012 0x8c001802b0001) (w 0x42 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2554812 : (runProg 5 (evenMask 217) (s2554812,get4 s2554812 0) p2554812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h59 h61 h79 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2554812 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1478,Z3460,(R (R u1 Z18 1) u2 2)⟩,⟨Z497,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3907,Z497⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z4059,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1186,(R u126 (R u117 Z2788 117) 126),Z1186,Z1186⟩⟩,⟨⟨(R u65 Z128 65),(R u126 Z1546 126),Z3614,(R u65 Z128 65)⟩,⟨(R Z612 u80 80),Z2064,Z3936,(R Z612 u80 80)⟩,⟨Z950,(R u127 Z2414 127),Z4134,Z950⟩,⟨Z1265,(R Z2909 u128 128),Z1265,Z1265⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1751 39),Z3745,(R u65 Z238 65)⟩,⟨(R Z665 u79 79),(R u98 Z2152 98),(R Z3970 u79 79),(R Z665 u79 79)⟩,⟨(R u82 Z1011 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R u126 Z2997 126),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1841 98),Z3854,(R Z401 u80 80)⟩,⟨(R u16 Z781 16),Z2223,(R Z4019 u96 96),(R u16 Z781 16)⟩,⟨(R u82 Z1109 82),Z2693,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1404,(R u126 Z3221 126),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1495 u95 95) u125 125),Z3467,(R u65 Z29 65)⟩,⟨Z519,(R u39 Z2020 39),Z3914,Z519⟩,⟨(R u82 Z902 82),Z2271,(R Z4068 u96 96),(R u82 Z902 82)⟩,⟨Z1192,(R u127 (R u117 Z2834 117) 127),Z1192,Z1192⟩⟩,⟨⟨Z174,(R (R Z1628 u31 31) u64 64),Z3665,Z174⟩,⟨(R Z616 u80 80),Z2094,Z3945,(R Z616 u80 80)⟩,⟨Z962,(R (R Z2482 u110 110) u128 128),Z4139,Z962⟩,⟨Z1273,Z2946,Z1273,Z1273⟩⟩,⟨⟨Z287,Z1792,Z3784,Z287⟩,⟨(R Z718 u80 80),(R Z2166 u110 110),(R Z3975 u79 79),(R Z718 u80 80)⟩,⟨(R u117 Z1053 117),Z2630,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1341,Z3015,Z1341,Z1341⟩⟩,⟨⟨(R Z405 u80 80),(R u117 (R u109 Z1886 109) 117),Z3862,(R Z405 u80 80)⟩,⟨(R u16 Z785 16),Z2252,Z4028,(R u16 Z785 16)⟩,⟨Z1129,(R u117 Z2732 117),Z1129,Z1129⟩,⟨Z1428,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1499 u95 95) u125 125),Z3540,(R u1 Z99 1)⟩,⟨Z546,Z2053,Z3922,Z546⟩,⟨(R u82 Z910 82),(R u109 Z2320 109),(R Z4073 u96 96),(R u82 Z910 82)⟩,⟨Z1214,(R (R Z2880 u55 55) u64 64),Z1214,Z1214⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R Z1729 u2 2) 34),Z3684,(R u1 Z207 1)⟩,⟨Z632,(R u109 Z2109 109),Z3957,Z632⟩,⟨Z967,(R u117 Z2525 117),Z4162,Z967⟩,⟨Z1282,(R (R Z2959 u123 123) u125 125),Z1282,Z1282⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1826 98),Z3792,(R u39 Z310 39)⟩,⟨(R (R Z723 u80 80) u110 110),(R (R Z2193 u47 47) u59 59),Z3982,(R (R Z723 u80 80) u110 110)⟩,⟨Z1063,(R Z2646 u123 123),Z1063,Z1063⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3096 u59 59) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1932 98),Z3895,(R u65 Z443 65)⟩,⟨(R u16 Z791 16),Z2256,(R Z4035 u96 96),(R u16 Z791 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u117 Z2747 117) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),Z3321,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1534,Z3575,(R u65 Z118 65)⟩,⟨Z558,Z2057,Z3926,Z558⟩,⟨Z917,(R (R (R u109 Z2327 109) u110 110) u125 125),Z4085,Z917⟩,⟨Z1227,Z2897,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z3716,(R u65 Z231 65)⟩,⟨(R u109 Z653 109),(R u34 Z2122 34),(R Z3964 u79 79),(R u109 Z653 109)⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1836 98),Z3830,(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2219 u123 123),Z3999,(R (R Z750 u31 31) u47 47)⟩,⟨Z1070,Z2680,Z1070,Z1070⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1944 98),Z3901,(R u65 Z452 65)⟩,⟨(R u16 Z796 16),Z2261,(R Z4050 u96 96),(R u16 Z796 16)⟩,⟨(R Z1179 u95 95),(R (R u117 Z2752 117) u125 125),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u61 Z1457 61),Z3335,(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1479,Z3463,(R u65 Z24 65)⟩,⟨Z498,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3909,Z498⟩,⟨(R u82 (R u65 Z866 65) 82),Z2268,Z4061,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,(R u126 Z2793 126),Z1189,Z1189⟩⟩,⟨⟨(R u65 Z129 65),(R Z1547 u96 96),Z3619,(R u65 Z129 65)⟩,⟨(R Z613 u80 80),Z2068,Z3937,(R Z613 u80 80)⟩,⟨Z951,(R u127 (R u109 Z2420 109) 127),Z4135,Z951⟩,⟨Z1267,(R Z2910 u128 128),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1763 39),Z3758,(R u65 Z239 65)⟩,⟨Z702,(R u98 Z2157 98),(R Z3972 u79 79),Z702⟩,⟨(R u82 Z1012 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1328 82),(R u126 Z2998 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z402,Z1850,Z3858,Z402⟩,⟨(R u16 Z782 16),Z2229,Z4023,(R u16 Z782 16)⟩,⟨(R u82 Z1113 82),Z2696,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1413,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1496 u95 95) u125 125),Z3496,(R u65 Z31 65)⟩,⟨Z531,(R u39 Z2021 39),Z3915,Z531⟩,⟨(R u82 Z906 82),(R u109 Z2313 109),(R Z4070 u96 96),(R u82 Z906 82)⟩,⟨Z1202,(R u127 (R u117 Z2843 117) 127),Z1202,Z1202⟩⟩,⟨⟨Z175,(R u34 (R u1 Z1666 1) 34),Z3670,Z175⟩,⟨(R Z617 u80 80),(R u109 Z2096 109),(R Z3946 u96 96),(R Z617 u80 80)⟩,⟨Z963,(R (R (R Z2484 u80 80) u110 110) u128 128),Z4146,Z963⟩,⟨Z1274,Z2947,Z1274,Z1274⟩⟩,⟨⟨Z288,(R (R Z1794 u97 97) u103 103),Z3787,Z288⟩,⟨(R (R Z719 u80 80) u110 110),Z2170,(R Z3977 u79 79),(R (R Z719 u80 80) u110 110)⟩,⟨Z1057,(R Z2641 u123 123),Z1057,Z1057⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u117 (R u109 Z1898 109) 117),Z3863,(R u1 Z421 1)⟩,⟨(R u16 Z786 16),Z2253,Z4030,(R u16 Z786 16)⟩,⟨Z1135,(R u117 Z2736 117),Z1135,Z1135⟩,⟨Z1430,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1500,Z3542,(R u65 Z115 65)⟩,⟨Z547,Z2054,Z3923,Z547⟩,⟨(R u82 Z912 82),(R (R (R u109 Z2323 109) u110 110) u125 125),(R Z4075 u96 96),(R u82 Z912 82)⟩,⟨Z1215,(R (R Z2881 u55 55) u64 64),Z1215,Z1215⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),Z3686,(R u1 Z212 1)⟩,⟨Z650,(R Z2114 u97 97),(R Z3961 u79 79),Z650⟩,⟨(R u82 Z997 82),(R Z2538 u97 97),Z4165,(R u82 Z997 82)⟩,⟨Z1285,(R (R Z2960 u123 123) u125 125),Z1285,Z1285⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z1827 98),Z3826,(R u39 Z320 39)⟩,⟨(R u16 Z725 16),(R (R Z2195 u47 47) u59 59),Z3986,(R u16 Z725 16)⟩,⟨(R u117 Z1064 117),Z2647,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1381,Z3111,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3896,(R u65 Z446 65)⟩,⟨(R u16 Z792 16),Z2257,Z4041,(R u16 Z792 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u117 Z2748 117) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1442 u96 96),Z3327,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z1535 126),Z3577,(R u65 Z125 65)⟩,⟨(R Z564 u79 79),(R Z2058 u103 103),Z3929,(R Z564 u79 79)⟩,⟨Z935,(R (R u109 Z2328 109) u125 125),Z4115,Z935⟩,⟨(R Z1230 u96 96),Z2901,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1742 98),Z3719,(R u65 Z232 65)⟩,⟨(R u109 Z654 109),(R u34 Z2125 34),(R Z3965 u79 79),(R u109 Z654 109)⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),(R Z2990 u62 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z383,(R u98 Z1837 98),Z3831,Z383⟩,⟨(R u16 Z778 16),(R Z2220 u123 123),Z4000,(R u16 Z778 16)⟩,⟨(R u82 Z1103 82),Z2681,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z455,(R u98 Z1950 98),Z3902,Z455⟩,⟨(R u16 Z797 16),Z2262,Z4054,(R u16 Z797 16)⟩,⟨(R Z1180 u95 95),Z2753,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u61 Z1465 61),Z3337,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1481,Z3464,(R u65 Z25 65)⟩,⟨(R Z510 u66 66),Z2011,Z3911,(R Z510 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z4063,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u126 Z2794 126),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z130 65),(R u16 Z1620 16),Z3620,(R u65 Z130 65)⟩,⟨(R Z614 u80 80),(R Z2089 u45 45),Z3938,(R Z614 u80 80)⟩,⟨Z952,Z2435,Z4137,Z952⟩,⟨Z1268,Z2912,Z1268,Z1268⟩⟩,⟨⟨Z275,Z1781,Z3762,Z275⟩,⟨Z703,(R u98 Z2158 98),(R Z3973 u79 79),Z703⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),Z1023,Z1023⟩,⟨(R u82 Z1329 82),(R u126 Z3003 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z403 u80 80),Z1852,Z3860,(R Z403 u80 80)⟩,⟨(R u16 Z783 16),Z2239,Z4025,(R u16 Z783 16)⟩,⟨(R u82 Z1119 82),Z2699,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1423,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1497 u95 95) u125 125),Z3536,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z541,Z2051,Z3918,Z541⟩,⟨(R u82 Z907 82),(R u109 Z2315 109),(R Z4071 u96 96),(R u82 Z907 82)⟩,⟨Z1211,(R u127 (R u117 Z2847 117) 127),Z1211,Z1211⟩⟩,⟨⟨Z184,(R u34 (R u1 Z1668 1) 34),Z3680,Z184⟩,⟨Z618,(R u109 Z2102 109),Z3952,Z618⟩,⟨Z964,(R (R (R Z2485 u80 80) u110 110) u128 128),Z4148,Z964⟩,⟨Z1277,Z2948,Z1277,Z1277⟩⟩,⟨⟨Z300,(R (R Z1795 u97 97) u103 103),Z3789,Z300⟩,⟨(R (R Z720 u80 80) u110 110),Z2185,(R Z3978 u79 79),(R (R Z720 u80 80) u110 110)⟩,⟨(R u117 Z1058 117),(R Z2642 u123 123),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3093 u59 59) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1906 34),Z3864,(R u65 Z434 65)⟩,⟨(R u16 Z787 16),Z2254,Z4032,(R u16 Z787 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u117 Z2742 117),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1436,(R u127 Z3260 127),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1532,Z3543,(R u65 Z116 65)⟩,⟨Z548,Z2055,Z3924,Z548⟩,⟨(R u82 Z914 82),(R (R (R u109 Z2325 109) u110 110) u125 125),(R Z4076 u96 96),(R u82 Z914 82)⟩,⟨Z1218,(R (R Z2883 u55 55) u64 64),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z3688,(R u65 Z226 65)⟩,⟨(R u109 Z651 109),Z2117,(R Z3962 u79 79),(R u109 Z651 109)⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2561 18) 34),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1286,(R (R Z2961 u123 123) u125 125),Z1286,Z1286⟩⟩,⟨⟨Z329,(R u98 Z1828 98),Z3828,Z329⟩,⟨(R u16 Z726 16),(R (R Z2196 u47 47) u59 59),(R Z3987 u96 96),(R u16 Z726 16)⟩,⟨(R u117 Z1065 117),Z2652,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3112,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1938 98),(R Z3897 u79 79),(R u65 Z449 65)⟩,⟨(R u16 Z793 16),Z2258,Z4043,(R u16 Z793 16)⟩,⟨Z1167,(R (R u117 Z2750 117) u125 125),Z1167,Z1167⟩,⟨Z1447,Z3328,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z1536 126),Z3579,(R u65 Z126 65)⟩,⟨Z595,(R Z2059 u103 103),Z3931,Z595⟩,⟨Z948,(R (R Z2354 u45 45) u62 62),Z4117,Z948⟩,⟨Z1235,(R Z2906 u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3721,(R u65 Z233 65)⟩,⟨(R u109 Z663 109),(R u98 Z2145 98),(R (R Z3966 u79 79) u96 96),(R u109 Z663 109)⟩,⟨(R u82 Z1008 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1322 82),(R u126 Z2992 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z391,(R u98 Z1838 98),Z3832,Z391⟩,⟨(R u16 Z779 16),(R Z2221 u123 123),Z4010,(R u16 Z779 16)⟩,⟨(R u82 Z1107 82),Z2682,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1394,(R (R Z3122 u123 123) u128 128),Z1394,Z1394⟩⟩,⟨⟨Z486,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3903 u96 96),Z486⟩,⟨(R u82 (R u65 Z859 65) 82),Z2265,Z4056,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1181 u95 95),(R u126 (R u117 Z2781 117) 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u61 Z1466 61),Z3339,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1490,Z3465,(R u65 Z26 65)⟩,⟨Z512,(R u39 Z2019 39),Z3912,Z512⟩,⟨(R u82 Z901 82),Z2270,(R Z4065 u96 96),(R u82 Z901 82)⟩,⟨Z1191,(R u126 Z2799 126),Z1191,Z1191⟩⟩,⟨⟨Z172,(R u16 Z1623 16),Z3635,Z172⟩,⟨Z615,(R u109 Z2091 109),(R Z3940 u79 79),Z615⟩,⟨Z953,(R (R Z2456 u47 47) u64 64),Z4138,Z953⟩,⟨Z1271,(R u61 Z2930 61),Z1271,Z1271⟩⟩,⟨⟨Z282,Z1782,Z3763,Z282⟩,⟨Z705,(R u98 Z2163 98),(R Z3974 u79 79),Z705⟩,⟨Z1051,Z2624,Z1051,Z1051⟩,⟨(R u82 Z1332 82),(R u126 Z3004 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1877 u45 45) u53 53),Z3861,(R Z404 u80 80)⟩,⟨(R u16 Z784 16),Z2250,Z4027,(R u16 Z784 16)⟩,⟨(R u82 Z1120 82),(R u117 Z2729 117),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1424,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z1424,Z1424⟩⟩⟩,⟨⟨⟨Z88,(R Z1498 u125 125),Z3539,Z88⟩,⟨Z542,Z2052,(R Z3919 u79 79),Z542⟩,⟨(R u82 Z909 82),(R u109 Z2317 109),(R Z4072 u96 96),(R u82 Z909 82)⟩,⟨Z1212,(R u127 Z2850 127),Z1212,Z1212⟩⟩,⟨⟨Z185,(R u34 Z1723 34),Z3683,Z185⟩,⟨Z630,(R u109 Z2103 109),Z3954,Z630⟩,⟨Z966,Z2488,Z4155,Z966⟩,⟨Z1280,Z2958,Z1280,Z1280⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1798 u97 97) u103 103),Z3791,(R u39 Z309 39)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z2191 u47 47) u59 59),(R Z3979 u79 79),(R (R Z721 u80 80) u110 110)⟩,⟨(R u117 Z1059 117),(R Z2645 u123 123),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3094 u59 59) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1910 34),Z3881,(R u65 Z440 65)⟩,⟨(R u16 Z789 16),Z2255,Z4034,(R u16 Z789 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u117 Z2745 117),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1440,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z1533 126),Z3572,(R u65 Z117 65)⟩,⟨Z554,Z2056,(R Z3925 u96 96),Z554⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u109 Z2326 109) u110 110) u125 125),(R Z4077 u96 96),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,(R (R Z2884 u55 55) u64 64),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1737 98),Z3706,(R u65 Z227 65)⟩,⟨Z652,(R u34 Z2119 34),(R Z3963 u79 79),Z652⟩,⟨(R u82 Z999 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1288,(R (R Z2964 u123 123) u125 125),Z1288,Z1288⟩⟩,⟨⟨Z332,(R u98 Z1829 98),Z3829,Z332⟩,⟨(R u16 Z729 16),(R Z2217 u123 123),(R Z3988 u96 96),(R u16 Z729 16)⟩,⟨(R u117 Z1069 117),Z2665,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1943 98),Z3900,(R u65 Z450 65)⟩,⟨(R u16 Z794 16),Z2259,Z4047,(R u16 Z794 16)⟩,⟨(R Z1177 u95 95),(R (R u117 Z2751 117) u125 125),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u61 Z1456 61),Z3333,(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z1545 126),Z3613,(R u65 Z127 65)⟩,⟨Z607,(R Z2060 u103 103),Z3934,Z607⟩,⟨Z949,(R u127 (R u109 Z2411 109) 127),Z4121,Z949⟩,⟨Z1262,(R Z2907 u128 128),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z3724,(R u65 Z237 65)⟩,⟨(R u109 Z664 109),(R u98 Z2151 98),(R Z3967 u79 79),(R u109 Z664 109)⟩,⟨(R u82 Z1009 82),Z2594,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2995,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1839 98),Z3849,(R Z400 u80 80)⟩,⟨(R u16 Z780 16),(R Z2222 u123 123),Z4012,(R u16 Z780 16)⟩,⟨(R u82 Z1108 82),Z2691,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1401,(R u63 (R u61 Z3137 61) 63),Z1401,Z1401⟩⟩,⟨⟨Z489,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3904,Z489⟩,⟨(R u82 (R u65 Z862 65) 82),Z2266,Z4058,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,(R u126 (R u117 Z2787 117) 126),Z1182,Z1182⟩,⟨(R u61 Z1467 61),Z3341,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2554812 ok2554812)
