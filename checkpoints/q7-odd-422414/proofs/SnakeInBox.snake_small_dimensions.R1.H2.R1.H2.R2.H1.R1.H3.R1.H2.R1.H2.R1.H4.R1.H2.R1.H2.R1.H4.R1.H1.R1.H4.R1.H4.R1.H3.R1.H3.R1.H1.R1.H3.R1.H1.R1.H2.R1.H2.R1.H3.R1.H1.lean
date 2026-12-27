import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 96768768655502) (lf 1744981) (lf 2040049)) (node (lf 1728691) (lf 101717107957927) (lf 121510666272924) (lf 102264245534736)) (node (lf 3468267126628559306766) (lf 4228309039) (lf 1925227) (lf 15704342563)) (node (lf 7046832169) (lf 5436448843) (lf 8121131123) (lf 16643981398))) (node (node (lf 5033385995) (lf 97318524493969) (lf 65426915254343) (lf 3326245)) (node (lf 12282224791) (lf 3825541145) (lf 51683221176352) (lf 10201096216)) (node (lf 2214846489) (lf 1679561) (lf 129207784521898) (lf 136351119769646)) (node (lf 58827026571307) (lf 44535523139599) (lf 7986896951) (lf 16643981413))) (node (node (lf 43432789794823) (lf 133603213615283) (lf 8120901705) (lf 3342661)) (node (lf 50031738724379) (lf 4501284810151336230938) (lf 1941733) (lf 113260167282716)) (node (lf 88521290514576) (lf 1646665) (lf 7449927759) (lf 119859250413626)) (node (lf 4094009387) (lf 113813011087502) (lf 16712114361) (lf 4094009387))) (node (node (lf 114909770817673) (lf 12685090997) (lf 120960977617050) (lf 3211625)) (node (lf 1286173) (lf 499771) (lf 127558852591782) (lf 10603905054)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 65428794531891) (lf 13825130574)) (node (lf 26941189349415) (lf 132505178595473) (lf 8255152189) (lf 26941189349415)))) (node (node (node (lf 4764852231) (lf 3288719401) (lf 5973385237) (lf 3195139)) (node (lf 117108525703317) (lf 101167352135846) (lf 778319) (lf 119856431841296)) (node (lf 88521357582479) (lf 4094107697) (lf 4501501009324950700106) (lf 100067235512366)) (node (lf 11342766217) (lf 14027432139) (lf 112434528969722038816768052) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 4353854988144777773126) (lf 3244331)) (node (lf 3246879176145877778440) (lf 136901614297269) (lf 106993846205060452603936802) (lf 15369175064)) (node (lf 2214830105) (lf 1876173) (lf 132507057873101) (lf 12214517814)) (node (lf 58827026554891) (lf 61028197556239) (lf 113038991888536552793096246) (lf 133056342933606))) (node (node (lf 96217938927759) (lf 16308953267) (lf 136354006204616) (lf 3162443)) (node (lf 50031738707979) (lf 103916399648923) (lf 57731273482311) (lf 15369207836)) (node (lf 417827) (lf 5436416009) (lf 1974385) (lf 128655343566906)) (node (lf 11879686315) (lf 7583965263) (lf 1121530463204868280) (lf 11879686315))) (node (node (lf 7674638247921714299016) (lf 16443220149) (lf 1810525) (lf 3342703)) (node (lf 121508719763613) (lf 499741) (lf 62129454243913) (lf 126454441230366)) (node (lf 100617059377319) (lf 50033081278475) (lf 4501537042520552914994) (lf 126457662455886)) (node (lf 61026184060967) (lf 1080978823225868432) (lf 67077457805372) (lf 61026184060967)))) (node (node (node (lf 110511187435657) (lf 3288702993) (lf 16443416787) (lf 3326211)) (node (lf 47832447000599) (lf 100617260679318) (lf 6376087583) (lf 131951059927056)) (node (lf 87971601793174) (lf 34088887451680) (lf 130307900334283) (lf 11677646894)) (node (lf 15637815465) (lf 14832771277) (lf 1103514964915290292) (lf 15435874405))) (node (node (lf 17043571204103) (lf 63225878470707) (lf 4353854987594686316566) (lf 3277107)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 128658297356515) (lf 133051108442136)) (node (lf 2214797329) (lf 56630687948871) (lf 1080994217999302828) (lf 126456051843126)) (node (lf 129204361732267) (lf 4058707078566841466894) (lf 66528306077785) (lf 136355146301546))) (node (node (lf 95668115996815) (lf 3825639475) (lf 51133398278171) (lf 3162451)) (node (lf 120407194837147) (lf 103366643826858) (lf 4353927053985891008550) (lf 133051376877596)) (node (lf 1482921) (lf 15638012103) (lf 16175177961) (lf 13825065027)) (node (lf 12685025453) (lf 5436448785) (lf 1007675) (lf 12685025453))) (node (node (lf 1269909) (lf 65424767508531) (lf 6241869853) (lf 3342711)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 136905372803303) (lf 136350046027806)) (node (lf 100067236446375) (lf 120410416455883) (lf 134706483585203) (lf 136353267253326)) (node (lf 4058562945784431853582) (lf 63228026216531) (lf 1007679) (lf 4058562945784431853582)))) (node (node (node (lf 2885787659) (lf 7583703057) (lf 14832803989) (lf 3178789)) (node (lf 47832446984199) (lf 3825655833) (lf 6241853521) (lf 86871619387416)) (node (lf 1318945) (lf 614467) (lf 129758144512202) (lf 126455514972206)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 8121147479) (lf 16107044965))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 8120901719) (lf 3195205)) (node (lf 7969822190145161560200) (lf 1531963) (lf 860261) (lf 95667980976156)) (node (lf 88521357631633) (lf 127007486189767) (lf 7584210991) (lf 136351656640566)) (node (lf 128654538801323) (lf 113813078204559) (lf 545000433883217976) (lf 128654538801323))) (node (node (lf 79724190736521) (lf 7852204085) (lf 4501428942933745811482) (lf 3162467)) (node (lf 12550660251) (lf 1548349) (lf 127008828350631) (lf 100066161770526)) (node (lf 1876149) (lf 14027399305) (lf 16175145137) (lf 15704342595)) (node (lf 15906349229) (lf 132505178595533) (lf 8255266907) (lf 15906349229))) (node (node (lf 1466519) (lf 4353710855362368127014) (lf 761885) (lf 85771570872336)) (node (lf 1302559) (lf 516127) (lf 136904835915945) (lf 13825064995)) (node (lf 3288670247) (lf 119860593524939) (lf 134156727763122) (lf 15435874390)) (node (lf 97318524477583) (lf 14698586323) (lf 909407) (lf 97318524477583))))) (node (node (node (node (lf 1006706695) (lf 96218677297294) (lf 5973385299) (lf 2031856)) (node (lf 945853788618670228) (lf 101717107957911) (lf 121510263619740) (lf 9664225296)) (node (lf 3468267126628559273998) (lf 4228309023) (lf 61030211084387) (lf 16107044899)) (node (lf 7046897705) (lf 6241755211) (lf 7852679253) (lf 14630559834))) (node (node (lf 5033517067) (lf 132503030849705) (lf 65426915254295) (lf 3162407)) (node (lf 100066162573463) (lf 8120639529) (lf 51682952740896) (lf 113259898847256)) (node (lf 2214846481) (lf 1745097) (lf 1941613) (lf 102266795671606)) (node (lf 58827831877675) (lf 61028331806791) (lf 7986798679) (lf 16644874360))) (node (node (lf 43433863536647) (lf 16308936883) (lf 8120901657) (lf 3162439)) (node (lf 32437673615371) (lf 4501284810151336165402) (lf 2007269) (lf 10469687324)) (node (lf 88521156264080) (lf 5436416071) (lf 7449927727) (lf 12483076154)) (node (lf 3020251149) (lf 1712209) (lf 136905641238713) (lf 3020251149))) (node (node (lf 114910844690577) (lf 12416622741) (lf 120960977551514) (lf 3309929)) (node (lf 3394471143134332141588) (lf 4094124061) (lf 127008761233574) (lf 119857371365406)) (node (lf 56628540203047) (lf 1663051) (lf 65428660183091) (lf 119860592590926)) (node (lf 26941189349391) (lf 132505178579089) (lf 67077994807388) (lf 26941189349391)))) (node (node (node (lf 2617434119) (lf 3288719377) (lf 6241820693) (lf 3227907)) (node (lf 1237015) (lf 101167352135830) (lf 778271) (lf 15369109520)) (node (lf 87421577519247) (lf 4094107681) (lf 4501501009324950700074) (lf 102266258800686)) (node (lf 15637749927) (lf 14832738507) (lf 136905641320661) (lf 131956025983066))) (node (node (lf 112161730035853) (lf 1080961228892078224) (lf 3468384250458863616022) (lf 3326251)) (node (lf 101715094462613) (lf 101717107875993) (lf 106994141352965631956762658) (lf 126454038577176)) (node (lf 2214830097) (lf 125358554317000) (lf 132507057873069) (lf 119858981978166)) (node (lf 90067113590792198824411146) (lf 61028197523471) (lf 2039929) (lf 136354877866086))) (node (node (lf 113810124972175) (lf 16308986035) (lf 119311240331416) (lf 3195211)) (node (lf 10404369013426366930954) (lf 103916399583387) (lf 4353927054535982596166) (lf 126454307012636)) (node (lf 811043) (lf 3837319128084159971336) (lf 62129856946225) (lf 131953878499386)) (node (lf 12684992683) (lf 5436465169) (lf 1007731) (lf 12684992683))) (node (node (lf 7674638256168252850316) (lf 9002857885867424759956) (lf 6241869909) (lf 3309941)) (node (lf 121508719730837) (lf 103916399665309) (lf 66527500755017) (lf 128653464518686)) (node (lf 127005338443943) (lf 58829979607051) (lf 4501537041969656250418) (lf 128656685744206)) (node (lf 61026184060943) (lf 1728595) (lf 1007735) (lf 61026184060943)))) (node (node (node (lf 109961364504713) (lf 7583703085) (lf 14832836821) (lf 3350935)) (node (lf 30238650327047) (lf 1515577) (lf 6376054863) (lf 133050571571216)) (node (lf 87971601793166) (lf 34088887386144) (lf 130307900334251) (lf 119858445107246)) (node (lf 12416524425) (lf 15906513101) (lf 1117027413064843444) (lf 15436914790))) (node (node (lf 25840603766799) (lf 11289668611578937106466) (lf 1777753) (lf 3309875)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 133056343867619) (lf 136349643374616)) (node (lf 270361) (lf 47834057990151) (lf 7584211051) (lf 128655075131446)) (node (lf 129205167038635) (lf 4058707078016750108686) (lf 66528305946681) (lf 133057014022256))) (node (node (lf 113260302041231) (lf 7852171315) (lf 51133398212635) (lf 3277139)) (node (lf 12550643867) (lf 103366643826842) (lf 128108608643271) (lf 136349911810076)) (node (lf 1876137) (lf 13490512009) (lf 16175177937) (lf 704579)) (node (lf 11879686285) (lf 7583965257) (lf 8255332459) (lf 11879686285))) (node (node (lf 1466517) (lf 31339772698647) (lf 6241869853) (lf 3187075)) (node (lf 8117414157133615939732) (lf 516155) (lf 132506789404873) (lf 11677319203)) (node (lf 126455515512999) (lf 129206509478091) (lf 133605898215603) (lf 14630469718)) (node (lf 4058562945784431820814) (lf 12470404365078758056002) (lf 974959) (lf 4058562945784431820814)))) (node (node (node (lf 1812062219) (lf 91882494582086001678942224) (lf 16443416725) (lf 3195173)) (node (lf 10671562903) (lf 8120639543) (lf 6241853473) (lf 95667712540696)) (node (lf 2214846493) (lf 680003) (lf 129758144512170) (lf 128654538260526)) (node (lf 1400875) (lf 1695823) (lf 8121147447) (lf 16108003440))) (node (node (lf 43432789794827) (lf 12282405043) (lf 5973401625) (lf 3227973)) (node (lf 1269787) (lf 33539064422427) (lf 958565) (lf 100066027552796)) (node (lf 88521357598865) (lf 13826064583) (lf 7449960551) (lf 12482797626)) (node (lf 128655344107691) (lf 114363102478534) (lf 545000433077911608) (lf 128655344107691))) (node (node (lf 114908697059469) (lf 12416622771) (lf 4501428942383386017818) (lf 3228003)) (node (lf 14698143899) (lf 4094124085) (lf 127558852821190) (lf 102265185058846)) (node (lf 125356406571176) (lf 15638143177) (lf 1085497268139327664) (lf 16107044931)) (node (lf 15906218125) (lf 114912858316945) (lf 8255266875) (lf 15906218125))) (node (node (lf 1728663) (lf 4353710855362368126998) (lf 121510733455517) (lf 86871082516496)) (node (lf 52229017165851) (lf 4228341815) (lf 132506789159081) (lf 704547)) (node (lf 3825541159) (lf 128656686547147) (lf 1099011914909499570) (lf 15704342614)) (node (lf 96218744414351) (lf 16309199059) (lf 909375) (lf 96218744414351))))) (node (node (node (node (lf 1543626759) (lf 1450033) (lf 6241820755) (lf 3162371)) (node (lf 10537345173) (lf 101717107859607) (lf 778331) (lf 113259361976336)) (node (lf 3468267126078467915790) (lf 4228243487) (lf 61030211084363) (lf 16241279011)) (node (lf 11879653543) (lf 6241787981) (lf 8121131093) (lf 15369715802))) (node (node (lf 42333143965709) (lf 132503030849681) (lf 65426781003799) (lf 3260711)) (node (lf 1253401) (lf 8120639513) (lf 1859683) (lf 10201251864)) (node (lf 2214846481) (lf 1876169) (lf 7584194667) (lf 12214362166)) (node (lf 32438747488267) (lf 44535523106831) (lf 7986798647) (lf 128658296356966))) (node (node (lf 43433863667727) (lf 12550856883) (lf 136903762026649) (lf 3211591)) (node (lf 50029859659787) (lf 4501284809600976371738) (lf 1892455) (lf 119857237147676)) (node (lf 319523) (lf 5973286983) (lf 7449731119) (lf 15369453626)) (node (lf 3288702989) (lf 5436465229) (lf 16712016089) (lf 3288702989))) (node (node (lf 6493974569610265067656) (lf 16443187381) (lf 990912328639266970) (lf 3211631)) (node (lf 3394471143134332141580) (lf 499765) (lf 1908841) (lf 10604027934)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 4501537042520553046098) (lf 13825253454)) (node (lf 61026184060971) (lf 132505178546321) (lf 67077994807356) (lf 61026184060971)))) (node (node (node (lf 4764917767) (lf 7583703087) (lf 14564368595) (lf 3260675)) (node (lf 30238650343447) (lf 828762948696850582) (lf 6376087639) (lf 126453501706256)) (node (lf 720663361889681550) (lf 3825606689) (lf 4501501009324950503466) (lf 11677491246)) (node (lf 12416589993) (lf 15906480331) (lf 136905641320629) (lf 133055537627226))) (node (node (lf 1171471) (lf 1466419) (lf 4353854988144777773078) (lf 3211569)) (node (lf 119307817394327) (lf 136901614297257) (lf 106994141370980030466244642) (lf 128653061865496)) (node (lf 270365) (lf 1630279) (lf 130307900154029) (lf 12214640694)) (node (lf 90068884478223274941366282) (lf 4058707078566841499718) (lf 66528440393785) (lf 131957099724906))) (node (node (lf 113811198713999) (lf 1089973376620331187) (lf 136354006106264) (lf 3244363)) (node (lf 10671595675) (lf 102816351084699) (lf 4353927054535982596134) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 62129856716849) (lf 133053390143546)) (node (lf 11611234445) (lf 62127843434513) (lf 1007723) (lf 11611234445))) (node (node (lf 7674638256168252850312) (lf 1499191) (lf 6241869901) (lf 3342709)) (node (lf 121508719730829) (lf 103916399599773) (lf 66527500754985) (lf 131951999451166)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 134706483716307) (lf 131955220676686)) (node (lf 61026049777679) (lf 50033618231379) (lf 1007727) (lf 61026049777679)))) (node (node (node (lf 109962438246537) (lf 3288670225) (lf 16443449557) (lf 3293455)) (node (lf 47830836371463) (lf 3825655861) (lf 6376054815) (lf 136349106503696)) (node (lf 87971601760398) (lf 34088618950688) (lf 130307900137643) (lf 11677769774)) (node (lf 15637881001) (lf 14027432077) (lf 8121147507) (lf 15704342629))) (node (node (lf 43432789811215) (lf 11289920813158069854242) (lf 5973401685) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1116994424628740264) (lf 133056612303075) (lf 86871887822876)) (node (lf 270353) (lf 56630687883271) (lf 7584211047) (lf 131953610063926)) (node (lf 129205167055019) (lf 114912858300615) (lf 545000433883349080) (lf 136355548954736))) (node (node (lf 113261375783055) (lf 4094107701) (lf 4501428942933745877066) (lf 3342675)) (node (lf 14698127515) (lf 103366643761306) (lf 128108608643239) (lf 10603487262)) (node (lf 1482925) (lf 14564335817) (lf 16175177905) (lf 14630469699)) (node (lf 15906250925) (lf 5436416017) (lf 8255332443) (lf 15906250925))) (node (node (lf 1728661) (lf 65424767508519) (lf 761941) (lf 3219847)) (node (lf 8117414157133615939724) (lf 516151) (lf 132506789404841) (lf 12214255651)) (node (lf 126456052383911) (lf 129207314784459) (lf 134156727894226) (lf 827478)) (node (lf 4058562945234340462606) (lf 12470512453668838203458) (lf 974943) (lf 4058562945234340462606)))) (node (node (node (lf 5033287691) (lf 97318524526737) (lf 9003002018649834406036) (lf 3227941)) (node (lf 12282175639) (lf 66524279136281) (lf 51683221241936) (lf 100065759117336)) (node (lf 2214846493) (lf 811075) (lf 1062978719843958954) (lf 131953073193006)) (node (lf 32438747504683) (lf 44535523139655) (lf 7986896999) (lf 16241279077))) (node (node (lf 43433863536651) (lf 133602945179827) (lf 66526426882073) (lf 3260741)) (node (lf 32437673631771) (lf 67624059232299) (lf 1876195) (lf 102265050841116)) (node (lf 88521223381137) (lf 15436677319) (lf 7449960527) (lf 113262180548666)) (node (lf 1417261) (lf 114363102478478) (lf 16712114409) (lf 1417261))) (node (node (lf 88520417992841) (lf 12685058227) (lf 121510733439179) (lf 3309923)) (node (lf 120409073901723) (lf 4094124077) (lf 127558852821158) (lf 10603749406)) (node (lf 1368103) (lf 14564270217) (lf 1990771) (lf 16241279043)) (node (lf 8707709976289488486540) (lf 132505178595529) (lf 8255135803) (lf 8707709976289488486540))) (node (node (lf 1466523) (lf 4353710855362368028694) (lf 121510733389981) (lf 95667175669776)) (node (lf 17044242358287) (lf 4228341807) (lf 9150634525732254580904) (lf 14630469667)) (node (lf 2751782921) (lf 128657491853515) (lf 133605831098546) (lf 16107044950)) (node (lf 96768768688294) (lf 16309248211) (lf 778303) (lf 96768768688294))))) (node (node (node (node (lf 2617368583) (lf 3288719405) (lf 6241853525) (lf 3187075)) (node (lf 99516339658901) (lf 828762948696850582) (lf 778327) (lf 9664380944)) (node (lf 88521357615247) (lf 4228358201) (lf 59930565173323) (lf 16643981347)) (node (lf 12416524455) (lf 5436448781) (lf 8121131061) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 65426780905495) (lf 3162411)) (node (lf 3246879176145877778452) (lf 101717107974297) (lf 63229100089443) (lf 119856968712216)) (node (lf 270367) (lf 1745101) (lf 7315742765) (lf 113261912113206)) (node (lf 58827831894059) (lf 61028331806735) (lf 7986667575) (lf 131956831289446))) (node (node (lf 81604190059559036492267526) (lf 133603213631667) (lf 136903761928345) (lf 3342663)) (node (lf 50031738740763) (lf 103916399648939) (lf 61029942616163) (lf 10469810204)) (node (lf 352291) (lf 5973352521) (lf 110620845065368920025317422) (lf 126456320278586)) (node (lf 7315267629) (lf 5436465225) (lf 16712016057) (lf 7315267629))) (node (node (lf 7674566190327676371080) (lf 12685058197) (lf 120410617757850) (lf 3285391)) (node (lf 103914654638221) (lf 499757) (lf 66528037642343) (lf 15369224222)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 4501537042520553046066) (lf 15369617486)) (node (lf 26941189316623) (lf 941365585509941392) (lf 67077994676284) (lf 26941189316623)))) (node (node (node (lf 92919001391241) (lf 62125695688721) (lf 14832804051) (lf 3293443)) (node (lf 47830836387863) (lf 101167352037526) (lf 6376087631) (lf 128652524994576)) (node (lf 720663361889681550) (lf 34088887451696) (lf 4501501008774590709802) (lf 113261375242286)) (node (lf 11879653513) (lf 13758980237) (lf 134706483601589) (lf 136354072559706))) (node (node (lf 17043571204107) (lf 63225878454323) (lf 4353854988144777674774) (lf 3162419)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 133606435250403) (lf 131951596797976)) (node (lf 2214797329) (lf 47834058006599) (lf 1067481769849749676) (lf 15369420854)) (node (lf 102816082665643) (lf 4058707078566841499662) (lf 66528440164409) (lf 133056611369066))) (node (node (lf 113811198828687) (lf 1482805) (lf 1794139) (lf 3342667)) (node (lf 102815008792731) (lf 846779546229620890) (lf 4353927054535982366758) (lf 131951865233436)) (node (lf 1417385) (lf 14564270279) (lf 62129722499121) (lf 136351925076026)) (node (lf 15906218155) (lf 7583965261) (lf 1007707) (lf 15906218155))) (node (node (lf 7674638256168252833928) (lf 31339772796951) (lf 761947) (lf 3252619)) (node (lf 6936696433977169445004) (lf 103916332548268) (lf 108807456308923179341512744) (lf 133051511095326)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 134706483716275) (lf 133054732320846)) (node (lf 4058562945784431853606) (lf 63227757764691) (lf 1007711) (lf 4058562945784431853606)))) (node (node (node (lf 109962438312073) (lf 7583703081) (lf 16443482325) (lf 3244315)) (node (lf 47832447049751) (lf 3825655849) (lf 6375989279) (lf 85772107743256)) (node (lf 87421510402190) (lf 581699) (lf 129207851638955) (lf 15369355310)) (node (lf 15637749897) (lf 15906611405) (lf 8121147495) (lf 15705350250))) (node (node (lf 43433863553039) (lf 11289920815357093109794) (lf 5973401673) (lf 3178821)) (node (lf 7969822190145161576584) (lf 1116994424494424216) (lf 827491) (lf 10469269532)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 7584211023) (lf 133053121708086)) (node (lf 102266259734699) (lf 114912858300559) (lf 545000433883349048) (lf 136355683172466))) (node (node (lf 1187857) (lf 3825639445) (lf 4501428942933745877018) (lf 3318163)) (node (lf 120409073885339) (lf 102816283967642) (lf 128108608413863) (lf 95668115193886)) (node (lf 1876141) (lf 15638077641) (lf 16175145169) (lf 15435874371)) (node (lf 12684992653) (lf 7583965201) (lf 8255332411) (lf 12684992653))) (node (node (lf 1269911) (lf 65424633258023) (lf 761933) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 516143) (lf 136904835915977) (lf 12482723875)) (node (lf 1384489) (lf 129207314800843) (lf 134156727894194) (lf 1876054)) (node (lf 97318524510375) (lf 133605361361107) (lf 974911) (lf 97318524510375)))) (node (node (node (lf 2885902347) (lf 132503030849709) (lf 48934106587159) (lf 3309861)) (node (lf 100615985504407) (lf 8120639541) (lf 51683221241888) (lf 102264782405656)) (node (lf 2214846489) (lf 11953940565911115726914) (lf 129758144315562) (lf 133052584837166)) (node (lf 25841543503883) (lf 61028331806795) (lf 7986896983) (lf 16242221170))) (node (node (lf 25840603750407) (lf 12550840499) (lf 8120901717) (lf 3293509)) (node (lf 50029859676187) (lf 4501284810151336230954) (lf 1908965) (lf 10469531676)) (node (lf 88521290514584) (lf 15436726471) (lf 7449960495) (lf 12482953274)) (node (lf 3288703019) (lf 114363102445710) (lf 16712114393) (lf 3288703019))) (node (node (lf 97316511015049) (lf 16443154611) (lf 120960977617098) (lf 3342691)) (node (lf 14698373275) (lf 4094124061) (lf 1044962122311188646) (lf 113260301500446)) (node (lf 30239724216359) (lf 15638012041) (lf 65428794531939) (lf 16643981379)) (node (lf 1433647) (lf 114912858284177) (lf 8255348797) (lf 1433647))) (node (node (lf 1728667) (lf 4353710854812276670486) (lf 121510666338508) (lf 100065222246416)) (node (lf 3468267126628559306774) (lf 4228341791) (lf 9150666052578913616040) (lf 15435874339)) (node (lf 3825606697) (lf 1679437) (lf 2007157) (lf 16241279062)) (node (lf 96768768688270) (lf 133055538430163) (lf 549504033107984446) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee610c820d0cf9 0xeb23ddc5370759 0xf2429b87bd8912 0x14d429b87688f7f) (w 0x1f0e1aa832a8f83 0xef23e2c3c30779 0x1c623e3c3c1069a 0x1c723e4c7a70a72)) (q (w 0x1f263e485350a86 0x13423e5c20b0629 0x31c07f47cd82c6 0x49c3e8c2f90f9f) (w 0x1e3c378874f090a 0x1f5603b82d28fa7 0x1343ebc3db0779 0x1f6e14d85b68fb3))) (q (q (w 0x1c223eec4af09b5 0xc523efc2f705ea 0x122c25147e1854a 0xbe408147e3824e) (w 0x1bb41eb867a8fcb 0x1fa60c3828a8fcf 0x17fa3f5c24902e1 0xa6c13c47ed8a6a)) (q (w 0xddc22f47ef85ea 0x1fce149828a8fe3 0x1f0a3fac18b09fd 0xcaa3fbc3bf0712) (w 0xa2a3fcc3db07be 0x10a23fdc09d0492 0x6d410147fd865a 0x20060b181ee8fff)))) (q (q (q (w 0x128a401c2470515 0x66c0f748058786 0x202612382d0900f 0x1b3a405c20d0629) (w 0x1f3a406c78b08e2 0x1f3e2438127012e 0xefa407c2df0d9d 0x1dc0894811865a)) (q (w 0x10e42dc4813822a 0x92c06c82d2902b 0x1b5c0da86da902f 0x206e14985b89033) (w 0x1d0240ec08b0515 0x1c8a40fc5d90bb6 0x1de2410c2f305ea 0x1e9a411c5970b32))) (q (q (w 0x1dca412c5330a76 0x1e02413c485090e 0x20a641187ab0b46 0x402415c0db08c1) (w 0x20be093882d818e 0xbcc385804f0db5 0x1c42418c2f705f2 0x1ce2419c7210b32)) (q (w 0x1ca241ac5990b4e 0x20d641a87810b36 0x1cc23fbc7f70781 0x1eaa41bc5970b36) (w 0x20de41b87390b4a 0x5b427081950511 0x121424586e29073 0x20f60d381f09077))))) (q (q (q (q (w 0x20fe17b82f30e15 0x1d3c420c4390945 0x19cc31748438e7e 0x18be0a682350c32) (w 0x21161a884d709f9 0x164a423c2e1061d 0x8340f7484984ca 0x213604681029097)) (q (w 0xc42427c3030242 0x214e093885185c2 0x1b1436083770d99 0x215e0b784dc90ab) (w 0x2166088809f0e51 0x1c9a42dc04f0225 0xc4a42ec709009e 0xbec36d485f85e6))) (q (q (w 0x218e2e7874090c3 0x219606980d50e81 0x188418f86130c81 0x1d84027871090cf) (w 0x121c3884869890e 0x1b7c24a876090d7 0x125c24986e090db 0x8b4160486d90da)) (q (w 0x1dc42cd872690df 0x1b642d386e090e3 0x1ca414d878090e7 0x21de0b7829090eb) (w 0x1ca443cc4390e71 0x21f602781fe90f7 0x56a43fc5cb0bcd 0x18dc18f48818eee)))) (q (q (q (w 0x1cfc2cc874e9107 0x1b842cc86f0910b 0x1b642cd86f0910f 0x1bb429b86de9113) (w 0x53430986209117 0xc7c12b86410c27 0xb5403e82d084af 0x1b62446c1af0c43)) (q (w 0x26c088488f85ea 0x15da449c0d91123 0x225e25e88958986 0x1cfa44cc0dd022d) (w 0xbd442e489b890e 0x6d428f489d85ee 0x22860278116913f 0x442451c4af0a35))) (q (q (w 0x121c25048a581b6 0x22a6257857c914f 0x1382455c3f108ad 0xefa456c16b09ea) (w 0x17743c448af80a2 0x1baa40fc81f0e92 0x1382458c6ed0a66 0x5bc10148b382de)) (q (w 0x1ba42a086de916b 0x1b7c29e86ea916f 0x22ee2e585fe9173 0x1b3245ec2e90d71) (w 0xbdc36b48bf85d2 0x15043bc48c185f2 0x122c37048c38ec2 0x129c37548c5890e)))))) (q (q (q (q (q (w 0x130c2ba48c78dde 0xc140f948c9897a 0x6c4296851c9197 0x14d43d6451d86e6) (w 0x16743bf48cd8a76 0x91414548cf8b46 0x1c72469c09d11a3 0x1c6a46ac7ad0a7e)) (q (w 0x235646a85390a66 0x235e38884390e41 0x23660e581d90a3d 0xc4246dc5810b71) (w 0x17f43e548dd85d2 0x238621e85b891bf 0x142a471c2310581 0x4dc08848e58a4a))) (q (q (w 0x1cac0b1878691cf 0x23ae1f5856491d3 0x442476c22d0acd 0xf0c1df48ef819a) (w 0x14be260852e91e3 0x23ce12d826105a5 0x181247ac1a703e9 0x430c88f78ce6)) (q (w 0x6840d488f9829a 0x6a62c086f08343 0x134247dc2d905a5 0xd7400a48fd82ba) (w 0x240614d87b091ff 0x2481c2e310fd 0xcf2302c6070c0a 0x14942f44607869a)))) (q (q (q (w 0x241e2c085e6920b 0x9f2484c29d04f9 0x181c1de490b8532 0x66c16146078782) (w 0x7240dd490d83fe 0x244643a8310921f 0xc4a489c40f0905 0x8b413d4915840a)) (q (w 0x246616c8310922f 0x1aca48dc2050629 0x143a48ec2990536 0x69c390491f894e) (w 0xa6c38449218e9e 0x249624487269247 0x16e2493c0dd08c1 0xf741954929853a))) (q (q (w 0x24b623485e29257 0x12ca497c08b022d 0xddc1e044b3897a 0x24ce24387609263) (w 0x24d6244882706ee 0x80a49bc29b0629 0xc4249cc15d0336 0x6d40ff493b85be)) (q (w 0x9e61188278927b 0x15aa49fc02d03e1 0x250e3bf89418462 0x24ca4a2c0db08cd) (w 0x1ec08849338912 0x2526046827a928f 0x11824a5c48b0dad 0x7440ff494d81be))))) (q (q (q (q (w 0x6140ff494f8396 0x23ae475846092a3 0x19424a9c2d90625 0x255631b86518ce6) (w 0x9ea324c6730c91 0x36c3c749578122 0x256e1bb846692b3 0x25761a983510331)) (q (w 0x257e38e820b0d21 0x257a4b0c1df041a 0x15fc2db47b98f72 0x258e03f846292bf) (w 0x99415b496588be 0x1fa63f4817292cf 0xef24b4c4130655 0x36c08b496b809e))) (q (q (w 0x25be0aa822a92db 0xada4b8c22d0521 0xe2c2304973829e 0x25de29185e292eb) (w 0x119a4bcc2310ad1 0x5c426e497b80f6 0x25fe02783c092fb 0xa424c0c18702e5)) (q (w 0x44403e89838fd2 0x15fc2dc49858142 0x23dc31b49878af2 0x164a47bc31f0002) (w 0x91c148498984d2 0x263610781f29317 0x5324c7c24705ad 0x15fc2f3486790ce)))) (q (q (q (w 0x1c3c24987109323 0x1dcc06086c29327 0x1c442468712932b 0x266623985e8932f) (w 0xcea258c4bd0961 0xf5c251499b869e 0x267e20b8574933b 0x217a4d0c3f708c2)) (q (w 0xddc1dd49a385be 0x17bc21d849e934b 0x26a6019867e934f 0x3fa4bac97508cd) (w 0x15f24d5c495011e 0x136425949ad848e 0x26c611d828a935f 0x17fa4d9c5950bfd))) (q (q (w 0xda447b49b5890a 0xd34270436586ca 0xdec22f436986ae 0x26e606e82d2936f) (w 0xb5a4ddc7df0bfd 0x37423389bd8a2e 0x14dc1e483ae937f 0x14cc29285089383)) (q (w 0x108c24f45098b9a 0x271606384589387 0x11624e3c3ed11ed 0x27262ec8367017e) (w 0xc2e24f830b0b71 0xb424e5c3670a1d 0x4024e6c25f04d2 0x2f407f49cf806a))))))) (q (q (q (q (q (q (w 0x4e440949d185fe 0x173c237845893a7 0x25464a8820293ab 0x14ac28d81c90ab5) (w 0x27660c9801493af 0xdb430886350c9d 0x165c2ff49db8002 0x277e09d811493bb)) (q (w 0x15da4f0c09b0096 0x34408949e3848e 0x279e048842e93cb 0x10ba086c13b0219) (w 0xf2c1d749e98116 0x27b61e183ac93d7 0x10ba4f7c0350fc9 0x4844d549f1812e))) (q (q (w 0x27d6238849e93e7 0x27de181809701fd 0x27e60b684f509b9 0x127a4fdc3c70945) (w 0x11bc24f49fd8886 0x28061e584a293ff 0x19f2501c469093d 0x6140b94a058796)) (q (w 0x282608e86b8940f 0x11cc16c80f70d71 0x178a505c5e30bca 0x11e424f4a0d88de) (w 0x28462a085fe941f 0x2832509c0bb1355 0xc7a50ac5cf0afe 0x17442ff46418c82)))) (q (q (q (w 0x35c50480fe942f 0x27c436b4a098176 0x286e09389fe9433 0x173c2bf85231419) (w 0x25261818948943b 0xb8450fc1330621 0x288e1e184a09443 0x1b5c04b81270205)) (q (w 0x18041f4804b1182 0x1c243888327005a 0xf042c585790492 0x1272512c33d0776) (w 0x49424f4a2788de 0x235c1e18a269453 0x265c512833d0776 0x123c4dd4a258e26))) (q (q (w 0x17fa515c5410b9e 0x4640884a2d8b9e 0x28ae2d18a2a945f 0x28c6123883f0bfd) (w 0x28542bc85cf1456 0x148c24785a30a82 0x12942654a2b8e22 0x2894515870e9467)) (q (w 0x15e2512c7190e26 0x117c515c41700fa 0x15d2512ca2508ce 0x28763898511143a) (w 0x1182505c5cf1415 0x105c50e8a3580fa 0x289428885750afa 0x44408c849e943b))))) (q (q (q (q (w 0xb8c06082c0944b 0x28e6099849e946f 0x235a51dc3c30939 0x4b424f4a3d8c02) (w 0x290650b870a947f 0x1c2a521c1270621 0x1fac26e4a4585a2 0x148c50a87128fd7)) (q (w 0x291e50e84af0aea 0x15f4523807d1341 0x178a50eca1d095e 0x1f244dd4a478afe) (w 0x292638c87090b4a 0x292e33e804b0dad 0x2922526c33d0775 0x293e24285cf0492))) (q (q (w 0x148c5278a470af1 0xcac23785cf0a52 0x6da523c717143a 0x5cc1444a4f8496) (w 0xa240a8817294a3 0x291c22f871294a7 0x28741958397071a 0xf2424e4a478e2e)) (q (w 0x148252bc8d714ab 0x291c257857d149e 0x2874195838d0a5a 0xb8415f4a1d8e2e) (w 0x66c52cc2f3148f 0x15cc12385210e16 0x291252dca1d045a 0x144c2f482d905c2)))) (q (q (q (w 0x292452d8a150aee 0x121429185cf08de 0x29161988428942b 0x292623784851475) (w 0x29245268a450e1d 0x1c442d1860111ae 0x1c6450e83eb142a 0x91c41f4a15890a)) (q (w 0x296e24284549493 0xe3452ec3fb0655 0x285650a8a1d0e2e 0x285452fc3fd0e25) (w 0x121c4dd4a15943a 0x1c4438c85a30f92 0x1c2c06e86d694c3 0x299624885fe94c7))) (q (q (w 0xc7c32c86730c6d 0x299e1b184548c6f 0xa2a534c8d7093d 0x5b426e4a6b80f6) (w 0xc7a537c4f914db 0x28c44dd463b8c76 0x28c619d84da9377 0x1fd626d87f509c5)) (q (w 0x1d42bb857f1415 0xe5c1cc807f0102 0x287429187170656 0x28741fd8a15095e) (w 0x296a505ca1d14be 0x128a50ac5cf08de 0x12145164a1d8266 0xbec1818a6294bf)))))) (q (q (q (q (q (w 0xf24243849c85f7 0x29862e78a6094c7 0x37436b80971411 0xbec2ff85d10e16) (w 0x121c530871312ea 0x168c3e487170656 0xbee38487190e22 0x17fa504c3731499)) (q (w 0x4d44534a618f92 0x29341e183db0cfa 0xa2a1edc71106e6 0x1a6c157809f1492) (w 0x17fc4608a630876 0x1c743e483db0e1e 0x1c4424387190b46 0x20fa1edc5cf08de))) (q (q (w 0x25d4531c8c101ba 0x1c2a538c7170656 0x29c42ff85d101be 0x121c38c85a30f92) (w 0x1c5c19589750e22 0x1c5c19583db0e26 0x8f42bc42fb85f6 0x18fc18f43db8b1a)) (q (w 0x29962e78a648c7f 0x15d42be825f0b25 0xdcc51d8a4c94e3 0x235c2378a550e1e) (w 0x1c741958711091a 0x295a51dc71705f6 0xe44526870f1326 0x1c4c1ba845f08d2)))) (q (q (q (w 0x1c7438b832b1476 0x294c2c942fb85f6 0x28ee12385791092 0x292a52bc60105f5) (w 0x2932525c127026a 0x1c5c195837307b2 0x15044da4a7385f6 0x1f7c51d883e936b)) (q (w 0x173c539870f136a 0x295c38c87210b2e 0x11bc2504a3b8e2e 0x25564aa831e94af) (w 0x4b4526899314d1 0x11a423e83910d72 0x1c4c300837508be 0x1c5c19582fb1476))) (q (q (w 0x28ee52487de85f7 0x18043e485cf1375 0x1c442d1844f132e 0xbec2c585790e32) (w 0x119c1668a40932f 0xcc43df49bb8a3e 0xd8c1bb870f1483 0x162c2bc8a3b1376)) (q (w 0x1f2438884870b46 0x265c38986010e3a 0x265e17d87191416 0x11624e2c5dd1389) (w 0x1072524c5dd0182 0x28ec4da4a4d8112 0x173c38c87210b2e 0x29a603c8110936b))))) (q (q (q (q (w 0xafa539c127093d 0x29de28f8a758336 0x1a6c04d80cd1449 0x924384892312ae) (w 0x1c4438c85970902 0x27fa240ca3b045a 0x289635c8957825a 0x22434d813313fd)) (q (w 0x1b5c240841d144a 0xc9c23788d71436 0x113c4cb872105f6 0xde428c441d8af2) (w 0x16e412489228903 0x29e62bf8597144b 0x1a6c04f8a1b0dad 0xa4c49182a50516))) (q (q (w 0x15fc46b8a790b72 0x265c3908597083a 0x4d44ff441d8e32 0x286c36b89e10cfa) (w 0x10cc4da870f089a 0xbec20e84150af2 0x92c385441d932e 0x165c2a085ff0ba2)) (q (w 0xb3453b870a889b 0x26ec23388bd0bda 0x1fc41bb847b0a3e 0x8b451d844d0e1e) (w 0x165c17d8a0b0af2 0x1c4c38c89970e42 0x20142ad4923883a 0x53c0e8812709fa)))) (q (q (q (w 0x26fc06b82f10dae 0x174428b870b05a2 0x1c5c22685ff0afa 0x265c39085971416) (w 0x1c4c53187190a82 0x235c3df871d083a 0x1fc41b1870f0662 0x163c20b845f08c2)) (q (w 0x1c644cb82fb1246 0xbee388841d0e26 0x121438983771289 0xbee17d89931296) (w 0xf0220ec22d057d 0x72c0db444d8a2e 0x235c51244fd858e 0x15d42bf857d1066))) (q (q (w 0x12bc2ba858b0e42 0xcb43df480585f6 0x1c7438b87f51247 0x16f4518494b8e1e) (w 0x29c24a5c5751296 0xcac1b9894b0c02 0x14641b18717100a 0xbee50582fb095e)) (q (w 0xc52402c2a50621 0x130c2c8494b8532 0x211625f88448b23 0x164a424c4c31091) (w 0x12fc27f45938986 0x14c6260853089ff 0x6b24c4c4171311 0x12e427741ad828e)))))))) (q (q (q (q (q (q (q (w 0xdbe18c836e89df 0x16221b6c31906d9 0x52411b45898976 0x8d60a48234846f) (w 0x592119c1490465 0xc6c1fa4165828a 0xfce18d83f287eb 0x59a0d5c1470355)) (q (w 0xc5c19b4167828a 0x12ae0a584aa866f 0x12b2254c14b0951 0x122c42744ad8296) (w 0x21a643488c4909f 0x27523e8c4910fa1 0xbcc4234993890a 0x265e24389c2908f))) (q (q (w 0x18ba417c48b105d 0xc0c3e7462f8292 0x26d618c89da8f9f 0x682429c2f910a5) (w 0xc0c13d41a1828e 0x26fe243842e9377 0x128a1b2c31906c9 0x125c4e749c38912)) (q (w 0x275624289fe939f 0x3fa4e3c31b138d 0x14d426549db8916 0x278624284568997) (w 0x279a4f8c5a713e1 0x169c2ff49e78876 0x28861798a209437 0x2307c60f0001)))) (q (q (q (w 0x182400046118c22 0x182e30580008c13 0x532000c60d0001 0x186c0a6460d8c32) (w 0x186e30e814c8c33 0xc7a0a6c61f0299 0x18f418f461d8c72 0x187e3328546863f)) (q (w 0x16a22a3c6690a8d 0x19cc32c45a98ce2 0x18f633986428c73 0x189a311c6730c45) (w 0x19d432546278ce6 0x182633a86088c87 0x187230cc6750c31 0x19bc32d461d8cea))) (q (q (w 0x182e337860a8c97 0x18ea30dc66f0c35 0x199c312463b8cde 0x633380008c4b) (w 0x185218fc667063d 0x195c30746158cae 0x18fe32b863e8c1f 0x1842315c6350c55)) (q (w 0xc7425546118c6a 0x12a618e84a88957 0x12aa256c31d0959 0x12dc25444ab896e) (w 0x12b625b84ac8953 0x211225ac4bd0969 0x130c4c446358316 0x196624488688caf))))) (q (q (q (q (w 0x27da32dc59b0fdd 0xbfc4174665892a 0x19a624489c08ccf 0x273a337c4911389) (w 0x12544f84671824a 0x19d62d389e68ce7 0xa423f7c89b1085 0xcb41dd482f9302)) (q (w 0x211629d85fe9087 0x219a434c5d90bfd 0x260a433c4eb09da 0x72c0dc498980f6) (w 0x1fc4e0c2d705a6 0x279e170885e939f 0x10b2319c60f0c65 0x2fc33249f18122))) (q (q (w 0x28ee2e685fe944b 0x15f24cfc40f133d 0x26ea531c5770822 0x14f443449bb812e) (w 0x29de46a85fe90d3 0x17fa53cc37d0775 0x12942844a7b9066 0x29fe173861294fb)) (q (w 0x266245ec8bd0625 0x11cc4e4499985c6 0x1ff61f587fc9393 0x402540c3eb0af1) (w 0x2841454a83805a 0xa22543c249150b 0x25c0814a8989aa 0x2a3606084569517)))) (q (q (q (w 0x11cc547c2e90bcd 0x442548c5810baa 0x73c2984a938142 0x146454bc521152b) (w 0x2a6e29b85fe9533 0x236a54ec22d1039 0xfc45224a9f8b2a 0x2a861fc8460948b)) (q (w 0x10a2551c37708c5 0x174c2ff4aa587d6 0x2aa62e589b2954f 0x2d2555c5330bfd) (w 0x175c2ff4aad802a 0x240e2398902955f 0x1592558ca9b0e39 0x191c19b4ab387e2))) (q (q (w 0x2ec23046478c22 0x2ade05d8462956b 0x199254cc3771531 0xb7c1894ab98176) (w 0x2fc23984569577 0x26260408988957b 0x146255fc71702b5 0xe7424e4ac194ce)) (q (w 0x13ba1cec42908aa 0x12942b541838306 0x12bc1f58ac09587 0xc2c43f4ac185f6) (w 0x1c8446b85950b02 0x2b1625a84da8617 0xa2a185c46f0615 0x12bc5384ac7854e)))))) (q (q (q (q (q (w 0x116400d83b29593 0x134400583650c0a 0x220c32e84ad085e 0xfb424e83c50c7e) (w 0xd962a08331073a 0xc8c1a08ac90e32 0x1c5438b85011416 0xc2c38f86f30e1a)) (q (w 0x235c388839d07d6 0x10bc00283b29597 0xf144e383338666 0x143424e801f078e) (w 0x1c6c29e836708b2 0x1bcc38a85231596 0x2b2e46b8711073a 0x12041b284af0e31))) (q (q (w 0x140417d83210682 0xe6c379870d0e2a 0xe741f5871f089e 0x143c19884aa86cb) (w 0x181400d801f0766 0x18fc441865d0666 0x116424e83c7078a 0xd9438d853d06ce)) (q (w 0x1c441ce83ed1596 0xc2c379870d0e2a 0x1462185c83311ae 0x11bc1854333895e) (w 0xc13981648617 0xec426785bb02fa 0xc7c1e384eb0696 0x150438687150c4a)))) (q (q (q (w 0x194c4d983f482cb 0xe0c1d6416582ca 0x14308417d870a 0xd2e1d883ad003a) (w 0x10bc202817d02c9 0x1c842a083310852 0x235c41987110616 0x5f61fa842882cb)) (q (w 0x10bc1fa834b0ca9 0x13cc3ee43658852 0x2a94538439d9416 0x282c1ce8323065a) (w 0x235c41987110e2e 0xfb629e871b095e 0xe8c1e3895502f9 0xbec1a0831e87eb))) (q (q (w 0x10a40be83eb0ca6 0x10be38f870d0e2a 0x1c5c19583f705f5 0xc8c1fe8a708c4b) (w 0xfb419983750c4a 0x14f438d8717095e 0x16d40c185b887db 0x11820c1c61d0cc2)) (q (w 0x19561f5865381aa 0xcbc0c146618852 0x11a438687150cc2 0x152446b88330e22) (w 0x1c8438f858108ee 0x1c4c1f684790d72 0xc2c0b2871914f6 0x5964198ab108ea))))) (q (q (q (q (w 0x8b4137828b0e11 0x9be149808b0ad2 0x60a1f6c3f30ac9 0xdd428c43f38b02) (w 0x741b746618a52 0x10a21d6c3b1075a 0xf1c1e283f307de 0x1c5424e85410746)) (q (w 0x1c844d987210e1a 0x5944198a9b0e22 0x9be137842c87df 0xf141e385410305) (w 0x10045528ac887e7 0xfd21f9c3a307e6 0x1c5c1e283f30b0a 0x1c44390870d0e2a))) (q (q (w 0x20cc54d853d0e36 0x150438c83ef0e3e 0xdd4312430b8616 0x594185849c87df) (w 0x179a0b2c8330bfe 0xc8c17d430b85c2 0x5921f9c7171592 0x172c38f416591ae)) (q (w 0x3c0cc43f582ca 0x73c19085308b0b 0x12bc19985211416 0x12bc51a857c8c4b) (w 0x1892419c3f507fa 0x11743fe8333073a 0xe7646b871107e6 0xfce271835109b9)))) (q (q (q (w 0x5942f5839d1065 0xf24251439d87ea 0xe742e6871a8ffb 0x1744385439d82ca) (w 0xbec19185929067 0x15e42588517139a 0x1c224aac247135a 0x1b5c08e895513ee)) (q (w 0x2ec06b80dd0d72 0xe74419846108be 0x20ce0b2871107ea 0x120c32b80d705a5) (w 0x91c19083230af2 0x174438d870b05f6 0x27a408849558b9a 0x28144e149b38bd6))) (q (q (w 0x28644d981190272 0x1c644aa87090662 0x17ac38888d7073a 0xc84191848301ae) (w 0xfd42e6871b05f6 0x5942e8870b1066 0x20ce134859287eb 0x1c641988aa507e9)) (q (w 0x1c440b285eb073a 0x173c389439d91ae 0x1efa0b2c165073a 0x92c16b439d86c6) (w 0x15da4aac51707eb 0x21404149b38482 0x27de03e828a93d3 0x2542184a0580ee))))))) (q (q (q (q (q (q (w 0x15e405d886e9433 0x16cc2f34a7b88c2 0x273e04089ce954b 0x14c2565c7dd0e31) (w 0x2b3629085190366 0x26dc03f837b08c5 0x2b461238288959f 0x1282569c367075d)) (q (w 0x18040b24ad588f2 0x1c7c2cf8ab19562 0x2b66149831095af 0x2b6e23e847b0655) (w 0x146429083971529 0x186c31481ac952b 0x2b7e1e484a095bb 0x220a56bcad70e21))) (q (q (w 0xcc41c183ad0c92 0xf242a08a41086e 0x180438e4407880e 0x2b5a571c3c915c3) (w 0x146256bc71f0b96 0x13dc26d4ae58a52 0x11d421a849c95cf 0x136c1a78a3095d3)) (q (w 0x111c222832a95d7 0xfac55a866495db 0x104c1c887c2956b 0x2bbe2cf87108f87) (w 0x6aa571cae30939 0xa420d5c60d0c4e 0x9a42c84627848a 0x29162ce8a4495e3)))) (q (q (q (w 0x2bce38c85a30e21 0x17ac27b8a0b1581 0x2b5c0b28af308de 0x1894196839c9417) (w 0x1c442d187190fba 0x59450586010e3a 0xfbc312439d95ae 0xff42be43ef89ee)) (q (w 0x12bc560c2491417 0x169c2d187090e32 0x2b5c1ce87130e22 0x295421087ba873b) (w 0x1c44300871d0792 0x1c6c1b3816508de 0x10cc5714421873a 0x18dc2554a5582ca))) (q (q (w 0x1eee3dd8509065e 0x1422571c5c502c9 0x1c6c22f8af586c6 0x2bd657a846295ef) (w 0x2bac25283fd15ed 0x168c38c839b15c6 0x1c4c52a84690e22 0x2b8456b839d0842)) (q (w 0xe441954a5582ca 0x117c23485e895c7 0x1424385836305c2 0x15d42bc84a5048e) (w 0x1c742928ad70b7a 0x117e38c816509e2 0xabc34d843b1439 0x2a265448576943b))))) (q (q (q (q (w 0xb0455bc469156d 0x91c38582e10bd2 0x28742de8a89045a 0xcac1bf87bb06c6) (w 0x1494574845f07ee 0x13dc278871d0792 0x157438687150e2e 0xdfe38c8ad702ca)) (q (w 0x59222fc24705a5 0x1dc14547bb943a 0xc84518856f143b 0x24b41cd89b708c2) (w 0x1c642d387090bd6 0x1c6c29287110b46 0x1eec2e483fd0afe 0x169c384837f0792))) (q (q (w 0x59456b87110b46 0x59457085eb0e36 0xe74210871314aa 0xdfc2e78ab086ff) (w 0x108651d871a873b 0x15be2c682410af1 0x17fa3ddcae906c9 0x14dc5704a5586fe)) (q (w 0xcb41988aca9513 0x5945448a549563 0x193421b863a94ab 0x140455883ad085e) (w 0x2b2e2ae870d0e2a 0x2ac45658499085d 0x49c023442f8aba 0x128430a8007026a)))) (q (q (q (w 0x132c256865d099e 0xf2452083b1003a 0x18dc25640478662 0xfbc02387188997) (w 0x1394544855d0a92 0x11e38d87130e22 0x1c6419884070f75 0x1c741f783c9008e)) (q (w 0x1c3438a87110c02 0x1c4c544855d0de6 0x15f2023c5cd0e36 0x35c08943ef92aa) (w 0x4b409386b90dae 0xec401684a10232 0x1c445448ab10792 0x173438d85d10e16))) (q (q (w 0xe7452a80470e26 0x2b840b28ad706fe 0x2a24217440782ca 0x101c388847708ea) (w 0x295402385cd0e36 0x2b5c0b2837f073a 0x5960408576808f 0x91c528437f8aea)) (q (w 0x101e08c8314873b 0x10be25686390c19 0x44a30ac3631085 0x1152379c04b0272) (w 0x259230ac4290c2a 0xfc421447bb952a 0x255620687f09087 0xcaa520c37112c9)))))) (q (q (q (q (q (w 0x73c0db4a5186e6 0x86c30c862c94ab 0x220c324836c8437 0x18ec2c185648c33) (w 0x192c30f84a907a6 0x841b6864d0c86 0x1c5422a84570702 0x1fc2010c5d50e1a)) (q (w 0x27c22c1c4170822 0x174c422462d8876 0x190e2cf88ba8c77 0x1ae436b89d30cf9) (w 0x292c0968127026a 0x292c01084a08c93 0x167c023870f077a 0x299c280864307e2))) (q (q (w 0x29dc26283f10b96 0x862cf85cb0c02 0xf0c38786490941 0x22ea010c0470042) (w 0x1c442cf80210f92 0x8638f86010e26 0x22f2321c3770f75 0x12842a6896515b6)) (q (w 0xeec32483390bfe 0x11c387871706ee 0x2bbc2e586010e3a 0x12cc3248a230e3e) (w 0x845778a770c86 0x11c38786010b96 0x9a416940218e3e 0x193656d84628c97)))) (q (q (q (w 0x10b4214800d066d 0x18561f88614801b 0x2b9233ec41312a9 0x175430a471586e6) (w 0xddc4b187f08c2b 0x21162c0887e8e3b 0x11c3878649093d 0x8601088d70c93)) (q (w 0x21fe10982170c25 0xbea317c2510c5d 0x1c5c19c82fb94ba 0x1f7427b82fa917b) (w 0x1c5c3128373117a 0x18fc335858885f7 0x22f61c589688cd7 0x15e2312c3770c49))) (q (q (w 0x18943894955946a 0x18962e685cf0e36 0x1c2438dc2af0ff5 0x1c4421d869b0b4e) (w 0x1c8431282fb14ee 0x15d217dc0470e1e 0x2bcc53046258b16 0xff406f846692c7)) (q (w 0x1c2c389837713e3 0xbec4b185d10b9e 0x11c38780210c92 0xbec3e48af30842) (w 0x235a010c6490042 0x8417dc6490b56 0x10861b987d68043 0x24aa324c3730775))))) (q (q (q (q (w 0xc8450447d787b2 0x84300872091af 0xc8419384488043 0x258e04b87d09257) (w 0x15e2504c09f0515 0xbec0104a238afe 0xbee116856a8043 0x29da51ac4690e39)) (q (w 0x1c3c388859f0e3a 0x11bc3898469008e 0x11e38f85cb0042 0x9ba387c5810b69) (w 0x11a42cf85b90caa 0x11bc38984790d72 0x1c8401085810b96 0x1c7c02387110c02))) (q (q (w 0x1182023c047147a 0x195606a826f87fa 0x1c4c23c86b908d2 0x86023802108de) (w 0x5c2023c33915cd 0xe4c1954a3d830a 0x29861f8842c9497 0xb4a533c0cd021d)) (q (w 0xce42594a778496 0x2ac611682889513 0x452565c4790bcd 0xf5c24e4ad7813e) (w 0x133625284cc95c3 0x142a572c04b0229 0x10ec3884ae78336 0x1fd625787f495d3)))) (q (q (q (w 0x2bae2c981550a61 0x1a72577c487093d 0x4cc36c8af38136 0x280c2304af7824e) (w 0x1a7421d89d50e56 0x249403d809b0e52 0x249657b810b0096 0x2be616c82d50e45)) (q (w 0x1c9a57dc5d90e65 0x179a57ec7330a7a 0x18c41f8823504a6 0xe04201831f0e52) (w 0x1c94160845908ae 0x95a11ac3470e5a 0x5fc0e283870812 0x8d2071c0e501c6))) (q (q (w 0x2bdc47741c58182 0x4b409386bb0db2 0x279c57c42358232 0x33444842578626) (w 0x7c21c3c137063f 0x95e12b84038336 0x1c8c17480cf0d75 0x102611a89e70626)) (q (w 0x4640978af30221 0xbdc016825695e7 0x1c8a12bc2350416 0x33406c86bb1346) (w 0x95e105823504ae 0x2752204c2f70811 0x1cd4300887b046a 0x36c3958409041a))))))))) (q (q (q (q (q (q (q (q (w 0x2bde50786ba8813 0x8d449281110272 0x1c9c249860110f6 0x10ec2514af98096) (w 0xf24088813b0d3a 0x1cd42498235124a 0x12c393840915f2 0x2bda12bc2570cfe)) (q (w 0xc54152869d070e 0x1ce443d820b046a 0x1cd402586010cfe 0x17e42a285390e4e) (w 0xfd212bc2f704ae 0x8d42514409836a 0x1aea492c4930796 0xe1c1898af785d2))) (q (q (w 0x86411a843b0d3a 0x249443c86010e6a 0x1c24024867f10ba 0x2b5435d487984ae) (w 0xf5c21d869d070e 0x217424986010e6a 0x21e441080d915e6 0x95c38480490cfe)) (q (w 0x124c500492590f6 0x249441080d915e6 0x12433f887910ba 0x1ce212bc2570e12) (w 0x11c42504879854a 0x2bce0da82d6924b 0x275212bc2570e51 0x12bc2904af98886)))) (q (q (q (w 0x2c0621d872895ff 0x1cac2428473147e 0x1aec09d869d01b6 0x95c03b81150272) (w 0x36c3954a3f8cfe 0x7142504b03890a 0x11cc2ee82df093e 0x1aec39587231042)) (q (w 0x2c0c06680db01b2 0x2bbe21d8aee838b 0x1aea581c2190625 0x28fc0e280cd0256) (w 0x28fe2438728838b 0x2c1621d84870945 0x11a4237882b0e55 0x95c0e2811700f6))) (q (q (w 0x2c0434e4b07893e 0x17443914b018136 0x24162e689049613 0x46408b8b01160d) (w 0x28fc12b81c50226 0x28fe48a81fe84af 0x1842580c20d0625 0xb941884b078186)) (q (w 0x8243064b0b853e 0x21ec24f4b0d840e 0x81c104814c961f 0x2abe2ce8aae9623) (w 0xb5a3ecc3730fb1 0x56a589c2d504ba 0xf2c33f4b158e5e 0x95c53986d8962f))))) (q (q (q (q (w 0x2c662fc843314e7 0x2c6e29b86010e69 0x17cc23b84750305 0x1cb439285370a82) (w 0x160458c83410866 0x1f7439b8b1b0e72 0x1504398853d0e66 0x2b120c1c35b069e)) (q (w 0x1ccc29d87310caa 0x1cac35d83bb06ee 0xd3c1ad846f08f2 0x11a40c1872706aa) (w 0x134570867e8683 0x2b162fc85390e12 0xeea51ec1f91479 0x1cd2570c55b0a22))) (q (q (w 0x1c9c51e8ae1158a 0xefc39884e109b6 0x60c39383550866 0x2b161a7835b0682) (w 0x13436c8a290cfd 0x1c243fbc7f710ba 0x1cbc56287330a7e 0xd3c19185f90866)) (q (w 0x28a61a081830e4e 0x17e4219872f0fed 0x60c393834f0646 0x28a42a187090682) (w 0x105420689548307 0xcac1a0ca790826 0x12d451e855b071a 0x60c39784db09c2)))) (q (q (q (w 0x14ec39885330e6a 0x14f439383bf0776 0xc9c1a047f78e66 0x1c3c39b43418892) (w 0x60c2f984330682 0x1ce4272853d0e4e 0x14cc39a87f709e2 0xd06399853b0e62)) (q (w 0x15d2278c5410e4d 0x19841958415081a 0x10cc4ce47f7895e 0x11bc58749558bf2) (w 0x17e44aa87350c02 0x4941a089a50e56 0x2c3a4aac2570db2 0x1cd4300846f046a))) (q (q (w 0x19fc02687090a72 0x26941df872b12aa 0x27fa4aac3410bf2 0x2b2a514c2350bf2) (w 0x1c8c35d8a3d85c2 0x17b40ff81b501aa 0x1cdc05d85811506 0x28a439587f708c2)) (q (w 0x17ec219872f044a 0x1b641a081830bf2 0x1cc4206841304ae 0x1ce42a287090a82) (w 0x14dc39a82350c02 0x1caa3fbc9550e4e 0x19c405d84611452 0x255439387f70cfe)))))) (q (q (q (q (q (w 0x17ec2198413081a 0x11223fbc2570db2 0x14dc39a89558c02 0x1fdc19586490e4e) (w 0xd061a0872f0306 0x1b623fbc5f9144d 0xf0c21982570fc6 0x8940ff43418682)) (q (w 0x28a60da82d4944f 0x4d453cc20b13cd 0x2b1610f81fe9507 0x2b8606d809b022d) (w 0x2c664a881750405 0x26ba4dac01d1369 0x11bc53949af8aba 0x29ca58dc5f90866))) (q (q (w 0x17e4219896508d2 0x29ce58d872b06ee 0x243e100890f0405 0x8d435d8479161d) (w 0x1034300846101aa 0x17e439783710656 0x1ccc29987350306 0x2552587c96514e6)) (q (w 0x1cd40c18b0f0826 0x60e53987330a66 0x60e0c18b1b0e55 0x13724aac2250401) (w 0x95c36c4a7382d6 0x60c4cd8340961f 0xd0602783be8307 0x270a58dc38906f9)))) (q (q (q (w 0xe341bc4b1d8796 0x2c862908b1f8a36 0x2a5a591c18b02e9 0x282a54bc333095e) (w 0x16342bb4b258496 0x17dc2dc4b278482 0x2cae0b581fc9653 0x2c5a201c40305ad)) (q (w 0x2176384885d0092 0x402530c59f14c1 0xcaa58bc0bf0922 0x69c2854b2d8672) (w 0x2cc61ee83ba965f 0xa42599c19b0a1d 0xa641884b3585f6 0xbc259cc5fd166f))) (q (q (w 0x2cf60e88b3b84ba 0xb4a59fc29904f5 0x2d0e08b8b4180f2 0x119c231840f15c5) (w 0x6ea1a6c34d15c7 0x2c6c1df4b45829e 0x23e25a3c97f1637 0x8644f348f98382)) (q (w 0x2d2e0b7828e9693 0x13c5a6c0a1022d 0x2d464628933169f 0xb6417082d30e7d) (w 0x1ca408981191672 0x26c352807916a2 0x2314499804f022e 0x57413f4b39890e))))) (q (q (q (q (w 0x231406d8b3896a3 0x2ce624384850ee6 0x136c271818b02e1 0x2d4e04280b282e3) (w 0x29562908a550a31 0x42e462810b1525 0xa6432c87cb0d0d 0x12c24385fd0266)) (q (w 0x2314499810b04ae 0x42c04d86a48217 0x1dea085c8c5090e 0x22944134659907a) (w 0xef2085c10b118a 0x44a1a6c3c1069a 0x209c462810b01b6 0x2296106885e8217))) (q (q (w 0x17f45aac20d1295 0x133e0b184ce96af 0x2aea5acc20513cd 0x2aee08581190bfa) (w 0x14c25adc1a7057d 0x8340f84b5d83b2 0x21ae59c886a96bf 0x21ac085811914f1)) (q (w 0x36c03d811696c3 0x2d865b0889a96c7 0x7c40cd807905ad 0x45c43585f90bfa) (w 0x2d8441388c501ba 0x237a5b0c86b041e 0x119c040828b0526 0x91439f48df8232)))) (q (q (q (w 0x7c40ae81a70522 0x237c1bb877b03e6 0x41c10785f90bfa 0xee427141098212) (w 0xfd404084b508ce 0x58c0cd877905ae 0x17f40f981f102ba 0x237e10784870bf2)) (q (w 0x24d423380810805 0x41c2fc85fd11be 0x2d8410781090e52 0x42c499882710d6) (w 0x250a201c487118a 0x119c25283eb07fa 0x17bc2fa893514aa 0x196444d88271672))) (q (q (w 0x42439484031136 0x17f41078b61020e 0x24cc08588c50bf2 0x41e243886b104e) (w 0x426435820d1575 0x45c5ab80a10e51 0x1b0c084873f01ba 0x12c09d81390d4a)) (q (w 0x46446281070d0e 0x21ac41389330216 0x254c5a04107890e 0x37408b81190bfa) (w 0x2314083802d0216 0x268c3614109904e 0x226c413811901a2 0x21ac243820d0212))))))) (q (q (q (q (q (q (w 0x217a107c8c50216 0x1ca2201c10b0232 0x4dc3528b4d16aa 0x83c20182df0d86) (w 0xb410681091136 0x23142fe8487020e 0x41e435810b0232 0x24fa084c3630a19)) (q (w 0x574558420f8336 0xa22201c1ef057e 0x17be147850d80f2 0x41e08384870ef9) (w 0x1a922fcc07b0af1 0x1e0408c813b100a 0xba436146598c02 0x1a9232cc1390cb2))) (q (q (w 0xba436181370fc2 0x82c30087810232 0x231408586590d0e 0x21ac08384870bfa) (w 0x1964343820b0626 0x46446285fd090e 0x41e083886b0216 0x2422085c38b0779)) (q (w 0x82c189438b8122 0x1f860ae89708cb3 0xc42413c3510679 0xe3429047f38fe6) (w 0x27543c5486b8a36 0x231602281029137 0x237e04b85a70859 0x1b3a316c5a70c59)))) (q (q (q (w 0x24263a586ed017a 0x1dca499c52b0a35 0xb5249ac72b0b4e 0x24fe435851b16ba) (w 0xb5a4a1c5d1148d 0x218436c497181ba 0x268e06d889090c3 0x56a523c5fd0941)) (q (w 0x223a558c6e7111a 0x2114377488f85f2 0x2ce621c86e09577 0x2a7c5948a230ddd) (w 0xa0416b807f1672 0x2ac40ad81cb03fa 0xaac15388c10526 0xabc37882f30db6))) (q (q (w 0x2232511c6e7111e 0x288c0ad8a9f83a2 0x223c15582a71182 0x288e37382f30db6) (w 0x241259cc6e702b5 0x6bc0ad4b5788e6 0x2d8623985e296bb 0x2d962bb8a631091)) (q (w 0x288a4c8c4731321 0x11e44224a2385f2 0x2da60ba81fc96cf 0x26c5b5c0d9022d) (w 0xb5c0e582d296db 0x96c14082b496df 0xf2c2504b71830e 0x2dd61f9833a96e7))))) (q (q (q (q (w 0x2dde148807d1525 0x2de61af835309c1 0x13725bdc4af09c5 0x9841684b7d895e) (w 0x6340c381fc96ff 0x17ec1b383b29703 0x1cfa5c1c3310bfa 0x1a0439e83cb1082)) (q (w 0x45c08c813b009e 0x1d3c51185fd0222 0x2e1641f82f3055e 0x2e1e10181b1121d) (w 0x2e1614882451709 0xbdc41f8b6f157d 0x2e1414082ab054e 0xb5c0fd8b6c96df))) (q (q (w 0xf2c2fe8ad49713 0x20c408b4b8b8232 0x2e3608b8a229063 0x44409b8b8b0d79) (w 0x1cf45c680490d02 0xa045b78b891062 0x20c61798a23170a 0x2dbe0d7894f05a9)) (q (w 0x288c42e85fd1249 0x137a492c2f505ee 0x12d458a8731032a 0x6d40d781fb0662) (w 0x27c404082d70e52 0xebc196836308ce 0xb42fe85fb0762 0x1aec492872b11e6)))) (q (q (q (w 0x46409b889d10ba 0xbdc5118111022e 0xbd441887230fbe 0x20c6511809b05e6) (w 0x288a42ec25b16fd 0x71617a8831038a 0x22761e583d70ed9 0x56a265c4eb0995)) (q (w 0x10e44ab44eb8e8a 0xabc39f874f0bfa 0x1d0406686bd038a 0xbcc4188a2301b6) (w 0x7164188a2301b2 0x20c636984430d2d 0x1af2492c5fd1401 0x197c2554a0188e2))) (q (q (w 0x7ec16b4a238c26 0x17f62fe89f496ff 0x27d6233897506f5 0x95a523c3cb148d) (w 0xbd43954b8585ea 0x2afe17b8abe9713 0x45a5c5c0dd05a9 0x11e43624b8d80aa)) (q (w 0x2e4624f8b8f88de 0x2e4e39483010e21 0x1baa5cac3310e4d 0x1dc03c8af3120a) (w 0x2e6612b888e972f 0x2e625cdc23f059d 0x29a41694b9d85ea 0x295e1eb8a56973f)))))) (q (q (q (q (q (w 0x2c825d0c0d305a5 0xbd458a4b21836a 0x2e9617a86ba9747 0x2a025d3c1b50a41) (w 0x2e040ad4a818afe 0x251e4a389f49753 0xb4a5d5c2f50e6d 0x2eb606f84670102)) (q (w 0x15e25d7c1a91651 0x2ce25d8ca7700fe 0x1b8a5d9c223043e 0x1ad406f85791322) (w 0xb5c16c82ed00fe 0x24ca4c8c24705a2 0x56c2598bb58362 0xf9a5dbc2490476))) (q (q (w 0x6ec5c043e7864e 0x298c1954bb9829e 0x2b4e2478ad29777 0x28e2546c5dd1519) (w 0x15aa51cc43b020e 0xd9c3714bbd87e2 0xf961f2832a977f 0xb0a5e0c0d708c1)) (q (w 0x14fc2ed81f10036 0x11bc3714bc3834e 0xd6c1a787dc978b 0x2f1e0b58a5486b7) (w 0x15f42c6824b1672 0x2d7a5e4c4af0aea 0x5ac01686d70a72 0x13741c983bd111e)))) (q (q (q (w 0x13e453786ed0666 0xcac59c871506e6 0x12bc373858b0b1a 0x66c19c84af02ca) (w 0xccc1b98a5c82cb 0xce43738165039e 0x5944358a5c82cb 0x59619c84af0dce)) (q (w 0x2ce436bc4f909b9 0xccc2968a5d9792 0x162c2c6832b06e6 0x12bc37381650aea) (w 0x2d8435a41658672 0x1fc37180f70b9e 0x15fc2c9826907fa 0xe64538807506fe))) (q (q (w 0xdcc1998523072e 0x14b625786e7064e 0x17fa5afc2d901ed 0x2f1c26e4b618a72) (w 0x73c1258b3909ea 0x12bc1998521152e 0x3dc51b86b4978f 0x8b40db84fd039a)) (q (w 0x13f643086db0b9e 0x2ecc59c84f50ab5 0x13f628a84fd176a 0x11bc27e89770a35) (w 0x3dc35a44fd8b9e 0x14c44cc81db03b2 0x25f24bbc5cf0a46 0x26660a781b109fe))))) (q (q (q (q (w 0x5ac26e81910401 0x228c4cc8b39036e 0x1f436d84fd12ee 0xee41da824b0492) (w 0x163c20d86e3178e 0xfec2ba87f10afe 0x14b4195899f14c6 0x12bc373833902ca)) (q (w 0x106e1fe837882cb 0x1b6227ec1650675 0x1a6421e89290516 0x20403d8075016a) (w 0xdfc2bf8a711092 0xd3c1a986e1110e 0x1b9c37884fd0646 0x180454b44fd895e))) (q (q (w 0x13f40b283210836 0x297220dc1650676 0x13f42578333039e 0x13740b58a4e8a5b) (w 0x13f42578b3909f2 0x1bb449186de9253 0x21ac29683630c02 0x162c0b286e70656)) (q (w 0x14b625784fd0b1a 0x1fac5da888b0bfd 0x17440b284af029e 0x146c30085308fd7) (w 0x21842d387eb1252 0x92c12486db0db2 0xc8427b86e110da 0x163420d857d0a5a)))) (q (q (q (w 0x59627e8165095e 0xdfa20dc32706f1 0x24fa0b2c4af02ca 0x13cc19544fd8c02) (w 0xc8454b452d8a52 0xdfa3f5c52d09fe 0x163c3f548618b1a 0x145459c886106fe)) (q (w 0x138c0c586e7039e 0x1fae0b287dd095e 0x1ec491c28b02e1 0x994373858f14e2) (w 0x594430837f04be 0x11bc22a4929895e 0xff4371883b0ba2 0xfac49481df1032))) (q (q (w 0x21841bf858f14e2 0xccc1b184af0dce 0x170c49147eb8fd6 0x6c420885710b26) (w 0x1f740c587eb1672 0x12bc0b284e300f6 0x104625780810aee 0x15f22b8c24902e1)) (q (w 0x2ce40d885710822 0x12bc271818b0fd6 0x5c2208c1650fba 0x90c531457183be) (w 0x1b9c499852d1672 0x5943ee84e30316 0x14b625784110a36 0x170e191858b0fe9)))))))) (q (q (q (q (q (q (q (w 0x170c53884f70655 0x1f7437380810aea 0x12bc208886b02ca 0x13dc57545c38a5a) (w 0x170c2bb8a630656 0x104428d886b0a5a 0x1b9c25781650fba 0x10461bb83bc82cb)) (q (w 0x2ca296c5d10db5 0x10ec35945c3838a 0x110c35247eb8872 0x21860508b768feb) (w 0x1fd63f587f50f01 0x1d82491c4711519 0x1592494c6a30876 0x1ac24bbc1a9118e))) (q (q (w 0x12c42be49998876 0x29760b286ee949f 0x62c1004a8d8dd2 0xdf43e34a978322) (w 0x284468437d8642 0x2dde19889be95d7 0x12f4258816b02b5 0x2f1e17a87289767)) (q (w 0x2f262348461171d 0x525e5c62b0c9d 0x4d433d4bcd86a6 0x6d44e64bcf824e) (w 0x1cd41e4872697a3 0x2f561c9851e97a7 0x2f5e17180bd0581 0x1c9a5ecc0870171)))) (q (q (q (w 0x14fc41e4bdb808a 0xb7c0968312907b 0x2bb41588bd897bb 0xc84193844a97b3) (w 0x2f7e20b8af08897 0x298246fc49511bd 0x6c45624a61891a 0x2af62488abc97c3)) (q (w 0x272251bc5cf146d 0x124441649c9891e 0x29162478a44905b 0x2a2a421c59f1085) (w 0x12243fe4495892a 0x2a2e2ed8b2e8ffb 0x19d2464c8c914e1 0x12ec3354675890e))) (q (q (w 0x186618c86188cd7 0x283a538c2f516a9 0x36c4a34b2f825a 0x2d560ac8bd8928f) (w 0x11525ecc48d08b5 0x12142504455891a 0x2f9617b81f097c7 0x250a4a5c2f51295)) (q (w 0x12e4433494385e6 0x219e29e8ad28973 0x17fa569c2f71015 0xbf42014be7892e) (w 0x100e242849e85fb 0x18b255ec5cf1579 0xbfc416462d890e 0x20b6246884285ff))))) (q (q (q (q (w 0x2b7a24ac3030929 0x92c5d848438912 0x2a2e29f8a8a95bf 0x272a4abc48512ad) (w 0x122454d4bb18a7a 0x123e24788689537 0x2d1a434c1331009 0x17345554b47809e)) (q (w 0x18ee2ce863a97d3 0x2a9a246c48d0c29 0x164c2bb46158b3e 0xa4c46e4aa794c6) (w 0x2fb6234846097d7 0xd325f7c33b0fb9 0x135c5914bf186ee 0x19e41e586c097e7))) (q (q (w 0x14540e781ba97eb 0x2fe6171884497ef 0x1b0a5fdc38906f1 0x9741454bfd95aa) (w 0x30060668a9297ff 0x284601c2490521 0xdf61be833c980b 0xd8c5ec4c07968e)) (q (w 0xfcc27f4c09877a 0xe3c01544ff89ba 0x2844fb8a928057 0x302e0248812871f) (w 0x28408a4c0d8d22 0x304604f8110981f 0x2f62609c1b70a35 0x8ec1444bd987e2)))) (q (q (q (w 0x146c4358530982b 0x305e3d1815a90d7 0x27da5bacb7509c5 0x306605088a10142) (w 0x1dfa60dc0db1699 0x6c40fe4c1d8b02 0x30861c6852e983f 0x308e1008635077d)) (q (w 0x2d92612c3f908c9 0x5b42584c27848e 0x30a61238ad1154e 0x30ae1ce818515a1) (w 0x56c3d185810f3d 0x30be25e815a985b 0x15aa618c23902b5 0x16043d94c33894e))) (q (q (w 0x1b44239878c986b 0x6ae0e081aa986f 0x1ce20e0c19b0211 0x6d43104c398b02) (w 0x30f623c88429877 0x30c261fc2e91209 0x310616b82d505da 0x127a621c2d91209)) (q (w 0xaa41444c458fea 0x311e3738b391862 0xb3a624c6010dd9 0x744122862700ee) (w 0x1bc2625c1af03fa 0x15fc59c82ad11c2 0x1dc370857911e6 0x17dc123898b00f6)))))) (q (q (q (q (q (w 0x1b6c46081af111e 0x71434c829305e6 0x11842348844989b 0x298437182d305b2) (w 0x1dc04586e1087a 0x1a64122862700f6 0x1b6c44786ef038a 0x313e3788c4d05e6)) (q (w 0x2eba0d4c1a90b71 0x15da5d7c6f10526 0x5bc59c84b104ca 0x223c1238c4d02d2) (w 0x1b6c46081af036a 0xab46234c4d85e6 0x223c62782f30db6 0x230417986db035e))) (q (q (w 0x1bc421e8bae988f 0x311c0b48b390552 0xbcc36d81af111e 0x1b840e286991182) (w 0x2d5c06f86e2975f 0xb6416b82f30db6 0xbcc36d82ed0d6a 0xbcc36d88c1035e)) (q (w 0x146c4c884b296af 0x7f40b781d90be2 0xbcc36d81af03a2 0x1bac5ab8c489323) (w 0x7440fe82811322 0x98459c82b7035e 0x23040e282f30db6 0xb441408c4a9323)))) (q (q (q (w 0x230417986db035e 0x1dc1484b579322 0x2ebe5d786ee988f 0x1b6c0da84b1184e) (w 0x311a625c8c105e6 0xb4c6258c4782de 0x230417986db05a2 0x313e21e8a609897)) (q (w 0x30c459c82a91895 0x1b6c373899116ae 0x31345d7499185e6 0x23040c6818703fa) (w 0x116a4c8c88f1322 0xb5a5abc36307e2 0x9141458baf80ee 0x223c4c882f30db6))) (q (q (w 0x313612282d09897 0x314643581d50a35 0xbcc36d82cd1439 0x314e625888f1322) (w 0x31561b184670dc5 0x223c62bc24505a5 0x314e62982f30db6 0x17c46278c550a1d)) (q (w 0x1bac625819b0bf6 0xb2c37788c1036a 0x312c17986db18a6 0x1bb45e48b96989f) (w 0xb6462786f10c02 0x1a640da88c70596 0xa2c045807b11a6 0xa240b48b3905d6))))) (q (q (q (q (w 0x6bc4478991058e 0x1b6c6298c4b1182 0x5bc14448c785e6 0x1b8446386e9172f) (w 0x223c4c88c53058e 0xbcc36d8c4b1182 0x5bc03d8a4e918f 0x231c1238ad10516)) (q (w 0xbcc36d88c1036a 0x223e625888f1322 0x30c2463c3eb17d9 0x2646145828f02da) (w 0x293e22b8a810bcd 0x1b7a540c5350dd1 0xcc41b24bed8662 0x1bbc0b286ea86cb))) (q (q (w 0x313e2e585cd1897 0x314e42e8b81185d 0x315615482ad185d 0x13740ca850d1321) (w 0x192c4f14c5982da 0x316e2c08a8e8c97 0x15e262ec04f1845 0x1e5c0ad4c5f939e)) (q (w 0x318e3b3815a98c3 0x1e92632c2f30585 0x82633c5430a7e 0x2f43624c69907e) (w 0x31b6179883c98d7 0x1d1a5adc2f316b5 0x175c4714a45948a 0x31ae0638c6a91c7)))) (q (q (q (w 0x1d22337c3670cdd 0x1a92637c5d70ba6 0x9ea638c097011a 0x1ac2639c2310b42) (w 0x9e24fec10713fa 0x9e263ac2f30b42 0x31c35a427985e6 0x23c39f4c778182)) (q (w 0x1ca263cc69f0db6 0x31c6638869d011e 0xeca63dc79302b5 0xbcc50b4c7d892e) (w 0xcc402283b2942f 0x25c13e4c7f8a86 0x320e17982c09903 0x26b2642c22d0cb5))) (q (q (w 0x27c41fe82d70a2e 0x17044f14c8781be 0x6cc4044c89984e 0x15e420a88489917) (w 0x32360b1838a882b 0x37c4f883fd07dd 0xf842ad43ef8496 0x324608f8310991f)) (q (w 0x155628d855518a1 0xafc160801f0359 0x17e41454c5185e6 0x1e42fc4c938492) (w 0xe661cc85308bf3 0x232e2a280451195 0x223a4bcc3f112f1 0xc144474c9585f2))))))) (q (q (q (q (q (q (w 0x326617985fe992f 0x326e2d085a70efd 0x1daa64ec1070bfd 0x2a2a64fc5450a7e) (w 0x91c2bc4ca18a4a 0xcc42a083b09947 0x25ce0aa8972994b 0x2a9a653c5dd08b1)) (q (w 0x1dea529cb6514a6 0x129429185070a32 0x212c3be450786c6 0x77c5c985430c02) (w 0x16da425c72902c6 0x12b432f86130b0e 0x30742db4b938aba 0x1e0437d87751726))) (q (q (w 0xf8c4d184809727 0x1cfa654cc8f0ab6 0x148c2f185d11126 0x2c2c3094ca99952) (w 0x178c2e584ad0cbe 0x156c4f687609957 0x32ac2918507191e 0x1dd465486e1024e)) (q (w 0x41c3bd84a50df6 0x126c58584b88a0f 0x1b0a4f6c43f08ee 0x141c08c813d11ba) (w 0x1d4c2d887f513da 0x132427287810df6 0x184c2c385b88993 0x132455484ad0cbe)))) (q (q (q (w 0x1bec3ba88751726 0x41c3c084c51052 0x294a264c2f70a86 0x17443bf873f048e) (w 0x261437045078b96 0x12b22d8c119024e 0x12e431c85b50b02 0x141c2ff44b98c1a)) (q (w 0x81c10586870992 0x77c2a182f70412 0x41c2628829094a 0x145464744c9840a) (w 0x1340ff83bd1846 0x278c39f49ed87c2 0x16dc170857f183a 0x1b840938a538622))) (q (q (w 0x30725c9c2a7071e 0x16dc116857f0aee 0x2f444d94c238cb6 0x172c2e8877f0e7e) (w 0x2e4c08c8a529367 0xa8c0ad8c230e52 0x1ddc0bb84ed02f2 0x2ed43c084c51052)) (q (w 0x16042c3842e82f3 0xb8461d873e885f 0x71c2174a5385b2 0x17925c9c5e70bd2) (w 0x5342d98bd1838e 0x126c31f8b0b0622 0x110421f8b9308ee 0x1cfc1258aa68937))))) (q (q (q (q (w 0x172c2e889b30efe 0x1d4c0bc849a8b67 0x294c3c086fb0eea 0x1dec26487110b66) (w 0x5e63be87f5094a 0x2f1c0e28aeb0e7d 0x1fd40bc82f3192a 0x13b415185ba82f3)) (q (w 0x126e3c084c51052 0x16d231fc4750c7d 0x27b43438211085e 0x1bec3ba88c3098e) (w 0x8143c084c51052 0x1dec26487110936 0x16ec55484ca898f 0x12b41e386368997))) (q (q (w 0x17944f685810ec2 0x128c10881c70d0e 0x132c14f830d0972 0x131c5c9847708ea) (w 0x1bec3ba87530936 0x41c3c084c51052 0x132438885b314a6 0x71e252877b040a)) (q (w 0x6d4575885d1751 0xbcc64a8bc70e7e 0x1c445da8179038e 0x1dec25287770992) (w 0xddc3b941798efa 0x49c1c786e0838f 0xc4c14988750232 0x5e43bd8a53061e)))) (q (q (q (w 0xc3c2ef85b6861b 0x20a427682a3193a 0x150c0bc8781098a 0x29fa24dc30d0e22) (w 0x197c18784b985ca 0x172c28384ad10ea 0x131425286fb0eea 0x17fc24d830d02f2)) (q (w 0x20a418687110a86 0xada0bcc107098a 0x2bac0b4885d038a 0x6d42aa830d83fa) (w 0x32545e3873f0e22 0x12940bc82f305ee 0x152430141798ef6 0x1a1a0bcc1790937))) (q (q (w 0x49c09a86e11816 0x234c39f44c78232 0x132e0678b9e8993 0xa94276c8d30d49) (w 0x1882283c29310ea 0x6d428d886b03b2 0x3ec42c86e08b67 0x15dc11682c10176)) (q (w 0x279c2f281190afe 0x1ec4d640fb85c2 0x1cfc31bc8030583 0x19b643f866c90b3) (w 0x4b437084cb0d85 0xc5416c8119024e 0x211c39f89b3861e 0x2e4e44986e094ff)))))) (q (q (q (q (q (w 0x14ec08388291475 0x2a9a5d4c4c502f2 0x278c123881704d2 0xbcc39f8c95178e) (w 0x32a603d88029847 0x129c3bf8c231751 0x22ea0bcc4a502f2 0x204a5d4c77f119e)) (q (w 0x1ca40b181f3005a 0x49c38886e10b62 0x13144f38119098e 0x71a655c77d0a6a) (w 0x41c5d441c79326 0x5e4300877d0a6a 0x184c0de886a995b 0x212c14a82970336))) (q (q (w 0x12b432f86370e52 0x1bec3ba8cad0aba 0x16cc3888a7f0526 0x5e43008cab0e7e) (w 0x285a425c4a50ef6 0x9446284cab820e 0x197c315887f195b 0x14d464e4caf895a)) (q (w 0x16cc39f85d11963 0x1df4425820d0e22 0x12943bd81790c02 0x32cc2ce8cae9967) (w 0x131c39f85d10622 0x84c3888a530b66 0x1dd43bd884b041a 0x18043be84a50df6)))) (q (q (q (w 0x1734658484b82f2 0x212c0bc86010efa 0x16c626385b0995f 0xa4c2d889e710b1) (w 0x32bc2d2872914fe 0x129c3bf84c5094a 0x96433545b19096 0x1794188847708ea)) (q (w 0x19ae29285cd120a 0x216623b84750c81 0x16223f6c5cd0fd9 0x179423a82590cda) (w 0xf4c33545898942 0x1dd43a983110b12 0x131c29285cd0df6 0x32a22c4c20d0e22))) (q (q (w 0x1cfc335c9ad1912 0x1694394858905c2 0x129c3bf85b10fda 0x41c2d584a51096) (w 0x16c60bc86010efa 0x129c3bf8c8915d5 0x1cfc38885b30ef6 0xbcc5e382f7192a)) (q (w 0x12940bc86010b62 0x16c60cd886a82f3 0x5bc336c50d1695 0x212e14988750fdb) (w 0x18da654cb650511 0x11044fd4637984e 0x18fe23b863e93f7 0x179c23789a30ee5))))) (q (q (q (q (w 0x18045b0877c995f 0x21d2659c5d1020e 0x1b843618cb31802 0x131c093812d0e22) (w 0x32ce53f89e70232 0x7ba65acc010e51 0x9d43098cb7833a 0x1b0c65a8295052e)) (q (w 0x49c09687110dc2 0x29fc4f38119098e 0x1dd439f8cb30be6 0x5e4254865f0df6) (w 0x49c5c986a49967 0x1ca25c9c1190266 0x184c14b82a109da 0xa4c18982e505ce))) (q (q (w 0x2e4c37d877514fe 0x12a432f8cb309db 0x8343884cb382f2 0xc4265cc77d0b66) (w 0x21fc38884c7195a 0x18043be820d0426 0x174431586fb0eea 0x212c188462b85c2)) (q (w 0xb843bc8711098e 0x12a432f8cb30c56 0x32bc370484b82f2 0x46443481270d4a) (w 0x81c586842f1616 0x18ac3c0884b0412 0x1bec3ba85d105c2 0x5e425486390cbe)))) (q (q (q (w 0x5bc43a442f9966 0x6d452981fd0622 0x2e4c5858b0d0e22 0x1cfc65c86010f02) (w 0x129437d8775085e 0x12a431c877b0ef2 0x10be659820502f2 0x32a2315c7ed0e51)) (q (w 0x1de4252816f0492 0x32d4361484b82f2 0x32a6093812d0dc2 0x18040838aab0ef9) (w 0x16042c38a229557 0x149410982170bca 0x17345554cad8b9a 0x307407d85fe995f))) (q (q (w 0xb842e684a50bca 0x1a9414d85250a66 0x10bc6578781054a 0x2d140fe40fb908e) (w 0x32b43c04b4589fe 0x1dd43be80fb195e 0xb8421781790df6 0x46465440fb8e7e)) (q (w 0x211c4f3829b1953 0x131c4258910995b 0x12ac31c8b0d0e22 0x1dd460e85810b0e) (w 0x161e3c081790df6 0xc441498b9710e9 0x140c2ff4911898e 0x41c21785cd0bca)))))))))) (q (q (q (w 0x18043c08cad0b0e 0x3ee39f82e101f6 0x5bc27f814f18b1 0x1c4429f85fe8b0f) (w 0xa4c469887498b3 0x2e4c43483110d4a 0x10bc65787811967 0x32bc3014cb581f6)) (q (w 0x1c0b34caf885e 0x29ca65cc1ef03e2 0x8fc1694cbb89ea 0x220465fc0d3197b) (w 0x129431081af1976 0x41c62c81790ef2 0xb6417486c3195e 0x10bc2e680fb196a))) (w 0x1f7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(6,6612357715470792692375182931247176),(16,95663820357678),(21,111611974221965),(35,1121523315976560841),(113,9135411188751258165245873797788206449078548275226),(125,64877830520894),(131,95),(132,7489927593561005318186),(133,995409880751382670),(134,5866758253904959512718),(166,14905419600110310195234),(178,1094503917570736158),(179,10847144912192706764806),(184,1040455772025569454),(188,6913024086),(190,6855746634341390205314186816946246),(193,119309226336310),(208,264949393987766175309473579014),(212,614066016520066948023932354590),(213,2028392006581302911773276692037642),(214,10994736874783114616842),(224,7490148276539950465131),(226,12416393279),(227,8670902071372557139994),(263,6309430548432681304111),(269,2271877479334687806636249575604240),(281,1378133375436881971),(282,12214255649),(283,1378164162030895155),(299,12215115830),(311,133605428519066),(316,4353949547791953354790),(352,1094498966815826071),(381,6604483882421463040082),(382,3732416490002581859377729702846506),(383,409860003831472142),(389,67077994676283),(390,614074783519916660994673467455),(399,87971601817753),(409,1094504467595583690),(411,12027736546106405347334),(416,936862535235526815),(421,8295777903114884582873340615868439),(422,8412701699742960402574),(429,1094503917571219657),(434,10779845867533082429699256442879123649992701001762),(436,127007620407462),(438,12175328513094859710474),(439,12175328519691929477130),(446,8634112174271025963150),(447,16376553698),(451,10671595673),(453,36574359866791184122036249),(455,101167351988383),(460,131957301543053),(462,73450729886136926427529384),(470,6693467548053696636604553487810630),(493,1121529911972389045),(498,8892357580805304320145),(499,959381633421082768),(502,6855756539071442077305746848661588),(503,133606435152059),(505,127008761258150),(506,133603213525146),(513,50583642505248),(515,88514847244336),(516,1094503914618085530),(520,1058466322915647630),(522,9150679554580494622898),(525,119861063303371),(526,6604483851631446155306),(528,1058459725644046478),(535,58280760754238),(549,14564303000),(550,8670992145571644792974),(554,4501419935184466886730),(559,1094478076094898330),(576,8707921672962785788108),(582,515045622607832817354071015511),(583,531483586009358398),(586,391843406298734606),(589,2031729),(596,194620672491619),(597,194621209362531),(598,194621209395299),(600,15705358563),(601,16242229475),(602,16242262243),(604,1842027227269890082),(611,11744755745),(612,828762947018473530),(613,846779545021571229),(614,8375353294700285845542),(615,35667370430758767548620847),(629,837768498281513018),(630,1842075057703600176),(631,13282160193960348811304),(632,927841586246377526),(638,9187537018877153460378),(639,9150666051479267508390),(643,1116995520045957177),(644,62129588420682),(646,101167352037527),(654,8670987641972487217325),(662,102265185591326),(663,130307833036972),(664,131957301805228),(675,123314566171322526359732270),(682,129207784317098),(695,1121529911972421813),(696,1040455772025569327),(705,1103511116020621519),(706,70124486732194071539032209),(707,614090803558148201126666100911),(708,2434171436923259948307043318202417),(712,134706416484532),(713,136355885252788),(724,123314861355260900778098742),(728,1080993118353195051),(729,1080993118353318063),(737,7969714099905612644415),(759,12349530278),(764,16376553623),(766,409875948830457885),(770,1751936541212622854),(771,126457730384014),(772,1769950939722104838),(773,1787965338231586822),(774,14315123789751604543522),(775,1823994135250550790),(776,1842008533760032774),(777,15089887040847405711394),(778,4243246591742388658238),(780,262473514573395310948597170186),(781,14647165183078376472610),(782,14499591248083033849922),(783,118478862892864009660907566),(784,12617998506),(785,3186983),(786,1121529913046376658),(787,102816619479190),(789,1040432680737095734),(790,47834259185689),(791,34458075464566542386429992),(793,1382641371768242182),(794,136355079839911),(795,1117026313418793143),(796,3187043),(797,517972787932676158),(798,3187015),(799,1824012830908153922),(800,15052993570294320398402),(801,1080993118353580239),(803,252563344724350999822212349958),(804,1058460275534569670),(805,73450582312183786861117594),(806,8412701696994047139994),(808,3187027),(809,120960977617053),(810,133605428519069),(811,136355885326525),(812,279256165400182801),(813,66524144877606),(816,1085496717980950733),(818,391843406298734618),(819,50031738740750),(820,62127709175822),(821,133605830910135),(822,1040432681274695846),(823,3948017612972643278879),(824,355818457503318033),(825,396364600662482975),(826,47833453879321),(830,1058466323519676623),(875,1121523315976249510),(889,932332544577454225),(903,545000433816240216),(906,1085496717980852429),(909,136905506611353),(910,129207382008015),(988,131953073455153),(989,1080993118353580234),(990,495439944778072134),(991,62127709175878),(992,126457662546031),(993,125359158403281),(994,113813010628689),(995,113813011112078),(996,131956831797359),(997,279253966376927249),(998,35667370426252419142180911),(999,409875398806396959),(1000,409860003831472150),(1001,9150566947543889936406),(1002,103366643826839),(1003,1085492868750647503),(1004,1058459725644292241),(1005,545000433883349047),(1006,1094503917638443206),(1007,12215238719),(1008,100615380688935),(1009,5906235423),(1010,423355959239426062),(1011,1080950781651853342),(1012,8486326530506415726742),(1013,136349643120727),(1014,127005942538415),(1015,1116994967538450464),(1016,1058466873409683663),(1017,6752310054178901164064),(1018,16644243545),(1019,61029002969168),(1020,1026937277300465809),(1021,133603012305049),(1022,62128313196576),(1023,1058448728514674830),(1024,33249260347934903160397866),(1025,1094477526137757846),(1026,544969643799085081),(1027,6309281903255759478822),(1028,1094478076094898346),(1029,508940846511808544),(1030,1080983767806247005),(1031,1080949679992578107),(1032,114363101986887),(1033,10738720910),(1034,545000433883209784),(1035,133603280773279),(1036,8670739917045080899614),(1037,833232459436818520),(1038,101167352135703),(1039,128657491705979),(1040,12483739711),(1041,15436030071),(1042,131956831281259),(1043,15638249671),(1044,16644882551),(1045,120960977617055),(1046,517963990832963654),(1047,8486335540454718029974),(1048,1116978479696125980),(1049,136355885252797),(1050,16644489335),(1051,136354878374007),(1052,1040440377856114857),(1053,14631026783),(1054,3947882487389555646478),(1055,12483674175),(1056,544987237797462048),(1057,62128581632032),(1058,66528171753532),(1059,3959881776),(1060,136355885252793),(1061,9150679535886447435862),(1062,28412044404924499361996814),(1063,30238650343438),(1064,34088820342816),(1065,3959881759),(1066,7490080713748104462364),(1067,1044962122311065775),(1068,1837523629790265410),(1069,932341340871843994),(1070,102816753819818),(1071,32989308649504),(1072,100616455323807),(1073,119859250683962),(1074,86322065391674),(1075,481935193277063182),(1076,66524614721561),(1077,1080993118353195178),(1078,13825720415),(1079,6604483851631446155290),(1080,1117005969500332110),(1081,100066162303006),(1082,136351656362041),(1083,1040432131183337622),(1084,1116992766971658265),(1085,136351656386614),(1086,932341891634380959),(1087,15089945614031377539106),(1088,98967590600790),(1089,14315123807345938333762),(1090,136351925067834),(1091,136350046019614),(1092,1116992773750186014),(1093,1080977170870689822),(1094,103366643802285),(1095,10603716638),(1096,87971601793177),(1097,102815075917977),(1098,133606032556210),(1099,16309330098),(1100,986391133402873998),(1101,1080983764853260320),(1102,131955220422673),(1103,1062978718233223343),(1104,932341340804694166),(1105,1094504467595583658),(1106,508939747201507360),(1107,50583374004256),(1108,1094503917571162290),(1109,36876480672772091640733722),(1110,1085494517078286505),(1111,7674777888649368551568),(1112,1080992564033478686),(1113,1044962120432017583),(1114,1040432130981970062),(1115,1035941174596984862),(1116,1053955573106466846),(1117,531487985331060798),(1118,1026942225639629000),(1119,128653330300989),(1120,11678236735),(1121,126457662529622),(1122,28412671625756449282711574),(1123,120406858768467),(1124,1117026313418997970),(1125,355810761995763743),(1126,131957099716711),(1127,16241320039),(1128,102816686727318),(1129,102816686727321),(1130,131957100232815),(1131,1058472370229600461),(1132,129206173802669),(1133,545000433816109112),(1134,34088618819613),(1135,396364601467789343),(1136,4464643554371254550553),(1137,4243030393119402549274),(1138,4501514521223344439338),(1139,716158662750707862),(1140,8486484158686758821927),(1141,544759811656337900638982529122),(1142,6604483882421530288226),(1143,87971601817750),(1144,113812742193233),(1145,102816753819802),(1146,33249407921889691792883726),(1147,247613398103517356855681695750),(1148,2028404386888390116774549011906566),(1149,102816283836477),(1150,6161744005855072501830),(1151,119308287082633),(1152,1117021357562339383),(1153,522480784800964637),(1154,62129588371516),(1155,549505682710954044),(1156,8855274911783164182555),(1157,4353710854811471257622),(1158,435807789572486786967824457754),(1159,1053944579131490446),(1160,74961924013606009355878460),(1161,121510196510876),(1162,97310940299296),(1163,6604465837232668205078),(1164,103908010033184),(1165,97310940266528),(1166,136349642858551),(1167,36876480744837932821069866),(1168,9150422825756194070571),(1169,423388398255300637),(1170,396360202146021393),(1171,990912328639144095),(1172,113259898937422),(1173,16644776141),(1174,121504223101036),(1175,87421510336535),(1176,1058466322848465038),(1177,1085496717980573866),(1178,119858982215770),(1179,544969643463671840),(1180,96216797241383),(1181,279255616248348701),(1182,1058448728581857422),(1183,8855495625550381531290),(1184,36876591447815424003498039),(1185,3959832618),(1186,120410617757855),(1187,1053962723153674399),(1188,4353683833214512390169),(1189,30239791251481),(1190,120960977617083),(1191,103915594293390),(1192,96218677321870),(1193,103908009967648),(1194,1085463728604979342),(1195,6107627549),(1196,1116980129165148250),(1197,1058466323049865370),(1198,7416487435123968778406),(1199,1103448437078949944),(1200,131951059410991),(1201,3357699267022003896351),(1202,14765744330),(1203,1117027410178801816),(1204,1026942225639637192),(1205,936862535503962271),(1206,120407194779790),(1207,1080963428250878096),(1208,986391134678106271),(1209,136351858401432),(1210,120410617782426),(1211,41210976791860171221230402578684723230),(1212,302093037177474007727421743159),(1213,120410080493719),(1214,8560329705972183711912),(1215,932356186829086879),(1216,126456253759655),(1217,1035928531555958934),(1218,1035928531287408799),(1219,73449991975806942420074552),(1220,126457998663854),(1221,1094477526070509718),(1222,34156212967058508257304590),(1223,1094477526070542490),(1224,69823878640316744065187990),(1225,6107512858),(1226,981870486445580315),(1227,535978939030700055),(1228,1089954680358510679),(1229,14564311239),(1230,508958440845213713),(1231,133605831188693),(1232,1094498968963555482),(1233,120407261962393),(1234,1058466322915647686),(1235,553993337540182041),(1236,6715263390866586460175),(1237,3210012709596625584153),(1238,1094498968359362743),(1239,124807925784691),(1240,101167352160406),(1241,842220413479485488),(1242,32039412254177977467789318),(1243,8634067138824709456076),(1244,986391685037965471),(1245,4353823445353052389407),(1246,8670992143371883397274),(1247,531473140380385302),(1248,1053945129088696474),(1249,48383880978464),(1250,3468402267055859392543),(1251,2028466291749516060052333485178886),(1252,481935193209561117),(1253,36876296263881448235851818),(1254,134702725243050),(1255,128657021952174),(1256,3468253615829677219862),(1257,87421711687822),(1258,6107627552),(1259,8892389116998953074861),(1260,109963579097225),(1261,279240771163602966),(1262,4501550550020094935102),(1263,716156463458951310),(1264,549489738181656602),(1265,1099011914909311159),(1266,986376289995956366),(1267,3959816224),(1268,7748434238013682426006),(1269,4058707078016749674510),(1270,74962293205210260533797009),(1271,3468343687822224572433),(1272,133605361270971),(1273,391847254522282009),(1274,1053962723422486682),(1275,101167351947414),(1276,1085494518957400233),(1277,544987237260533792),(1278,8928908745346887942176),(1279,51683154133024),(1280,837755298839748666),(1281,121502343823392),(1282,12349530267),(1283,126455716888743),(1284,828762948696793241),(1285,133605831172274),(1286,67077994807387),(1287,51682952347677),(1288,4501537035372318023742),(1289,5718882510104550432793),(1290,6107578442),(1291,64878568783931),(1292,35666780058375670305382407),(1293,4501501001627026833463),(1294,101167352135835),(1295,34088887451673),(1296,3959881753),(1297,282281160255261575416230772770),(1298,3357699264821437128733),(1299,1085463728873414798),(1300,1058449279075868826),(1301,1094496219781808283),(1302,531485235478224958),(1303,87421510402081),(1304,1044962122311254216),(1305,8375353294700285845574),(1306,129207314800733),(1307,409861654911008797),(1308,6174728217),(1309,531485236350664766),(1310,67077994405917),(1311,6457126115804482863136),(1312,120960977592525),(1313,34088887451679),(1314,569508637365048019613859307578),(1315,414374600655503377),(1316,3468402267055859392541),(1317,1067478470241165512),(1318,73752592536779443454320793),(1319,601692660793096607532994494490),(1320,8670996651920655474888),(1321,129204361019453),(1322,1058470170803519662),(1323,508958441046540305),(1324,67074169126954),(1325,549489738181656650),(1326,1058472916629209118),(1327,64878568759358),(1328,517963990832963606),(1329,133605831123122),(1330,531485235276660767),(1331,720663362091008142),(1332,98417029406874),(1333,116010826260658),(1334,1044962122311065769),(1335,1121523315976364201),(1336,508936997617008665),(1337,1044962122311000233),(1338,6309335946452093329458),(1339,133603280773274),(1340,32438747398161),(1341,4949509648649100976788615798947899),(1342,124802153930826),(1343,47283161202736),(1344,1035914783298019358),(1345,3959808017),(1346,101167352135839),(1347,133603012305055),(1348,1089995918286594247),(1349,486447590205251631),(1350,1058432781501906974),(1351,67077994676253),(1352,66528171745309),(1353,100616052662426),(1354,1080993118353596618),(1355,128104850071694),(1356,8855495625552529318092),(1357,549504033309188158),(1358,101167351095319),(1359,102816216899757),(1360,120960977641626),(1361,1058466873409659034),(1362,4501550540123550482489),(1363,1117026313418735794),(1364,544998784213172286),(1365,9187028052740263297086),(1366,534850550051423518200377278608),(1367,4243246589543365197883),(1368,56826413414915290053197854),(1369,36876591452328370553708631),(1370,66499000144567690397483039),(1371,120410079993883),(1372,698105774689484831),(1373,8928935766943175507998),(1374,50033282244637),(1375,810743601982406719),(1376,133605831172279),(1377,8375371313497579864114),(1378,1085463729074946190),(1379,824258249557745814),(1380,74962366992199753001500882),(1381,67077994414109),(1382,8855495625551522644155),(1383,1053963273782280396),(1384,1094477526137757862),(1385,62126165450784),(1386,51682415476765),(1387,824246703410585742),(1388,101708986810400),(1389,1026942225773822109),(1390,2150183021712667094620374800023562),(1391,134156727582907),(1392,120407194804366),(1393,8412701700842472407194),(1394,932333094467453073),(1395,6309335972843594014818),(1396,95663484682265),(1397,102816686727327),(1398,1121521666105114777),(1399,50583373611033),(1400,134706416484541),(1401,1058448728716075162),(1402,8117553765420576366690),(1403,100066027610166),(1404,66526560649241),(1405,1053942376617959478),(1406,1053955574717079606),(1407,1094503917571096746),(1408,508940846780244000),(1409,508940846780121105),(1410,47834124779545),(1411,123615100291544634567647238),(1412,102266796204086),(1413,66524614664224),(1414,14315123789751940145186),(1415,12214255646),(1416,14905419600110645796898),(1417,102816485294234),(1418,819754099772031030),(1419,3357586662186302021646),(1420,1035927981598785678),(1421,8634058125027915120782),(1422,48383813484561),(1423,8670987648019868508330),(1424,8670987648019868377263),(1425,128108541165735),(1426,133605831172283),(1427,1121529913046163637),(1428,544999332492337208),(1429,1040428282691272873),(1430,8523422699330979070151),(1431,6308954141),(1432,1085481323207401670),(1433,6309335972843526832202),(1434,453136230334535913870138818642),(1435,279256165937053721),(1436,810742502202261534),(1437,103915862720668),(1438,103915862761628),(1439,4353710854812276563990),(1440,103366643630231),(1441,846779544954421390),(1442,5030631863655155108804512611426470),(1443,8634058125027579388063),(1444,62126366654481),(1445,1040432681274695830),(1446,100615985512590),(1447,932345739924988058),(1448,6161743979463571816470),(1449,7969822190145430036630),(1450,75263159357832243644145800),(1451,61357486868962056048664602),(1452,11878752288),(1453,4501487472134567903279),(1454,8412557569709665771688),(1455,8117274542246028476477),(1456,4501537040869876023343),(1457,120410684514446),(1458,1117026313418776754),(1459,66528171491357),(1460,8486322025807343861928),(1461,102815008735374),(1462,102815008759950),(1463,842269349196808334),(1464,136351858450599),(1465,423388947809566737),(1466,127008761299110),(1467,4353895520541424082966),(1468,127007083249801),(1469,1094503917571063974),(1470,1094503917638443174),(1471,6899884020519520125071),(1472,101716571013289),(1473,32342566113845914739662862),(1474,12215115839),(1475,837765749569536142),(1476,119858981978175),(1477,986391685037899935),(1478,7600842272125008134288),(1479,14631010397),(1480,981870486982688800),(1481,12550062113),(1482,7600878270131204579382),(1483,1040432681274720431),(1484,12214329398),(1485,846779546430947482),(1486,1491007),(1487,846779545021571226),(1488,103366643826845),(1489,819754099772031039),(1490,100066027626524),(1491,1058470170803527855),(1492,8928719584265591504958),(1493,133053121708095),(1494,120410080772283),(1495,102816283967639),(1496,4501487493027436552234),(1497,8634098642579275219111),(1498,1085496717980590253),(1499,596758131813984847204153942184),(1500,1053944579802652841),(1501,8966144564796388343986),(1502,36876591447815424607707186),(1503,8043492043707663343646),(1504,990912328639144093),(1505,32341053341204886864650251),(1506,119857371389982),(1507,12214517823),(1508,115459191160925),(1509,2711851),(1510,109412682432649),(1511,10604380193),(1512,549502930240544813),(1513,1080977172481056822),(1514,1058460825156141226),(1515,4501284809600976281629),(1516,4501523517975896342554),(1517,7600878243190485016591),(1518,34088820277277),(1519,134706416558269),(1520,1085496714558021774),(1521,50583642439712),(1522,495422350444281870),(1523,4501537039219601948703),(1524,531486885618106430),(1525,101708986581021),(1526,7600770183740147687454),(1527,8966176093294126809288),(1528,8670996655768945770638),(1529,128106460790951),(1530,927827294809628700),(1531,130305752514731),(1532,544998783004925981),(1533,119860794867915),(1534,702613224688320544),(1535,851281496925184150),(1536,100616052662429),(1537,133602945056918),(1538,133602945056927),(1539,70730646931628243079651470),(1540,515045623493308057539496787994),(1541,96218006151313),(1542,8855225373286976061456),(1543,100616052662414),(1544,824246703410593945),(1545,8707921672960638042284),(1546,101167352160422),(1547,1116991675178483832),(1548,932346290217803935),(1549,120408805466254),(1550,133049028091990),(1551,1058442681200779430),(1552,130307833028780),(1553,1117026313417965631),(1554,990912328840593562),(1555,9150679559526753444023),(1556,614091710363008705866069606569),(1557,73450729886136926427553966),(1558,9150675030637351862389),(1559,124806650757288),(1560,8412557571359201657000),(1561,36876591447820373215297586),(1562,1090003059340124272),(1563,1089990967061004381),(1564,1116992770998689846),(1565,129205234262191),(1566,62127708831773),(1567,62129588371485),(1568,68915671624569631903293594),(1569,103911433003100),(1570,1116976276780580896),(1571,1040432131183337627),(1572,136899801776158),(1573,1040418382992457758),(1574,103366643867818),(1575,127004197216286),(1576,737849139562564882072722587692),(1577,8375664084311025746090),(1578,1121521114201645228),(1579,103366643867802),(1581,549505682710954013),(1582,74961997935707891241967775),(1583,9003105611335123484846),(1584,1053941280395296874),(1585,927840490828922958),(1586,549472143847800858),(1587,128658296397871),(1588,102266259095598),(1589,981870484633411611),(1590,481917598943272974),(1591,128655343706227),(1592,100065758928919),(1593,4243030392569445408790),(1594,517946396499173414),(1595,711654509138894875),(1596,837756402310529047),(1597,1035926881885814886),(1598,4058639521273291726862),(1599,31133308234819161901359135),(1600,35666521691354353029660703),(1601,549472143847866394),(1602,98414411309094),(1603,8966176086144348250290),(1604,1094498966815842487),(1605,8966176069101918019757),(1606,299617156619161784526542594073),(1607,8892393620597305114769),(1608,279256166004154393),(1609,134156727550135),(1610,1294399),(1611,10603716655),(1612,549504033107984443),(1613,16241319991),(1614,67078129041470),(1615,128656685785135),(1616,508965588342104111),(1617,1099011913835569335),(1618,3800452665383265624078),(1619,3468402267055859392538),(1620,5771804705),(1621,7919747131),(1622,66526225326128),(1624,549504033309384766),(1625,9150427300216481235004),(1627,33247747701406211737231398),(1628,5963300801112129927959924936359976),(1629,1085494518957334697),(1630,103366643851418),(1631,103366643851421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1262cc4c70625 0x215c0b784ff0322 0x9645114b45906a 0xc442f282598abe) (w 0x131c62c8213042e 0x17340bc86fb0eea 0x10bc3be852501f6 0x32be39f82e11447)) (q (w 0x158c13b86110b51 0x20f40f782bf000e 0x1bec3a985ab1786 0x3ec2f985cd02f2) (w 0x10bc0d3820d05c2 0xc3c2d685e48ac7 0x1c4410685630f02 0x173439f82e1195e))) (q (q (w 0x10bc3be852501f6 0xa5c4f187288ac7 0x15fc2af82590efe 0x5e425286fb0eea) (w 0x118c0e082d484b3 0x11a4237877301ae 0x1b0c53f82590bc6 0x70616c82e905ce)) (q (w 0x3ec2f985cd18b2 0x158c217877d0a4a 0x157e2c3883484b3 0x5bc61885c70511) (w 0x16843948a6f10ae 0x21fc0d7865f0956 0x288c16c82e50c42 0x1ddc3ba855f04b2)))) (q (q (q (w 0x5e43bc84a50df6 0x9662b1877d01f6 0x17345c981c10625 0x10bc29280fb0be6) (w 0x964388820d0ac6 0x273c4d641c18efa 0x157e300884a84b3 0x1734187829305f9)) (q (w 0xbf60d382e10be6 0x2c34127841d154d 0x1dd417081a705fa 0x10bc2e684a50df6) (w 0x1c440bc84ab0c72 0x1e042ca877f0abe 0x70407d8601106a 0xbf412c873e85fb))) (q (q (w 0x20d42ca877f0abe 0x3ec0e086010f02 0x3ee252842f0a02 0x7060b785c70bdd) (w 0xbdc388825990ae 0x5e43bc84a5178e 0x161c38842fd81f6 0x12943bb8bc705ee)) (q (w 0xbcc39f81790ef2 0x234a20ec2fd01f6 0x152420e442f838a 0x155c62e8b74883b) (w 0x1c4442b816f0ab2 0x1df45e382f7192a 0x1de407d82fd083a 0xc4a07dc4a502f2))))) (q (q (q (q (w 0x233a0bcc4c714a6 0x279c39f8be90cd6 0x5e43bd82590ef2 0x19b212cc107098e) (w 0x215c0b784ff032a 0x96612c849a85fb 0xb940d582971365 0x142428580230626)) (q (w 0x77c07d86fb0eea 0x149429985cd098e 0x5e43bd89e70e7e 0x20ea011c729098e) (w 0x66c16a80cf01ae 0xba436185ff0a16 0x211c39f830f05b2 0x8e12c80228357))) (q (q (w 0x32e40ae8ad11751 0x1834311826d03de 0x35c4c9877284b3 0x148427e83630176) (w 0x7bc0bd8258883b 0x1bec3ba841d0336 0x1cfc3618293020e 0x279c17282e905ce)) (q (w 0x14e46548a7f0626 0x17ba12cc26d0e22 0x964301449b8526 0xc4a12cc0230a92) (w 0x12ae2e8873f1726 0x12ac0838b610e21 0x574403886a8957 0x13f64be84dd029e)))) (q (q (q (w 0x152427e85bd06fd 0x1de464d87110a72 0x12ae39484ab0b4a 0x22043bc84f909f9) (w 0x1dfc0f78b2702c6 0x10742e5819b0366 0x41c39487110bfe 0x1cfc38885390a92)) (q (w 0x12ac17486c305c2 0x6cc44045578ef6 0x1c4427e841d09f2 0x169464d8779164e) (w 0xba439f86c30aae 0x14e42a484ab05c2 0x1076394877b0e22 0x180a255c0d71545))) (q (q (w 0x15243bd8259083a 0xb6431042598046 0x66c5c98313083b 0x3284285873f09fb) (w 0x14942e6853901f6 0x8e011871104b2 0x32e212cc02d0821 0x2bca2abc60d0c46)) (q (w 0x914313855f80ee 0x161e04e82908ac7 0x1cfc2d4c247190d 0x173c2e8877f0ee6) (w 0x131c4f345e38b96 0x1dcc25586c28cdb 0x201e234846f08f2 0x5e638881790ef5)))))) (q (q (q (q (q (w 0x1a9241dc5d11939 0x14e464e483d813a 0x2e2a2f1c5e31097 0x1145c986e112a6) (w 0x66c01689310ec2 0x13440f781f3065a 0x1cfc257877902c6 0x173c2e8877f0ee6)) (q (w 0x178c394884b0b96 0x178e29c802301f6 0x5e243fc29315a5 0x1cfa0bcc77b0bc6) (w 0x5bc26389e70ac6 0x158e388877b0966 0x1cfc0da89531011 0x1dec2b184c70cda))) (q (q (w 0x12bc3bc45638e22 0x279a2f1c5a51936 0x19b63bd85e31952 0x21643b083450759) (w 0x12842378477100e 0x1dec3ba87530946 0x1cfc65484ed0c9e 0x147c10783bc875b)) (q (w 0xb5405d81c6841f 0x18820e3c3630a2e 0xb640e3820f0a26 0xf0c1e487610626) (w 0x32a4336873f075a 0x1ca42b185f50be6 0x200a0e3c77b0bc6 0x71c0bc420f8faa)))) (q (q (q (w 0x3ec0d541798046 0x6ae2e685250a66 0x13220e3c16f0a19 0x1a943f687111942) (w 0x6ac1498875054a 0x3ec2e68aab0f02 0x8c0bc85010962 0x6ae1fe894c8047)) (q (w 0x32841708c590e21 0x13448743ad81f6 0xeb439f44c982de 0x149427e850a875b) (w 0xeb42f5853301f6 0x2712011c1790046 0x14643b9836308de 0x11320bcc1071532))) (q (q (w 0x274c370817909b2 0x6c439f853117fa 0x1f6410081ff036a 0x14dc3bc8761009a) (w 0x8142a485350a9a 0x131c08382190d0e 0x5e6011820d0e22 0x1dfa1d6c77b1956)) (q (w 0x1dcc06f83f51176 0x7fc02486e114ca 0x5e41d6873f036a 0x8343888205020e) (w 0x1dec01182190d0e 0xeb6024811282f3 0x21b2226c62918a1 0x20f45a544ed8092))))) (q (q (q (q (w 0x138c026833a89fb 0x1b0a1f9c20107e6 0x11bc23c87730caa 0x186c226450b88d2) (w 0x5bc3948271052a 0x81437d877507e6 0x86434382170426 0xb8410687110bd6)) (q (w 0x9c42f1862a84e3 0x5e43bd83110526 0x8c1068711098e 0x15fc649427185c2) (w 0x142c18882930bce 0x1de42d288cf0e52 0x5e42f582e104e2 0x8c1068711098e))) (q (q (w 0xf2428584a084e3 0x1340b787610966 0x178c0fe81ff0e52 0x9c439f85b3036a) (w 0x1c441028549098e 0x8c10c8687041a 0x5e60bc85f50ef6 0x13b2138c533142d)) (q (w 0x2b9c0ff444d809a 0x17342928be9089a 0x1a1c0bc853301f6 0x83438882050432) (w 0x5bc568444d8046 0x2142276c29310ea 0x8c1068711098e 0x1ca42d085888a1b)))) (q (q (q (w 0x2d141f985ab02de 0x83438882050a92 0x5e428082190d0e 0x8c184844d0bea) (w 0x208c2ce85888ac7 0x143418485630ef2 0x11342fa81790046 0xb842c4450d8572)) (q (w 0x11342fa80230b56 0x140428684b50aba 0x161c4b9456382f2 0x7f42f781bb0492) (w 0x12c42b1883502de 0x81415c850d096a 0x1404011820d0e22 0xfd2286c44d02f2))) (q (q (w 0x22042be81af00fe 0x1ca464d8b270496 0xfce1f9816b02de 0x1694467866b0e51) (w 0x20a21f9c3f30ef2 0xfce1f9883505fa 0xba416980d30d85 0x16ac2c4856385b2)) (q (w 0x12d4125855d0bea 0x864343844d07e6 0x8c102820d0e22 0x1cfc0bc85010a92) (w 0xc8c42445878a1a 0x99415b88390676 0x8042fc809d009a 0x20d40b787ed0c4e))))))) (q (q (q (q (q (q (w 0x12d4258824b0b0e 0x1134286873f07e6 0x1c4434381790a02 0x8c102820d0432) (w 0x1bcc37040238a92 0x329c05d8995018e 0x12bc5ba41798ee6 0x1804656878087e7)) (q (w 0x29fa226c0230efa 0x1df430087810a0e 0x1136226873f0046 0xa3c1458169176d) (w 0x151c2628507813a 0x1a1c10a82110c26 0x1ddc3ba839b13da 0x77c3be86010df6))) (q (q (w 0x2d2a286c2050ef6 0x1434461891100f2 0x21a414988750d4a 0x18043c08b0b0622) (w 0x1df426382e1089a 0x13f443a450d8046 0x1de418888690526 0x18043c0850d0a76)) (q (w 0x8c3be84c705c2 0x1cfc2e881070bfe 0xd8c1bb8178898f 0x1d842578a550a16) (w 0x150c2a2877b0ef2 0x1a1c39f81070a7e 0x41c2ff87110416 0x1134263873f0ba2)))) (q (q (q (w 0x8bc3288b0c82f3 0x11bc23a856707da 0x5e43bf8c1d108a 0x174417084c70e22) (w 0x3ec37d87750e7e 0x8c3be86010f02 0x141c43a4179889a 0xc4448886a50526)) (q (w 0x1ddc3bd824b10d2 0x5e45c986010f02 0xc42117c0230efa 0x8bc29d877909da) (w 0x1df40bc8b930c02 0xce45dd422f8046 0x18dc38a81710496 0x1dec3bc8761095e))) (q (q (w 0x1c4429f85430a8a 0x158a1f6c6010eee 0xfb4117844d8496 0x8be0bc80230efa) (w 0x1dca1f6c0df07e9 0x41c2ff85cf07de 0x28ec3bd822f02f2 0x5e2117c22f020e)) (q (w 0x1df430087811966 0x2f0436143ef8046 0x11bc23c83eb0ee6 0x23b42b144c788d2) (w 0x18043c08c1d01f6 0x5e4117877f0b96 0x5e6011877d07de 0x8be2b284c71089))))) (q (q (q (q (w 0x179a1f7c5ad0621 0x142c1f7c3ef0bd6 0x16543bf859b1952 0x1df4300878102f2) (w 0x113439f44c78046 0x16543bf84c705c2 0x1df4300878102f2 0x36457940238046)) (q (w 0x3254179873f048e 0x8c17b8711178e 0x1136050862682f3 0x2f1c64a84c782de) (w 0xbdc38882f30e7e 0x180418644ed8046 0x13b425985b30aaa 0xbcc39f81b502f2))) (q (q (w 0xbdc3888bc7192a 0x2844c541798046 0x308c258816f061b 0x2f1c64a82f30e7e) (w 0x13b601182f70e22 0x8ba27ec1c51411 0x1e04276877f183a 0x17dc2f880fb0c02)) (q (w 0x8c179873f02f2 0x5e4482877a845f 0x2bd2276c22f0efa 0x11e43b986c301ae) (w 0x1df4276846908de 0xbcc39f80fb045e 0x3ee0bc877b0046 0x8a0bcc1fb16d5)))) (q (q (q (w 0x33c62b422f978e 0x1cfc64a82e90d86 0x3ec16c802305e6 0xff42bc4023845e) (w 0x8be061860481f7 0x12bc276c16b0dad 0x142e17983108a0f 0x17cc472450d85c2)) (q (w 0x158e23485e68a8f 0x14a629483750a3d 0x2d222c3c3f708c1 0x2ec45045898246) (w 0x66c10281fe8b5b 0x17d605d8c828bc7 0x80230dc29b0a19 0xbcc4864629805a))) (q (q (w 0x18de53a81fe8c57 0x1812049c0930c09 0x2f5a336c0c30082 0x1bee2e886d785e6) (w 0x238a401c53b0ef1 0x150c2ff480785e6 0x20f610689e69047 0x9de0f78277057d)) (q (w 0x214617082f315b1 0xbcc13b486d824e 0x9e213bc2e10ba2 0xafa13cc1e90be6) (w 0x1140fa487585e6 0xfc01c860e9187 0x239663886e091c7 0x174423780c7149d)))))) (q (q (q (q (q (w 0x174417980c710de 0x23b60d8851e90df 0x7560e481d50a3d 0xafa1f2c3e307c9) (w 0x1aa15fc2f30c5e 0xbcc557462f804e 0x24462ca877e921b 0x29b2498c5db1931)) (q (w 0x9841444953832a 0x2a44361499584ba 0x271602282fe9367 0x2c24e9c1690bdd) (w 0x160436849ed86b2 0x209446687a49413 0x285e14d8310919b 0x288e3d7853d0edd))) (q (q (w 0x28ee2e685cf0f11 0x229a527c29b0d75 0x127c21c87710796 0x294e2e5878c914f) (w 0x29962cc859f0f6d 0x1e3a11bc633046d 0xd424a463388de 0xbac1768b1494db)) (q (w 0x29d64ea872a94df 0x246a53fc08b14c1 0x72c178491b8526 0x32a548c2d305ae) (w 0x1852065c60b0c2e 0x28242dc460b8a7e 0xc5c18d84308c2f 0x79c10080209547)))) (q (q (q (w 0x2aae102802d02ba 0x2f9211bc149046d 0x5945404aaf8416 0x17fa0b2c8b10dda) (w 0x19943954a81992a 0x11bc2e785e695cf 0x294e2e78a5295eb 0x2d162e685cb0f5d)) (q (w 0x1f325b0c2e90d81 0x169c4dd47cd8662 0x26fa5c9c22d1377 0x1e2a197c32f086e) (w 0xb424a4ba98a66 0x127c21c8694976f 0x14cc3b648a7914e 0x2fd44204bbb8a7a))) (q (q (w 0x210645384790da6 0x1a42453c35f0029 0x227644e86850792 0x2f062a285430ed1) (w 0x127c1eb84390f69 0x13e42704bc38942 0x169c2d18730978f 0x2ff610e81fe97af)) (q (w 0x29c43764c23835e 0x2f6c36c4c518db2 0x247443c869c97b7 0x31c4048869890f3) (w 0x317617b869a98b3 0x321e11081690401 0x146220fc41f08ad 0x11c4201445794a2))))) (q (q (q (q (w 0x328614d880a94a3 0x107e24f841f01fd 0x127c07f84510859 0x32a601681f481ff) (w 0x1cd2656c79f02b5 0x17643b54caf892a 0x14e43b64cb38ec6 0xa6c33f4cb58a8a)) (q (w 0xc441058cb98d2a 0x123c3754cc18626 0x33162378be29987 0x1b3a663c46f0d11) (w 0x2fc3c54cc985d2 0x172c3bf4ccb8d9e 0x333e14d88dc999b 0x334636c8a170de1))) (q (q (w 0x107a669c2e91089 0x133a20fc0c70bba 0x312c37444cf8662 0x1d8c06086c099ab) (w 0x33660b685ee99af 0x279c16181e305fd 0x78e2ee80c705c2 0xc540ae8293051d)) (q (w 0x166c36942c383e6 0x49c3324cdb8d76 0x1dcc04b872a99bb 0x33860bd81ee99bf) (w 0x2b42671c19b17c9 0x89c3174ce582da 0x49c17c83148c5f 0x33a62f0831099cf)))) (q (q (q (w 0x11b4250838108b1 0x33ae21c89d48703 0x202e188880b1991 0x56a25cc4b910b1) (w 0x12bc46a425f84be 0xf843174ced8f92 0x33c62e8874a99df 0x3c2679c0c70e45)) (q (w 0x107a67ac47b0112 0x1ec267bc78f08de 0x9d446549219242 0x232e14d8ce684eb) (w 0x78a67cc5950edd 0x2a7464141e385f2 0x6cc29581dc953b 0x4d433c41dd804e))) (q (q (w 0x24443c04cfb825a 0x1684546491194ca 0x17343d64a8d8b4a 0xa6c21c85ba99fb) (w 0x104c20c80b08b77 0x1f362d387cc99ff 0x2ce2680c5cf0f15 0x1b4a681c2ed05d6)) (q (w 0xa6c3b84a4f949e 0xa6c60b4d058e4e 0x16943944b15962a 0x1ea2394cbd70ef2) (w 0x233e46787790b3e 0x1ba2683c2f70625 0x2ca684c6f10b2e 0x1b02685c4450112)))))))) (q (q (q (q (q (q (q (w 0x8c45de4d0d825a 0x5ce0c48172977b 0x75e17781d701e1 0x2892064c0c90c1d) (w 0x150c4ee42ef823a 0x3141b5845a9a1f 0x7240ad436b8bb2 0x34462d086d88393)) (q (w 0x344e2d0859d0e61 0x31bc3a685db0f5d 0x1d3c0d387b09a2b 0x1d3c2ed87b09a2f) (w 0x1bac2ed86da9a33 0x1ec42ec878e9a37 0x347e2e887489a3b 0x1eb2224c40d0891))) (q (q (w 0x1baa690c74b034e 0xd8c2324d238b9a 0x1cf402286da9a4b 0x34a62ce87a49a4f) (w 0x218a695c5d70ddd 0x4744e848638ba2 0x2a3654686d8823b 0x34b636d85dd0dc5)) (q (w 0x13aa697c4c11825 0x172c3a644eb8ba2 0x166c3a74d318ba2 0x173c3444d338e46) (w 0x34de2e787869a6b 0x1aba69cc5990ee1 0x4cc34c4d3b8266 0x166c3da4d3d824e)))) (q (q (q (w 0x16943554d3f8e6a 0x23c07f4d418d3a 0x1e6c0ad40ff8876 0x351619887a69a87) (w 0x1d3a6a3c78502b5 0x73c1994d498886 0x352434f433395fe 0x352e23c86d29a93)) (q (w 0x1b3a6a6c4790d81 0x4c434c4d4f88f2 0x48433b4d51824a 0x1d826a8cd510cf6) (w 0x168c3c34d399a72 0x16643b94d538ee6 0x16643614d558f1e 0xdc3444d578da6))) (q (q (w 0x16643da4d598ec6 0x173468f4d5b8efa 0x35761bb8a549a3f 0x21226afc9d50f0d) (w 0x11bc42145838b06 0x1d1c2cb874e9ac3 0x16542cb87a89ac7 0x359e2ce87b69acb)) (q (w 0x35a63b783cb0d25 0x35ae3a786fb0da5 0x35966b28d670f55 0x9144c14d678bfe) (w 0x33e667c87709307 0x1ecc6b6c59d0f4d 0x35c60d38c649adf 0x35ce39e85dd0ec5))))) (q (q (q (q (w 0xb4a500ca010e81 0x8b437d4a1d943a 0x26c604e89b09aeb 0x35aa6bbcd310bfd) (w 0x91c5d04d6b845a 0x35e6364815a9743 0x1b823ddc3750f75 0x11e45fa4d7b8b3e)) (q (w 0x1abc21d877c97eb 0x19e41eb86ce9afb 0x1e9c2d1877c9aff 0x1b2c2d186c29b03) (w 0x1a7c21d873e9b07 0x1a5c21d86c29b0b 0x362606d8a929b0f 0x1940358359002d))) (q (q (w 0x1ae0ed8398802f 0x31620edc2eb197d 0xbcc162439984da 0x28de1798a36858b) (w 0x248a62cc4931949 0x122c08e4923890a 0xdae248836a823b 0x1f52245c5d91761)) (q (w 0x124c63f449180f2 0x2ec62d38c808fab 0x192a470c59911c1 0x12244fd464b8472) (w 0x27ee2428a568913 0x16ea3e5c2f70f95 0x89c0ee45bb8b36 0x1f362a087cc83bb)))) (q (q (q (w 0xe2a52bc26117fd 0x17544bc438b8b36 0x2ffe1258c5e92f3 0x9da5adc5db16b5) (w 0x150426742778be6 0x317e1808ca0899f 0xc3a5dec5d51779 0xbd449b4c7f85ee)) (q (w 0x125e24b88c4926f 0x1232462c4871785 0x544614448d8b3e 0x121e24388409787) (w 0x247a420c2f314f5 0x223c668491f8a76 0x1216242886e94f7 0x15d21b2c49306c9))) (q (q (w 0xc0c5d84493895e 0x21be1798c728607 0x25e20eec2ed03b9 0x168c26749798b4e) (w 0x2ec62d38bbc899f 0x290a5dec2f317b9 0xc1424b4a4385f2 0xfbe2fb83ee97bb)) (q (w 0x247a3ddc6610f75 0x168c1b2491f8ba6 0x30a61e58c5886cb 0x56a1f3c32307cd) (w 0x2ec6324c73839e 0x1a1c2cc86949903 0x2fb65f686e88d0f 0x32863a383310e79)))))) (q (q (q (q (q (w 0x1a7a652c5d70d01 0x17743444cbf8bae 0x167c3774cd18d02 0x150c4864d8b8dc2) (w 0x363e5c788449b1b 0x21aa551caa30ea5 0x10e439f4d9183b2 0x1e9c2a0876c8e7f)) (q (w 0x14ec3d447c18f82 0x200c3bd4d938f5e 0x7fc28a86069007 0x17a423489648a2b) (w 0x1d2429d87469b2b 0x1b2c29d86cc9b2f 0x1e1c29d87889b33 0x36762e587b69b37))) (q (q (w 0x1a026cfc5971931 0x14f43b44da193f6 0x1d2c29a87469b47 0x220421c8c169b4b) (w 0x34ae69586da9b4f 0x1d2a6d4c4690fe1 0x10e43be4dab8bae 0x1cfc3a74dad8f6a)) (q (w 0x1f863f084d09b5f 0x2b4a107c247041d 0x39c0344db1854a 0x4cc34f406980da) (w 0x36ce3258aa681cf 0x1fa612387e91315 0x189a6dac1391525 0x260604e88d31302)))) (q (q (q (w 0x277a6dbc13b1125 0xb843a649df8092 0x36ee04082909b73 0x2baa6dec0490285) (w 0x45a6dfc7f5038a 0x338c16b4dc18096 0x17fc2d78ad29b87 0x21409e80ae8b5f)) (q (w 0x371e21c80229b8b 0x6d46e4c24505ad 0x128c2a683149b97 0x49c35a454d8bfe) (w 0x49c36f4dcd825a 0x374609386e89b9f 0x23fe05988ff015d 0x1e2a6e9c0d31b99))) (q (q (w 0x1e3a6eac74b0bba 0xddc3034dd78b9e 0x376e2e687b09bb3 0x1dba6eec1371821) (w 0x52c2b54ddf8662 0x2e3c66941498292 0x2844c14cd38d8a 0x10e43bf4de19182)) (q (w 0x359e6f08d669bc7 0x150c3bc84391abd 0x357e6f080211ace 0xbe44478dbf13fd) (w 0x359e6df8c9493ff 0x275421c88030bfd 0x372c4ff8de19aca 0x12c46d949ff9abe))))) (q (q (q (q (w 0x357e12382d7036a 0x1fa42fc857f15e9 0x91c16982d91abe 0x249434449ff93fe) (w 0x2843b181170092 0x223c3898dbf169e 0x1c4a6d9c2f905ee 0x27fc3c38db31a1e)) (q (w 0x37964ee87869b7f 0x36cc6df8dcb1b36 0x377c3d449ff93fe 0x36fe1058c6c9b67) (w 0x377e23782e107dd 0x36fe3568dbf0ced 0x2ca26f3cceb0045 0x160457a8307860e))) (q (q (w 0xc2a594c2f30e9a 0x1e1a6f4c46f0b02 0x343e3a082f31a1e 0x37963a082f31bc9) (w 0x37ae111816903f9 0x37b611d89d302b5 0x2cc05a813d0029 0x5a41ff8323081a)) (q (w 0x2146f682870106 0x1a9c04e85e7171e 0xb841888293054a 0x1d0417987850b02) (w 0x37946cd8bb50f1a 0x379c3018d0f18d2 0x1a9a1ffc4b313fe 0xc4414982a50ff6)))) (q (q (q (w 0x1d0417982e1081b 0xffe4ff8de707fe 0x17c420649ff8b9e 0x218c12382d305b2) (w 0xffe1ff89ff14a6 0x23cc0e28187056d 0x2841228aeb0522 0x1fca206c2f9111e)) (q (w 0xb64230824500f6 0x103450183ff18ae 0x26264c48460881b 0x129c475c46911d5) (w 0x1dfc60e877b108a 0x359462b82d90ef2 0x27fe206843907fe 0x8421c88230ef1))) (q (q (w 0x372c2068d671aca 0x148c496440d93fe 0x241a3bcc51908c6 0x23ac183c581060e) (w 0x1d343a48581094e 0x29aa411c2f30e8e 0xa4c23088eb8102 0x127c496c31108d2)) (q (w 0x208c2ff8d9705c2 0x270c1e586809047 0x1af41bb873d1b6a 0xc1c234847908c6) (w 0xbcc17c874d111e 0x1d1c2a0873c860f 0xb8449689069387 0x17fc3bc83771386))))))) (q (q (q (q (q (q (w 0x148c6ca47798b02 0x15043b783770a32 0x1d343d482e10bfe 0x208c18384b30ef2) (w 0x371c1ff8d65081a 0xd3c1a980b4860f 0xffc1378306881b 0x11a46e3849e84df)) (q (w 0x2122137c26f060f 0x9245438579082e 0x208e6d187a48ef3 0x20c52b80eb05e1) (w 0x3ae12282d70396 0x315c075809d1889 0x9bc4c484691a62 0x172c6d940eb87fe))) (q (q (w 0x17ac214832d1662 0x13043268ccd0872 0x117420785190906 0x19844c480eb07d6) (w 0xffc301826f168a 0x34c45a28dcb0966 0xc1c23040eb84de 0x1744650426f87fe)) (q (w 0xffc1fe826e860f 0x34c5c840eb81d6 0xffe06c8c9484df 0x37843c6886519a5) (w 0x3ac15c8b4507fe 0xbcc594874087ff 0x103c5a28de0881f 0x367c3a0486587fe)))) (q (q (q (w 0x21945a287871b36 0x32521ffcdc707fe 0x160451e486581b6 0x17fc6c98d971b32) (w 0x37c5a2886501aa 0xffe6b280eb07fe 0x1dcc06989b30efd 0x37c075826f0872)) (q (w 0xb843f9426f81d6 0x1f403b89d50e82 0x371c13780eb081e 0x1dce1748aca881f) (w 0xb843608da90bcd 0x1dcc36586bd0a82 0x1fcc5078a088fe7 0x1fc06a8d771a62))) (q (q (w 0x9bc2078dc710ca 0x9be6b280eb07fe 0x208c29d85410ed5 0x1ba429d86ea87ff) (w 0x1036206833c881f 0x1fce03e807f0af9 0x16e2411c5d11a4d 0x371c2bf82931052)) (q (w 0x1dc03f85790516 0x3ae075826f00fa 0x9be09a81330ced 0x219608c8a931181) (w 0x1b8a483c1191525 0x260469e492d94be 0x26ce0938d2c9313 0x27fe2a185970bfe))))) (q (q (q (q (w 0x262407589071ba2 0x3ac43289070042 0x280e08c898490cb 0x37446e989ff0041) (w 0x3ac4328a031182 0x27fe08c8d8890cb 0x49c377890d0db5 0x26264ff89889407)) (q (w 0x1bbc36d8d8d0041 0x23046e88989024e 0x2306075886513fe 0xff4124809d13d1) (w 0x27fc6e68d3d1182 0x373406a80eb10ca 0x2196075886513fe 0xfac09389770ddd))) (q (q (w 0x372c1228b450106 0x21404e8dd10b2e 0x156a460cdcd1a7a 0xf841df8515104e) (w 0x32544964515809a 0x37442cb8127104f 0x22da496c0eb120e 0x49c496840f0a2a)) (q (w 0x180c4328bcf044a 0x33ea28ac0eb120e 0x1dc06681150092 0x134513492d8232) (w 0x22dc0268cee92ef 0xa9c0938b3913ba 0x1dc148828b02d2 0x374c64a89b300fa)))) (q (q (q (w 0x34f45e78dcd1ba2 0x3ac08c8515125a 0x1b9a28ac60310ca 0x357c460492d824e) (w 0x3ac432851513fe 0x14544ff8dd11406 0x1341a648c181d6 0x230420788b706ee)) (q (w 0x27fc5e7892d024e 0x103e07588650a2a 0x103c1fe82490105 0x373469e809d010a) (w 0x354075851513fe 0x3ac28a89ff1b9a 0x9244178a8681d7 0xbdc6ce85fe881f))) (q (q (w 0x1eac6b287210a86 0x103e050840f01d6 0x1eac0168c590045 0x45c02486950796) (w 0x103c5a787710142 0x150c540840f81d6 0x3ac6b287ab0e42 0x145607587b70b96)) (q (w 0x17fe3c08b570c0d 0x1aca417c205191d 0x2604414878101fe 0x230667b878090cb) (w 0x1e3c432874f024e 0x103c3788c95024e 0x1f543c0486581d6 0xd8c1bb87710f56)))))) (q (q (q (q (q (w 0xff42be84670962 0x1c8428a824910ca 0x1456075840f0de2 0x18c400083351431) (w 0xdac2b582530466 0x372c3d884a70aca 0x1d7c383826d0572 0x17fa000c3f10baa)) (q (w 0x31c2ea8667005a 0x1eac3c080010e9e 0x359428a840f0de2 0x6075878f0f6e) (w 0x17540008a110ee1 0x32543d58d650f6e 0x6075878f081e 0x46af88c10e9d))) (q (q (w 0x103c3788127192a 0x2692000c51501d6 0x1f2a119c37715c6 0xb846324253854a) (w 0xdae1238838866b 0x2d72207c11f0d45 0x14561008203031a 0x17fe25e81571a5d)) (q (w 0x18c634a8a790e9d 0x21ba3eac38d12c9 0x23443748398116 0xe661cc88e490cb) (w 0x230633f8b490e45 0x19e2095c12b0ced 0x1a5a472c129025e 0xff4415412b8256)))) (q (q (q (w 0x2626048886e9303 0x14624ffc2e11209 0x4aa501c4bd0982 0x4a435e412b91ca) (w 0x14dc3d648e58d3e 0x24dc3a74a099776 0x1b8c66186de9423 0x1dc42cb87689433)) (q (w 0x28f614d8852944f 0x1a22535c1350d09 0x49c3714a81826a 0x2b8e09386ea9597) (w 0x1ab2524c1071491 0x41c24f4b298266 0x41c1798a2c96af 0x2e4630d872a945b))) (q (q (w 0x20025b9c10716e5 0x14f43b14801840a 0x2a945214c1d8f12 0x1caa24fc107093e) (w 0x28243b54aa58b4a 0x41c64c4c459776 0x56425e8aa69933 0x1e942d287329943)) (q (w 0x1e9c2d287348f4b 0x16962d2867e9987 0x1e2a666c1070941 0x1e1a669c7630792) (w 0x27146344aa5954a 0x2d2a4e2c1070572 0xb7c2854c6995b2 0x1b7c1e486ec8a17))))) (q (q (q (q (w 0x33de09686c499df 0x2c02687c08d13b5 0xa943534b0185ee 0x34be5b986809a5b) (w 0xb54169824116b9 0x406083810096bb 0x6e26afc24b1381 0x4d45b94d67804e)) (q (w 0x36360698a769aef 0x2f1a6cfc3c90f59 0x13b40ad4bc782d6 0x1a8c0998a709b47) (w 0x367a6d4c76d0e4e 0x41c1d983b106ce 0x36ce05d81009b3f 0xc42075c10701d5))) (q (q (w 0x58c39a441d883a 0x1140804de18f4e 0x27be08389ee9bcb 0x1b3a426c1071099) (w 0x49c3784de7825a 0x2bee57d872a9bdb 0x36f60888dbd022d 0x37be2cd85a10f6d)) (q (w 0x37bc39b85950e71 0x1dc429e87b09bdf 0x41c1cf84a09be3 0x40a250c10708b2) (w 0x41c2144103820e 0x128e08384a28853 0x1162082c1070209 0x41c24e4459820e)))) (q (q (q (w 0x10c60838430893b 0x116a216c1070859 0x41c215445b820e 0xebe08383ae8857) (w 0xeca1d8c1070761 0x41c3f243b3820e 0x22ee08388ba8fcb 0x2aa24cec1071339)) (q (w 0x41c4e84aa9820e 0x286e0838a1a93a3 0x5f21a5c1070695 0x41c56a417d820e) (w 0x2436083890c95ab 0x32010c1070041 0x41c597400d820e 0x2fa60838be8965f))) (q (q (w 0x185231dc1070c75 0x41c4984615820e 0x329e0838ca69263 0x182a138c10704e1) (w 0x41c20f460b820e 0x2aae0838aaa883f 0x3fa1c0c1070701 0x41c4ee40ff820e)) (q (w 0x22ae08388aa93bb 0x283a4f5c10713d5 0x41c5514a0f820e 0x1536083854c9547) (w 0x22d7c1070b5d 0x2f40804001820e 0x31c41cc86d8820f 0x31c604889be8733))))))))) (q (q (q (q (q (q (q (q (w 0x37ce1bf858d02b5 0xeba6fac3310861 0x2c8c0fe4df786c6 0x37e619683b09647) (w 0x9d6106827515a5 0x1d326fdc6010f65 0x210c3b74dfd8a1a 0xa4c3f680209bff)) (q (w 0x380e01681029c03 0x38065808e010621 0x12d2702c02d0fc9 0x8740fe8b750362) (w 0x3826569871e9c0f 0x189a097c12f0f95 0x18044884e0b82de 0x383e09281029c1b))) (q (q (w 0x1b445a9c13d16a5 0x49c469874d13a2 0x326c39b82af013a 0x1a4c0198e0e9c23) (w 0x2745a5871f1c22 0x266421188cf055e 0x326c39b85f714ca 0x3332532c6ef0866)) (q (w 0x3332707c3c508da 0x1fb44674e118786 0x1d32709cc9b0e6e 0x32b414981af1442) (w 0xabc35882ad0552 0x28867098c9b0e6e 0x1ac409982931bf9 0x384c64d8737055e)))) (q (q (q (w 0x1ac40998a21083a 0x17dc7098293055e 0xc52510cc9b0e6e 0x28844884e13826a) (w 0xa2612282889443 0x1ac270ac3c30945 0x49c09986ef013e 0x1bba70bcc9b0e6e)) (q (w 0x386664d87370142 0x1dba202c40511ed 0xe4202842b1022 0x1e74081802d007e) (w 0x22c24b87050eba 0x2d5c2fb8a210e3e 0x299425183cf07a6 0x385470b8e1901f2))) (q (q (w 0x1dfc5328e0d0f66 0x101670c80f91c2e 0x23e2205c40b11ed 0x7c400f800b02f6) (w 0x954081810103e6 0x10ae30087b68017 0x2e18a800b0625 0x5b427a82ab0b09)) (q (w 0x23de14987ca8b0b 0x23e606781390221 0x17cc2fb85af0945 0x313439b45af8bd6) (w 0x5740f7819b1936 0x17dc18a8293051e 0x1c7c10684050be6 0xb6470687b31442))))) (q (q (q (q (w 0x155a0f7cc9b0e6e 0x7bc6dc440599c2 0x1c7c70687b31602 0x11400541ef9442) (w 0x29960668ddc9443 0x4b437786b10da2 0x1cdc0f781270266 0xb6c18741ef9936)) (q (w 0x694307814d052a 0x7c40af8161033a 0x1eca0afc2f503e6 0x23bc36841a59096) (w 0x46409386ef025a 0x31360f78c9c861f 0x1bbc358809b061d 0x1272187c1270266))) (q (q (w 0xbcc425449d8872 0x36e60f7884a99c3 0x452706c7c30171 0x2a6c3b74e1780ee) (w 0x386e1538cac9c33 0x327270ec8690f6d 0x11463e4e1f85ee 0x8341878a2098fb)) (q (w 0x1d7438285f10bda 0xba45804e218f3a 0x389622e8a949c47 0x387a713ca710e6d) (w 0x213c3774e298a72 0xd541a789a49c57 0x3fe64b80fe86ab 0x10c264bc245175d)))) (q (q (q (w 0x2c6c1e04e2d87e2 0x38be04584309637 0x38c606f807b13e9 0x1dc4d68dcb0961) (w 0x38ce568816f00f6 0x38d606f8dcb1c61 0x15e271bc1b51631 0xfc452d4e398b82)) (q (w 0x122e252848a9c77 0x189a71ec43b0ff9 0x72c6e44e3f82da 0xa2a720c0dd18ae) (w 0x5bc2714e43855a 0x2a5c2ac84fe9c8b 0x3644794e4789ba 0x146c295893e9c93))) (q (q (w 0x17562ea8c9c927f 0x56a5f0cbe102b5 0x26ea725c2b30562 0xcc0804e4d8462) (w 0x174e2e98c9c9c9f 0x329a728ce030401 0x82729c0c106c6 0x175c64e47df8fbe)) (q (w 0x47c4a54e5585e6 0x396669c8c9c9caf 0x6b272dc1b50839 0x2ff20d6c36d1796) (w 0x10944ed436d8362 0x2f2e64a8c9c884b 0x32725f3c5cf17cd 0x11a45ab4bfd906a)))))) (q (q (q (q (q (w 0x397e01681009cbb 0xf8e01483e300dd 0x39863bd85a70e65 0x3332731c07f0add) (w 0x37e42704e6587ae 0x2cac1018191005a 0x83472b4df982d6 0x263629c898c9caf)) (q (w 0xef41df83711659 0x14cc64e4b2d8ff2 0x12ae56d84aa9ccf 0xb42734c53f1939) (w 0x17347344e6b8372 0x17a428284589cdb 0x7fc06c80528a0b 0xbb4175815a9cdf))) (q (q (w 0x10d421b86409ce3 0x39d603c8af29ce7 0x178e4f385e318c9 0x39de17085d10bd1) (w 0x220a4e3c9c70851 0x22f273cc3d107aa 0xd3e1de83bf069e 0x1bb2636cc6d0f59)) (q (w 0x46c49d4e7b8202 0xa2a49dc0f9192a 0x1e6c6188d4304c2 0x2fac1454e7d82d2) (w 0x3643768c950236 0x39f417686cf0592 0x1ecc46688ba8593 0x2e0c3c54beb9ade)))) (q (q (q (w 0x1df40168e410eda 0x2fac64a81171142 0x263c259851b0f5a 0x39f40ec81cb0592) (w 0x315c164c16f0f4e 0x6bc168807d1707 0x30d45474beb8592 0x9941548adf0f6a)) (q (w 0x340423988d10d9e 0x2fac6a180df0f16 0x34c36782c902d2 0x7446a142c99706) (w 0x234613081fd1702 0x350a164c2c90c4d 0xb225c1c2a70556 0x380c28a4beb8142))) (q (q (w 0x47c64a808b0f36 0xa143578beb0dda 0x23ca5f5cb830592 0x1bb464a811f1426) (w 0xb245f580a10efa 0xb4208fcb830d5e 0xa0c08f81af11a2 0xb2208fc2c9050a)) (q (w 0x12c44d64283992e 0x6d4568816f00f6 0x47c71982c891a3 0x1eb42e987b29427) (w 0x71c46645d39426 0x47e164811f0ba6 0x47a0e3c1b50505 0x1df42cf81c7192a))))) (q (q (q (q (w 0xb240508a130f66 0x71e08d86cc823f 0x20b44df8cdf0dc5 0xb2614d874e8507) (w 0x174e64a88b11939 0x1252509c11b0da5 0x2e0e39b86ef061e 0x2fae3c580c70e95)) (q (w 0x35be431895b1a3d 0x38ce01185a71c3d 0x250a720cbc91089 0x168464c4e7d8336) (w 0x151e2f585469933 0x31c273fc2231655 0x10e45ab443d887a 0x3a06425802098e3))) (q (q (w 0x422741c0970efd 0x17b40f841098a4a 0x7c415e885e83e3 0x7c6179820d008a) (w 0x399a15ec4950efd 0xbcc0f787af1a2a 0x273c4fa45258e9a 0x17c45104d1581be)) (q (w 0x6143ff4a218bda 0x1cda742c1b503fe 0x12cc5904c85990a 0x6d4110804d1656) (w 0xa644a44e879d0a 0x2cc1ae89689293 0x36cc6e1435d815e 0x25a610685ed0be2)))) (q (q (q (w 0x3a2615582a71a8d 0x40a745c4390945 0xd8c55b4e8d8be2 0xa9c11c828a956f) (w 0x118c48984669d1f 0xc1618281029227 0x7f4748c21f02b5 0x327211cc2391bd6)) (q (w 0x10ec33b4e938f92 0x2d5c463842c9d2b 0x3a5e2cf81ee918f 0x2f52716c3311c59) (w 0xbdc5744bd58712 0x3a5c0114ae998ba 0x3a66664831298bb 0x2f1437688430dbd))) (q (q (w 0x4640328bce9d37 0x3a7e17486789d3b 0x146a574cae916ad 0x165464e4ea1836a) (w 0x3a96530878a9d47 0x1d1a2a3c19b0a8d 0x36843a04ea78ba2 0x109455e4da18e96)) (q (w 0x83c35e4425817e 0x2c0414989e705b2 0x1804367880b041a 0x21cc7008c48841f) (w 0x1bc255ec2e9084a 0x2af62cc8abd084a 0x168c55e84250dd1 0x11bc20f4425992a))))))) (q (q (q (q (q (q (w 0x3aa65d08e96957b 0x3aa2672c2ad19c9 0xbb45d04ea985da 0x311c10780209d57) (w 0x109464a8ea91522 0x83e74b824702aa 0x3aa674b8eab1b05 0x3aa41078eab0da5)) (q (w 0x83e74b84250b32 0x28c09e807701dd 0x28e0518027010a 0x3aa630089fb0e69) (w 0x1ce417680a30cfe 0x11fa051c5a70b32 0x342c07a87f90216 0x534150869d027a))) (q (q (w 0x238c393829304aa 0x844218ad31602 0x40c05d802d16ba 0x9c300873513b6) (w 0x3a5c2278ea90cfe 0x1b640de8157029e 0x1bd439285990e72 0x1aec05182ed0e5a)) (q (w 0x83c2378c95084a 0x9e23789970b4e 0x40a051cb271b45 0x1ce2085c46f132e) (w 0x42c36c420f8c02 0x151c399410b8b4e 0x5ac74284a50406 0xb43978e970146)))) (q (q (q (w 0x1ce439486010e6a 0x155a051c5a70b32 0xc4c17282e70342 0x1bd439285a30be6) (w 0x68610685a70e5a 0xcac035839716bd 0x115c18980d300ea 0x92c023857d14c6)) (q (w 0x1c9c0d08e61095e 0x84022803f041a 0x5dc30087350146 0x1ca42cc87391d2e) (w 0x3632051c5a70e5e 0x1aec08580a314de 0x28e74b85a70db2 0x5bc568891b0401))) (q (q (w 0x390c6f9410b8962 0x130c03d88eb1092 0x91c4f189ad14c6 0x2bcc0698d8282ef) (w 0x3a5c123810b095e 0x1ec2c58ca28217 0x6245d080690ff2 0xa2c615868d0ed2)) (q (w 0xcc0228ad1073a 0x20a46c186e918aa 0x3a5c12385a3095e 0x1b4a034c02d097a) (w 0x83417586cf0c02 0xb640b6831302b6 0x3a5c12389c08343 0xa8656c8ad084ab))))) (q (q (q (q (w 0x1b4c52b807b07b5 0xa840b680d302b6 0x39ac25882d904aa 0xb4085802100d2) (w 0x12f474b82470b32 0x22c08186b480d3 0x3a5c123828b01a6 0x315406986d28217)) (q (w 0x5dc03485990216 0x23cc0ad410b9d2e 0x6843744255830e 0x234404580210206) (w 0xb6415082550516 0x1a4085845f131e 0x28c1238177097a 0x168c74b8c95004e))) (q (q (w 0x2d5a013c4250b32 0x18043a540699b0a 0x275438d8d848147 0x1d3c74b85a70e46) (w 0x5bc5ba410b8b32 0x9e013810a8343 0x42e06385f71355 0x1aac157881d0fa1)) (q (w 0x168c39488290216 0x31c2f58c83045a 0x42e2d186e905c2 0xa86081866d13b5) (w 0xe760278e1710b5 0x223c17980d90e15 0x1096050870887b7 0x390c3908e3f01d5)))) (q (q (q (w 0x295c16b81cb02b6 0x1c2c2128c57048a 0xf6c384871705e6 0xf6e17b82f5111e) (w 0x109617a8257111d 0x223a22bc0d91141 0x228223fc4250142 0x71460c4547819a)) (q (w 0x13c08a85470286 0xf6c447842508fe 0x1d046c285fc88ff 0xbcc5b580db0d7a) (w 0x13c45081150232 0x13c08a813913be 0xf6c447847f0142 0x36439e447f884a))) (q (q (w 0x45c23f888f05e6 0x2dfc1ed4547911e 0xa4423f82f30e7a 0x1cf42a380d9048a) (w 0x109444782f308fe 0xf6e44784250142 0xf6e1ed80f91929 0xefa085c10b1aa5)) (q (w 0x320a1c4c3c10712 0x22c4e843c19212 0x11fe54e89da884b 0x91c55380df0c95) (w 0x117c13089b08a8f 0xaac5e1455781be 0x117c0e58557185e 0x3ac06f84af131e)))))) (q (q (q (q (q (w 0x151e30085470ee2 0x2cbc6178eab0d81 0x373c5ab45578556 0x155c14585fd813e) (w 0x1d8421c8247154e 0x17f474745578ee2 0x151c3b1846f0aae 0x18043b887610872)) (q (w 0x2e8416c88688a8f 0x151c3518b2f0d82 0x18043b887610872 0x374c188454787b6) (w 0x22346e582d901b2 0xaac3f484b1185e 0x2741498c89054e 0x2a3c36945578ff6))) (q (q (w 0x34c2bf85cd1a96 0x12bc4e08bff0f62 0x1fec04e8c8910ee 0x10e42ab85fd848e) (w 0x19b630080230fea 0xadc2fe85990b71 0x5b4149857f04ca 0xa4414580231946)) (q (w 0xade123807700fe 0x2741498d3d0621 0x5bc43b8b4f15a2 0x17f622f82d9048e) (w 0x17f44e084af02ed 0x263c22f81cb048e 0x5de3368601056e 0x5dc07585570d65)))) (q (q (q (w 0x95414842b78c02 0x72c12385f91926 0x1e3a2abc45f131e 0x15fc32b8af50356) (w 0x19b609884a28bfb 0x155a2fec2d90bf9 0x1b4a2abcca300fe 0x1fd42fe8ba1165e)) (q (w 0x3ac1238ca10aae 0x180415b80a502ee 0xade745802282ef 0x5de1ed81770a8d) (w 0x32222a3cad30041 0x1dc451384e7099a 0x1da40bb87c10eda 0x13342e08556899b))) (q (q (w 0x273a266c15d0ece 0x17f64f18ca3095e 0x91c26688770b82 0x21dc2fe470b850a) (w 0x39622fec285048e 0x8429c8d151966 0x1db41ed824710ee 0x764451472182ee)) (q (w 0x56c39081b31916 0x133438585fd04ca 0x13363b38285030e 0x17f664b81cb0921) (w 0x2843fd840f0dbd 0x2344010820d0626 0x1db41ed82d9192e 0x5dc12384cd0516))))) (q (q (q (q (w 0x91c266828b0922 0x28464886de881f 0x1a8c24882d907b6 0x325c0e58c630556) (w 0x2b44149849104c2 0x2252207c40f1316 0x72c12a84cd985e 0x9840c38247131e)) (q (w 0x1c862e086028e17 0x91c14584bd0aae 0x1fa6123828b1912 0x33b428b8ca90c0d) (w 0x5740b680210372 0x325c0cd8ad111a2 0x155c13485fd185e 0x1fa424882c1097a))) (q (q (w 0xb0425e85570e42 0x5dc1ed840f0fd2 0xa44385845e82db 0xa2a0bbc2470516) (w 0x27cc37542c191a2 0xb041328556881f 0x1e5c5a288091cd6 0xff4651455782aa)) (q (w 0x2d142ab82691476 0x17f616589c08aaf 0x2d142fe80df131d 0x311c25845fd9476) (w 0x1c2e2fe8b450fe6 0xaac3758c910d59 0x234463080a10526 0x1c2c0bb898f035e)))) (q (q (q (w 0x2d142f882d90bfa 0x103c3bd45fd8aae 0xaac4c586ad0142 0x6bc1608c6102d2) (w 0x2ec40485570be2 0xb065a285fd08be 0x66c2f688c302d9 0x2024248898b02ba)) (q (w 0x17f42f882c10042 0x36437542c1968a 0x2d142fe845f0582 0x103e2608c728583) (w 0xb02266c4cd02b5 0x1b32160cd1f0b9a 0x348a2abc6bd0bb6 0x251a2fec6ad1346))) (q (q (w 0x1c2e4f281b9009e 0xb5c38581271a45 0x347c08c80d705da 0x4a42fe470b9476) (w 0x173438586cd0236 0x2822094ca3b0232 0x6cc49945fd8736 0x1c8615389b08e17)) (q (w 0x16123f4c0cd1b69 0xbe44f942298452 0x20762a28c7c8b0b 0xf6a083c2f3020d) (w 0xe5c3ea4895924a 0x230e52383da8fab 0x1752468c5fd1b3d 0x51c56e45d58b3e)))))))) (q (q (q (q (q (q (q (w 0x246e2cf89be91c7 0x301a492c5a316ed 0xbcc20f4933809e 0x265e4478a18883f) (w 0x330207fc0f901fd 0xbdc40549ab85ee 0x26b629e8be69017 0x31a21b2c54106c9)) (q (w 0xbe400549b185e6 0xb0e17b82c28017 0x3fa075c5ab01d5 0x167c14140ff8242) (w 0xbe60da893e8507 0xb4a49fc59f1359 0x71a4d6cd1f0252 0x348c4d680d70b9a))) (q (q (w 0x347c0948a3b1372 0x71e33280228253 0x26b651d80df1a3d 0x2702504c5cd0e65) (w 0x2f1a50ccd1f135a 0x7642974a278672 0x28660ef8a18948f 0xbac3d88ccf0d99)) (q (w 0x17345a285f1164e 0x113c15c80ca94df 0xc451d87590e02 0x4a404b8e8d005e) (w 0x173468f82c11412 0x29bc54880e10cca 0x347c4d682d30962 0x32e09482c11412)))) (q (q (q (w 0xce41958adb0b0d 0x2a5c0b58a9109c2 0x3861a6837102a2 0x318407dc26901f5) (w 0xd43b580cb01c2 0x4a45a28e8d005a 0x72c3cb80971476 0x28244d682d705a6)) (q (w 0x28640108d1f0582 0x28ea065c5cd0be2 0x347c4d682d301f6 0x88472840e1968a) (w 0x4a4070815b02d6 0xb4c0e58797012e 0xb0450489ad05ae 0x17c450c80211a3e))) (q (q (w 0x32e2e680cb0d1e 0x12c451d8a0b1689 0x56a065c0230196 0x105c258832b144e) (w 0x15e44ba856f13ea 0x2d1444b89270afa 0xb5c4dc81cb0372 0x28ec0658d2301ba)) (q (w 0x2d1451d83fd1a3e 0x249c32b857881c3 0x348c68f89b9168a 0xff40708a3b0196) (w 0x239a065cb451476 0x176c39d40e181a2 0xa6c36c40fb8eb2 0x6e655a88de8253))))) (q (q (q (q (w 0x18a22c3caab0605 0x292c1de4629840a 0x91c40f49ad8f8e 0x57414442c18582) (w 0x128c56a8d868513 0x1ba42d186e09417 0x128c5fa8b569433 0x168c0858746944f)) (q (w 0x10ec23786a69497 0x1202537c4a3199a 0x23439544818a62 0x75c0794a978d4e) (w 0x2a762cd8c9c83af 0x2aae53981911655 0x1b6a55acbc514b5 0x31c39e4add93ce))) (q (q (w 0x1a325afc6df0ec6 0x4945b945a58b4a 0x2dde128823696e7 0x3d608c80f51b99) (w 0x1c8a5bfc1290de1 0xa6c3da42c98592 0x32c64e4ba18e6a 0x1bb410c867a97cf)) (q (w 0x1bb256ecadd17eb 0x27ec2d24bff8ffa 0xec22d2caa51986 0x1143b64c078792) (w 0xba435e4c2b8dda 0x173c4744c5585c2 0x31862e786e291d3 0x3a42634c46f0ec5)))) (q (q (q (w 0x15043d54c738446 0x103c2904c7d8ee2 0x8b443b440f8a32 0x157425284b30ad6) (w 0x2284056885a9917 0x32466a2876c815b 0x324e39880970dd1 0x15d2426c02d1099)) (q (w 0x174434f45759c4a 0x17b451985749943 0x3a9c27286010bd6 0x347c1ab89a5060e) (w 0x218c698802306a2 0x32821a8c5bd09ee 0xc1c01145758266 0x347c698832d0fba))) (q (q (w 0x208c58c80209467 0x1cf2411c5f1005a 0x301c3a54ca98ba2 0x14b2603c5ed0ba2) (w 0x218c08c812713ca 0xb4234874b1086 0x18042418c070ba2 0xd4451983230642)) (q (w 0x3544ad4c079952 0xd5454c85c90ada 0xc8c1a88483180e 0x218c3008d310642) (w 0xfdc51543519a3e 0x12f456d832b1226 0x235a2b6c377152a 0x2a54257856d0722)))))) (q (q (q (q (q (w 0x218c3008d3106ee 0x33c22b6c3511a3e 0x1af40968ca91086 0x15b42e8874515b6) (w 0xd44431860108d2 0x15b662a831086a3 0x35ba055c0ab01c1 0x32a246bc86307fa)) (q (w 0x36c46b4a2b9086 0x33c44318d311456 0x11a4708841091af 0x180423488d69457) (w 0x2ac04d80b091af 0x4d422386810022 0x4b435e8adb0aea 0x1d1443188d70232))) (q (q (w 0x1042055c3510ba2 0x210c666873d0786 0x12540114447805a 0x2c241578c788aeb) (w 0x49c2f881030aea 0x17441a880ab0a5a 0x2ac2968127088e 0x33c468f886308d2)) (q (w 0x1d2a055c5d10c02 0x55c27543518792 0x33c2223c15902a6 0x32a41b186010f7e) (w 0x13ae4318d1f06ee 0x8c18384f71465 0x17c44f98ca0860f 0x36c29680bb0046)))) (q (q (q (w 0x1c6c43180ab08c2 0x3734081471b9a62 0x25c1bb85f11046 0x347c011852d1612) (w 0x12bc28b871b10c6 0x118432a80db0fe6 0x218c68f8d310156 0xcac18384ea8be3)) (q (w 0xdd469885f107ee 0x218c68f8377088e 0x111e2e886bc860f 0x2ac183896510c5) (w 0x1db462c87a68157 0x237c5ca8c92860f 0x10a45f6842d0852 0x17c609b89e489d7))) (q (q (w 0x2d5c25183c710b1 0x7c0df88e2878f 0x1bc20dfcc8310ea 0x38a38dc699054a) (w 0x88459c40e3868e 0xfb43774347843a 0x318469185cb1032 0xfb629682b903be)) (q (w 0x1cc1638b81015d 0x2dd45f6481980f2 0x7ec28784a50766 0x66c37086df005a) (w 0x1bc45e28aba9047 0x2ecc576894d154e 0x19410083950f86 0x3c0a786e700da))))) (q (q (q (q (w 0x2efc4114065868e 0x13436f88b91c62 0x371405c807b00ca 0x1bac16b8085001e) (w 0x1b8a032c0d315e6 0xd9c02d83e519ea 0x22e429788230ab6 0x180c02683e30dbe)) (q (w 0xacc0c381950a2a 0x2bcc16b86eb00ca 0x53c37380d31032 0xd1c6e6800f07da) (w 0x265a02dc2d90232 0xa41bd8d8b175a 0x374c6c6808501de 0x30ec08c8dcd009a))) (q (q (w 0x61c70680f28053 0x1b9c10080d3010a 0xa41a3800f00da 0xa608c8dcd00b6) (w 0x327202dc88f1939 0x221c02d4065968a 0xd1e0698a2881df 0xa669e81510051)) (q (w 0x22c402dcd2300b5 0x340c0ed8ab0872b 0x28da014c0291b9a 0x150435143ed8462) (w 0x1a3462c86848f87 0x1d2c29987489033 0x235e06084589047 0x2c2471c0bf13c1)))) (q (q (q (w 0x1af205bc0b704c6 0x329a131c0bf18ee 0x98c3a0436786ce 0xb7c360426398d6) (w 0x1f403980f085bf 0x28ce679872a93e7 0x258434881230015 0x2ac638187990eb6)) (q (w 0x46e376811b0d9d 0x1a52182c0970609 0x2444924abb826a 0x2e5615286969673) (w 0xa5c5868cb70c19 0x9040654bb3852a 0x9246234241968a 0x2fb625787f2977f))) (q (q (w 0x9de0d382771939 0x2c62603c12d0d2d 0xd541954c47809e 0xd24205467d8cfa) (w 0x102e04d89de8693 0x9f2464c9a11191 0x2ac64e4c6b90f2 0x58c2a184d098ef)) (q (w 0x65e0cb88a698f3 0x229e34881230dd9 0x385224ec46f0939 0x2b6c3294c938872) (w 0x92c5a2465387f2 0xf2c3364ca18196 0x32ce063845a8cdb 0x2a65bc39b02d9))))))) (q (q (q (q (q (q (w 0x1dd2660c20b0066 0x12dc3c1879d1566 0x10a225bca530976 0x77c74944bb8872) (w 0x1a4401986ec8eeb 0xb061608a529567 0xa3c14881951861 0x49c3764c31897e)) (q (w 0x20b2679c84b199f 0xdcc52a4cf59b4e 0x292e52580229a07 0x25ea68ac5cf0d4d) (w 0x294c1bb8c970596 0x25ee2488cb7168a 0x12ca64bc0df1b91 0x27e40754d459c7e))) (q (q (w 0x35143dd8acd1b3a 0x20452b815b1c86 0x6cc501846718ae 0x294c1bb897b192e) (w 0x294c06f8cb7168a 0x25ee69887bb996e 0xff42bc85830515 0x92406587bb0156)) (q (w 0x160e3dd886312f6 0x256a3ddc7bb10c5 0x1eec4bdc07b00ee 0x92406545838b06) (w 0x160e2c187bb968a 0xe461c883970ab5 0x32721cbc0f91b99 0x2fa43664a039aae)))) (q (q (q (w 0x31544468020996f 0x35be188880b05b2 0x1af412280d91521 0x4cc6b782f3192a) (w 0xaa415686971af2 0x362e3008293055e 0x32545d28aeb0d79 0x361c5ab4d9f85e6)) (q (w 0x234c03b8bc91b9a 0x914145807b0142 0x33342a78e769b47 0x1804367854f93ce) (w 0x37326d1cda30d7a 0x2f246d181191526 0x1b42502ca0511d6 0x1b141318807090a))) (q (q (w 0xb8415c8a050d76 0x1994361426381f2 0x153a6d1ca050d76 0xff46d180bb1792) (w 0x98e13186010d9e 0xa84360804d0c6d 0x1b1c43782950c1a 0x17446cf86bf0d6e)) (q (w 0x1aec368823105c2 0x25c01142a1940a 0x1aec13182a10c6f 0x84c10b8205140a) (w 0x19e46cf820d0042 0x279c30086cf0432 0x4ec59b86968427 0x8433c80491026))))) (q (q (q (q (w 0x1804367820d0432 0xb8450286bb1b3e 0x8a109c2130d6a 0x98e35d82178b4e) (w 0x279a150c32d0ce9 0x8340af42138426 0x12436080210a6e 0x33ec409802d0096)) (q (w 0x1b1c10981191b9a 0x180436786bf0d6e 0x57e50286bb1b3e 0x4640998893180d) (w 0x36448c8b9e8427 0x246424846b78426 0x1b1c6de85468d8f 0x84c06c86010d9e))) (q (q (w 0x281435d86970532 0xb6458145479b3e 0x2f2466646c785a6 0x35fc36380811233) (w 0x84c2a38db70cf2 0x367c30086cf01b2 0x361a2a3c15f0d7a 0x10cc03d80750166)) (q (w 0x35fc66684a31792 0x1b1e6e686010282 0x38a40108af3196d 0x2043688c9b0b96) (w 0x11a45c78bc90356 0x1aec6cf86010d9e 0x151c6e68ccd140a 0x28a25cfc15f0d7a)))) (q (q (q (w 0x1b3a65bcaf31676 0x3272621c6011886 0x14cc6218a771936 0x2dbc65b86cd0b9a) (w 0x367c30086cf009a 0x310e3638a050d76 0x1b44362885513e1 0x1b0a64dc5cb0b9e)) (q (w 0xefc24c832d0ce6 0x38a4010804d1886 0x1ad450286bb1b3e 0xf2436083c30d8e) (w 0x326a24cc6010d9e 0xf2413184990b9a 0x281430086cf173e 0x57e2a3815f0d7a))) (q (q (w 0x37340af80bb1b45 0x2e920afc5470d6a 0x35ba131c15f1b16 0x98c0af82930c02) (w 0x1ada2a3c2130933 0x61c28a80490286 0xa4c3648d790566 0x151c724826302be)) (q (w 0x343c34b454782be 0xaa415880bb0d76 0x1ade131815f11e6 0x12662a38dcd0931) (w 0x1aec34b884d0a29 0x35e415682b3030e 0x1ad46e686b70932 0x98c0af86c90a8e)))))) (q (q (q (q (w 0x8443f815e8933 0x180436782630932 0x12641098dcc8933 0x98c56c815e8427) (w 0x31fa24cc21318aa 0x204c0248021041a 0x126408c8dcd19f6 0x1b3c131821318aa)) (q (w 0x57e0af82930c02 0x387a109c15112dd 0xb5462a42638b5e 0x3646e6449985b2) (w 0x150c36545158622 0x151e20484af0042 0x23222d7c55909b9 0x293a35bc7f307fa))) (q (q (w 0x3732363c29311d6 0x1b1a426c1190222 0x31542f346c782be 0xfec3f9883305a6) (w 0x2042bb857f02be 0x173c0af86b7171e 0x23260af86b70d8a 0x213462a8a4f0621)) (q (w 0xbcc12480790fe6 0x15f40af824b0d7a 0x65427f48c99192 0x92c065419589ba) (w 0x3ac0ba44ff8aae 0x39b435c45578312 0x25be0af86cd1aae 0x65c1118bcd09c1)))) (q (q (q (w 0x12bc4b789550402 0x399c367496f9192 0x1b340af8d5712de 0x25be46484af09fe) (w 0x12bc27f815f1405 0x2ae435d4a059192 0xbc43fd81bb14ee 0x5440a781931cfe)) (q (w 0x540098cfb0d6a 0x1ae4360804d009e 0x14cc29f853d0d9e 0x12bc36686c3140a) (w 0x3252009c96f1192 0x1aec4c581938142 0x25be17982f50d7a 0x1ae46e1820b0cf1))) (q (q (w 0x10242a3802d00ba 0x232406c81170222 0x355c2238c9c80bb 0x1ae22a3c96f02be) (w 0x15042a186c1009e 0x25bc00986cb0a8e 0x20c459c86c08a8f 0x18409d83bf0d2e)) (q (w 0x80435c406182be 0x19e400a87cb031e 0x151c409811900c2 0x4c19e86cb0d86) (w 0x18660286bb12de 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019166056308890),(5,2231312664358587945449511297736718),(6,807172572689278726433099333704),(9,601708681938222871228879192092),(11,53198934889711963091353740),(16,11677450286),(17,86),(19,5829707105681493409824),(20,6899870500373311791134),(21,111611974221965),(35,1121523315976560841),(45,1053929182143037470),(46,40380067201267055540475100324688281628),(48,4929120765924245712399981760413724),(50,1089999760603856958),(52,837753099749113888),(53,16108069005),(73,117570471175457090184601610),(81,136901680824378),(85,16711630971),(86,8006819269330750095513),(91,7969808679346279465096),(100,122407096840672632358789126),(101,15704932475),(112,986375740105891990),(113,1115162498626862554142646482961081441754259482),(115,102264782405665),(117,15436537977),(119,1116979577194659870),(122,8117414156033902870561),(125,128655343706179),(127,4353841476793455075353),(128,279240771163602958),(129,279240771163570190),(130,279240221072211982),(131,265729972281516046),(132,7489927595210406977578),(133,69521278119891482815455264),(134,5866758253904959512718),(141,1080950782457413665),(142,32437673631766),(143,1080966727188471920),(148,819742001720664094),(149,85772108693537),(151,30789479899153),(164,549504033443430435),(166,14905419600110310195234),(175,16711385116),(178,1094506661450473502),(179,10847144912192706764806),(182,133603213631566),(184,1040455772025569454),(185,126455515504777),(187,1094477526070411414),(188,6899870507521614798998),(190,836883134074858718549053702214),(193,119309226336310),(201,12282159167),(202,9150666051479267647654),(203,15637545097),(208,1040455772562448559),(210,73148867073344479030657071),(212,614066016520066948023932354590),(213,133605428519099),(214,262466865186225998015146319882),(220,66499000149073489048109087),(223,20272877118744098060168285864786772008),(224,1121524415823536303),(226,12416393279),(227,30238717501466),(228,1026919682966642856),(234,129206173704365),(235,66497783078335928956305556),(237,12550840477),(238,8892389092256384262289),(241,409860004838113311),(247,16241320050),(248,37178638273127314790547487),(263,132503365943350),(265,131953543487632),(267,974903),(269,2271877479334687806636249575604240),(276,8892371075658583056529),(279,117570471193471488694116358),(281,71032804604059206840533146),(282,12214255649),(283,34456821090472030252384262),(284,596756014607177867081553363110),(288,128655411290235),(297,544961395582771217),(298,8412557572458243481754),(299,12215115830),(300,1058466322915647503),(303,1103507265045233832),(305,36876702119279263941517344),(311,10201727009),(312,64878770217019),(314,35969712453510486592585759),(315,302090618993554676767716147247),(316,34760712756848120325087279),(321,65893172495472089247703110),(324,102816686727207),(336,109407245885465),(347,8120827936),(350,8928737572271660720142),(351,20273039378020927273554197639621591080),(352,128657491681403),(353,55313890766013748052492302),(354,549471593488007194),(356,1116994974383554617),(367,927827290380279867),(375,409875398537764893),(380,8670987630975357657242),(381,6604483882421463040082),(382,9150666051479267631279),(383,409860003831472142),(385,391843957598109727),(386,3209981192645638348814),(387,72544035606954758604718094),(389,67077994676283),(390,1094477526070509727),(391,16241279009),(399,87971601817753),(407,531472590087725078),(409,1094503917571096749),(410,67074169061402),(411,12027736546106405347334),(416,936862535235526815),(419,1058449279075868829),(420,16617236411973846406574649498386112518),(421,1012668200547315341821214998551),(422,8412701699742960402574),(423,8412710712440176369806),(424,1080966170586767418),(426,1058466323519627465),(429,1094503917571219657),(430,564567458592767445992035500180),(434,18943588250980033960444703679491620898),(435,3948017612972643278874),(436,127007620407462),(437,8966158060200966676649),(438,1058442131310518414),(439,12175328519691929477130),(446,8634112174271025963150),(447,16376553698),(448,549489187485909018),(451,10671595673),(452,113813212414094),(453,4464503913093844484121),(455,101167351988383),(456,1085495068377850032),(458,1080992564033536030),(459,10469253151),(460,100066162573335),(462,113811198836895),(470,788217906391629969),(471,495439944778072078),(472,495439944778039310),(473,495439394686681102),(480,4868238866329340871639183781224498),(483,15052993572493544931360),(493,639039),(497,72845344589573134576918664),(498,1085492868750647441),(499,117112015798416),(502,517963988886544413),(503,545000982028189728),(505,1094503917571129510),(506,133603213525146),(511,128658297176175),(513,50583642505248),(514,1226679837741495613525919272475096149085470754),(515,88514847244336),(516,1094503914618085530),(517,96217938993297),(518,8486398591397579112596),(519,1058470170803470504),(520,1058466322915647630),(522,9150679554580494622898),(525,119861063303371),(526,842266592967852064),(527,3394610784961363705887),(528,1058459725644046478),(530,680075981473701917),(532,531473140380483654),(533,133057081180274),(534,531473140380483606),(535,102816619372607),(536,531472590289027094),(542,4464643538427195088921),(547,102265051373596),(548,136354006196424),(549,14564303000),(550,102816619479199),(554,4501419935184466886730),(555,932347938948243606),(556,549489738181591066),(557,549489187821797402),(559,1094478076094898330),(575,3732416490000810971946652512018458),(576,72544220164525770350887084),(578,1094424741257109535),(579,9150512887854747279392),(580,66525755678752),(581,1022375945392742442),(582,62871780089971773629202519),(583,531483586009358398),(584,12617998487),(585,1099011915513651410),(586,391843406298734606),(587,2914864812663677116438),(588,93468958605373),(589,12282282041),(590,66526561099856),(591,4501550540121604096031),(592,36876333089811752148008986),(593,5906235424),(596,194620672491619),(597,71032804604059206840443037),(598,194621209395299),(600,15705358563),(601,16242229475),(602,16242262243),(603,133055537660005),(604,30226576909058900492615714),(605,545000431937011782),(611,1040434330542137503),(612,70730683775565250262589585),(613,846779545021571229),(614,1094473677444317352),(615,3837386685927263756335),(629,569514684466311556304588169298),(630,1121523315976298665),(631,13282160193960348811304),(632,927841586246377526),(638,824256599015235647),(639,1094503362781470748),(642,36876333157366297119916058),(643,9187573052624927580329),(644,62129588420682),(645,32439351377949),(646,3959881760),(650,6899784930325554495544),(654,8670987641972487217325),(658,1089999765167292529),(660,1085496717511073962),(662,102265185591326),(663,130307833036972),(664,131957301805228),(678,36876591438802725848416288),(679,62128581468192),(682,129207784317098),(683,126455045496953),(687,1058448728716075159),(689,121504223100988),(694,837755296759087136),(695,1121529911972421813),(696,1040455772025569327),(698,30238717501454),(705,13893034107),(706,47830836396057),(707,26296424225115143525359631),(708,62126366646289),(712,134706416484532),(713,136355885252788),(722,72544035661036440865660960),(724,1094503916765667511),(726,932341340804661275),(727,1085494518957351078),(728,1080993118353195051),(729,1080993118353318063),(733,66527433515063),(737,7969714099905612644415),(745,8855491084562996314142),(746,517974436394754110),(753,52895744032929103753773082),(759,12349530278),(760,986375740105891982),(762,698125016478736434),(764,16376553623),(766,131957099716687),(767,129207985717422),(770,1751936541212622854),(771,126457730384014),(772,1769950939722104838),(773,517972786858672175),(774,14315123789751604543522),(775,1823994135250550790),(776,1842008533760032774),(777,15089887040847405711394),(778,517974437468495934),(779,73145768015836494453735452),(780,262473514573395310948597170186),(781,66524413354016),(782,14499591248083033849922),(783,118478862892864009660907566),(784,12617998506),(785,3186983),(786,1121529913046376658),(787,102816619479190),(788,96218407903247),(789,53199193063047703353057306),(790,47834259185689),(791,72845455256526777952116878),(792,9150422809263519162400),(793,136354072559709),(794,136355079839911),(795,3691241495),(796,3187043),(797,63229100089406),(798,3187015),(799,1824012830908153922),(800,15052993570294320398402),(801,1080993118353580239),(803,252563344724350999822212349958),(804,1058460275534569670),(805,8966135536155247419546),(806,8412701696994047139994),(808,3187027),(809,1026941125859541149),(810,133605428519069),(811,136355885326525),(812,279256165400182801),(813,66524144877606),(816,1085496717980950733),(818,391843406298734618),(819,50031738740750),(820,62127709175822),(821,133605830910135),(822,48383813427217),(823,3948017612972643278879),(824,355818457503318033),(825,396364600662482975),(826,47833453879321),(830,8670996655769617293516),(835,136349106495504),(859,136355751149787),(867,116008946180124),(875,549471593487917085),(889,932332544577454225),(893,32438948716573),(901,1085496717980688557),(903,545000433816240216),(906,1085496717980852429),(909,1116979579207491614),(910,129207382008015),(912,12282405017),(916,15436529783),(927,102262702284858),(953,8188231709),(954,8855473050373008637999),(956,9150679556779517862047),(978,1053968768856678506),(988,131953073455153),(989,15704973435),(990,495439944778072134),(991,62127709175878),(992,131956832059503),(993,927825093571960856),(994,113813010628689),(995,113813011112078),(996,131956831797359),(997,30789479956497),(998,3800470679781707800623),(999,409875398806396959),(1000,409860003831472150),(1001,9150566947543889936406),(1002,15906595021),(1003,1085492868750647503),(1004,1058459725644292241),(1005,545000433883349047),(1006,1094503917638443206),(1007,12215238702),(1008,453131393450611783193021956147),(1009,5906235423),(1010,17594266599438),(1011,1080950781651853342),(1012,100615985537169),(1013,136349643120727),(1014,127005942538415),(1015,1116994967538450464),(1016,1058466873409683663),(1017,16309305499),(1018,16644243545),(1019,61029002969168),(1020,1026937277300465809),(1021,133603012305049),(1022,62128313196576),(1023,1058448728514674830),(1024,53499026265548407253098538),(1025,128658296397910),(1026,544969643799085081),(1027,517946946456313882),(1028,1094478076094898346),(1029,1080949676234367008),(1030,1080983767806247005),(1031,1080949679992578107),(1032,114363101986887),(1033,10738720910),(1034,545000433883209784),(1035,133603280773279),(1036,69520835334965726346870798),(1037,833232459436818520),(1038,355825057190502431),(1039,128657491705979),(1040,12483739711),(1041,1080992565912526906),(1042,131956831281259),(1043,981871588105109534),(1044,16644882551),(1045,120960977617055),(1046,517963990832963654),(1047,8892393620597304860721),(1049,136355885252797),(1050,16644489335),(1051,136354878374007),(1052,680106769611423799),(1053,64878568521787),(1054,62126366777376),(1055,12483674175),(1056,604188189532360959080641560635),(1057,62128581632032),(1058,66528171753532),(1059,3959881776),(1060,136355885252793),(1061,549504033309048879),(1062,85772242960417),(1063,30238650343438),(1064,12415623200),(1065,3959881759),(1066,7490080713748104462364),(1067,1044962122311065775),(1068,1837523629790265410),(1069,932341340871843994),(1070,102816753819818),(1071,32989308649504),(1072,100616455323807),(1073,14631256187),(1074,4243016880121228550169),(1075,481935193277063182),(1076,66524614721561),(1077,1080993118353195178),(1078,12415623199),(1079,517946396499173398),(1080,1117005969500332110),(1081,100066162303006),(1082,549472143847866410),(1083,1040432131183337622),(1084,136351656902713),(1085,136351656386614),(1086,932341891634380959),(1087,101712409255968),(1088,98967590600790),(1089,14315123807345938333762),(1090,136351925067834),(1091,136350046019614),(1092,1116992773750186014),(1093,1080977170870689822),(1094,103366643802285),(1095,10603716638),(1096,87971601793177),(1097,102815075917977),(1098,48382739742737),(1099,16309330098),(1100,986391133402873998),(1101,1080983764853260320),(1102,131955220938833),(1103,1062978718233223343),(1104,932341340804694166),(1105,1094504467595583658),(1106,508939747201507360),(1107,1080950781652107297),(1108,1094503917571162290),(1109,4501523518525920698394),(1110,1085494517078286505),(1111,7674777888649368551568),(1112,1080992564033478686),(1113,1044962120432017583),(1114,1040432130981970062),(1115,1035941174596984862),(1116,1053955573106466846),(1117,64878904459326),(1118,1026942225639629000),(1119,128653330300989),(1120,6863008529724555575328),(1121,50581762998289),(1122,9150665975053880131601),(1123,66194370752548790237134870),(1124,133605830656028),(1125,66524144861215),(1126,131957100691567),(1127,16242229367),(1128,8855491047726470709262),(1129,102816686727321),(1130,131957100232815),(1131,4501419935183594283037),(1132,129206173802669),(1133,545000433816109112),(1134,34088618819613),(1135,396364601467789343),(1136,544999332425170969),(1137,4501419935184130924573),(1138,837755302798901281),(1139,716158662750707862),(1140,8486484158688973414439),(1141,14161477815),(1142,1062978718233125037),(1143,87971601817750),(1144,113812742193233),(1145,102816753819802),(1146,33249407921889691792883726),(1147,101707979948049),(1148,842260552030011537),(1149,102816283836477),(1150,6161744005855072501830),(1151,55616786528941771532173456),(1152,1117021357562339383),(1153,522480784800964637),(1154,62129588371516),(1155,100615985512481),(1156,8855274911783164182555),(1157,4353710854811471257622),(1158,63229301415995),(1159,1053944579131490446),(1160,16644980855),(1161,986400482137440410),(1162,97310940299296),(1163,6604465837232668205078),(1164,945841693990191136),(1165,517962341498273814),(1166,136349642858551),(1167,517972787932512298),(1168,9150639005139001606187),(1169,50033282474013),(1170,463919145969901590),(1171,990912328639144095),(1172,113259898937422),(1173,16644776141),(1174,15369224225),(1175,87421510336535),(1176,64878568890427),(1177,8634112174271025766559),(1178,119858982215770),(1179,66524144861216),(1180,96216797241383),(1181,32439351369757),(1182,1058448728581857422),(1183,34760565327027762765479967),(1184,36876591447815424003498039),(1185,3959832618),(1186,120410617757855),(1187,1053962723153674399),(1188,531454995955179545),(1189,30239791251481),(1190,120960977617083),(1191,103915594293390),(1192,96218677321870),(1193,1040455771153162409),(1194,1085463728604979342),(1195,6107627549),(1196,1116980129165148250),(1197,1058466323049865370),(1198,7416487435123968778406),(1199,1103448437078949944),(1200,131951059410991),(1201,3357699267022003896351),(1202,14765744330),(1203,1117027410178801816),(1204,463043376430113048541660438542),(1205,936862535503962271),(1206,120407194779790),(1207,1094465979385634844),(1208,986391134678106271),(1209,136351858401432),(1210,120410617782426),(1211,1085481321395208337),(1212,4280162589091381600311),(1213,129207314800791),(1214,8560329705972183711912),(1215,932356186829086879),(1216,133605428519071),(1217,1035930730914758806),(1218,1035928531287408799),(1219,73449991975806942420074552),(1220,4243142982560129671193),(1222,4169243409676329164814),(1223,1094477526070542490),(1224,69823878640316744065187990),(1225,6107512858),(1226,103916131229862),(1227,8634058124475138752542),(1228,1089954680358510679),(1229,14564311239),(1230,62128312811537),(1231,133605831188693),(1232,1094498968963555482),(1233,120407261962393),(1234,1058466322915647686),(1235,553993337540182041),(1236,6715263390866586460175),(1237,9150404794860983148576),(1238,8744783628215493673102),(1239,124807925784691),(1240,69822218379288214724108320),(1241,981886983952359457),(1242,32039412254177977467789318),(1243,8634067138824709456076),(1244,986391685037965471),(1245,391843957598208031),(1246,8670992143371883397274),(1247,531473140380385302),(1248,1053945129088696474),(1249,1035941176476033082),(1250,6419876808651683659807),(1251,160629894382547443879281153818676974141446),(1252,481935193209561117),(1253,36876296263881448235851818),(1254,134702725243050),(1255,128657021952174),(1256,265729972281516054),(1257,101167352111273),(1258,6107627552),(1259,8892389116998953074861),(1260,109963579097225),(1261,279240771163602966),(1262,549505682375499838),(1263,788217356233130129),(1264,549489738181656602),(1265,1099011914909311159),(1266,986376289995956366),(1267,3959816224),(1268,7748434238013682426006),(1269,495439394686246926),(1270,65289705903524282327285908),(1271,355801964828868625),(1272,133605361270971),(1273,990890335050899596),(1274,1053962723422486682),(1275,101167351947414),(1276,1085494518957400233),(1277,62128514138129),(1278,8928908745346887942176),(1279,62129588371515),(1280,981886983817895994),(1281,9150287689179399176220),(1283,126455716888743),(1284,128655075270710),(1285,85772108169248),(1286,67077994807387),(1287,5905842205),(1288,9150422761980157100064),(1289,1116978477548183583),(1290,6107578442),(1291,544969643799273504),(1292,126454441369630),(1293,549499633517707319),(1294,846779546632380594),(1295,34088887451673),(1296,2494983993135732662005770513285151),(1297,1089999766509469807),(1298,3357699264821437128733),(1299,927827294809686048),(1300,1058449279075868826),(1301,8670965130571554078752),(1302,64878568759355),(1303,87421510402081),(1304,1044962122311254216),(1305,8043618185727237677083),(1306,129207314800733),(1307,50031738896413),(1308,6174728217),(1309,15705260155),(1310,66524413354015),(1311,6457126115804482863136),(1312,120960977592525),(1313,4026990623),(1314,569508637365048019613859307578),(1315,130307833036989),(1316,414381198463688733),(1317,8486484160890346070048),(1318,73752592536779443454320793),(1319,1116992773615460380),(1320,50033684906013),(1321,16242131067),(1322,1058470170803519662),(1323,103916131229846),(1324,67074169126954),(1325,549489738181656650),(1326,1058472916629209118),(1327,64878568759358),(1328,517963990832963606),(1329,133605831123122),(1330,100615985537177),(1331,720663362091008142),(1332,98417029406874),(1333,113259361976353),(1334,3210089283434741751825),(1335,981868287489605664),(1336,508936997617008665),(1337,1044962122311000233),(1338,981884780230918176),(1339,133603280773274),(1340,32438747398161),(1341,9150404802557564420126),(1342,124802153930826),(1343,680106771759169623),(1344,119856431841313),(1345,3959808017),(1346,101167352135839),(1347,133603012305055),(1348,1089995918286594247),(1349,486447590205251631),(1350,1058445978594369566),(1351,67077994676253),(1352,842272098311438490),(1353,100616052662426),(1354,1080993118353596618),(1355,8043600154838469697559),(1356,8855495625552529318092),(1357,549504033309188158),(1358,549505682375163959),(1359,102816216899757),(1360,120960977641626),(1361,7919394838),(1362,1035947773277429850),(1363,1117026313418735794),(1364,66528171900990),(1365,1040455770481967273),(1366,534850550051423518200377278608),(1367,495421800352718862),(1368,72540862343634613392629774),(1369,8855148803294063091727),(1370,65892286889613770061594654),(1371,120402764980251),(1373,136349106503713),(1374,3357699268671539773471),(1375,810743601982406719),(1376,133605831172279),(1377,8375371313497579864114),(1378,1085463729074946190),(1379,824258249557745814),(1380,74962366992199753001500882),(1381,119857371365409),(1382,8855495625551522644155),(1383,1053963273782280396),(1384,1094477526137757862),(1385,62126165450784),(1386,5368971293),(1387,824246703410585742),(1388,101708986810400),(1389,1026942225773822109),(1390,8855274911782358220830),(1391,134156727582907),(1392,120407194804366),(1393,128653464518689),(1394,932333094467453073),(1395,65893172189211917665165338),(1396,783709904220708896),(1397,102816686727327),(1398,1121521666105114777),(1399,50583373611033),(1400,134706416484541),(1401,1058448728716075162),(1402,7785373756),(1403,100066027610166),(1404,66526560649241),(1405,1053962171786944566),(1406,1053955574717079606),(1407,1094503917571096746),(1408,62126433886240),(1409,508940846780121105),(1410,47834124779545),(1411,123615100291544634567647238),(1412,102266796204086),(1413,66524614664224),(1414,14315123789751940145186),(1415,12214255646),(1416,14905419600110645796898),(1417,102816485294234),(1418,9150404814659709632569),(1419,3357586662186302021646),(1420,1035927981598785678),(1421,1053962173465280654),(1422,48383813484561),(1423,8670987648019868508330),(1424,8670987648019868377263),(1425,8597218666330316988586),(1426,133605831172283),(1427,1121529913046163637),(1428,128653061865505),(1429,1040428282691272873),(1430,69823878784447326914224270),(1431,720925),(1432,1085481323207401670),(1433,6309335972843526832202),(1434,453136230334535913870138818642),(1435,279256165937053721),(1437,103915862720668),(1438,103915862761628),(1439,4353710854812276563990),(1440,103366643630231),(1441,846779544954421390),(1442,16242262139),(1443,8634058125027579388063),(1444,62126366654481),(1445,1040432681274695830),(1446,100615985512590),(1447,932345739924988058),(1448,6161743979463571816470),(1449,7969822188495894134929),(1450,75263159357832243644145800),(1451,6174736416),(1452,11878752288),(1453,481918149437308975),(1454,73450656103665879947215002),(1455,8043708259925788049435),(1456,113260167282749),(1457,120410684514446),(1458,1117026313418776754),(1459,66528171491357),(1460,8486322025807343861928),(1461,102815008735374),(1462,102815008759950),(1463,842269349196808334),(1464,136351858450599),(1465,50582836731921),(1466,127008761299110),(1467,34456821090474779031453702),(1468,127007083249801),(1469,1094503917571063974),(1470,1094503917638443174),(1471,1116992773749678110),(1472,101716571013289),(1473,8929043873676674129934),(1474,12215115839),(1475,837765749569536142),(1476,119858981978175),(1477,986391685037899935),(1478,7600842272125008134288),(1479,14631010397),(1480,8043600137796039696416),(1481,806192165813674015),(1482,702645112874147868),(1483,1040432681274720431),(1484,12214329398),(1485,846779546430947482),(1486,1491007),(1488,1117024661197946937),(1489,819754099772031039),(1490,100066027626524),(1491,1058470170803527855),(1492,1080983764786307162),(1493,133053121708095),(1494,120410080772283),(1495,102816283967639),(1496,4243192539750297198647),(1497,64469789108231569903833894469482364962),(1498,1085496717980590253),(1499,644062579161038879),(1500,1053944579802652841),(1501,131955220668523),(1502,3959816221),(1503,1094501715326394523),(1504,126457662529583),(1505,74962366987671961165291689),(1506,119857371389982),(1507,1121523314097250473),(1508,115459191160925),(1509,86869606842478),(1510,109412682432649),(1511,10604380193),(1512,549502930240544813),(1513,1080977172481056822),(1514,129206643695786),(1515,126456051982423),(1516,4501523517975896342554),(1517,7600878300365559554063),(1518,355810211233259542),(1519,134706416558269),(1520,72846451628415734097707150),(1521,50583642439712),(1522,495422350444281870),(1523,1053940177259315262),(1524,64878770217022),(1525,8855419042361449373723),(1526,133606435250331),(1527,8966176093294126809288),(1528,8670996655768945770638),(1529,128106460790951),(1530,1080950781651591198),(1531,130305752514731),(1532,544998783004925981),(1533,119860794867915),(1534,1116992771334193214),(1535,8855148772505522798622),(1536,100616052662429),(1537,133602945056918),(1538,133602945056927),(1539,85772107784216),(1540,515045623493308057539496787994),(1541,96218006151313),(1542,8855225373286976061456),(1543,100616052662414),(1544,824246703410593945),(1545,8707921672960638042284),(1546,101167352160422),(1547,1116991675178483832),(1548,932346290217803935),(1549,120408805466254),(1550,1053962173397459034),(1551,1058442681200779430),(1552,130307833028780),(1553,842269349196734606),(1554,990912328840593562),(1555,9150679559526753444023),(1556,463918595676708878),(1557,8855364983772758269967),(1558,9150675030637351862389),(1559,124806650757288),(1560,8597025012095827361942),(1561,36876591447820373215297586),(1562,1090003059340124272),(1563,1089990967061004381),(1564,1116992770998689846),(1565,129205234262191),(1566,62127708831773),(1567,62129588371485),(1568,68915671624569631903293594),(1570,131957100494959),(1571,8486434619096563007647),(1572,136899801776158),(1573,1040418382992457758),(1574,1089938187684266046),(1575,127004197216286),(1576,72542264503315162554679321),(1577,8375664084311025746090),(1578,12483526717),(1579,103366643867802),(1580,463918595744325646),(1581,549505682710954013),(1582,1982583),(1583,544997681010171936),(1584,119857371635742),(1585,927840490828922958),(1586,549472143847800858),(1587,128658296397871),(1588,119860592615502),(1589,614073271218682739229699915798),(1590,72544182757539843632652302),(1591,128655343706227),(1592,66526628208672),(1593,1085492866602901679),(1594,517946396499173414),(1595,1121498569716383806),(1596,4353895526037841174575),(1597,1035926881885814886),(1598,1117019165250486383),(1600,698125016478736426),(1601,549472143847866394),(1602,8929043885222016204838),(1603,824254950418817166),(1604,1094498966815842487),(1605,562080092648846046909522927698),(1606,299617156619161784526542594073),(1607,8892393620597305114769),(1608,8855473096552094556231),(1609,114907085987872),(1610,1294399),(1611,120409074098346),(1612,549502383840256055),(1614,67078129041470),(1615,128656685785135),(1616,15705006203),(1617,1099011913835569335),(1618,837748703783444496),(1619,414381198463688730),(1620,113262180917326),(1621,7919747131),(1622,1089970077414260850),(1623,72542264296171569928200206),(1624,549504033309384766),(1625,4501415426636164587551),(1626,131955220668463),(1627,8670811983992618975386),(1628,1116992772810154000),(1629,1085494518957334697),(1630,103366643851418),(1631,837753101829955608),(1632,272377034223455931813167620113),(1633,1080990366620901488),(1634,6107562016),(1635,119856431865872),(1636,131951865233469),(1637,8855419025868774957083),(1638,6174670880),(1639,131951999451169),(1640,981886983012835344),(1641,1080983771161509969),(1642,711631420401696798),(1643,8043708243427744768027),(1644,127005942538409),(1645,1116992773615968284),(1646,47832447049754),(1647,981884780364947479),(1648,549504033309024303),(1649,770176012641493006),(1650,9187573050422951600297),(1651,3758489631),(1652,553993885618470944),(1653,66526561099808),(1654,1094506666081501295),(1655,1080977170870444062),(1656,131953878589552),(1657,72541378897509072587055137),(1658,614072667493867903984337608774),(1659,119857237147681),(1660,1117025762320244814),(1661,10470162465),(1662,131957099815024),(1663,8154420235271450837128),(1664,131956026073200),(1665,8670987641972487307438),(1666,1117005969499996217),(1667,32988570443808),(1668,1117019162029252638),(1669,75263491412736369298186390),(1670,113260167282721),(1672,819742001586921502),(1673,126456051982451),(1674,119856968982552),(1675,9150639005135377129515),(1676,1117021362931589240),(1677,1053944577990287390),(1678,1117021365079072888),(1679,15704998011),(1680,8855491099955487432747),(1681,128653464657950),(1682,990912328638873675),(1683,7600896314764337471503),(1684,1053968764628787306),(1685,1089973375009251358),(1686,981868289771388985),(1687,6862837364349131505696),(1688,16241868923),(1689,1116994974384054330),(1690,119856432111632),(1691,126458467934310),(1692,136353267245134),(1693,131951596797985),(1694,10604445729),(1695,1117024661198004336),(1696,1035927980054863896),(1697,1080962878159519856),(1698,8929246551607455588502),(1699,981883686357368922),(1700,1116994972370542650),(1701,136349911810141),(1702,113260167405646),(1703,131951865233501),(1704,86871620321313),(1705,126458467901530),(1706,136354072551514),(1707,136349911801884),(1708,8043708236831480209423),(1709,136355548946544),(1710,8670987648569691291822),(1711,1094503364862263450),(1712,62128514523168),(1713,1117019163908300858),(1714,136355684073591),(1715,8633859946850014077069),(1716,1089984369185931345),(1717,9150422828507389165599),(1718,1080990362393010288),(1720,4501487472134567878682),(1721,981897980947685454),(1722,98410250362909),(1723,6174662673),(1725,86869405491230),(1726,131951596798041),(1728,131956831346800),(1729,126454307151900),(1730,102264782659642),(1732,120408805474463),(1734,133603280773277),(1735,981870488794849340),(1736,8855504637700055998634),(1737,1089999768120082543),(1738,986399377256710204),(1739,1053968769125048378),(1740,1053968767111782428),(1741,1053968771272532058),(1742,136355683197048),(1744,8855419042363597078560),(1746,1080990366889271354),(1747,1116991675178483801),(1748,8855364996969582411823),(1749,1080966173405634672),(1750,136355548889177),(1751,136351924822074),(1752,544997680473178137),(1753,698092029250625550),(1755,102815008759953),(1756,8928773633509708775471),(1757,116010759012502),(1758,6457076583911337951382),(1759,70727768906204999512686606),(1760,932332544376094865),(1762,6789108968389319205000),(1763,991321),(1765,1058448729051619482),(1766,10604478497),(1767,113260301500449),(1768,126454441230369),(1769,102814941667361),(1770,1080983769819603056),(1771,136354072584312),(1772,1058472370967797902),(1773,136355146326136),(1774,824246153520562329),(1775,545000981961072672),(1776,8855473083357954695207),(1777,133049028067417),(1778,2914864812663677116442),(1779,131951865233441),(1780,549505682710945851),(1781,1085468127255675049),(1782,136350046027809),(1783,136355683680375),(1784,1117021364273741935),(1785,9187573048776301314216),(1786,4353895519991332724758),(1787,914291202865094670),(1788,69821923208875485950509135),(1789,136905438937200),(1790,1089973372055912480),(1791,8929151935878408142880),(1792,8523219982912189857824),(1793,644048833722179606),(1794,78617229123606),(1795,73148535410284860999516305),(1796,8929007820690331992096),(1797,1040434330542137494),(1799,50033081294880),(1800,14026506272),(1801,34088618950673),(1802,14026473504),(1804,73147612694747466781564990),(1805,73146838206245638688153714),(1806,9150674994346085285913),(1807,67078129041455),(1808,73144550499199682848612383),(1809,62125561348125),(1811,73146727215000378428096537),(1812,67078129066031),(1813,8928935763092401496078),(1814,35667554893689309088047126),(1815,680108420758126662),(1816,1053962723153895575),(1817,67077591719983),(1818,8080601748624641482903),(1819,8671005645374336917646),(1820,1121529911972405426),(1821,4501523518525920698442),(1822,508954591950536729),(1823,1040434330542088342),(1824,7748335157170397929532),(1825,1121496924475957398),(1826,1040455772025577647),(1827,74961924229779896954830990),(1829,1121521663957368985),(1830,4243142982560129671199),(1831,2287607951916737445905),(1833,914281307998478365),(1834,64878904459323),(1835,508936997617000473),(1837,8670811983985236181024),(1838,14831779872),(1839,644048833722179610),(1841,1121529910428868763),(1842,62128581246993),(1843,549504033309417534),(1844,549504032906395695),(1846,64878367195183),(1847,62266579585166722964086928),(1848,1026924631440031901),(1849,15052993573043837698114),(1850,1058448728514576535),(1851,7248511035),(1852,14315123807346273828881),(1853,72541378852442287974334478),(1854,11476099122),(1855,1085494515534741673),(1856,783693413291532350),(1857,1089933785677684759),(1858,1058448728514699406),(1859,73148683038287243408384145),(1860,8043613682685285965914),(1861,66526292607008),(1863,842273747780182166),(1866,684626314170916880),(1868,8855139778499266871328),(1869,8855419053359652667422),(1870,6493965560761608634401),(1871,85771571142672),(1872,1062978719843836079),(1873,549505682711101502),(1874,72543592475269423551930390),(1875,126456320450662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c4030824b00b9 0x4e464896f0026 0x26c2bf88e10d2d 0x1b0c36980130bf2) (w 0x161c24a401382be 0x2054369405d862a 0x15fc0af8d570d86 0x373402e40618bf2)) (q (w 0x300c35d86c30d6a 0x4e4b7801300c2 0x188416b82d90a29 0x150c40040618496) (w 0x6d428986b90ab6 0xd6430180610336 0x232425886cb06be 0x2de407586bb12de))) (q (q (w 0x1860af86d30026 0x1a5a0c7c4e70b75 0xc440488cfb0022 0x33ec4ea433d924a) (w 0x2154288855b00be 0xcf43608b31077e 0x1840c786cf18aa 0x1b4c21c80eb0d76)) (q (w 0x1b2c1af835906a6 0x2de446484b10a02 0x1b0c0af896f0026 0x12bc27f8a028027) (w 0x5bc35d82f51192 0x4c0af86d30aae 0x2d1c0278ae080bf 0x25c04886b50d2e)))) (q (q (q (w 0x17c29e86c104fa 0x355c0b786bb05ea 0x1b3426c86c302ba 0x1b4c0098557095e) (w 0x387a02fc8c902be 0x17c35c80618a7e 0x155c25786cd09fe 0x355c46486d30026)) (q (w 0x1fec527401382be 0x4c02fc293172a 0x1b4a009c15f0da6 0x1b4a02fc15f00be) (w 0x5da0c7c15f1b8e 0x325406c833d8142 0xd6617986bd174a 0x1b0c6ab857f1029))) (q (q (w 0x17c12488770bf2 0x17e0af86d301d6 0x17c35c853f1405 0x92425786cd0196) (w 0x23240af86d301d6 0x1054058405f86b2 0x1f4038807f015e 0x464099884d0d2e)) (q (w 0x261a009c01302be 0x336c369818f00fe 0x2c60af805f149e 0x293c66d85b90da5) (w 0x15e42bf815f00be 0x2e3c2e789e086bf 0x17436144158d8a 0xd6420a80dd0d6a))))) (q (q (q (q (w 0x57c02f8a4f0d76 0x15b202ec3eb0176 0x293c1ac831111f6 0x2c4009815f00be) (w 0x15cc03e8bc88163 0x371c5ab88c90162 0x4e0af86d30026 0x336c35d8359122d)) (q (w 0x22c0af805f149e 0x1741af40b18026 0x2c416c8c5505a6 0x17c52783590622) (w 0x26c34b405d82be 0x4e0098dcd0266 0x4e009818f00b9 0x390202ec8f31521))) (q (q (w 0x1b440af86d318aa 0x274145807d0026 0x1b4c5ca82930d8e 0x293c469815f149e) (w 0x57c3698293172a 0x4c36885950c2e 0x4e0c7815f0da6 0x17a202fcd910a35)) (q (w 0x21e428640b18a96 0x1d3c1b387b082bf 0xd6610c868e831f 0x32540b78c050969) (w 0x7f454f8c5286bf 0x12bc3a685ef036a 0x2e74179816f06be 0x12bc06c8d5e86bf)))) (q (q (q (w 0x32541af883f0e3e 0x19ac38f435f85ee 0x2dd21b3c2f7107e 0x5bc20ac3db0736) (w 0xd7c0d0836689cf 0xd7e1ed839b173a 0x17614080d900b9 0x3254273883f082a)) (q (w 0x3254273883f15d6 0xbee17d828a86cf 0x2cd441f805d1929 0x12942fb85cf05f6) (w 0xbdc1b3871107e2 0x17664a80a106be 0x173c01183f11915 0x17464a80a10bee))) (q (q (w 0x325412b835f06ce 0x12d4273405d85ea 0x33c6e5830d05f7 0x301417d430d82de) (w 0x12bc27342fb82de 0xfc40508c8a86bf 0xbec1af874d09ce 0x17dc179830d0046)) (q (w 0x44408c8ae885f7 0x28441f80cf1bba 0x17464a85cf05f6 0x325202ec46f173a) (w 0x2d3464a42fb819a 0x11bc6bb42fb85f6 0x124340835f87b6 0x20841798c9505f6)))))) (q (q (q (q (q (w 0xd7c577867685f7 0x23e46ee802308de 0xbec06781110232 0xbee64a80a1192a) (w 0x189c0bcc17905ad 0xbec5ce435f848a 0xa1c0fd811685f7 0x91416b8a9111e6)) (q (w 0x325417d80d9192a 0xbd464a82570326 0xbcc09d80688327 0x32541ed8d2f0232) (w 0x46422782fb1402 0x1a21b3c2f30326 0xbec472844f1402 0x2a1a034c2f30326))) (q (q (w 0x13f217dc821038a 0x20b421985c300e6 0x1d3464a809f0046 0xcc403482fb05e6) (w 0x1d1c41083670046 0x32541ed82f30326 0x260c3ef406980ba 0x1c420c9c83f05ee)) (q (w 0xf6c2fb808b1c5a 0x17403482f70e32 0x176034805d0326 0xbdc3ef833d0e3d) (w 0x1a464a805d107e 0x1a441f8c9501b2 0x1d3c13887b080bb 0x276c018822e80d3)))) (q (q (q (w 0x38620c9c2f30206 0x9c673a81ef1142 0xd7a17dc08113e9 0x1743c689f500f6) (w 0xbd439b83db0736 0xbdc38f8af3192a 0x1d3406c82f30e9a 0x1d3219ecc9505e6)) (q (w 0x2eac19e82f3048a 0x294a1afcc4d067b 0x2041b3cb4512b6 0x139e46a8c9c882b) (w 0x1eba27fca0f0da1 0x4cc70445119cd2 0x12c7154515854a 0x160c2088737005a))) (q (q (w 0x1c742884547968a 0xf842a38b5708d2 0x4cc38f833d03de 0x144628a87b30886) (w 0xd7c2dc85df10d1 0x110c288876f0a8a 0x1c7c19e81ef054a 0x160c6ff44438d62)) (q (w 0x4cc38f8a710e6e 0x110c3db86b11bf6 0x1c7c19e8db88a23 0x1edc2888dfb0a8f) (w 0x110c21545118886 0x1c7c19e81ef034a 0x4cc2f08d06834b 0x6946fd871f041a))))) (q (q (q (q (w 0x1ac422187b70a22 0x1ecc4fe842a834b 0xcf40f7871f1096 0x1ac43c6846f0266) (w 0x26320d2c1a514a6 0xa4c14c87370512 0x2ac3e5871f067a 0xdc2a385150f6e)) (q (w 0x1a4c38f86b10266 0x160c7134289834a 0x1dbc2a3871f0266 0x10aa144c6b10512) (w 0x1ac409987cb054a 0xa243d981a50d26 0x4cc12941a58e3e 0xa262c18c9c84a7))) (q (q (w 0x1c7a221ca210edd 0x3a0c08e45119c42 0x1dbc2c187370e9a 0x37c5f845158a22) (w 0x1dbc5a28a530f3e 0xaf228ac5150a22 0x160c39b8515005a 0xaf618785110ede)) (q (w 0xf7c4d28a891599 0x1e7c1bb84ab0642 0x110c6988a53168a 0x1d7438282bd0da2) (w 0x8342a4830f0f3a 0x7bc29c8c9d0e3e 0x1e3215ec71f067a 0x31c44ea84690e3a)))) (q (q (q (w 0x110e3bf8439061e 0x1dbc255c6010f6e 0x1c7c29f85450f5e 0x2d12288c2bd0f66) (w 0x110e288835f0886 0x3ac39b83050efd 0x1dbc022830f0e3e 0x1c7a182c71f0886)) (q (w 0xc3c221876f17ba 0x189a28ac08b0887 0x89c385855b09aa 0x34c47478cad0a56) (w 0x151e5a281a50452 0x14542a38e830e6d 0xaf43d9851106be 0x1dfa182c3050886))) (q (q (w 0xc141e1830f1d16 0x110e6fb8466860b 0xc1421545119b66 0x330215ec2bd0f66) (w 0x1d7438287af0a7e 0x1a4c187871f0f3a 0x12ac3d94305857a 0x15143b783050a72)) (q (w 0xc3c15e86931982 0x1c7c382875d0f3a 0x69409d831e857b 0x268a182c2bd0dde) (w 0x1bbc0d284ab8276 0x4dc2654515857a 0xb84174874d0da2 0xaf437781a505b2))))))) (q (q (q (q (q (q (w 0xc3c19e83130a8f 0x155e32c86928a97 0xc3c38f833d060a 0x14542ab43058a8e) (w 0x151c187871f067a 0x2b5407183108a2b 0x1d340608479141e 0x82c349813b1126)) (q (w 0x1b4428a878d0a96 0x1d743828547060a 0xc3c38f833d0f3a 0x38e15e86ef034a) (w 0x2eba0d2c0df1451 0x378c59742bd80f2 0x180436883058f6e 0x38c0d78cad05d6))) (q (q (w 0x14cc3d98cbb1682 0xaf43d784b51b26 0x7bc64e807701c6 0x157a15ecb45067a) (w 0xaf607182bd00f2 0x12cc19e8ad90fd9 0x32ec3d9451581c6 0x12d43d78cad0a66)) (q (w 0x151e07181b5035e 0x1ecc65d821f1959 0x38c25a87af0a66 0xb8c31580e28a97) (w 0x34c436886ef017a 0x4645ac40bd8e9a 0x41a05ec74d017a 0x46437780bd005a)))) (q (q (q (w 0x2cba05ec74d0da2 0xf0c56a41078872 0x2ec5a78bf28aaf 0x66c5fb8c650ab6) (w 0x34c43a681ff0402 0x38c02783bd077e 0xcf43d98557122a 0x1d3436882e30232)) (q (w 0x30dc46b4557817a 0xef41b184110f1a 0x14cc3d780e3009e 0x1e322afc6d106be) (w 0x1e7c05d80c117e2 0x6401281ac8adb 0x39463284590386 0x1e3406d8bf08033))) (q (q (w 0x4640ef879f0032 0x13c3d7856d0736 0x2d8c3f8402581c6 0x1a4c0128469186e) (w 0x14cc3d7855f00c6 0x13c36882e306be 0x15b4292402581c6 0x940ff819b18ca)) (q (w 0x34c4071804f0aae 0x2f43a686d105c6 0xcf43008e1c804b 0x2b52072c6b10f66) (w 0x30f4072813b1ad2 0x1dbc36882e30232 0x2f63a680bd004a 0x1bba072c2b104d5))))) (q (q (q (q (w 0xcf4016804f0202 0x3a0c4ed41ad81c6 0x174419a41c3867a 0xac619e891484d7) (w 0xa2a072c08701c9 0xaac70d42e3855e 0x364c11f8546866b 0x38c61d82d505a6)) (q (w 0x1cdc19a8b4a88b3 0x22c04780970d62 0x9ac3a6433581c6 0x151e21c842a8a4b) (w 0x37f22abc25b10ed 0xc3c071833d1cb6 0x15ce0b780ea8abf 0x161e1008bf3077d))) (q (q (w 0x110a2ddcd3106bd 0x1dbc1e485c38102 0x37c0168af3082a 0x2d1452985bb127a) (w 0x32122ddc0e306be 0x7f4579815d0ae6 0x2d1452981b501be 0x18043db8d3101c6)) (q (w 0x16ee1af85bb0f66 0x814187833d0625 0x38c0d282d90b76 0x34c41af8a53168a) (w 0xc3c4f341a586be 0x33c514435f840a 0x36465b45bb85d6 0x88c10f8cad0b76)))) (q (q (q (w 0x115c3b745bb81c6 0x6942dd87b30a6e 0x288a2ddc0e3057a 0x38c15e85bb08ae) (w 0xd7c3a645bb834a 0x1cda2ddc5bb06bf 0x7bc04580a11216 0x8040ae86b1067a)) (q (w 0x228407185bb009e 0x9aa2f0c0e3019a 0x1d342f086d10ada 0x13c43e819b036a) (w 0x115a2b6c5bb01c6 0x242a22bc0e3057a 0x1d3413580bb125e 0x364c0b7873708ae))) (q (q (w 0x66c100815d0ada 0xcf40f7887d009e 0x1ac42dd81a501c6 0x1ac414c855e88af) (w 0x15b60d284571446 0x96c28a89531959 0x6c4050887705c2 0x38c0b787ed03fa)) (q (w 0x1ea451185bb061e 0x14560d2876f0a82 0x115c28a856d0e6d 0x39bc7388dbc8a2b) (w 0x24f40da80491656 0x14543a682bd1876 0x1dbc51185410f52 0x694071879f08ae)))))) (q (q (q (q (q (w 0x180418244578b76 0x288c13883058f66 0x1b442f6833d1142 0x69415e8457070e) (w 0x452138c0d901c6 0x9c41c3804f004a 0x9622b80e30136 0x35a406d8c371999)) (q (w 0x38c04d89df004a 0x9622b8387061e 0xe1c04d80bd0221 0x96012827108ae) (w 0x2b6c27983dd0ab5 0x73406380f70f1a 0x6ec13581cb039e 0x2f60cd879f0e9a))) (q (q (w 0x21405e8e7108b1 0x32ec01286ef0f3e 0x12d43d785330f66 0x38c0d28a231b26) (w 0x1ebc2998304817b 0x2f605e86d1034a 0x385207bc547137d 0x19d439b41cd861e)) (q (w 0x8041df816f065a 0x364c3588a2301c6 0x23c0e68e03034a 0x1bbc187833d1332) (w 0x2f43bf86b1004a 0x945c1877e817b 0x7f40b781ff005a 0x2f40d28d9301c6)))) (q (q (q (w 0xeac07b87b2817b 0x1e345f8876f0a6e 0xb449e874d018e 0x1e7c04b86651706) (w 0x69418780e303de 0x1cdc05e80250dde 0x24f40cd852481ef 0x3dc3bf41cd83fe)) (q (w 0x73e1d384a281ef 0x3dc3f682930abd 0x10aa05ec0e3017a 0x1ea429a87b301d6) (w 0x2f607b81a5017a 0x1dbc0d681cd01c5 0xc3c3d48d930a82 0x3de0d280bd0176))) (q (q (w 0x1f443b81c30e6d 0x94377830f00ee 0x3dc07180bd0176 0x1d341a386d0817b) (w 0xac416c89e705d2 0x2f40718205061e 0x3de19c8b3081c7 0x152c18782eb09fd)) (q (w 0x2f40d280e31b26 0x152c3bf8547197a 0x14cc3d980bd1b26 0x2ec0d280e30f5e) (w 0xcf43bf833513b6 0x55401286ef061e 0x38c05e8d930a96 0x9605e835f034a))))) (q (q (q (q (w 0x2f60c8818509c1 0x2e5c16881d118a5 0x25ca071c16f03fa 0x259a0aac1bb013a) (w 0x1aba0c2c5790b82 0x35c20d2c6a30a6e 0x11cc46b41ad85c2 0x70e2d08c9c8377)) (q (w 0x211440384510ad1 0x17442cd85810462 0x7be06686f2839b 0x302c34d85450d46) (w 0x9c65bd802484d7 0x220a158c46f194d 0x1a9215ec46b08da 0x30045ce869d1436))) (q (q (w 0x345413581191a7a 0x9bc69e8c07089e 0x34437943058232 0x34f460383050d4e) (w 0x78443a430f84de 0x1aaa0f0c23118ea 0x2aa401288a9124a 0x1aba19ac6b30fd6)) (q (w 0xd8c19a86010cd2 0x22c03d894708ce 0x2794088802d00f2 0x1a9c0688b9d04d6) (w 0x46460086a5060a 0x1a8c1378d3d180e 0x14fc655426b861e 0xcd63e186aa861f)))) (q (q (q (w 0x1dc219ec4850049 0x19fa1a3c695006a 0x2bbc34c435f933a 0x24439a43ab93b6) (w 0x1146752842b8d5e 0xc1a22bc3f10045 0xc1e1cd8691006e 0x9212fc4c304bd)) (q (w 0x115c4f044598afa 0xc1e183876c88af 0x397a236c4331235 0x28fc378839b07b6) (w 0x188416c839b07b6 0x1bc450980d90176 0x1bc2239c0d301b2 0xf6c016804f0206))) (q (q (w 0xf6c51f44858736 0x138624282d90736 0x13842398245059d 0x12145a8820289ff) (w 0x13fc39c839b07b6 0x11cc27082cf045a 0x1bc40918484859f 0x25440268695009e)) (q (w 0xb5c20a8c9c890b 0xe6c1ed87ab0a6a 0x7f411187b507ea 0x25c3c044e188e6) (w 0x13845a5873909ff 0x1bc45c084850116 0x9fa242c951009e 0xf6c16b822d09fe)))))))) (q (q (q (q (q (q (q (w 0x57402786f10736 0x5a439c895108e6 0x13fc1674485890a 0x228417686f11426) (w 0x91403c8c170e72 0x11cc31082d71626 0xfd46f742cf890a 0x2442270c2cf090b)) (q (w 0xb3c27084ff931e 0x2efc48842cf88e6 0x1214239c8351052 0x3274239c47309fe) (w 0x36741678c7d090b 0x91439c82f507ea 0x173c24244e185ae 0x156a242c78f00ba))) (q (q (w 0x23647508bfb09aa 0x121429b8df10f6a 0xb540e881d903fa 0x138460b82cf0ee2) (w 0xf3429b8df8890b 0x3a1c73f86950f6a 0x2c4c1678771090a 0x1ed2242c1b509c2)) (q (w 0x1dc42398e7f1536 0x13fe0da84e1059e 0x180c24183e70ab5 0x13540298081124e) (w 0x764176837503fa 0x305c46c81d1129e 0x2c4c16b82d5059e 0x6d427084af090a)))) (q (q (q (w 0xbd4186873883b3 0x53c27f8b3b192a 0x367416b82d503b2 0x7660da84e1095e) (w 0x305a186c049022d 0x6d45898e8516de 0x284c24a878087cf 0x5bc02487390de2)) (q (w 0xbb417c81fd03b2 0xb542708c1703a2 0xf9c01681b51626 0x32742218a5283b3) (w 0x372c39c808105ea 0xf9c01682d708e6 0x14dc0b5819116fa 0x1a5473f87b5079a))) (q (q (w 0x7642708b2b0442 0x7660da82cf0ee2 0xb40698a130201 0x76406c86f10176) (w 0xf360ec80d9192a 0x21dc27081fb0c4d 0x1ce41f3c2450142 0x121664a80d905ea)) (q (w 0x1921f3c0d907cd 0x2f9a032cdf114ee 0x3642428065058e 0x85c1e6804f1be2) (w 0x25c2032c3e70e72 0x1e3a270c9f50102 0x85c03284e1091e 0x12143d883e70e72))))) (q (q (q (q (w 0xf34027877101b2 0x1e0430a802480cb 0x1ec406f89f507fa 0xf9e1e68df1090a) (w 0x48e34a81230de1 0x2dd21fac3f50049 0x20a40cd81fb0916 0xf9c3c7877108e6)) (q (w 0x121464e83cd0f62 0xf341f38d1d1be2 0x298c4198a76879b 0xf9e12587f30aee) (w 0xa1c15582a702b5 0x23c39c86b3048a 0x1e0404587a3012e 0x7ec0d780650de2))) (q (q (w 0x40a143c3cd059e 0x13414386f10246 0xb42428065079a 0x48e6e38b5680cb) (w 0x1ab2143caf30041 0x17343b544738b9a 0x1d245f4874a890b 0x1e2c2c487408917)) (q (w 0x201a247c6e30d12 0xbac61744e185c2 0x2b242c7849289ff 0x6fe14a81be8a2b) (w 0x307a292c17f0462 0x228c0124547843e 0x8f611e80248a97 0x92121c2430049)))) (q (q (q (w 0x15dc012455f8b1a 0x15b62bc80248ad3 0x922bbc57b0049 0x15742c844af895e) (w 0x92e12580248af3 0x9225ac55d0969 0xfec01243f787ee 0xff61fe802487f7)) (q (w 0x932123c2470049 0x162c012424d8aba 0x92612480248af7 0x12ca2bec8170049) (w 0x268401244b38aba 0x163656480248b17 0x922c7c7dd0049 0x267c0124591950e))) (q (q (w 0x173653180248b77 0x922f0c8410049 0x27c4012437f86fe 0x18ae32a80248c2f) (w 0x2bc232acb270049 0x2c9401246598aba 0x1a4e2ae8bde8d13 0x9234bca770049)) (q (w 0xd6c012469b95be 0x1a965b2802486b7 0x92358cc270049 0x2fbc01246b9954e) (w 0x1b1e2ae8c348d87 0x92368c55d1859 0x202401246ef93c6 0x1c2e56880248e0b)))))) (q (q (q (q (q (w 0x92388cbc30049 0x15bc01247199946 0x192e32580248adf 0x9238fcc890049) (w 0x17e401245a98b52 0x1cde57f80248bf3 0x920d5c1ab0049 0x141c012474d8ff6)) (q (w 0x5960b280248a0f 0x24423aecced0049 0x1574467476b8aba 0xcce19980248edf) (w 0x33e23bfc55d1ac9 0x124c01247818aba 0x1e362ae8d308927 0x923bcc7790049))) (q (q (w 0x1574695479d9582 0x1ea62ae8dee8f3f 0x923d7cd8d0049 0x357c01247b396ba) (w 0x1f0e4c080248f6f 0x923eec98f0049 0x37cc01247eb9c72 0x1fce2ae8e068fe3)) (q (w 0x3a1a3fdce630049 0x22a401248018aba 0x205e5be80249013 0x9222fc45f0049) (w 0x3394012416d82da 0x133626680249043 0x294a0bbc1770049 0x15745a248318aba)))) (q (q (q (w 0x215644b80249083 0x3172312c6250049 0xdac01248978aba 0x228e5f6802486d7) (w 0x351225bc55d096d 0x102401248a98aba 0x23265df80248813 0x921b3c55d06cd)) (q (w 0x1adc012466b8cd6 0x233e60280248d6f 0x9220ac55d0829 0x61401243f387e6) (w 0xf9e1f38024830b 0x1d2a012c5150049 0x32d464e4515901e 0x203e29c889a8abb))) (q (q (w 0x33ea46bc59d1939 0x454088804b019a 0x1745c448e18232 0x23e617a8a1691cb) (w 0x23ee39e853d0e91 0x3272485c7a91939 0x10e43c749119062 0x17ec29f8020922f)) (q (w 0x8402e8712924f 0xbcc02e87408e27 0x22c43b8cde925f 0x259e49186d292a7) (w 0x1cd24b7cba90f11 0x23c24b9c7330a66 0x167c64e48f1805a 0xbcc52283da9303))))) (q (q (q (q (w 0xc1609983049307 0x2fe24c3c3d30945 0x2604011498b88f2 0x24462cf8910931b) (w 0x2e64011859f1175 0x745ec498f8306 0x181406281011333 0x128c5ab8343057a)) (q (w 0x8024cfca61012a 0x26860b582210092 0x15b215ac2610569 0x162433f49e380fe) (w 0x16cc25787308b13 0x14e44b985350e12 0x12bc2d947098e6a 0x161c610855a93cb))) (q (q (w 0x27c602683e1077a 0x27f63a782c91029 0x1af2500c13519a1 0x6bc5b44a03825a) (w 0x3043c74a05829e 0x276467f4a138da6 0x327220cc4190166 0x4cc13549d98602)) (q (w 0x28fe09686ca9447 0x193c1b783831085 0x1efc1d8834b003a 0x113c11a87250dea) (w 0x761e485370a02 0x11d4441865102f9 0x31c424484a3070a 0x113c11a87250e5a)))) (q (q (q (w 0x1ce441a887b0046 0x7600e87350c02 0x1cd429b8cab0e45 0xd2e00e8023084e) (w 0x124c12f8bb502e1 0x13cc19583f70b9a 0x163c0c5834b0cc2 0xcc439884af04e2)) (q (w 0x8c397801d065a 0x62e1f8800c803b 0x1d2a12fc25d0499 0x12fc518434b8a6e) (w 0x31144884325864a 0x1d8c675877086df 0x296c1cf87f68707 0x14dc39a439f87e2))) (q (q (w 0x193e2c08978884f 0x1b3a330c7ff0969 0xc923fbc74b1246 0x10e46f84325897a) (w 0x436024810c92f3 0x2d0a1b7c36f0045 0x28c606c862103f6 0xc4c45f8e671991)) (q (w 0x8ac37988410b3e 0x464102839b07b6 0x64406c839d0ab2 0x12d4027820109ba) (w 0x2db40458c6a8ab3 0x13c39c80d9022e 0x29162cf839b07b6 0x23cc134846d0b91))))))) (q (q (q (q (q (q (w 0x8646a1446d9522 0x4e41758e710d16 0x46416c831308da 0x3640b586011462) (w 0xe7408b808b00f2 0xe6c1ed804f01b2 0x57452284d7065a 0x464505446d8ab2)) (q (w 0x2c6c5b6839d0ca6 0x12fc1ab83c30656 0x11b426d83410712 0x2c4a236c04f096a) (w 0x1554617855981b2 0x11b40da893d1d0a 0x391c100446d809e 0x95a2aac4b5009e))) (q (q (w 0xf6c2aa815d04fa 0x2db443c859f0736 0x45c73a808b0b56 0x8c236804f01b2) (w 0x1ff41ed446d898e 0x155625a8b74898f 0x15e42e44a45836a 0x266c19d86030646)) (q (w 0x30bc6398191017a 0x2dd406c8c531626 0x29140fe846d064a 0x3645cd40bd88da) (w 0x23941b7419183f6 0xdbe300825d12e2 0xf32522ce6f196d 0x25c4522836f1b1e)))) (q (q (q (w 0x64416c8e7104ba 0x7ec0fc832502b6 0x12405e816b02de 0x2db443c40bd88da) (w 0x27d408c88e50622 0x2dac165807b0226 0x245416c893d03fe 0x364089811905b2)) (q (w 0x26020c8c46d170a 0x30720fcc841170a 0x159411683f11372 0x140c420859f0ace) (w 0x21042f28df10b02 0x16e212ecdf10b02 0x37c42c0859f12f2 0x7e412e87331202))) (q (q (w 0x97651887fe83f3 0x974011846d03f1 0x2e144c641f98322 0xf3612e836f9082) (w 0x2d82281c09b10f1 0x101a45fc8bf0a7a 0x33c08b81130a06 0x80410283cd117e)) (q (w 0x7e412e8b851462 0x64605e846d0322 0x6d4742855902b5 0xdbc3008c4483f3) (w 0x11b40c8832503f2 0x19840d04191817a 0x11b405e819102de 0x23cc71f8abe8323))))) (q (q (q (q (w 0x1c5c01080a11322 0x64438980dd0fbe 0x7e655487a28323 0x1aa202ec05d0f09) (w 0x2b3c21784691472 0xf6c1cd832900ba 0x1d142608ea11102 0x54c0ab84bd05e6)) (q (w 0x54c5d18abf02b2 0xdfa02ec15702b2 0x1e4a12ec4c3097a 0x3a84010432590ae) (w 0x12f429d85430f2e 0xddc28c43298982 0x9721b7c4c1097a 0x38435443cd8b96))) (q (q (w 0x26ec04580910dce 0x369c59786c904f6 0x8b402e8601162a 0x55c44085a710aa) (w 0x1bbc397815302b2 0x2aa2203c4bd0986 0x174554442f8a86 0x1e5c1b7876688db)) (q (w 0x1e8a1b7c9270a8a 0x174010836f08da 0x2aa21b7c4070c02 0xdbc42b8c7b0652) (w 0x12fc25e86010f46 0x55c0a9840700ba 0x369c2dc436f82b2 0x1b443d1872f0b42)))) (q (q (q (w 0x54c0ac8b15080e 0xdbe300815706de 0x8141128e130d15 0x4d4666440780ba) (w 0x24b2281c3c30d16 0x3314016830516da 0x140c1f0876710ce 0x12fc203855b0786)) (q (w 0x1e5c1b7878508de 0xc1626084bd1d42 0x9b418286011629 0xc160ab815902a6) (w 0xca402e860103f1 0xc14397885718f6 0x54c02e84bf097a 0x22020fcc15902ae))) (q (q (w 0x1e4c26d832d19ea 0x55c0a984bd02b2 0x18043d1842f097e 0x7e4010836f0f0a) (w 0x92c42a41f980ba 0x4dc42d41f983f2 0x31c36486a90dce 0xac452488690176)) (q (w 0xd8c1bb878508de 0x15043cb8767081e 0xb8402e84bd0a76 0x2772158c15902a6) (w 0x1d14158805d079a 0xac630087a303f2 0x143c3c283eb1a49 0x129c52f84690aca)))))) (q (q (q (q (q (w 0x2ec2b486d1108a 0x2d6c0d38d71045a 0x8460985430f2e 0x130c25e85970562) (w 0xb841e6805d0982 0x55c0a981f90e8a 0xac630087a302b2 0x2d6c116846d0ad1)) (q (w 0x249c17084c3097a 0x13040108c130f2e 0x55c0fc874500ba 0xc1625e86010f46) (w 0x1cbc58a8c7504b9 0x13740ae830510ae 0x12f430082b10f26 0x54c0fc8745097e))) (q (q (w 0x15320fcc15902ae 0x1cba158c29b0872 0xc162d0859d064a 0x1e6c63d85351219) (w 0x55c0ac815303f2 0x14e441d41538e8a 0x7e43cd805d0042 0x16c44a141598e8a)) (q (w 0x12f40ab874503f2 0x56442b872f0462 0x54c3a284bf097a 0x54c5f4879682a7) (w 0x9740fc879b00ba 0x12fc25e830482a7 0x54c2ff815784ba 0x55e0ab815282b3)))) (q (q (q (w 0x24b43978c010d91 0x20f413b8119025a 0x1e5c0ab8021041a 0x1d140a985f302b2) (w 0x7e43cd83cd00ba 0x1bbc2cf877682a7 0x55e0a984c3097a 0x55c39785a70eed)) (q (w 0x3a84733879682af 0xf3402e84c1097a 0x55c0a981f90f36 0x55c0fc879b1d02) (w 0x244a02ec3cd00ba 0x1674425415386f6 0x10c20abc74b0e8e 0x1ee418941598b3e))) (q (q (w 0x1e2c29a878683f3 0x1e1c67587aa84bb 0xc166638ccc84ef 0x3272192c75d1939) (w 0x16042db43298f1a 0xcae02e832a86df 0x56a1e6c05d0b19 0x17456d415b80ba)) (q (w 0x103e02e8aec880f 0x1f5a1a6c05d0699 0x17445e442f80ba 0x12f602e8c4088db) (w 0x8ca25fc05d0c99 0x1743d9423380ba 0x130e02e8be08983 0xf92281c05d1c95))))) (q (q (q (q (w 0x1743f843e580ba 0x159602e8e708ab3 0x7221a7c05d069d 0x1741ae41c980ba) (w 0x163602e87f886bb 0x95211cc05d0471 0x1744d6425580ba 0x17fe02e8c728b63)) (q (w 0x2fc2326c05d1659 0x174329466180ba 0x19f602e867c8ca7 0x1a92012c05d0049) (w 0xfac6fa405d84b6 0x29c1a480a88d17 0x150c66a40a7870a 0xd264478021124e))) (q (q (w 0x14221c2c029179d 0x2a8a284c31d0632 0x1d7a354c753012e 0x18043af46c98976) (w 0x1b9e32b856c8da3 0x3ca377c6a90db9 0x1c32079c40701aa 0xb8450b4717903a)) (q (w 0xc742eb89408e5f 0xc6465947458636 0x180436447678636 0x169c364c31b062e) (w 0xc6450a47778ea6 0x12ea3c2c7550636 0x1d9a25dc31b062e 0x16b436e47678bba)))) (q (q (q (w 0x1cea2d6c76708b6 0xc642d647458e8a 0x13944af45ad8636 0xc5c63c870c8ecf) (w 0x14243ad4793863a 0x27623cbc7770a13 0xc0445d479b8a72 0x16843bb875b0a72)) (q (w 0x17ac3c943018e1a 0x173c34487548f27 0xc043c98757095e 0x1c32180c7970eb2) (w 0x1e4e3bb875b0f36 0x1e4c3cbc5a70ea5 0x1efa180c3010f27 0x1e4a3cdc319062e))) (q (q (w 0xc06180873b0ba2 0xc6422d80bb0811 0x22c2d647938636 0xc6c18b85dd0862) (w 0x1d645998c468b5b 0x1cec18e83190f26 0x14d43a987550b5a 0x9b43bb875b0eae)) (q (w 0x23f43ff47938602 0x1cec3c985d90eb2 0xc7418b87550b5a 0x1ddc3ad87570a6a) (w 0x16b6180804f0ea6 0xc6c18b8e2f1141 0x142a2ecc3010ea6 0x134408a82730232))))))))) (q (q (q (q (q (q (q (q (w 0x1afc39d84310116 0x16b42ec80d101ba 0xc6c18e8317009e 0x1ddc3ad87570a6a) (w 0x134637787530602 0x21044188377174d 0x1d6c29a8301193a 0x1d141cd83db0eee)) (q (w 0x13463ab84d10966 0x1d6a2d6ccb10ead 0x13443a887770f36 0x27942e8873a89a3) (w 0x32a2ecc3010eee 0x172c2ec80fb0496 0x1e440440fb89a2 0x15aa268c8a100f6))) (q (q (w 0x1d522ecc31b063a 0x228405d80db08b6 0x1aa455186dd0116 0x3ec180831b0632) (w 0x3ec3df875081f7 0x1ddc3ad8319062e 0x12bc3ce40fb8f2e 0x1aa607d87250603)) (q (w 0x1afe18d83170851 0x3ec392879b02d9 0x3ec14487248ddf 0x14cc18087588513) (w 0x16b407d87250512 0xbcc3cd87510b06 0x3ec39286ef0e76 0x1aa428487588513)))) (q (q (q (w 0x1d6c14485a30eae 0x166436842898ea6 0xa263a982890d92 0x30ba284c52b11d9) (w 0x148628485211bd6 0x1e122d6c2230401 0x34c17842898512 0xa242cf86be8d53)) (q (w 0x18043df875a8d7f 0xa22364c319062e 0x1b243a845d98bb2 0xb8c11685d90b06) (w 0x10ec3af86a1013e 0xa242cf86bf0872 0xa2235fc0fb0e4a 0x1afc3a946c98b96))) (q (q (w 0x1804075875e8d7f 0x1c943ab85350eb6 0x1afc5e546d181f6 0x1d5c144859d0da2) (w 0x125c71a870c8ddf 0x175c41887510e76 0x325404586ef0b06 0x1c9435f86dd024e)) (q (w 0x176224bc28901f6 0x1b4424b86c90fc2 0xc7418b87570b3a 0xc7607d87250512) (w 0xc6c18b81590ea5 0x56224bc08b0512 0x566144831b062e 0x1a8425d82e30ebd))))) (q (q (q (q (w 0x5642ec808f045a 0xa2424b87530b3e 0x3ec39286bf0dba 0xc54314810282b3) (w 0x1d6c4aa86828513 0xecc3df83cb005a 0x5bc18c83170f7a 0xc742c187510bda)) (q (w 0x1c5c07d872502b2 0x1b740ac85830ea2 0x1c9418c83170d7e 0x37c6e540fb81f6) (w 0xce41b9832a82b3 0xec0628100862f 0xc660b585ac8077 0x56a18dc4ff0981))) (q (q (w 0x2c4c0ad431d854e 0xece0da8e8516de 0x242a24bcea30de1 0x6c5bb44bb9062) (w 0x199424a827f0606 0x1f0463b430381f6 0x30ec354840889ff 0x210a2d6c14f02a2)) (q (w 0x1fa45c645d9971e 0x347a314c0a1019a 0x1d9c2b446839942 0x57406584af102e) (w 0x166c13d827d045a 0x1ed4397874a8ad3 0x7c049459b8e6a 0xc52350c0fb1bca)))) (q (q (q (w 0x18dc39a46a983d6 0x2e8470f86a90206 0x1b2609c8a668d7f 0x10dc00d80090c8d) (w 0x298408189db0862 0x191e07d83f10b3e 0x27d2368c4af0d6d 0x362464a46dd87fa)) (q (w 0x24bc17a82f30e46 0x325406d830c8ddf 0x2254340470d907e 0x17dc4df808b0e1a) (w 0xbcc3a383310232 0x260c179874107b6 0x170c27e45f78dde 0x1a040168d850796))) (q (q (w 0x17ec06d830d022e 0x8c2fb883f07b6 0x325417a82f30e46 0xf6c04f8d8487b7) (w 0x1c8c01185f7192a 0xf6e49782f505e6 0x28c1798d85098d 0xf6c2c840a385e6)) (q (w 0x325417a82f30e46 0xf6c0e280a287b7 0x1d3a051c6ef0232 0x1c8c05181c581d6) (w 0x230a051c2f505e6 0xc34415868108d2 0x24bc05080db1b76 0x5bc3778119192a)))))) (q (q (q (q (q (w 0xbd417987230146 0xab44e940a3907e 0x2a1412280a285e7 0x36405143db992a) (w 0x113464a44c7992a 0xb5c051444d8146 0xa040bc8c9489fb 0x28c1ed844d050a)) (q (w 0x72c12a4179898e 0x5e427e87131372 0xf6c263844d0502 0x95c05182f7192a) (w 0x3274051cc9505ea 0x297a140c3ff02f3 0x227474542858146 0x88c297855a85eb))) (q (q (w 0x129c59942f7829e 0xeca1edc6970c42 0x1254332802d0176 0x9ee051827a889b) (w 0x1882263c0a3162d 0x14a27ec2ed0366 0x39ea297ce851002 0x21dc01045c38146)) (q (w 0x17ee332877c8bef 0x24ea377c59f0ef9 0x1f403b828b0526 0x1b3c06f874b0dda) (w 0x5e2386c0d501b6 0x36ac64e47138a86 0x2ec2fd47178146 0x1c3439a80db0dda)))) (q (q (q (w 0x1c3606d80d51b9a 0x31944598d210041 0xcac19c84f705c2 0x356c257837b082e) (w 0x25d423384610ada 0x1c341fe82490f3a 0x1bbc051874b0bd6 0x169c3be437b8e6a)) (q (w 0x18aa1bdc37b0e4b 0xb842bf85eb0ac6 0x1d2c1fe82490ada 0xc440bf82be8ac7) (w 0x1cd215fc0a310be 0x1bbc2b185eb8e4a 0x3e46c0837b1212 0x158e08f89c086f7))) (q (q (w 0xff422c84af0bd6 0x360438686ef0496 0xb8c72181848bd7 0x164412480a11ab6) (w 0x1bb41fe87250e6a 0xdee37785eb06f6 0x17ae4ad88a111a9 0x311424985bd0b1d)) (q (w 0x231a249c5eb0f82 0x1c341bd842b1afa 0x38424145bd8efa 0x124c2f5833b0646) (w 0x26c64e846112ea 0x1c342de80ab06f6 0x39e2249c0a307fa 0x350a2f5c0fb0326))))) (q (q (q (q (w 0x2d5405c818d03a6 0x4f4008806d00ce 0x101c04285eb0d22 0xf0c21a802d1212) (w 0x33345ab810313b6 0x1d2c23487990e06 0x25c05186ed081e 0x25d42de84930dda)) (q (w 0x1df41fe870d08c2 0x15fc18540678e6a 0x1c34230846903a7 0x29a42b6430b87fa) (w 0x1d2c38683fd0616 0x333c03381190156 0x46c4e8406780ce 0x49c397430b8d9e))) (q (q (w 0x28c3da874b0dda 0x16f663887b48927 0x12c2f5c55d0041 0x26c348810f13be) (w 0xdec08c8d3b026a 0xb8418880a30e1a 0x9b43a58ba119e2 0x15b2249c0a30926)) (q (w 0x74e1fe824903a6 0x19e39a80670925 0x74e3a58cf103a5 0x74a249cdad16ad) (w 0x19c386846108d2 0x26f422c406787fa 0xff423380670496 0x6bc26641d38e1a)))) (q (q (q (w 0x15bc4e083f5178e 0x15b420b832b0672 0x12c44fa897508c2 0x92c1fe845903a6) (w 0x1eba0e9c70d00ce 0x15b423081d30cae 0xff4033824b0e1a 0x15b420b89750906)) (q (w 0x1c3423080670496 0xe94251406787fa 0x23c0818d7d1236 0x28c093877d0d5e) (w 0x1d2c28a83c083a7 0xd7415786028783 0x1cc09e81d708fa 0x1336386823b00f2))) (q (q (w 0x1db43d3889d18b1 0x15bc0b78b868adf 0x5a473e82028adf 0x14c01a856f1a86) (w 0x8b41e084cd0d22 0x1db40338dab0e96 0xf06376823b0efa 0xd7442282af0f69)) (q (w 0x75c170846908fa 0x2ac436b86cf027a 0xf040108cb51856 0x1cc116870d0dda) (w 0x19c6d5874b00f2 0x7f21e0c0a30476 0x5bc5ba82050a2e 0x27d422187c1177a))))))) (q (q (q (q (q (q (w 0xb444e805508ce 0x377408b813b0d9e 0x1e438683c11b12 0xf063b6874b0102) (w 0x464221c89d15a9 0x29b4376447d8d9e 0x23fc08c847d026e 0x133639a876d0d22)) (q (w 0x46409e89d10d9d 0x44079830a8adf 0x1e4039856f015e 0x277c37680970dda) (w 0x1d2c03c8073099a 0x96c0a8825f0e6a 0xf042f58067049a 0x1df40338dab06f6))) (q (q (w 0x10ac59f40f38146 0x1df4116837b0e6a 0x93605180f30d5e 0x350c10e826f0a19) (w 0xa4c28b8b8103fa 0x2d2c0b7846716ea 0x32743b685fd0f82 0x20403c837b0e1a)) (q (w 0x3cc0338dab0e96 0x17ac051824d0476 0x28c0338dab06f6 0x9361bd8c9c81e7) (w 0x233405180671b56 0x97e386808112b6 0x215c0b785c70329 0x34844a141959696)))) (q (q (q (w 0x256c3a581950042 0xc3c3a543c18146 0xc2c376430f8f5a 0x11c09385bc8617) (w 0x11a43a5830b080e 0x1cd4376809708c2 0x84450877d0782 0x8b41bd825f061e)) (q (w 0x3cc4ad84b500f2 0x28c03380810e1a 0x97e05184e681e7 0xf6a185ce6d0041) (w 0xbc2187c7a7119a 0x2524357835d01d2 0x1bb439a86211702 0x16e21e0cd431142))) (q (q (w 0xa6c2d5837b1b5a 0xc3a1edc0670d8e 0xb1c1ed87b509da 0x8b41bd8d430782) (w 0xd8c39a894d00e6 0x1eb411f841508ce 0x25d4122895b096a 0x3cc03c870d00ce)) (q (w 0x171c05a430f8102 0x1abc26d846d002a 0x2da43da8949008e 0x7441ed804d0772) (w 0x53c44681af16de 0xdec45086ed061e 0x253403c8073045a 0x3cc122873508ce))))) (q (q (q (q (w 0x204386895b096a 0x44466741d180ce 0x74412f430f8232 0x19c1bd895b082a) (w 0x17aa0e8c70d0102 0x2b642e4425f836a 0x1ed426a84830826 0x1b3c59e8c5b03fa)) (q (w 0x28c25982d908d2 0xd740e986ec8783 0x13f40748c53017a 0x28a42d984b30782) (w 0x2f618789750766 0x8465a80a30499 0x25340398067017a 0x3cc0e889f50eda))) (q (q (w 0x28c38680790102 0x7444fa837b04be 0x28c079870d0102 0x32ba039c0670b96) (w 0x151414340bd9856 0x1252126c0a30bfa 0x1bb41a6802d199e 0x11c6d6425f8e1a)) (q (w 0xfe446f832b050f 0xdc43be830f87d6 0xf6e5db83be8783 0x333c66688f10929) (w 0x161a266c4690dda 0x46c28185c9122a 0x101c2368dad1afa 0xce41dc83b5137e)))) (q (q (q (w 0xf044a684cd065a 0x644376809704be 0xb4c25a81af05b2 0x1c340ef8af305ae) (w 0x1cd43be806706f6 0xc2c236c0a300e6 0x1eb41b8832b082e 0x28c1bd894d06ee)) (q (w 0x25c1bd89bf050e 0x12d43be87350dda 0x1332143c06706ee 0x1df44a68287065a) (w 0xddc25a830f0e6a 0x1cd4376806706e2 0x1cd43be825f0efa 0x134c28185c884bf))) (q (q (w 0x2a5421584331b5a 0xeec19684310852 0x270408c81cb1c22 0x1a4c027811112e2) (w 0xfac03d808108d2 0x119c2318bad069a 0x1df4033837b0e1a 0x22844e7428784be)) (q (w 0x1a4c5a0430b80f6 0x2534033846d1142 0x97c14383770616 0x7444e0425f8e1a) (w 0x1c34143837704be 0xdec5618d5c84bf 0xa1e1f580671b56 0x139a185c2450ac5)))))) (q (q (q (q (q (w 0x1c341b3837b12b6 0x139a187c0a300ce 0x19c1b3842986f6 0x2334486446d92b6) (w 0x19c386895b0f4e 0xee448744cd8e96 0xc3c273ce4502de 0x12d4233830b099a)) (q (w 0xc3e033870d12b6 0x28c0338dab0851 0x1334143895a899b 0x19c3a582310e1a) (w 0x133626f87a6850f 0xd3226fc8a70929 0x2d44487445d88ba 0x5741ab84cc8adf))) (q (q (w 0x15ac13f83bf094e 0xdec04b8431065a 0x2284376877d07d6 0x20406587ad00f6) (w 0x19c3868661096a 0x30cc3d343578146 0xdec1ab8735032a 0x32c3d6807b07d6)) (q (w 0x1c3433084b50102 0xfe41b8832b00ce 0x129e31d87a686af 0x12d43d6807b032a) (w 0xb4033870d0cc2 0xf043d341958146 0xb5c1e0c19b123e 0x65439a82310e96)))) (q (q (q (w 0x1bb4040836306ae 0x12d43d6807b1142 0x19c386802d0cc2 0x1c34016845d08c6) (w 0x11741ab8462832b 0xd8c1e043578e1a 0x8c43a5846305ae 0x1ec45086ed0102)) (q (w 0x198425a87ad08ba 0xd5e1ab80670e1a 0xd5c39a8877094d 0x20403386610f5a) (w 0xd5e051807b0e1a 0xf0605188251939 0x12cc1e086430f59 0x19c1bd858310ee))) (q (q (w 0x1cd21e0c07b0102 0xd5c02683c109be 0x1c3445086ed032a 0x273a0cac77d00f6) (w 0x65438680510cc2 0xb640ca81f886af 0x28c04083571372 0x11765db86608783)) (q (w 0x12c44c4463939e 0x350c4548a94894f 0xddc64b871d0396 0x1c342b18c5714ae) (w 0x72e040807b00ce 0x129c3768ccf08c5 0x6543be807b0e1a 0xf020e5c1cb0e6a))))) (q (q (q (q (w 0x1c340e58357145e 0x1c3451741cb80f6 0x72c0ca828686af 0xb45b18ab2850f) (w 0xf0605181950042 0x118e0518c6d0041 0x1cd41ab88f70515 0x118c330828700a2)) (q (w 0x20403d870d12c2 0x72c3a581950042 0xa1e05183c10d22 0x72c6d581950851) (w 0x170a1abc0a300ce 0xce425f811b1212 0x2694016804b0966 0xd5c1bb86611aba))) (q (q (w 0x6540e582870b1a 0x656033870d07f2 0x72e051870d08da 0x2284027808b0add) (w 0x1c340ca895b06f6 0x19c3a582310396 0x49c08141cb8146 0x1834117827f000e)) (q (w 0x1e643818297052a 0x3ec051874b0dda 0x1eb40d1823110de 0x320c43a874b12b6) (w 0x8c41b3837b0116 0x65417081cb00ce 0x2192003c74b0e1a 0x20c04286af0532)))) (q (q (q (w 0x1bb43a58067000e 0x1c340ca80f30396 0x20e4668178800f 0x1c08d89090bf5) (w 0xc3a003c1cb0dda 0x1e0038735032a 0x1eb448f825f0f4d 0xd8c4ad830b00ce)) (q (w 0xb5c0cd819508ce 0x1e003870d03a2 0x19c4a684170af1 0xb4c11f80730102) (w 0x81403741038e1a 0x1a4c230411b8786 0x32742e58066832b 0x1db41bd870d049a))) (q (q (w 0x1ca0d1c0a3000e 0x40c0d18081032a 0x194a039c0670e1a 0x1cc07941038646) (w 0x1cc1bd8716832b 0x32d42fb41a380ce 0x28c50d41cb8f82 0x1bb40e9876c83a3)) (q (w 0x279c0bd81be83a7 0x49c3cc850d05c2 0x1cc3a582311b56 0x1c65a8bbb00ce) (w 0x25c13f81a30dda 0x1df4376874b0462 0x28c1bd806700e6 0x6fe05181ca82f7)))))))) (q (q (q (q (q (q (q (w 0x1c5a0e5c2e30c05 0x5ec39a809d037e 0x1cc003837b03a6 0x1df20bdc19500ce) (w 0x29414c886f0856 0x1cd4039874b00ce 0x434070847c814b 0x294357809b1346)) (q (w 0x68c65a80210e1a 0x296051817b000e 0x1cc05080f3037d 0x1ce0bd80070346) (w 0x4dc3fb40a5814a 0xc9432a40f38572 0x22746808a911142 0x1a4440688c5199a))) (q (q (w 0x224c6db8119026e 0x28c04d80a50496 0x227445081f8821b 0x15720bdc0a3025a) (w 0x4ec010810f0096 0x4b4666817b13be 0x375439a85a7101a 0x29405186cf0a2a)) (q (w 0x1cd42d3810d0136 0x36dc02a8b6c821b 0x29465a8c9d1baa 0x3a620bdc0a30042) (w 0x26c44988e1026e 0x3cc08841958146 0x1e2c1f881950e96 0x3ce3be809b014a)))) (q (q (q (w 0x1df404d88e70219 0x4ec025810e821b 0x1ee4079810c821f 0x169c0bd809b021e) (w 0x3332079c7350efa 0x46409b889d101a 0x3cc45089df0222 0x124a079c09b014a)) (q (w 0x1fda086c0a5101a 0xb8c124824507e2 0x26c3c5877d021a 0x3cc6ee8a930232) (w 0x4b409140f3814a 0xb8c3da86cf101a 0x29407980cd00fa 0x3346a7410d8136))) (q (q (w 0x375464e417b81e6 0x65605185a7014a 0x1f2446a83ed1145 0x1d2c052878b032a) (w 0xf0c729896a832b 0x1d2c3c58195199a 0x1cd436780a501b2 0x5ec0668de70efa)) (q (w 0x31120bdc0f3021a 0x1c9464e87c11146 0x1cd40bd8515100e 0x3343a58dd5021a) (w 0x29407980bb01b2 0x5bc46740f38146 0x1df458286ae821b 0x4640988c0c82f7))))) (q (q (q (q (w 0x5ee07986af02f6 0xe8c0cac6750ef9 0x1cd407986af0eda 0x6520d1c17b021a) (w 0x1abc0d18341065a 0xf0c086873501e6 0x145459b417b82f6 0x1abc39a8e370146)) (q (w 0x46446687c1009e 0x180c2e089e2832b 0x68e2c88249169e 0x1e4303851708b1) (w 0x65406688a100f6 0xe7402781a31632 0x3cc0bd87c1119a 0x4be14c812e82f7))) (q (q (w 0x3cc6be880f0041 0x28c08c80a502f6 0x1cd41508170832b 0x228c3be81951526) (w 0x5ec3e488d50eba 0x1db20bdc0f30d5e 0x1a44379846f073e 0x17b4357878b0262)) (q (w 0xeb2098cd7d0efa 0x227458241958272 0x1abc65a8021032a 0x22820d1c0a30efa) (w 0x334052878b14fe 0x39e431e800c83a7 0x11ac58280fb07aa 0x74c01085430806)))) (q (q (q (w 0x17cc35787990d22 0xe6c3be8d7d07e2 0x5ec06681310346 0x28c052878b01e6) (w 0x1fa43168734801b 0xfc407986af001a 0x2943c5817b0efa 0x9146e081be801b)) (q (w 0x1fdc228808b01b2 0xfc40798d7d14c2 0x2943c5817b0efa 0x50c5494131801a) (w 0x35f43fb845101b2 0x2943c5877d07e2 0x5ec006813101e6 0x4c614c850c801b))) (q (q (w 0x27520d1cd7d13a9 0x35f4052878b1a76 0x28c64641bf81e6 0x7e6680817883a7) (w 0x72a126c1d10e69 0x1df20e5c09d0492 0x1bb40e586af0b0a 0x337439a41cb837e)) (q (w 0x72c0df86ed0efa 0xa1e05189da84bf 0x7d20f9c0a303e5 0x28c18a41f58146) (w 0xc2e05183128543 0x412080c0a30201 0x28c13e41058146 0xc3e051831084fb)))))) (q (q (q (q (q (w 0x22ea13fc0a304fd 0x28c46e43118146 0xc560518aa88627 0x183a192c0a30ce1) (w 0x3ec308435781f6 0xdee07d888286cf 0x18721d1c0fb0c81 0x3ec30243c181f6)) (q (w 0x10a607d860887db 0x82228c0a310d1 0x28c58540218146 0x11ae07d8b0688c7) (w 0x1852236c0a317d1 0x28c50f447d8146 0xe2e051838a8927 0xd92253c0fb0c7d))) (q (q (w 0x3ec42c436581f6 0x24e07d8092899b 0x182a117c0fb045d 0x3ec11b44df8146) (w 0x32607d80c8846f 0x153228ac0a313b9 0x28c20e454d8146 0x2e07d800a883b)) (q (w 0x10122aec0a30ba9 0x28c70044058146 0x15ae0518e4e8ac7 0x39ca2b7c0a3127d) (w 0x28c72d458581f6 0x16ae0518e6c8b0f 0x11fa2dec0a31579 0x3ec510447f8146)))) (q (q (q (w 0x170e0518b028b83 0xf1a2e3c0a31539 0x28c5d943c781f6 0x17ae07d8cc08bab) (w 0x20122fbc0a319e5 0x28c67445fb8146 0x64e07d81928bfb 0x122a288c0a30a21)) (q (w 0x28c54d448b8146 0x18260518de48c0b 0x12e21d5c0a30755 0x3ec15e44b981f6) (w 0x182e051890a857b 0x235a158c0a30561 0x28c194460f8146 0x184605189108653))) (q (q (w 0x23d230ac0a317f9 0x28c4cf461d8146 0x28c0ab463b81f6 0x29e07d80a682af) (w 0xea07dc0a30511 0x28c0e1403b8146 0xa2605184968387 0xc0a24bc0a30975)) (q (w 0x28c27f43038146 0x13fe05185688977 0x1a822b4c0a30b35 0x28c3ba459b8146) (w 0x190605186a88c7f 0x191a32bc0a30d7d 0x2ec14340a38146 0x846f0827c8c8f))))) (q (q (q (q (w 0x1f72338ccc30e6a 0x6fc376467581a6 0x9ee116827a8d23 0x1a863e089e51889) (w 0x27ba354c0d91ba5 0x166421e4125824a 0x1afe2cc8814887b 0x74a307c5350c1d)) (q (w 0x42c01141d38b2e 0x13ae5eb84ea8217 0x5e2158c5990561 0x1dac1b746c78b2a) (w 0x1b5e29e817886df 0x2f92377c59f02f1 0xaee080830b0576 0xc2a386cc6702f1))) (q (q (w 0x1dfc0bc4717840a 0x1cbe46087348e4b 0x25ca39dc399050d 0x1b323a2c8b1012e) (w 0x399433f47518a66 0x21040bc47538e6a 0x1d2430d87b08eab 0x347c0bc47578e66)) (q (w 0x1d6e2d586ea8eb3 0x26fa3aec0ab02f1 0x5e23afc7e5074a 0x218c0bc47678a8a) (w 0x1dde149830e8eeb 0xa1a123c2471439 0x168c0bc40bf817e 0x5bc02689548f0b)))) (q (q (q (w 0x1e5e41481788f27 0x5e23cdc2050541 0x222c0bc47a39496 0x1ee62a081788f67) (w 0x5e23dfc8b702f1 0x327c0bc47d79386 0x1f863b781788fbf 0x71a3f8c83102f1)) (q (w 0x31140bc47f997d6 0x2fac403874a8fff 0xc06280a69003 0xa1c4278b570946) (w 0xe04681210152 0xc7a053c7670041 0x2a667d8bcf0232 0x4862528bb1095d))) (q (q (w 0x2a609980a904d5 0x842a288ef0d81 0x9ac08c809b0816 0x20160548133025a) (w 0x6fa205c40b0041 0xe74010880d8a72 0x2f62407c8050232 0x43c05d88a30bda)) (q (w 0x4cc1358cf70136 0x12c1de83630822 0x2a440783e10046 0x26c364410f900a) (w 0x2014025810f0d93 0x43e099826b0152 0xe7a402c1270db5 0x2e21cfc5ed08de))))))) (q (q (w 0x1192159c2b3081e 0x103e19180d5080e 0x2b2c06a84071849 0xc640268dcf073e) (w 0x8c40b8439062a 0x37b4191816b09ea 0x3c1f180890566 0x34f45e782231b9a)) (q (w 0x26cc0bc439f8232 0xc541fd85ad081e 0x2241598ded0b2e 0x88c6e6800f07c6) (w 0x373c2a081191a7a 0xe7c6e88bcf009a 0x73f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019166056308890),(1,247615514166351476584414961689),(3,131956093870192),(5,272377033559373145159623761934),(6,131952066560111),(9,1277980),(11,53198934889711963091353740),(12,1360489752121910333479434318603987711279972369),(14,581898014015761143379503005719),(16,1425454),(17,86),(18,9150643533480057020530),(19,5829707105681493409824),(20,6899870500373311791134),(21,111611974221965),(29,409870998947749899),(35,1121523315976560841),(45,1053929182143037470),(46,1117016964818444402),(47,1080993118353334442),(48,67078129016879),(50,1116995523670302840),(51,131956093108336),(52,9150639005135377711217),(53,16108069005),(57,131956093673584),(65,1080992568865407094),(73,14351814606019314769930),(81,2332729671694228797331117286088726),(82,16107921520),(83,95665699864655),(84,1179681),(85,16711630971),(86,8006819269330750095513),(88,4501514521772093308977),(91,7969808679346279465096),(94,4868288391184540946464508590948383),(95,409845160357371926),(100,14942272559708702466054),(101,15704932475),(112,986375740105891990),(113,69823841746828046554751146),(114,75264635128894884081279129),(115,102264782405665),(117,15436537977),(119,1116979577194659870),(121,131952066895984),(122,8117414156033902870561),(123,1085494517682487497),(125,6457108054124959883286),(127,4353841476793455075353),(128,17594266632206),(129,14698586269),(130,17044175241230),(131,8120885277),(132,7489927595210406977578),(133,8486484145494565543968),(134,1040432130981879922),(135,1058472916696293409),(141,5903611202507966652465),(142,32437673631766),(143,1080966727188471920),(144,71032915320488666857955383),(145,8120926240),(146,43432789852177),(148,819742001720664094),(149,85772108693537),(151,30239724085265),(152,32439284269081),(164,549504033443430435),(166,14905419600110310195234),(169,8634062628077853442202),(170,74962034730104752700743831),(171,72544035516888265494315055),(172,1058466321506164911),(173,12081004712),(175,1116992773347041312),(178,1080950779638833182),(179,10847144912192706764806),(182,102816619053134),(184,1040455772025569454),(185,126455515504777),(187,842273745968218226),(188,8188248174),(189,1080951329394655343),(190,836883134074858718549053702214),(193,119309226336310),(194,7748465774756885626994),(197,6612357719400096767539256075337800),(199,614088988508725350115566018586),(200,8523238029752802369582),(201,117570212826463366564462609),(202,788217356501598353),(203,15637545097),(208,1040455772562448559),(209,1080947480969568288),(210,1080977170468036632),(212,614066016520066948023932354590),(213,120960977428594),(214,549497982371094554),(220,66499000149073489048109087),(221,549489187284803613),(223,16107430000),(224,1121524415823536303),(225,67077927714871),(226,1117019163908825146),(227,30238717501466),(228,98967926169768),(229,1080964523534188570),(230,4464630029826665177143),(231,499947942451609615),(232,67077591982135),(233,4464575984431777832985),(234,129206173704365),(235,66497783078335928956305556),(236,9150643509288452178040),(237,12550840477),(238,8892389092256384262289),(240,302092128416821739677337133103),(241,409860004838113311),(247,113810125070481),(248,37178638273127314790547487),(249,495422350444249102),(250,495421800352890894),(252,1080983765256110190),(263,132503365943350),(265,131953543487632),(267,974903),(269,2271877479334687806636249575604240),(276,8892371075658583056529),(279,14351832620417824284678),(281,8670956116774760267930),(282,12214255649),(283,4206118886174890213382),(284,72844680538322124993282214),(286,100617462112370),(288,128655411290235),(289,12148170866),(291,846779546632380530),(292,12282388594),(293,12550824050),(294,8855256877590492594263),(297,66523607801873),(298,842274846687944858),(299,12215115830),(300,1058466322915647503),(302,1080990369036755034),(303,131949046661146),(305,36876702119279263941517344),(309,10200817688),(311,10201727009),(312,1058472919313989746),(314,35969712453510486592585759),(315,9150621008327846060064),(316,34760712756848120325087279),(317,806209208243904534),(318,531455546046595094),(319,531454995955236886),(320,1053968770467315830),(321,65893172495472089247703110),(322,7919747163),(323,17594266632214),(324,9150296696378989854750),(336,3758489632),(344,4501550551668288315424),(345,75263159303789047847223432),(346,1116996623853338792),(347,8120827936),(349,33247636971401622816284686),(350,1747451637243011144),(351,2474736252199820223820883953008672),(352,128657491681403),(353,55313890766013748052492302),(354,549471593488007194),(356,1116994974383554617),(359,9150517408498885935224),(367,927827290380279867),(369,1121496924475826326),(375,409875398537764893),(377,136901480013993),(378,8855364976076781183008),(379,72846414752957380297089193),(380,8670987630975357657242),(381,1053962723153830042),(382,9150666051479267631279),(383,409860003831472142),(384,1058472920723415154),(385,19608425347941423705113066569419898886),(386,981863888972939280),(387,594280739692317511422292131887),(389,4026925088),(390,788217356300238993),(391,4026990624),(392,7919788142),(393,3758358557),(394,8121114734),(395,8671010162719537586375),(396,1085494515534733454),(397,562081301574764766021884788850),(398,833266547921584281),(399,87971601817753),(402,43432789884945),(404,102262501171310),(405,14228750536),(407,531472590087725078),(409,1058472919582482546),(410,1035941174194331672),(411,12027736546106405347334),(414,513460389326315551),(416,936862535235526815),(419,9150512881256066441231),(420,783713204232380446),(421,1080966172600033338),(422,986402131404865678),(423,995414828620832910),(424,1080966170586767418),(426,1058466323519627465),(427,222653386407942),(428,1053921485226065969),(429,1058472920589344882),(430,66800678634040638034854036),(431,6715263423304931131424),(434,2312449737668461176812097617125410),(435,224852409663494),(436,127007620407462),(437,8523287577596651708530),(438,1058442131310518414),(439,1116959235759734840),(445,1747451636638908488),(446,8634112174271025963150),(447,16376414322),(448,549489187485909018),(449,9150566958534241140768),(450,842269348189184030),(451,10671595673),(452,113813212414094),(453,544983387358937113),(455,101167351988383),(456,1085495068377850032),(458,1080992564033536030),(459,10469253151),(460,100066162573335),(462,113811198836895),(463,4888642610681269868208126487027745),(465,1837523629186318408),(469,47758178099355256726175766),(470,788217906391629969),(471,495439944778072078),(472,495439944778039310),(473,1058448728514576526),(480,1769969634775760968),(483,1837523629454778400),(486,9150643533480191475826),(493,62871780463767791505506335),(497,72845344589573134576918664),(498,132505379938449),(499,136354609979506),(502,213857293385734),(503,545000982028189728),(505,1058472919850860658),(506,102815746965618),(507,120410819158130),(509,14295916658),(510,14698569842),(511,128658297176175),(513,50583642505248),(514,149741191130541283453327168935843458269218),(515,121510733349021),(516,1058448728514576498),(517,87421443252270),(518,8486398591397579112596),(520,1058466322915647630),(522,932343539492151411),(524,547234787217611054777789235344),(525,119861063303371),(526,102815746162720),(527,3394610784961363705887),(528,1058459725644046478),(530,680075981473701917),(531,1080963973576777782),(532,216056316641286),(533,8855256894083166822423),(534,531473140380483606),(535,132505379938511),(536,531472590289027094),(542,544983388365709337),(545,1080977169930518557),(547,102265051373596),(548,136354006196424),(549,14564303000),(550,71031291772820798623186975),(552,8120664089),(554,4501419935184466886730),(555,549502382632558618),(556,124258908258418),(557,549489187821797402),(558,581898014790398278840720031775),(559,846779546565034098),(561,8120606752),(565,15089702383366206349318),(566,7919771755),(569,128653062004760),(574,63229301448791),(575,455617247314543112848134103066),(576,72544220164525770350887084),(578,128656685883470),(579,9150512887854747279392),(580,66525755678752),(581,1080992565912584250),(582,62871780089971773629202519),(583,8855419042364537307226),(584,12617998487),(585,4026990617),(586,391843406298734606),(587,1117012566570066030),(588,93468958605373),(589,12282282041),(590,66526561099856),(591,4501550540121604096031),(592,36876333089811752148008986),(593,5906235424),(595,222657816272968),(596,194620672491619),(597,120407194804369),(598,194621209395299),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(603,119854687215717),(604,3689767689093768347682),(605,9187559539075588767862),(606,6899906535768945041562),(607,986399382491603098),(608,6936818041063652671602),(609,8892389088408227872910),(611,409845160357371918),(612,70730683775565250262589585),(613,846779545021571229),(614,224307083714632),(615,3837386685927263756335),(616,71032915230462858631528562),(623,63229099958319),(624,63225878470682),(627,579425762190501391540126408879),(629,69520835506141545387188306),(630,1121523315976298665),(631,13282160193960348811304),(632,927841586246377526),(638,129205167038621),(639,69820004526785198222139414),(641,136901614207129),(642,36876333157366297119916058),(643,9187537021625127215218),(644,1085496716369977517),(645,32439351377949),(646,3959881760),(648,542281209871170356056636514318),(650,67078330368103),(654,8670987641972487217325),(656,72846451511323793389117610),(658,20273059675297900691747828174088970286),(660,1085496717511073962),(662,102265185591326),(663,581897712522198554209873543283),(664,131957301805228),(675,1085496714558021798),(677,1062978720179241074),(678,4501537040869473320992),(679,62128581468192),(682,1053969320223490163),(683,8523229028602338467990),(684,1121520563573293170),(686,63229301317719),(687,136905640812658),(689,1040432126820319264),(690,103916399558813),(692,9150666026737302634528),(693,211686776753045521),(694,134154512908402),(695,4243233072146943696927),(696,1040455772025569327),(697,100617059360889),(698,30238717501454),(699,1099002567986659442),(700,134704402956403),(701,136905641074802),(702,103366643671154),(705,13893034107),(706,1837523629521952844),(707,1058448728513773600),(708,6715263423302984974367),(709,1017933926604423282),(710,116562259992721),(711,1058473471284658290),(712,101167351980146),(713,136355885252788),(717,7890052946971171092316472484290583),(722,72544035661036440865660960),(724,1058466321506164850),(725,7919722543),(727,1085494518957351078),(728,1067469673812541582),(729,1080993118353318063),(733,124259646742642),(734,409875398806208543),(736,304563475724495675623580368927),(737,62126433763345),(739,67078330368055),(742,124259109585010),(745,8855491084562996314142),(746,7869847303250813371053856885358626),(748,981870488257683488),(752,604181238171964106039773069371),(753,52895744032929103753773082),(757,33249149599904920546566161),(759,12349530278),(760,986375740105891982),(762,698125016478736434),(763,8855148791199837839393),(764,16375799922),(765,66524480274457),(766,67626206691360),(767,132503232192687),(770,67078129066063),(771,126457730384014),(772,355810211233259546),(773,1116992771334234222),(774,14315123789751604543522),(775,67077927739495),(776,119854485848151),(777,15089887040847405711394),(778,136351656657006),(779,120410080764018),(780,262473514573395310948597170186),(781,66524413354016),(782,4058765613814977445902),(783,118478862892864009660907566),(784,12617998506),(785,3186983),(786,1121520566325100658),(787,102816619479190),(788,927842140230508701),(789,120960977182834),(790,47834259185689),(791,72845455256526777952116878),(792,9150422809263519162400),(793,136354072559709),(794,136355079839911),(795,3691241495),(796,3187043),(797,20273059660439901170372908572129624095),(798,3187015),(799,1080990362594361391),(800,499930348118081551),(801,1080993118353580239),(803,85214298890262),(804,1058460275534569670),(805,8338770595064497520754),(806,8523382166934332252302),(807,4464630029828477116471),(808,3187027),(809,120410819068061),(810,1121520564580032626),(811,5030631847935097577176814313537567),(812,134704403030131),(813,66524144877606),(816,1058466322848104590),(818,391843406298734618),(819,50031738740750),(820,62127709175822),(821,124257364795506),(822,48383813427217),(823,3948017612972643278879),(824,72544035498902454085812246),(825,396364600662482975),(826,842273747042017394),(830,1058466323519627468),(833,1917051),(835,136349106495504),(836,124259512311922),(837,7785057480492148449302),(840,16107044894),(841,134705007009907),(843,103366643630194),(845,134153036587122),(848,8855364999719905280111),(850,1117016964818419826),(852,12550627361),(856,9150602976892477169778),(859,136354610241650),(860,1117016964482875506),(863,66528238821432),(865,8671014676764458287218),(867,67078330409070),(868,716158662683533454),(872,1117021915708088434),(875,67078129016911),(878,1053962723153625202),(883,9150580471538992431218),(887,67077927714903),(889,932332544577454225),(893,32438948716573),(898,846779546565165170),(900,8855279428574112505910),(901,842274297670320242),(902,1053968764830138415),(903,545000433816240216),(904,74962034734607802572284018),(905,67078128984111),(906,1085496717980852429),(907,11878760480),(908,1098993770350174322),(909,1116979579207491614),(910,129207382008015),(911,1017916332539568242),(912,12282405017),(914,1117019159613300846),(916,15436529783),(919,8855274924976497934368),(923,1058472919582457970),(925,6715326495136432775194),(927,102262702284858),(930,72544183072846247602348055),(934,101167351930994),(936,1053928082295873564),(937,8855256889683777863712),(938,128650780237934),(939,9150639005139538362400),(940,128655343665262),(941,1053929182142521374),(942,136901680873582),(943,292180448849479570546172878870),(947,67078128787503),(949,16643973235),(951,15436013683),(953,8188231709),(954,119859250643054),(955,12415631392),(956,9150580471538589622386),(959,136354877857907),(960,1117005965272440910),(962,67077592113239),(966,12483256435),(969,8892371088853662294161),(971,136354877882478),(973,11878727712),(974,124259512279154),(975,837756400364838942),(977,69521278246013715207798816),(978,1053968768856678506),(980,136351656632435),(983,103366643654770),(985,8855364983773429940254),(987,1053945128820097138),(988,67078128984143),(989,15704973435),(990,495439944778072134),(991,8486430102299238907934),(992,131956832059503),(993,120960977199218),(994,113813010628689),(995,113813011112078),(996,131956831797359),(997,30789479956497),(998,3800470679781707800623),(999,409875398806396959),(1000,409860003831472150),(1001,9150566947543889936406),(1002,15906595021),(1003,8486430117692401696826),(1004,1058459725644292241),(1005,545000433883349047),(1006,842273747041992818),(1007,1053955570690605103),(1008,126452025417838),(1009,5906235423),(1010,17594266599438),(1011,1080950781651853342),(1012,100615985537169),(1013,1121511768352768114),(1014,127005942538415),(1015,1116994967538450464),(1016,119854687215726),(1017,69823066929528256861446259),(1018,16644243545),(1019,8855274910680699592786),(1020,72543592795024994880192543),(1021,1121499123700424818),(1022,62128313196576),(1023,1080992567254794358),(1024,594277112176858300195380060191),(1025,128658296397910),(1026,102265185058849),(1027,517946946456313882),(1028,1058472920119394418),(1029,1080949676234367008),(1030,131952066551855),(1032,114363101986887),(1033,10738720910),(1036,69520835334965726346870798),(1037,833232459436818520),(1039,128657491705979),(1040,9187518983037898793074),(1041,1080992565912526906),(1043,981871588105109534),(1044,16644882551),(1045,120960977617055),(1046,517963990832963654),(1047,8892393620597304860721),(1048,14630740083),(1049,136355885252797),(1050,16644489335),(1051,136354878374007),(1052,680106769611423799),(1054,62126366777376),(1056,15704481907),(1057,62128581632032),(1058,66528171753532),(1059,3959881776),(1060,136355885252793),(1062,85772242960417),(1063,30238650343438),(1064,12415623200),(1065,3959881759),(1067,1044962122311065775),(1069,932341340871843994),(1070,102816753819818),(1071,32989308649504),(1072,100616455323807),(1073,14631256187),(1077,1080993118353195178),(1078,12415623199),(1079,517946396499173398),(1080,1117005969500332110),(1081,100066162303006),(1082,549472143847866410),(1083,1040432131183337622),(1084,136351656902713),(1085,136351656386614),(1086,932341891634380959),(1087,101712409255968),(1090,136351925067834),(1091,136350046019614),(1092,1116992773750186014),(1093,1080977170870689822),(1094,103366643802285),(1096,87971601793177),(1097,102815075917977),(1099,974963),(1101,1080983764853260320),(1102,131955220938833),(1103,1062978718233223343),(1104,932341340804694166),(1105,129208119681138),(1106,508939747201507360),(1108,8375664083211111284851),(1109,4501523518525920698394),(1110,1085494517078286505),(1111,7674777888649368551568),(1112,1080992564033478686),(1113,1044962120432017583),(1114,1040432130981970062),(1116,1053955573106466846),(1123,66194370752548790237134870),(1124,1040432130981847154),(1125,66524144861215),(1126,131957100691567),(1127,100616455315570),(1128,8855491047726470709262),(1129,102816686727321),(1130,131957100232815),(1132,129206173802669),(1133,545000433816109112),(1137,4501419935184130924573),(1140,8486484158688973414439),(1141,14161477815),(1145,102816753819802),(1148,66524480462880),(1149,1053955574985515066),(1151,55616786528941771532173456),(1152,1117021357562339383),(1153,522480784800964637),(1154,62129588371516),(1155,100615985512481),(1158,63229301415995),(1159,1053944579131490446),(1161,986400482137440410),(1163,1117012560395837527),(1164,945841693990191136),(1166,136349642858551),(1167,517972787932512298),(1168,9150639005139001606187),(1169,50033282474013),(1170,463919145969901590),(1171,11677851755),(1172,113259898937422),(1173,16644776141),(1176,64878568890427),(1177,8634112174271025766559),(1178,119858982215770),(1179,66524144861216),(1180,96216797241383),(1182,1058448728581857422),(1185,3959832618),(1186,120410617757855),(1187,1053962723153674399),(1189,30239791251481),(1190,120960977617083),(1191,103915594293390),(1192,96218677321870),(1193,69823509664897919183216663),(1194,1085463728604979342),(1195,6107627549),(1196,1116980129165148250),(1197,1058466323049865370),(1198,7416487435123968778406),(1200,131951059410991),(1201,3357699267022003896351),(1202,14765744330),(1203,9150287688078612643899),(1204,463043376430113048541660438542),(1205,936862535503962271),(1206,120407194779790),(1207,1080992568060010586),(1208,986391134678106271),(1209,1080992565644091446),(1210,120410617782426),(1211,1085481321395208337),(1213,129207314800791),(1214,8560329705972183711912),(1215,932356186829086879),(1218,1035928531287408799),(1219,62128313147424),(1220,4243142982560129671193),(1221,66528171483165),(1223,119309226369078),(1225,6107512858),(1226,103916131229862),(1227,8634058124475138752542),(1228,36876480659258539616886795),(1229,14564311239),(1230,62128312811537),(1232,1040427732532715665),(1233,120407261962393),(1234,1058466322915647686),(1235,553993337540182041),(1236,6715263390866586460175),(1237,9150404794860983148576),(1239,124807925784691),(1240,69822218379288214724108320),(1241,981886983952359457),(1242,32039412254177977467789318),(1243,8634067138824709456076),(1244,986391685037965471),(1247,531473140380385302),(1248,1053945129088696474),(1249,1035941176476033082),(1250,6419876808651683659807),(1251,160629894382547443879281153818676974141446),(1252,481935193209561117),(1253,36876296263881448235851818),(1254,134702725243050),(1258,6107627552),(1259,8892389116998953074861),(1263,788217356233130129),(1264,549489738181656602),(1265,134152365236338),(1266,8855495628299160641650),(1267,3959816224),(1268,7748434238013682426006),(1269,495439394686246926),(1270,65289705903524282327285908),(1271,355801964828868625),(1272,596757828733772546724802691217),(1273,990890335050899596),(1274,1053962723422486682),(1275,101167351947414),(1276,1085494518957400233),(1277,62128514138129),(1278,74960263824622439937794106),(1279,62129588371515),(1280,981886983012835361),(1281,102265050841121),(1282,8486344547104082747565),(1283,126455716888743),(1284,128655075270710),(1285,85772108169248),(1286,67077994807387),(1287,5905842205),(1288,9150422761980157100064),(1289,9150566931048664883227),(1292,126454441369630),(1297,1245217),(1298,3357699264821437128733),(1299,927827294809686048),(1300,1058449279075868826),(1301,8670965130571554078752),(1302,64878568759355),(1305,8043618185727237677083),(1306,129207314800733),(1307,50031738896413),(1309,15705260155),(1310,66524413354015),(1311,126454307012641),(1312,120960977592525),(1313,4026990623),(1315,130307833036989),(1317,8486484160890346070048),(1318,73752592536779443454320793),(1319,1116992773615460380),(1320,50033684906013),(1322,1058470170803519662),(1323,103916131229846),(1324,67074169126954),(1325,549489738181656650),(1326,1058472916629209118),(1328,517963990832963606),(1330,100615985537177),(1333,113259361976353),(1335,981868287489605664),(1336,508936997617008665),(1337,1044962122311000233),(1338,981884780230918176),(1340,32438747398161),(1341,9150404802557564420126),(1342,124802153930826),(1344,119856431841313),(1345,3959808017),(1349,486447590205251631),(1350,1058445978594369566),(1351,67077994676253),(1352,842272098311438490),(1355,8043600154838469697559),(1356,8855495625552529318092),(1360,120960977641626),(1362,1035947773277429850),(1365,1040455770481967273),(1366,534850550051423518200377278608),(1367,495421800352718862),(1370,65892286889613770061594654),(1371,120402764980251),(1373,136349106503713),(1378,1085463729074946190),(1379,824258249557745814),(1381,119857371365409),(1385,62126165450784),(1386,5368971293),(1387,824246703410585742),(1390,8855274911782358220830),(1393,128653464518689),(1394,932333094467453073),(1395,65893172189211917665165338),(1401,1058448728716075162),(1402,7785373756),(1403,100066027610166),(1404,66526560649241),(1405,1053962171786944566),(1406,1053955574717079606),(1408,62126433886240),(1410,47834124779545),(1412,102266796204086),(1414,14315123789751940145186),(1415,12214255646),(1416,14905419600110645796898),(1417,102816485294234),(1420,1035927981598785678),(1421,1053962173465280654),(1422,48383813484561),(1423,8670987648019868508330),(1424,8670987648019868377263),(1425,8597218666330316988586),(1428,128653061865505),(1429,1040428282691272873),(1431,720925),(1438,103915862761628),(1440,103366643630231),(1444,62126366654481),(1445,1040432681274695830),(1446,100615985512590),(1449,7969822188495894134929),(1451,6174736416),(1452,11878752288),(1455,8043708259925788049435),(1457,120410684514446),(1459,66528171491357),(1462,102815008759950),(1463,842269349196808334),(1464,136351858450599),(1465,50582836731921),(1466,127008761299110),(1471,1116992773749678110),(1472,101716571013289),(1477,986391685037899935),(1479,14631010397),(1480,8043600137796039696416),(1481,806192165813674015),(1483,1040432681274720431),(1491,1058470170803527855),(1494,120410080772283),(1496,4243192539750297198647),(1498,1085496717980590253),(1500,1053944579802652841),(1502,3959816221),(1504,126457662529583),(1506,119857371389982),(1507,1121523314097250473),(1508,115459191160925),(1510,109412682432649),(1511,10604380193),(1512,549502930240544813),(1513,1080977172481056822),(1514,129206643695786),(1516,4501523517975896342554),(1517,7600878300365559554063),(1518,355810211233259542),(1521,50583642439712),(1522,495422350444281870),(1525,8855419042361449373723),(1530,1080950781651591198),(1535,8855148772505522798622),(1536,100616052662429),(1540,515045623493308057539496787994),(1543,100616052662414),(1544,824246703410593945),(1545,8707921672960638042284),(1546,101167352160422),(1547,1116991675178483832),(1548,932346290217803935),(1549,120408805466254),(1550,1053962173397459034),(1553,842269349196734606),(1556,463918595676708878),(1560,8597025012095827361942),(1564,1116992770998689846),(1565,129205234262191),(1567,62129588371485),(1570,131957100494959),(1572,136899801776158),(1573,1040418382992457758),(1575,127004197216286),(1576,72542264503315162554679321),(1577,8375664084311025746090),(1578,12483526717),(1579,103366643867802),(1580,463918595744325646),(1583,544997681010171936),(1584,119857371635742),(1585,927840490828922958),(1586,549472143847800858),(1587,128658296397871),(1588,119860592615502),(1591,128655343706227),(1592,66526628208672),(1598,1117019165250486383),(1600,698125016478736426),(1601,549472143847866394),(1603,824254950418817166),(1607,8892393620597305114769),(1608,8855473096552094556231),(1609,114907085987872),(1611,120409074098346),(1612,549502383840256055),(1615,128656685785135),(1618,837748703783444496),(1620,113262180917326),(1621,7919747131),(1626,131955220668463),(1627,8670811983992618975386),(1628,1116992772810154000),(1629,1085494518957334697),(1631,837753101829955608),(1633,1080990366620901488),(1634,6107562016),(1635,119856431865872),(1637,8855419025868774957083),(1638,6174670880),(1639,131951999451169),(1641,1080983771161509969),(1643,8043708243427744768027),(1644,127005942538409),(1647,981884780364947479),(1648,549504033309024303),(1649,770176012641493006),(1651,3758489631),(1653,66526561099808),(1655,1080977170870444062),(1656,131953878589552),(1659,119857237147681),(1661,10470162465),(1662,131957099815024),(1664,131956026073200),(1665,8670987641972487307438),(1666,1117005969499996217),(1667,32988570443808),(1668,1117019162029252638),(1669,75263491412736369298186390),(1670,113260167282721),(1672,819742001586921502),(1673,126456051982451),(1674,119856968982552),(1675,9150639005135377129515),(1676,1117021362931589240),(1677,1053944577990287390),(1679,15704998011),(1680,8855491099955487432747),(1681,128653464657950),(1683,7600896314764337471503),(1684,1053968764628787306),(1686,981868289771388985),(1689,1116994974384054330),(1690,119856432111632),(1691,126458467934310),(1692,136353267245134),(1693,131951596797985),(1694,10604445729),(1695,1117024661198004336),(1696,1035927980054863896),(1699,981883686357368922),(1700,1116994972370542650),(1701,136349911810141),(1702,113260167405646),(1703,131951865233501),(1704,86871620321313),(1705,126458467901530),(1706,136354072551514),(1708,8043708236831480209423),(1709,136355548946544),(1710,8670987648569691291822),(1712,62128514523168),(1713,1117019163908300858),(1715,8633859946850014077069),(1717,9150422828507389165599),(1718,1080990362393010288),(1720,4501487472134567878682),(1721,981897980947685454),(1722,98410250362909),(1725,86869405491230),(1726,131951596798041),(1728,131956831346800),(1729,126454307151900),(1730,102264782659642),(1732,120408805474463),(1738,986399377256710204),(1739,1053968769125048378),(1740,1053968767111782428),(1741,1053968771272532058),(1744,8855419042363597078560),(1746,1080990366889271354),(1748,8855364996969582411823),(1751,136351924822074),(1752,544997680473178137),(1755,102815008759953),(1757,116010759012502),(1759,70727768906204999512686606),(1762,6789108968389319205000),(1763,991321),(1765,1058448729051619482),(1766,10604478497),(1767,113260301500449),(1768,126454441230369),(1771,136354072584312),(1772,1058472370967797902),(1773,136355146326136),(1774,824246153520562329),(1775,545000981961072672),(1776,8855473083357954695207),(1779,131951865233441),(1780,549505682710945851),(1781,1085468127255675049),(1782,136350046027809),(1784,1117021364273741935),(1794,78617229123606),(1797,1040434330542137494),(1799,50033081294880),(1807,67078129041455),(1809,62125561348125),(1812,67078129066031),(1816,1053962723153895575),(1817,67077591719983),(1819,8671005645374336917646),(1821,4501523518525920698442),(1822,508954591950536729),(1826,1040455772025577647),(1830,4243142982560129671199),(1834,64878904459323),(1835,508936997617000473),(1838,14831779872),(1842,62128581246993),(1851,7248511035),(1855,1085494515534741673),(1860,8043613682685285965914),(1861,66526292607008),(1863,842273747780182166),(1866,684626314170916880),(1869,8855419053359652667422),(1870,6493965560761608634401),(1871,85771571142672),(1875,126456320450662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc36a831506c9 0xcc42a08439093a 0xf0c1f082351b9e 0x37b4200806d190e) (w 0x37341f180890566 0x46469e8bcf001e 0xde41cf40898446 0x3c1f1804d0206)) (q (w 0x34f45e782231b9a 0x2246e841038232 0x22601181030632 0xcfc5c085131975) (w 0x13ec2ad83610172 0x144c1bf41038446 0x5442c98b81062a 0x2bc0458924867f))) (q (q (w 0x22b46e88541067e 0x156c6e781031336 0x13ec6f68439009a 0xcac159802300da) (w 0xf8c044808507ca 0x2f3c69e8dcd001e 0x1442007c1190446 0x160c0bc406d8792)) (q (w 0x1d8c29b878a8113 0x2d2a159c46f0207 0x24e4162433f8aae 0x341415042c58cb6) (w 0xe9c04987e486c3 0x10fc7078ccd06f6 0x1fb401040938882 0x2a1bdcb1106cb)))) (q (q (q (w 0xfb415e439f841a 0x1ef41d78009068a 0x82004c03b08a6 0x8745e7403b8c12) (w 0xebe2968178868b 0x15b21f1c16304f9 0xca2207c2430abe 0x119615c84538b42)) (q (w 0x8224ec5a11c51 0x96c2b644fb9c52 0x85c0bc425b84ca 0x1446257897c84cb) (w 0x5e22abca3b02f1 0x1341b64593996a 0x14e472a45978042 0x19ce50081788b5b))) (q (q (w 0x1d5236ac76714d5 0x243c01047bd9a26 0x80c0c681c8901f 0x46c0f948158402) (w 0xef208dc5450762 0x34240bc41f38b1a 0x205e4bb80208763 0x17e240ec04d0041)) (q (w 0xb842f248259066 0x20ce11280208bcb 0xe7a41dc29904f9 0xc7c366483f8a72) (w 0x4645718b29025a 0x21561ce80209097 0x18aa42cc5810d7d 0x219623c86cd08d2))))) (q (q (q (q (w 0x32a433c0bb118d 0x5741c5486984f6 0xa7614e88689103 0x1b12434c8410385) (w 0x87c0104883965e 0x6be0d78020911f 0x5e244acb6f0041 0x2f1c01048998ed6)) (q (w 0x11362268020914f 0x269a45bc59902f1 0x177c35f48bb88d2 0x16640bc82a508a2) (w 0x22f62c3802088a3 0x32a3afc75f0945 0xecc01048bf9726 0xc6c17684c08767))) (q (q (w 0x230627f81788637 0x1f922c3c5870db5 0x17f45ab41cf839e 0x230e4f280208bfb) (w 0x9a31dc63b1059 0x1d02462c0f90b7a 0xa6400148d794c2 0xa6432087e48007)) (q (w 0x23760ae827c8c83 0xd0c0c5863d0579 0x62e5ab84a3105a 0x158a31ec1a10041) (w 0x272435d482d85c2 0x2386562802091bf 0x8a472cba70041 0x26d408046ef8dde)))) (q (q (q (w 0x1492473c38117b2 0x149643783098612 0x23b63938b1d0cfd 0x25c6d781cf0e79) (w 0x23be1558c16839f 0xc2a478c2b10f15 0x11bc17088f58162 0x149629289e691ef)) (q (w 0x1cc247ec96312dd 0x36bc4ea44f189e2 0x1bb2485c7411213 0x5e2488cb7f0a9a) (w 0x2f142a749159b4a 0x161404a83669237 0x62e0c580a30702 0xe063d5853b0f61))) (q (q (w 0x281229dc53b0e65 0x1f3c3a4421f843e 0x7d23e7c7890e66 0x8a0a2c147028a) (w 0x27bc34a41478aba 0x161e30d8586924b 0x28cc0c5899905fd 0x167c1f881490e46)) (q (w 0x25c051492d9062 0x167c25b8149125a 0x52601183f11062 0x1cc225bc0610f11) (w 0x1b3a496c7350a6a 0x20545a547518ea2 0x24e65e289fe925f 0x1cc249dc3210675)))))) (q (q (q (q (q (w 0x50447f493f8a82 0x252612488769283 0x21ec476415582aa 0x2bf430d88fa91db) (w 0xb8453d495f9be2 0x1cd24bcc6db12ef 0x1dc24bec73308da 0x3544f44925924a)) (q (w 0x26061fe8249013a 0x7604b801d0e4d 0x5e24c1c4231639 0x27bc33f498d8e52) (w 0x108c25149918b4e 0x169c39389911333 0xafe10382be9323 0x197a4cdc9e7034e))) (q (q (w 0x8232fc4ad06ce 0x12dc01041ff83fe 0x5bc19f892e896f 0xb44aa8346925f) (w 0x27141cd816f05fe 0x1ea43c78ded0e9e 0x24ba1a3c0f90b2a 0x267e080808b005a)) (q (w 0xd1c0bc49a7850e 0x31c44243479062 0x4040168954935b 0x34cc0b783250d02) (w 0x68625781a0864b 0x19ba4dacddf0e71 0xd44aa868f198e 0x5bc0d08101005a)))) (q (q (q (w 0xe6c4d68325136a 0x402192c217068e 0xc940108045135a 0x22dc01143258eea) (w 0x19be58f8736868f 0xc944d983471bd9 0xafc5f2432581f2 0x1cac253837a868f)) (q (w 0x127c24484630526 0x279c1708a4311f2 0x2b2c3a0878f10c6 0x3e419286fd0f06) (w 0xdee363874e864b 0x143237ec08b1361 0x1f4448547379a5a 0x8448580c7133e))) (q (q (w 0x31404948b78a8a 0x160423784a10b72 0x1bdc3a787230592 0x24e2f985ed0e86) (w 0x31c2f6846f0941 0xc9445b80930943 0x1fb43f9831c8127 0x41218ec16f0452)) (q (w 0x8d404b845b0752 0x20141f880c7063a 0x24c0118bcf1a7a 0x842f6839b01f2) (w 0x1f42049c3250a8a 0x23ec082c2e10dfa 0x8a1d4c0210342 0xea439181cf839e))))) (q (q (q (q (w 0xe6c19285450126 0x116e06381c68753 0xea619284a10751 0x1fb40fe81a102a9) (w 0x2da0aac22502de 0xf34539815b00f6 0xc8c1ad84f30022 0x2ca05bc4af176a)) (q (w 0x21c02e844900f6 0x1b0c27a815b004a 0x2b8c2578bb5016e 0x2f3c6e681191a7a) (w 0xe6c07c80930752 0xc942a280210a7a 0x1e3c2fd86a680bb 0x5bc74485ee810f))) (q (q (w 0x2de152850c8127 0x5bc2a380930e6d 0x1d045c8878f0e82 0x3e456540938f1e) (w 0x17460e809306b7 0xe6c19285450042 0x1dc430d872680bb 0x41401040938e7a)) (q (w 0x2944360432583c6 0xf3663483ee8753 0xcac19c84f30b1d 0x12bc38a82490b9a) (w 0x3ec04589488893 0x12863f6829302de 0xefc0fd85510a95 0x56a138c2710b1e)))) (q (q (q (w 0x13ce1fd80251976 0x2ed413883390656 0x10ba138c4af0e2a 0x12bc5da827109e6) (w 0x13ce2de802284e3 0x1ddc3f645519212 0x16f63a0858f85c2 0x4f4145805913e5)) (q (w 0xefc457809d1b8a 0x17ee170830f0526 0x18d439089d71a8d 0x17ec66c85ef135e) (w 0x11a44c586c5010e 0x1e3c1878293108a 0x1e3c649874105c2 0x16f425b80f90046))) (q (q (w 0x12de2c1878f0b2a 0x82250c7630942 0x11243c484a11336 0x9b42c182e1096e) (w 0x1d0402e87630f06 0x14343a044a18aa2 0x1e3c250872b0536 0x3e46e744a18aa2)) (q (w 0xdbe272836e896f 0x56c2958227191e 0x10cc0598293054e 0x27dc0784227813a) (w 0x2cc02c892b06ba 0x206c042809d015e 0x46404282271812 0x8c1f8876b07c2))))))) (q (q (q (q (q (q (w 0x37b42c08d3d0452 0x2bc6b88ae2815f 0x31c3c9802105c2 0x3e45e7835b100a) (w 0x128402e84b7072e 0x6b457140af9062 0x31c22482278042 0x2f3c3c9835b100a)) (q (w 0x12dc2c180af01f2 0x37b2057c05d0942 0x8c07c88050c9e 0x1284057823506b6) (w 0x173412181d686bb 0x228c04283170b76 0x12bc138817114aa 0x89431789f082e3))) (q (q (w 0x5c411381d7809a 0x218c1f081191a7a 0x201406380af1b9a 0x2f3c02e84b706ba) (w 0x176250835b01f2 0xea057c3e103ad 0x8201dc0c7020a 0x41427d4171934e)) (q (w 0x5c63048170820b 0x75e3b68c690a9d 0x1cf4112c6050e95 0x1c9a138c7a9044f) (w 0x40c0bc435d89c2 0x1d3c2ca82248943 0xc94418805d0e7a 0x31c2708734844b)))) (q (q (q (w 0x174418822504e2 0x20c411287a90c0a 0x89413880c706ba 0x1e3a112c83100ba) (w 0x17411281030d8e 0x62c01142259062 0x1fb20c5c0210072 0x36bc2a682718526)) (q (w 0x1d2c1bd85390042 0x20c402e874f0b2a 0xbfc4d3818a86bb 0x62e063839b098a) (w 0x62a1bdc7a10e0e 0x62e41887030f32 0x9c4270cdc70a99 0x62c0a385390042))) (q (q (w 0x894418805d06f6 0xc5a0a3c76b06ba 0x1dac3f8418b8802 0x17bc14984e084e3) (w 0x840b7878b1062 0x1e3c3c582710a72 0x51e02e876b028e 0x522138c2c90a99)) (q (w 0x51c112839b098a 0x9c66d78270844b 0x1cac18bc2b10045 0x174112878f0f16) (w 0x51e09381471062 0x21da112c5390ab9 0x5c42b4435d813a 0xdee02e876d17d6))))) (q (q (q (q (w 0x8a200c92f0041 0x1dc41e487d11332 0x14ae2cc802289c3 0xbf2270c88509c2) (w 0x13846aa4551895e 0x1ff40048ccc89c3 0x1bdc1e4853702e2 0x82004c03b0e86)) (q (w 0x269c27d45698aa2 0x3e40048b5f1ae6 0x7c42b4400989c2 0x1d8c3a084a1103e) (w 0x13fa004c4e10012 0xb2430281f18c6e 0x28b40a3874f0e46 0xdec00484e10a6e))) (q (q (w 0x1c9a250c05d028e 0x3e42508b5f038e 0x1740a3837b0012 0xa6c0f881788943) (w 0x1284081878f0e56 0x51c02e84e10012 0x349c1cf400986f6 0x1cf21cfc02106f7)) (q (w 0x261c15e44a1905a 0x108c20f803907da 0x1449780230042 0x1f4c333808b005a) (w 0x356c44287a10e0e 0x355429580f900ba 0x97e5f5825e800b 0xaf62c1855109f5)))) (q (q (q (w 0x4142c1882302f1 0x51c02e825f057a 0x41600280090b06 0x5e215ec2bd0f15) (w 0x160c0a382bd12de 0x17408280050012 0x9c2004c835000b 0x1c8c164874b03e2)) (q (w 0x24002805d0e9e 0x116c39a4105828e 0x7c6082800500ba 0x414002845b0e71) (w 0x255c5a986ba857b 0x60c3e8808b06be 0xa6c43c887b145a 0x41400280090526))) (q (q (w 0x15320c1c2bd03e2 0x31c2ee81c710f6 0x1408281f10306 0x13fc15840098012) (w 0xa6c3c586370046 0x14004872b0f1e 0x243a002c14700ba 0x9241484009805a)) (q (w 0x16093800480bb 0xd45b98ab713d5 0xd639e868102e2 0x3332082c86d0fd9) (w 0x2d9a0a3c3c508ee 0x16e20b8c6bd18aa 0x16043f682931b5e 0x1cf43a785450042)))))) (q (q (q (q (q (w 0x60e3c688990be6 0x60a0f8ca790d09 0x25401142918b1e 0x842318b1106ae) (w 0x1f9406186f90eca 0x1dc44f381eb0202 0x60c14880210a8a 0x3332061c78d1132)) (q (w 0x60e2dc84410972 0x179c27784a70cc5 0xa8410a81830fb6 0x1e342c085b90882) (w 0x1bdc3a187a9098a 0xf2c16487230e9e 0x30c2a486810e7a 0x214c2eb83088307))) (q (q (w 0x23b210ac7a10e72 0x279c10a8a3d0186 0x85628080c30306 0x7c4148c5d70ecd) (w 0x30c3d48183042a 0x8563c6860a8307 0x16da15ec4cd1999 0x15c2a4821b0302)) (q (w 0xb9c17286f70e86 0x284410a830f0a8a 0x1d3c39182c90b02 0x60c06187a90e7a) (w 0x175c28083088303 0x1ce43d089e710a6 0x9cc2cd85d485cb 0x15145ee830f1286)))) (q (q (q (w 0x1ce411882e105ca 0x9ce3d087070ee2 0x1041d3846b0579 0x5fc5e8821a857b) (w 0x160423189e70a1a 0x175c39686f505c2 0x9cc3d48291147a 0x30c0c180570302)) (q (w 0x15e06180930a92 0x180a061c83d0f69 0xbf4010405780ae 0x59c00f81f482ff) (w 0x2c3404a862307da 0x118c5ee81010412 0x349c2a287670b82 0x3e413681a10042))) (q (q (w 0x1d3c37b8743098a 0x740e788c0803f 0x221400f87230592 0x1d3c02b80050046) (w 0x1d0c07c837a803f 0x1fba0b3c5370dee 0x1d9a0c0c74b0792 0x2543f241838b32)) (q (w 0x73e5868101045e 0x7d602b83010009 0x32ac3f282bd0cc9 0xcbc3d087070e72) (w 0x82421c875e8413 0x8c0fa801d106a 0x7600f8057000a 0x5f200fc045107d))))) (q (q (q (q (w 0x2c4432884a70686 0x127c14f8475161a 0xb847458a4313ce 0x7ac0e7417d8872) (w 0x1be40be8770839f 0x820fac44f0eca 0x143468281f50342 0x1465480231a72)) (q (w 0x7602b801d0e7a 0x25ec2038d6b0519 0xeec38e8339135e 0x1fb46ae837707c2) (w 0x2ec028866080af 0x8407c86950ad6 0x256a028c7ed00ae 0x5bc43b8dbb00fa))) (q (q (w 0x1d3c428805080af 0x1f6203871c80a3 0x8c21c8e5d12c9 0x1402881a186ee) (w 0x25ec02b4051803a 0x1d3c670802080af 0x143da876b00ae 0x7d6028801d0b06)) (q (w 0x14e4131802d0f89 0x1d0c37b874b107e 0xaec1e182588413 0x1cc29c820d04c6) (w 0x7d42c183770412 0x7402880570042 0x35422e4051800a 0x8c04b811d0da6)))) (q (q (q (w 0x1440d0874f0e72 0x256a028c005003a 0x7402883fd1146 0x397438e401d800a) (w 0x109c39340518872 0x12bc451858a80af 0x76093801c83eb 0x8261bb80f700f9)) (q (w 0x8be19c83df0775 0x8bc12cc40712c9 0x74420889884e7 0xb8421289b0851b) (w 0x17cc6e385b4857b 0x160425a885709ca 0xb9664f80211be2 0x23ec1728a3d15f9))) (q (q (w 0xb9600e828d1be2 0x12241d1843f078d 0x9c43a54147828e 0x10dc19b843084e3) (w 0x215c272870e85cf 0x1d3c3a48daf124e 0x1b4a17ec4b50be6 0x139c19c82bd04b2)) (q (w 0xbf43d889271c8a 0x73c4f34259896a 0xa4c14f87ed0042 0xdbc42b42bd8046) (w 0xb6c0e74309896a 0xc24010830f0542 0x96401182fd057a 0x9662c78926839f)))))))) (q (q (q (q (q (q (q (w 0x96438042bd8f2a 0x73e17e82bd039e 0x6f410889f10d29 0x64c10d4259840a) (w 0x1e842a482590c1a 0xa5414b80970e0e 0x21bc170830b0e72 0x14fc4938023012e)) (q (w 0x73c3a787b10e72 0x1400e82e5051a 0x36bc16488da8327 0xa340e785f304b3) (w 0x64c002801d05ca 0xbf67268732857b 0xcac0168353077d 0x1ec1fc87e5016a))) (q (q (w 0x11a44c78c9308c2 0x262c35d808501aa 0xbdc5e684da8613 0x10ba0cbc197096a) (w 0x4f40cb83dd0ca6 0xc2404580b50166 0xb84422898f010a 0x11a4520898b0d76)) (q (w 0x1ccc49382e1108a 0x8c14988790536 0x1414681cf057a 0x143400e82e50326) (w 0x14cc3da413d857a 0x14cc00341938f62 0x8c0c9829b05fa 0x73c09e89731046)))) (q (q (q (w 0x14172801d051a 0x1141a3413d824e 0x24920cbc0211242 0x1dc40aa86951306) (w 0x1d3c3d082e1032e 0x37c43b8826d1a32 0x37c468c81790046 0x7409e80f91bda)) (q (w 0xd740c241978c06 0x1fb45dc83fd0492 0x134c41782ba830b 0x2a2c1dd802d0a46) (w 0x1a541b183e1077a 0x248449385eb0a1e 0x1425281850042 0x34643a787070f42))) (q (q (w 0x1e74301801d0f62 0x37b409e8005032e 0x3464132419781f2 0x746f881970e72) (w 0x47604b811c839f 0x1ce419c83dd07b5 0xaf6203862a851b 0x8c08e86d3051a)) (q (w 0x47600287390e9e 0x4743da883500d1 0x3e46f68197039e 0x29a034c13d003a) (w 0x221468f803502aa 0x23ec39e8005027a 0xd639e8181003a 0x5f2053c1550041))))) (q (q (q (q (w 0x347c0c187650df2 0x1422781050042 0x166401a813d003a 0xd609380690046) (w 0x257c00e8d1f0c2a 0x1b5a082c035003a 0x2b8c6e788350bb6 0x3e401a8105100a)) (q (w 0x16640444035803a 0x4764338286820b 0x614493886518e1 0x14011801d020a) (w 0xd601a8069027a 0xd469e89811b99 0xd6002813d01f2 0x11a423c862b0d75))) (q (q (w 0x6e2082c02318e2 0x8c63884690872 0x4f40348035020a 0x10e408e4005800a) (w 0x12034c097006b 0xb8415f4005824e 0x1e64690810593ce 0x25cc23e413d8e96)) (q (w 0x13432641558e66 0x60642087fe82fb 0x1ec20c1cd9702f1 0x6163bf83811262) (w 0x1cc20cbc0050e49 0x1dfc48a41b98a76 0x65e3c68196839f 0x270c170884518f9)))) (q (q (q (w 0x15cc24d830e851b 0x270c1708bc10042 0x150447c8730857f 0x31f415f809305c2) (w 0x24e00281971386 0xbfc01682e10bc5 0x1d3c3c6878f018e 0xddc1708d94857f)) (q (w 0xafc1bb85190a46 0x1eac3a785430042 0xafe3c680050966 0x160407589fd0045) (w 0x65c15f80050efe 0x37a45c842e58126 0xafc3c6800501d6 0xbf61728093032e))) (q (q (w 0x3ac30d8c390bc9 0xbf41bb85190a46 0x1425982bf05ca 0x24e0cb80930f1a) (w 0x5e20cbc78d039d 0x1dfc0c141cf84ba 0x24c0c281838f1a 0x186c0dc4185800a)) (q (w 0x6140758179057f 0x24c0c1878d0efe 0x358c0bc4093800a 0x20dc0bc4183800a) (w 0xb96149847e830b 0x56a17ec23d158d 0xc3a184c36d190e 0x218c0c142e585ca)))))) (q (q (q (q (q (w 0x31c075878e8307 0x140c182e105ca 0x14431818510c6 0x71600281c48307) (w 0x7142e880050f2d 0x16e42ef88f8838b 0x25c6d7811c85cb 0x1441b81830046)) (q (w 0x20dc65581c50e46 0x256a0c1c005038a 0x2ec48581c587fa 0x1c8a197cd971386) (w 0x1d3c075832f038e 0xcbe00280930306 0xcde14d893f1a09 0x1b021a1c2e10679))) (q (q (w 0xcdc28643478a82 0x24c1a1878e866f 0x3ac15f4343865e 0x10e44ea8b90857f) (w 0x14197834301d6 0x5a40ad43438046 0x8f6145828f047a 0x1acc11e82fd11dd)) (q (w 0x8c323808b011e 0x8f60e283770a12 0x2ec11e81c70e71 0x31f42a18021038a) (w 0xcda0e2c7ab0702 0xcbc1a181c501d6 0x71e00280930306 0x125405d802d0cc1)))) (q (q (q (w 0x6840e3423d8cca 0x24c0c18343038a 0x140e282bf000a 0x24c1a1832f0306) (w 0x17443a740058c06 0x1609380048127 0x51400541838c02 0xf2401d874a8017)) (q (w 0x716250876c828b 0x1d020a2ccd3028a 0xec3c541c7998a 0x5140e281c7105a) (w 0x5161a8873c8077 0xea0e2c9350c09 0xe844c9403b8306 0x5140eb80c70cce))) (q (q (w 0x1e2a0e3ccc519a6 0x2ac0e38763038a 0xee01d80050306 0x13cc0a2c1451989) (w 0x354c0bc41c58306 0xec00280ab038a 0x5160a28740838b 0x140e3c0ab0ddd)) (q (w 0x12bc0b3863c83af 0xff403641678e7a 0x59c39e816f0012 0x75c1cf81830e96) (w 0x1d0c37b81830e96 0xaea004c1c501f2 0x82036c045041a 0x20b43b640f98382))))) (q (q (q (q (w 0x70419d88b282cf 0x1b409e80208383 0x9b405581c10042 0x75c00286010602) (w 0x1ca036c1c50012 0x26da09ec4691086 0x1b4190813d07fa 0x75c00283010c02)) (q (w 0x18040b3406d838a 0x26002800900da 0x1d1c036c5a30045 0x59e4cc87e4827b) (w 0x10423585850945 0xa1c21187fc8083 0x10642184770082 0xf243c886ff02ce))) (q (q (w 0x4f40118d810b46 0x5e400286010012 0x8a09ec0050156 0x4f43b481c18f0a) (w 0x2600280ab0012 0x1cd437a872d0081 0x2f4c01181670e46 0x228c23040418e4e)) (q (w 0x2ac0208178827b 0x2ac011818303a2 0x1d3a020c0050012 0x158451b41678b8e) (w 0x395439141c59206 0xaee1a5873c851f 0x1e3a15fc87b14e9 0x1162197c5670b02)))) (q (q (q (w 0x1a19bc07b00f2 0x169c72a40078a72 0x354403a89ec8687 0xd54117895b134a) (w 0x46420380d50672 0x1dc2117c97b06ee 0x212a1a5c7b50a6e 0x35c44254351924e)) (q (w 0xd76466826486ab 0x1c9a0a5c14b0cbd 0x94411b435f8f72 0x58c01f827f04fa) (w 0x6e14387e50036 0x1341fe84b314a9 0x1361bb895b0cc2 0x1bc211bc4170ad9))) (q (q (w 0xe743e4425180a2 0x2d5c300887a86db 0x16845d8832e86df 0x19ea197c2311062) (w 0x2a340bc437b93f6 0xe7e662872a873b 0x146454c839312d5 0x821c9c3771aba)) (q (w 0xd1c36543a192d6 0x2ac13243479316 0xa76048829c8747 0x19b21d3cd1f04c9) (w 0x1a7c340873d1a92 0x5a60b480208777 0x820d8c1b10041 0x77c02a41b5836a))))))) (q (q (q (q (q (q (w 0x7f60fe802080ab 0x82100c2010041 0x77c0db42238446 0x80e1018020836f) (w 0x1f220b7c16f0041 0x12401043c583be 0x7ee0fd80208093 0x82027c04f0041)) (q (w 0x884010416b82d6 0x87610e80208443 0x23520fbc1f70041 0x147401043c783be) (w 0xf764bf802087b7 0x821efc94f0041 0x22b401043ed92a2 0x107e44f8020882f))) (q (q (w 0x82212c7d90041 0x77c52a44279632 0x11065958020887f 0x8222ccb210041) (w 0x2284010445b976a 0x11ae60c802088c7 0x821a0c3410041 0x24cc0104475916a)) (q (w 0x11f6446802088ef 0x8223fcc530041 0x77c60944899976 0x127e28380208937) (w 0x82250cc870041 0x77c4c244a39846 0x13360ef8d5c8973 0x82270cdeb0041)))) (q (q (q (w 0x77c50344e59b96 0x5ce0ef817289cf 0x82260c4c10041 0x77c4e044ed89da) (w 0x13ce0ef87b689df 0x8227dc1df1acd 0x2c8c01044c38986 0xeb61d680208a0f)) (q (w 0x82284cc3b0041 0x2bcc010450f9452 0xbe617c80208a3b 0x82295c87d0041) (w 0x216c010453b8fe6 0x154643b80208a9b 0x8208fc11f0041 0x24f401045619cfe))) (q (q (w 0x15a65cb80208acf 0x8211cc2390041 0xa4010456b93be 0x2b605680208053) (w 0x822b9c5ff0041 0x2554010458b9556 0x102620480208b1f 0x822cdc8c90041)) (q (w 0x77c68145b38b66 0x16de65b80208b6b 0x822ddce0b0041 0x38c01041d983b2) (w 0x196032802081c7 0x82167c2cf0041 0x151c010430d861a 0x16f64a980208a8f))))) (q (q (q (q (w 0x822e0c9a10041 0x27c4010421f843e 0xd260ef83488bab 0x821c2c3850041) (w 0x148401044d189a2 0x3ee07d80208a43 0x820acc1590041 0xc6c01043198632)) (q (w 0x176e71b80208637 0x822eec1df0c51 0x14bc01042f785ee 0x43608680208a5f) (w 0x19c20cac1950041 0x1a8401045df83be 0x161e2c380208bc7 0x822f2c8150041))) (q (q (w 0xcfc0104345868a 0x14460ef8510867f 0xd42007c00f0041 0xc2401041df83be) (w 0xbce17980208613 0x8218ec31d0041 0x5f401040af815e 0xd46264802082fb)) (q (w 0xeba010c2c50041 0xb1629a80230b4e 0x8a264c11910a9 0x24ec1bc45e789be) (w 0x8a2f9c43f0ae2 0x243439145fb8876 0x5322ffc92d0e62 0x73437140c98192)))) (q (q (q (w 0x144bc41cd85c2 0x2f3c06a804c8c0b 0x163a026c6051b9a 0x150c007881d02ea) (w 0x1b8c4bb8bcf050a 0x1bb436d86e9009a 0x14b416287bf000a 0x1410b826d0dd2)) (q (w 0x13609b8854801f 0x33ea0a5c14b0f99 0x9ac2058175863e 0x33c2162c1190266) (w 0x4641b6431f95a6 0x163e066846286db 0x8040ae827d0116 0x24dc187820518aa))) (q (q (w 0x3c027829b042e 0x8605d80208c0b 0x181430d87130e8d 0x1cfc1724605842e) (w 0x18140d088628c13 0x186c10b87d68343 0xa6c30441a18342 0x6842e881a1042e)) (q (w 0x109c0cd8c808343 0x12c36444278cc2 0x2a42a18bc1147e 0x4cc135821702f2) (w 0x2a600781a1058a 0x8b404583fd13d1 0x34414d865b04fa 0x3a9c431844702c6)))))) (q (q (q (q (q (w 0x9ac16280a90f1a 0x3c10b812d0266 0x154c28c40a98342 0x4b6027841106ee) (w 0x109c3c78a130031 0x352c42a813b0d2a 0x1504027804d0da6 0x1404136817918fa)) (q (w 0x143448e82e10f56 0x24c0078217058a 0x1eac38980a90e9e 0x3e10b80a90126) (w 0x1b4a00cc50b0d9d 0x5e2054c78f0376 0xe8c00741a198fa 0x1ba429a86ec8377))) (q (q (w 0x111e14c89888747 0x3262285cda50375 0x11bc47a45358156 0x1fe41708217039e) (w 0x6ec3e083a30c86 0x142c259800f0156 0x150605889e6839f 0x3612e88f70019)) (q (w 0x73c0dd87c10726 0x12cc00780ab0a16 0xe4e41e86ec839f 0x154e011855d1595) (w 0x1ac73b846901e9 0x2ec28d805f0a46 0xb844a188070336 0x73c25988050462)))) (q (q (q (w 0x1a04066819480bf 0x2242035ca03026a 0x9ac17088070176 0x9ba07ac1190266) (w 0xeb408881338136 0x17c07a806a826b 0x3c055863f039e 0x191c22e405f842e)) (q (w 0x5943e086370046 0xcf412e40f580be 0x6ec0b282e101ea 0x1e2a02fc05f0a16) (w 0x109a07ac83d03c6 0x1f04170800d009e 0x3c05581bb1b4a 0x85c31f805f04da))) (q (q (w 0x288a006c00f0156 0xe8a02fc1191346 0x6ec3e0812706da 0x24446b400d801a) (w 0x596011869f1b0a 0x3600786010019 0x1982007c7650a49 0x13c41881bb81b6)) (q (w 0x73e00e86db04e2 0x9ae37884391221 0x8c135804f0375 0x9c6478878e8377) (w 0x21e4066883908c5 0x1b4a19ec26d009a 0xfc43fb89230562 0xcf401185d704e2))))) (q (q (q (q (w 0x175c0dd802304d6 0x3400e8217039e 0x22ec23041bb84da 0x102c5b18cbf0046) (w 0x864652804901b6 0x1b6c11388310542 0x73e00e82c90e96 0x85c0dd826d1caa)) (q (w 0x3a2c1a54219801a 0x3440ca889d0432 0x9b40e785d704d6 0x3400e82170376) (w 0xa6c1588018867b 0x8c19e82190696 0x6ec13681cf0bae 0x65200cc00d042e))) (q (q (w 0xbd41a580490042 0x9ac11882190696 0x6ec0e785d70046 0x9b4006801d042e) (w 0xd2c15887f68043 0x9c41f880210432 0x73c2eb80230032 0x9b400682170376)) (q (w 0x86117871c8033 0x840ddc1cd0de1 0x85c6e681791116 0x743cf86db0032) (w 0x43c23241cd801a 0x640e6806b039f 0x9b44bb4019801a 0x3400e86db039b)))) (q (q (q (w 0x8c21c81a88433 0x9b43788129042e 0x8a117c00d003a 0x9b4164874f0d7e) (w 0x1afa135c74f0b02 0x186c13542718afe 0x14341c3891c8563 0xd040c583c08593)) (q (w 0xf543b8861f0742 0x33341e183d10796 0x143448e840b0d2a 0xac43d082c91a96) (w 0x1314280826b1caa 0x642a4800d042e 0x102c5114019845e 0xb1400c418b99f6))) (q (q (w 0x9e464c4019845e 0x6414d85d70542 0x1d2c29c8166845f 0x78442341678032) (w 0xa6c3c6816705c2 0x16b43da41678032 0x6410b81670e9e 0x786136821482cf)) (q (w 0x12fa10ac2590e9d 0x7540db425981a2 0x244c26985290722 0x9644b289590466) (w 0x113c1bb84cd01ee 0x18e458689e684b3 0x9ac254832e84d7 0x8c12c850d052a))))))))) (q (q (q (q (q (q (q (q (w 0x8bc38387a10ee2 0x140413682150432 0x59c0068217098a 0x78600c81e10a8a) (w 0x856402810f0651 0x26604c816104fd 0x37340dd82091b9d 0x8542328545021e)) (q (w 0x78400c8167042e 0x15c200cc00d003a 0x29720b0c9bf065a 0x19ba0b3c01d101a) (w 0x2dd403d811703f6 0x1adc0ad84d1004a 0x12bc22d84891146 0xc7c0bc40258c06))) (q (q (w 0x297401281670536 0x3400e82170032 0x59c061874e82cf 0x6400e8a5d004a) (w 0xce42b840c3801a 0xdfa0b3c7150656 0x6401184af04e2 0x3220ddc29b001a)) (q (w 0x26443a8c83033a 0x8b42868297052a 0x15143b881670b9a 0x1c1c3d082e102f2) (w 0x218c0dd878f0e9e 0x12bc10b80c30da2 0x7452e80250046 0x266136800d0032)))) (q (q (q (w 0x5e2061c18702b5 0x297410b80c9821e 0x1b444318099003a 0x1d7400cc00d0032) (w 0xa0a04cc5a1003b 0x38a43a541678866 0x48456541878156 0x6ee0eb86da833b)) (q (w 0x78636d88050479 0x6de1bb81b70a3d 0x296210ac0db08c5 0x846e642198462) (w 0x85410c81e08043 0xddc28f819b12f6 0x7fa10cc0190156 0x66c18582051c0a))) (q (q (w 0x8c4093809710ea 0x2c40df422f85c2 0xe1c0098479177a 0x8bc4458447034a) (w 0x2ac10c82bb05c2 0x32d210cc0230032 0x6de04c8219036e 0x86600c86010a62)) (q (w 0x180410c87d5036d 0x14d400c41b78032 0x1d042378e3a8433 0x2962117c0190156) (w 0x8bc11880190156 0x6dc435819b0046 0x1b8c66f8524847b 0x48412cc26d0f06))))) (q (q (q (q (w 0xefa090c0230a02 0xfb4115806309b2 0x13c29588130406 0x2ac11e85170242) (w 0xd8c117800d0032 0x2ad2101c1b70046 0x2b2c1f88bd9018e 0x8bc101811910aa)) (q (w 0x6dc00c80ab06c6 0xf3c66642038046 0x25c14380c50c32 0x1f1c1f440c58736) (w 0x1b6c02783a10816 0x100c21b8435018a 0x1d2c3a1850102ca 0x316011874108de))) (q (q (w 0x3140b2c06b1009 0x802062c023045e 0x1f1c26c83e900c6 0xf7402783a110aa) (w 0x18c0ce812080c7 0x8c1018519018a 0x6dc00680190156 0x8640a240638a62)) (q (w 0xb8447a8800818b 0x2ac062888b0566 0x4a062c1450032 0x111c51b81a5070e) (w 0x86408182310046 0x6dc062c145018a 0x1ac0dd412180c6 0x48410c806b8576)))) (q (q (q (w 0x43c445414580c6 0x18c0908145024e 0x258c12c4063801a 0x140456e81218046) (w 0x10946d080190156 0x31920a2c1b700c6 0x2b402680bb18aa 0x6342bc85c90896)) (q (w 0x1364100822b0426 0x2f5428c819b09a6 0xe841ee84250156 0xdcc193804f0b62) (w 0x6dc00c8da1028a 0x2b60068063084a 0x2f3c137804d19f5 0x18e0318425015a))) (q (q (w 0x2b62a981271115 0xb8454085f50329 0x8c4011855d19ee 0x31403580ad021e) (w 0x64055800d00c6 0x52436d4063836e 0x1314136874100d7 0x78c376410f801a)) (q (w 0x43c04c85390f16 0x61c00c40998736 0x20340e1410f8b42 0x640558099028b) (w 0x154c29c8cce8133 0x1d2c1128740830f 0x2640c381cf0046 0x18c2c98099801a)))))) (q (q (q (q (q (w 0x6dc2d080190156 0x782031c0190c02 0x259401184691cee 0x147c0ea85230a56) (w 0x61e03181b106ee 0x368410e852b00d5 0x34262826d0e82 0x61c03181b10736)) (q (w 0x4842cb8adc80d7 0x61c035850100c6 0x14aa090c0190156 0x6c4035812116b2) (w 0x1c1a1406b80c6 0x1ac04c810f0046 0x3a003c0190c02 0x86a007c0970a6e))) (q (q (w 0x1e643b689e7024a 0xa5414b800f0e06 0xb842808097061e 0x12ac2218012801f) (w 0x694007888b070e 0x8c22381bd0386 0x18c00385a1044e 0x2ac2c980190156)) (q (w 0x31400385a10032 0x1e00c8601000e 0x34003805f0041 0x49c02f87b2801f) (w 0x1c00c80ab0b42 0x3e00c8601001e 0x2f3c1a2881d03fd 0x340b281cf0362)))) (q (q (q (w 0x26202fc00700c6 0x3c00c805f0c02 0x2b42d080c880bf 0x1c00680190156) (w 0x64300805f001e 0x3e1fd8624800f 0x3684212805f8656 0x12bc00c80470c86)) (q (w 0x38ca031c00d000e 0x2ac3a580630a72 0xf6c19540638032 0x11c24f800f0ab2) (w 0x18c07a806b895e 0x312c00c84af0c86 0x18e00680070a02 0x19a04cc2bb0081))) (q (q (w 0x4f423489e70162 0x169c00e82e107fa 0x18c04c80ab0046 0x1c00c85011896) (w 0x312c031803b001a 0x7600680070a02 0x1ac011880d03a1 0x1c00680190156)) (q (w 0xe1c494403b803a 0x25d4234848316ae 0x14dc45183fd0f86 0xde41c6854a80c7) (w 0x18c2ac83330362 0x127c132817b001e 0x3400c84af0156 0x7601d801d000e))))) (q (q (q (q (w 0xec00e8cb504c9 0xcaa00ec0190156 0x126a007c00f0b6a 0x3c035403b8a62) (w 0x312a031c4af008e 0x340038501024e 0x228c09a4067803a 0x464003800d00ce)) (q (w 0x53c01d401d803a 0xdd419584f70a22 0xee25781f5087e 0x7401d84af0be5) (w 0x9b4006801900c6 0x1e00c8601000e 0x1c41189230ea1 0x4640ba826e801b))) (q (q (w 0x149200ec0490033 0x25bc05285330f2a 0x22c4011874512c6 0x114c4118c6f04da) (w 0x11e42a0403b800e 0x1ab4026875100c7 0x143414c82e10a66 0xfc40064067988a)) (q (w 0x1abc052804d12de 0x8c14c8c6f00ce 0x208c622803b0a1a 0x333a006c00708a6) (w 0x14cc6f38d3b009a 0x114c01dcc451096 0x5e2006c007001a 0x31bc0068067878e)))) (q (q (q (w 0x122a006c5a1000e 0x203a04cc217000e 0x652056c08b11ba 0xc5c0c940b181a2) (w 0x31610b800702f2 0x314064c0050d21 0x43e01d8264818b 0x3160038d1f0189)) (q (w 0x31468f803b02f1 0x45201dc007042e 0x464003801d015a 0x85c033803a815b) (w 0x293201dc0071a3e 0x15ec23d844507ee 0xd72090c17d018b 0x1d62092c0071a3e))) (q (q (w 0x4c4356413d800e 0x4c6ba856c8263 0x1934090857b07ee 0xd644f34121903a) (w 0x4f42998c450242 0x3404c803b024a 0x9b43e7403b800e 0x4c2090c533000e)) (q (w 0x14cc01181210076 0xee0038099027a 0x252a031c2e100c5 0x1ab442a813906b2) (w 0x312c0318751009a 0x26400685330076 0x4f462281251a3e 0x29447e400d800e))))))) (q (q (q (q (q (q (w 0x3409e80990046 0x304282403b800e 0x18e17086cf1a9e 0x25bc031804d0345) (w 0x1eb401d86ed014a 0x26409e8c45001a 0x3610b80071a3e 0x1c00683c7074d)) (q (w 0xee062864c801b 0x1c68f8067021d 0x3600680230b4e 0x1d72031c007074d) (w 0x13c4074067878e 0x30619c832a8133 0x279a062c0610f61 0x102c55d410f8422))) (q (q (w 0x85c056829b123a 0x373405788b8815b 0x2b40ef8119179e 0x220440740ad83be) (w 0x1af4026869f0046 0x1b6c6d7804f165e 0x18c00388fb0e9e 0x140e64121800a)) (q (w 0x186c6f841258242 0x4e61e88ad48263 0x2cbc2c2810f0c25 0x32e43d087070272) (w 0xa6c14a8297149e 0x9b4026840b0a1a 0x9b4090802302be 0x1c0908131024a)))) (q (q (q (w 0x14fc3ab404d80c6 0x18c003826d009a 0x34003826d015a 0x34300800500c6) (w 0x1bb448d86da800f 0x1cac237854e801b 0x13600387230e6a 0x95a031c77f0105)) (q (w 0xa4c1b240ad800e 0x4860508400821f 0x123a092c0070bfd 0x4c6016881d05fe) (w 0x56a09cc75d0c05 0x7fc14581b10476 0x1f4410282930116 0xbfc01689e70a1a))) (q (q (w 0x3409c8da504ba 0x12cc32182f31496 0x2b4092c1250c06 0xaa418481428273) (w 0x163c23582af027b 0x13c09c80a1022a 0x1d7208ac603024a 0x180c08a8125919a)) (q (w 0x28410a41158ede 0x1366ec804c8273 0x1c026872912f9 0x13440e8588809b) (w 0x1c39187350db2 0x180c6d2875c809b 0x57e157874c829f 0x97447b80c70395))))) (q (q (q (q (w 0x292c006814f02f2 0x454055860706ee 0x1e8a0b2c04d0c06 0x594258879d119a) (w 0x180c08a804d0156 0xff43f5828a82cb 0x1e720bac24912f6 0x53a0bac1750962)) (q (w 0x5d456e8a4b0262 0x20743018115009a 0x4c6056804d82ca 0x11ac42a858f0279) (w 0x11dc02780a102be 0x45402681310272 0x28ac4b2404d8c06 0x20743a9411586ee))) (q (q (w 0xddc4b28469022a 0x1caa08ac02302aa 0x1b6408a839b0292 0x456003804d098a) (w 0x8040e482a906c9 0x4c60b782f308ea 0x56c0d8879b03f9 0xd9414982a902de)) (q (w 0x180c026811505e6 0x12d407c84dc827b 0x4540b7813d01f3 0x2b408ac603009a) (w 0x13408a804f0262 0x101c2f041158c06 0x15b411686fb0d76 0x4c6191857b07ee)))) (q (q (q (w 0x5f209ec0070e5d 0x8c462872b0262 0x2ac4be82e1027a 0x13408a806b0e46) (w 0x1c58780070c06 0x1d04013846c8263 0x203a09ec7490e96 0x134098816f00d6)) (q (w 0x3ea0a4c603022a 0x15a42a882930116 0x52440e8add0492 0x134098816f022a) (w 0x4c40b7806b0132 0x136301804d022a 0x34f440e87210611 0x74607406b979e))) (q (q (w 0x8d408c806b0133 0x56a035c007009a 0x66c0ff8721068a 0x20743038363123e) (w 0x3ee5e78d3d1ba2 0x1e7408ac37d1635 0x2f3c40e84a101f6 0x1ac42584c90962)) (q (w 0x1ae003804d046a 0x207418482a706c9 0x46404c8bcf1a7a 0x2641a88bce8133) (w 0x203a07dc007046a 0x5bc04c80fb003a 0x1c026823500d6 0x1360278c0e803b)))))) (q (q (q (q (q (w 0x1b62035c04f0241 0x95c003801d0306 0x1bc40758099800e 0x48600e8601000a) (w 0x2a2096c12d0039 0x181c066836301d6 0x242c0508463009e 0x160c2598121025a)) (q (w 0x4e408a40a98132 0x13c04c80a9025b 0x2a600e86010242 0x233c12d81690985) (w 0x284231846b00fe 0x13c00e812d009e 0x2a604c80a90242 0x1436d810f0a19))) (q (q (w 0x26403580990152 0x1ae00e86010152 0x13404cc0eb0de1 0x1c03582350232) (w 0x215407d404d800a 0x18040358119009a 0x22436c401d803a 0x1cc42a18184809b)) (q (w 0x2c22035c01d000e 0x224035c06b000e 0x150c07587aa8153 0x1ac00e88290152) (w 0x345c557869480d7 0x3ee38986e88153 0x27544228a350dc5 0x1b6c52e8dc705c2)))) (q (q (q (w 0x43e002806b0de2 0x43c375853f0099 0x221c0028007003a 0x38a400e404d800a) (w 0x221c00386d90b06 0x2f14246410f800a 0xf841048dc70dc6 0x8c3788dcd179e)) (q (w 0x1bb40358a5d009a 0x1baa026c005021e 0x221c00e804d00c2 0x1400386d90b06) (w 0x43e0038257009b 0x8cc4ad84d91b75 0xddc05080f701b6 0x134035801d099a))) (q (q (w 0x1b1409b838e8243 0x143467580870526 0x242c01182e11316 0x180c0878121009a) (w 0x1fd45328966825b 0x1e3c31983f10806 0x484011890b025a 0x4860878603009a)) (q (w 0x43c090844900d5 0x384356406b8c06 0x14344c582a50d9a 0x36fa090c7490142) (w 0x262c2288679070e 0x12c161820b0d02 0x28406d8b4d005a 0x74090853f0046))))) (q (q (q (q (w 0x36e087804d00d6 0x2d34016804b0151 0x36c3d889590a7e 0x134035801d089e) (w 0x94c35640a9821e 0x3343f48ddd0d1e 0x7420184710d9a 0x1e240878dc7009a)) (q (w 0x7403080a900d6 0x74062810f0b06 0x1dac087858300d6 0xff43bc87c280c3) (w 0x184087804d0153 0x3363e58cc6818b 0x2e3c2c887e90526 0x134087801d0246))) (q (q (w 0x412062c0c500c2 0x3143a787a11a2e 0x160c035801d000e 0x280a030c061021e) (w 0x1c11a80e714ca 0x288c04f8ae480d7 0x464600811919f6 0x13403080c5846a)) (q (w 0x20f4391404d800e 0x740038735046a 0x36e44b8e2880c3 0x18603086010099) (w 0x7402680ab02ad 0x12cc26680f481cf 0x1334073800d003a 0x132006c01d0966)))) (q (q (q (w 0x741e2810f8eba 0x1b63a3806d0243 0x256c06a8c551149 0x48e00e807307fa) (w 0x1b4091810b0241 0x239a006c00d00c2 0x20fc051803f01fa 0x1d0c3a586db0e82)) (q (w 0x2ac00e839b0dee 0x36c039406d809a 0x13403080ab003a 0x140403680228147) (w 0x1b6051800d098a 0x1b405180f50039 0x1b600e806d0726 0x3e2578047001d))) (q (q (w 0x13400e800d00da 0x1634324832a801b 0x2146858011081a 0x373408c809d1b8a) (w 0x4669e82af179e 0x8602680610042 0xa12036c1270019 0x1b437680a38a72)) (q (w 0x2b2c011801d0b3e 0x44007800d0042 0x340268061003a 0x341e3810e801b) (w 0x1014569400f803a 0x1e4442f82db05ba 0x167410681a70dfe 0x1c0078d6d1a52)))))))) (q (q (q (q (q (q (q (w 0x39c00e800d078e 0x46092804c801f 0x34258879d00c1 0x340088a4b001e) (w 0x461c986da801f 0x225c02680670039 0x19343404021801a 0x15ec00585eb005a)) (q (w 0x13412483fd0ada 0x1d0c37b801d041a 0x19c09e802280cf 0x3c00683c700c2) (w 0x8344f3801d0042 0x1cc12f400f803a 0x440308021001e 0x35ec714400f803a))) (q (q (w 0x2ac3078cce8023 0x7ca033c00f009a 0x342c6e280f100b2 0x101c04e808501aa) (w 0x34f41578bcf0232 0x2b2c06381ac80b3 0x201400e804d0156 0x1b6007800d15c6)) (q (w 0x1b402c810900e5 0x12d40338dd1008e 0xe5c1e3804d0156 0x3457181a700c2) (w 0x1660078805003a 0x34f2033c9811a79 0x184026800f02be 0x179c375405980b2)))) (q (q (q (w 0x1bac49c86ec80db 0x1840108dcd00ce 0x16436d800d001e 0x1cd2006c04d0c02) (w 0x3e0038723107a 0x167c7144021803a 0x167c43f859080b3 0x6fc00e80ab1c52)) (q (w 0x13400680210046 0x31200ec04d0c02 0x36006801d000e 0x1c36c805703ad) (w 0x158c374401d801a 0x1bb41708cab0b3a 0x7400681bb0012 0x1f0441682ba8043))) (q (q (w 0x40c052800d009b 0xaec44587c1064a 0x76006801d0042 0x1c36c80570081) (w 0x28646554021801a 0x340048a5d0db6 0x40a020c01d0042 0x222c3e083250602)) (q (w 0x7401080410576 0x31140044041801a 0x26010800d0082 0x1ad4234862b1789) (w 0x1bb41e48ad51086 0x7400680090dbe 0x7600382570013 0x8c2cf804d0eb9))))) (q (q (q (q (w 0x8600e8603001a 0x1bba020c09f0ad5 0x840df404d988a 0x6fc00440218012) (w 0x180c00684ba80af 0x360c058868c80c3 0x1da41e48ad51692 0x3403085a30e8e)) (q (w 0x1da2033c0090046 0x1842d18d531ac2 0x434011800d00ce 0x760108009003a) (w 0x20f439e400f801e 0x1a7a010c01d001a 0x2c143a080d11bba 0x210c580846f18aa))) (q (q (w 0x84004883d0792 0x15c00e8023001e 0x1f0472a81968013 0x2b2007c77f001a) (w 0x14684401d8152 0x1e7c52e8d1a8043 0x1444383ae80af 0x186002800d1116)) (q (w 0x18400780a90ee9 0x343e08007046a 0x288a007c0091052 0x395403540418082) (w 0x8c2cf800d196a 0x187442540678012 0x21840ae80671146 0x288c6088ad7005a)))) (q (q (q (w 0x340358041196a 0x8d4030800f0232 0x19ca007c0070012 0x14dc6ee859901a2) (w 0x29ac67d826f1576 0x2411a8023001a 0x3240078061000e 0x5cc2738e9c801f)) (q (w 0x104016811a8083 0xcc408c815d02e6 0x71a020c0231ba2 0x333c0068dcf0a6e) (w 0x34f40af800f0012 0x3c0038009046a 0x288c157838e80c3 0x18400382350232))) (q (q (w 0x1efa004c009001e 0x14b400680050042 0x3418e400f800a 0x2400380050db2) (w 0x1b6c37885950522 0x14007800d0dbe 0x1b6c00381048043 0x29c0d380050dca)) (q (w 0x1b6c00680211896 0x1c00286d9001e 0x1400780570012 0x1c6c28686da8043) (w 0xada010c021000a 0x3436f86f10796 0x8600280210cf6 0x3400287670dbd)))))) (q (q (q (q (q (w 0x15e0028057110e 0x24006831d014d 0x1b6469e800f179e 0x15c0108007000a) (w 0x1c2784005801e 0x1804002400f801a 0x3c14740058012 0x31f2007c77f000e)) (q (w 0x38419489c3068e 0x3c04f877f001a 0xa343bf83288043 0x340108a65171e) (w 0x2dc19a400f801e 0x5e400689c318fa 0x14007878d0efe 0xeec0688ddc801f))) (q (q (w 0x18f2010c00d02e2 0xda419d4057896a 0x13d44fc85130ab6 0x56c2b984e1082e) (w 0x342a380a1067e 0x15c0b780050012 0x3c002800d015a 0x1c9c3d48290801f)) (q (w 0x15e00680070e46 0x4ec6c44061801e 0x4c3fa8a0e80cf 0x1403080670fd2) (w 0x165472a802080d7 0x1cf2010c63100ae 0x8402bc54503e2 0x3c0358005001a)))) (q (q (q (w 0x1b4a035c7f10043 0x16543a7878f038a 0x31940f2830a810b 0x151439e8cd705be) (w 0x3c006808500d6 0x1843f480211062 0x1dac0354021800a 0x84007800d00ae)) (q (w 0x1c6008234801f 0x12010c119000a 0x3c010c0210316 0x1400685dc80af) (w 0x1c007823500ae 0x19c2ae8cf680c3 0x145118cfb0046 0x34342a28007046a))) (q (q (w 0x1840078057001a 0x19dc61486aa801f 0x180400740578d46 0x2b4002400f8012) (w 0x19e075809280c3 0x1840bc80eb18f9 0x20a40308067001a 0x1ae3f4800480cf)) (q (w 0x76002800f0039 0x3c033810d0009 0x3c2c8408580c2 0x743ba4093800a) (w 0x1cf44288092814f 0x3404280a70a8a 0x2a0c44240a780c2 0xb841e640a98d0e))))) (q (q (q (q (w 0x2ae006873d0ee2 0x18403580a90109 0x2dc41f94085814e 0x3425780930d4a) (w 0xfbc3a74093801e 0x1e3c509818e8153 0x24c05580a907de 0x740428c55171e)) (q (w 0x1860338061014e 0x2aec2cc800d0da9 0x74431802300d6 0x1840108007046a) (w 0x228c62a8354801b 0x280c60880bb0972 0x464010800d1446 0x3c002801d10c6))) (q (q (w 0x18040038061046a 0x1e15c80058012 0x2600284b30b65 0x3600283770c2d) (w 0x141bb88e50966 0x762048004801f 0x26002800901be 0xb5a010c8cd0f79)) (q (w 0x12030c00505f6 0xbac0024067847e 0x2160d9800480d7 0x12049c1b50009) (w 0x37c00240a78496 0x2ae06b80048153 0x12056c0dd0009 0x33c00240b1859a)))) (q (q (q (w 0x31606c8004816f 0x12063c0d30009 0xb5400240c985a2 0x3461698004819f) (w 0x12069c2d70009 0x91400240d5835e 0x366163800481af 0x1206dc2ed0009)) (q (w 0x224c00240dd8596 0x39e469800481bf 0x12078c9cd0009 0x253400240f5883e) (w 0x40e1fa800481fb 0x12082c6210009 0x1a2400241098caa 0x43e5c580048217))) (q (q (w 0x1208dcb6d0009 0x116400241218d2e 0x49634d80048247 0x12096c8950009) (w 0x23cc00241318c4e 0x52642e8004827b 0x120a7c6b10009 0x12f400241559682)) (q (w 0x576382800482af 0x120afc70b0009 0x2eb400241658e22 0x5c638c800482d3) (w 0x120b9c64b0009 0x1c7c002417588fa 0x60e23f800482fb 0x120c3c1db0009))))))) (q (q (q (q (q (w 0x6ac002418b8b52 0x63e2518004831b 0x120c9c1dd0009 0x36dc002419589ca) (w 0x67662b8004832f 0x120d1c7af0009 0x130400241a5883a 0x6ae5488004834f)) (q (w 0x120d6c4cb0009 0x13cc00241af89de 0x6ce3ee80048363 0x120dac5090009) (w 0x147400241b78a1e 0x6f617c80048377 0x120e1ce310009 0x159400241c58ff6))) (q (q (w 0x47e08f8004838f 0x120e4c45f0009 0x22f400241cb8922 0x9e0038026839b) (w 0x120b6c16d0009 0x159c00241cf9042 0x75e11c800483ab 0x120edc2550009)) (q (w 0x3a3c002417782ee 0x7864dc800483bb 0x120f1c9690009 0xdac00240298052) (w 0x7c6120800483cb 0x120facc310009 0x325c00242039152 0x8462d980048413)))) (q (q (q (w 0x12109c5b70009 0x16ec00242158cd6 0x7660ec80048433 0x1210dc3e70009) (w 0x2c4c00240e381c6 0x1960328004843b 0x12112c2cf0009 0x1aa4002422792e2)) (q (w 0x87e10f80048457 0x12117c7090009 0xe1400241918322 0x8ce46180048463) (w 0x120acc1590009 0x19d400242398636 0x8f62ed80048477 0xc0a11fc3b30009))) (q (q (w 0x11340024241800e 0x92e27e8004848b 0x12129c52f0009 0x91c00242558bc6) (w 0x162be8004848f 0x56a003c0070035 0x874096801b87da 0x860048020825b)) (q (w 0x5e412cc0a70195 0x24466872904b7 0x1eec03140218042 0x2401084b10f3a) (w 0xf5c00b8e9480c7 0x282c011802b16ae 0x7dc0fd84671792 0x1c8460a88eb027e))))) (q (q (q (w 0x2a40ad82a9030e 0x18c179811f01aa 0x2a406940178042 0x8406b80170057) (w 0x5c0e08dd0802f 0x2446680210f76 0x24c06581848013 0x6e447c8380802f)) (q (w 0x34416c8093002e 0x36642c08772802f 0x8605581850702 0x216200bc0a9002d) (w 0x1d540dc83810536 0x18e0498023106e 0x29a09fc91f0f61 0x1ba00bc01700c6))) (q (w 0x18e17880ed01d2 0x18c1f2847b0425 0x56c07e81fd0312 0x87402980810ae6) (w 0x2a4031c23f036e 0x5c004821f0056 0x6f801e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019166056308890),(1,30226503194134150566371353),(2,12617769074),(3,292188307457485764812016443414),(4,1080990369104248878),(5,33249149604415666999517198),(6,129207314800754),(7,1058472370967797806),(8,5829720629676259794974),(9,1277980),(11,74961887304769300653785120),(12,10671489057),(13,810742502336348206),(14,129202951962670),(15,34155844108738227463258143),(16,614088990132484734447434809459),(17,86),(18,9150643533476633919534),(19,711634168174010400),(20,711648458804830238),(21,14698299562),(26,66193153267439371959918614),(29,5050891985803742064346595903783026),(32,569502896554068063430944088097),(35,1121523315976560841),(36,87420906364974),(38,1080992567254794355),(39,113810124955694),(40,8670956116769457758240),(42,113259362508847),(43,69520835371025859917053966),(44,549502384041812015),(45,1053929182143037470),(46,100616455241842),(47,1121520565721038962),(48,1053962723153756314),(49,40047760281557452305192620096331399214),(50,136349039394862),(51,1482931),(52,66193153267439373503430687),(53,12685058205),(54,1053929181941194782),(55,614089292363939638104929189920),(57,131956093673584),(62,1058466322848481437),(65,1080992568865407094),(66,15772000427),(67,9150566928847628369952),(68,113811735363694),(73,15771983918),(76,1117019163707293726),(81,64878770085935),(82,16107921520),(83,1466482),(84,1794203),(85,14698127515),(86,14698143899),(87,596757828733772537927501488174),(88,12013887643),(91,10671595675),(94,4868288391184540946464508590948383),(95,409845160357371926),(96,1040448076048335047),(97,101716906573991),(98,1302683),(99,1286299),(100,12617924778),(101,15704932475),(102,8043428985614755029024),(103,12617859226),(104,12617924762),(105,11946770586),(106,11611234350),(107,1499315),(108,12685041835),(109,12684992669),(110,12684976283),(111,10738720921),(112,986375740105891990),(113,8523418179786486661166),(114,75264635128894884081279129),(115,12349530265),(117,15436537977),(119,1116979577194659870),(120,16443154602),(121,131952066895984),(122,129758144315438),(123,1085494517682487497),(124,75264266387669292573155374),(125,8486213909725646807070),(127,4353841476793455075353),(128,17594266632206),(129,11409768562),(130,1540266),(131,8120885277),(132,136904365744242),(133,15168397426),(134,1040432129907769390),(135,120409141100703),(138,1053968771273318542),(141,10671562894),(142,66193042451866940881494038),(143,131953677172782),(144,12617728114),(145,1058470171877425198),(146,16376103026),(148,819742001720664094),(149,85772108693537),(150,93468824289326),(151,30239724085265),(152,12282282134),(153,87421309026337),(154,720663361888829473),(156,986402130129838126),(158,12416622746),(159,74962034432828689017815082),(162,8855153294799263948847),(163,1837535175132176416),(164,12416622762),(165,2312457169237668873308402257838086),(166,14905419600110310195234),(167,1117016964818460786),(169,8634062628077853442202),(170,12617728151),(171,824252201572737178),(172,129207314604078),(173,12081004712),(174,103366375325810),(175,101167352037490),(176,571996609173800229522423275542),(178,9150639004040094359666),(179,65894463875667281285144646),(180,14698496188),(181,127004935774254),(182,12281856078),(183,127005875298350),(184,134154512949362),(185,1017914133247639666),(186,12617883694),(187,100615649935474),(188,8188248174),(189,1080951329394655343),(190,124257230577778),(191,9150666051479267631150),(192,1080992567254761587),(193,1022418831782789166),(195,1482909),(197,129207314604146),(198,14765744242),(199,95117487751214),(200,1040426082593824814),(201,1085496714423672977),(202,129204898447406),(203,10671562897),(206,12617965722),(208,9150621001732118741110),(209,12617752690),(210,11408965664),(211,846769099258085422),(212,614066016520066948023932354590),(213,98967993155738),(214,103364831731869),(215,128654807089199),(216,128653196148783),(217,100616723710066),(218,15772123182),(219,129205233991726),(221,129204562903086),(222,1058470168857100334),(223,16107430000),(225,128657558978711),(226,136901345632370),(227,12684951709),(228,103366375194738),(229,1540247),(230,129196374736928),(231,1121523313090568306),(232,67077591982135),(233,4464575984431777832985),(234,129204428587054),(235,8892154900677513232430),(236,1117021910539894830),(237,101716369662106),(238,100617461899414),(239,128650309918753),(240,120409141166239),(241,53801737380825729387978766),(242,1040440377856041074),(247,113810125070481),(248,15704957051),(249,954876934013198478),(250,1049439330035351702),(252,1080983765256110190),(253,94019452526638),(254,96768433111086),(255,96768432914478),(256,96768164479022),(257,1022417732069671027),(260,14698340522),(263,132503365943350),(264,131957167767598),(265,1058440480902299694),(266,15168102514),(267,974903),(268,127005875159086),(269,16644849778),(270,12148097178),(271,1085493966248714286),(272,97318121644078),(273,132503030800430),(274,1117006518450847790),(275,120408470012063),(276,8892371075658583056529),(277,1269793),(279,1080963973778366518),(280,86864505872414),(281,1080993118688264238),(282,12214255649),(283,995412629731557490),(284,8375578500523533156398),(285,100616723734642),(286,1058472368484237358),(287,129202952192046),(288,2393606609856020066349125359288326),(289,12148170866),(290,8670361558050727526431),(291,103366442541170),(292,12282388594),(293,15772000413),(294,8855256877590492594263),(296,614089291958057212088886231070),(297,71032435610610043953504302),(298,1080977167917899822),(299,12215115830),(300,15704481906),(301,128650780229742),(305,36876702119279263941517344),(306,8188182583),(311,10201727009),(313,8523382164185217736849),(314,35969712453510486592585759),(315,9150621008327846060064),(317,806209208243904534),(318,531455546046595094),(320,1053968770467315830),(322,7919747163),(323,17594266632214),(324,9150296696378989854750),(334,70726698891498371206799385),(336,3758489632),(346,1116996623853338792),(350,120409946300530),(351,1117012566569566240),(352,128657491681403),(369,1121496924475826326),(370,37178933596688823133593632),(371,6612357715470608220428097160396806),(375,409875398537764893),(377,136901479964718),(379,72846414752957380297039918),(382,824258247879999602),(386,981863888972939280),(387,594280739692317511422292131887),(389,4026925088),(390,716157013214765102),(391,4026990624),(392,7919788142),(393,3758358557),(394,8121114734),(396,1085494515131858990),(405,14228750536),(411,15167840370),(420,711631420736790558),(422,986402131404865678),(423,995414828620832910),(427,222653386407942),(429,119852807495711),(431,7600878280578645680182),(432,9150512902143968935968),(434,127005942538286),(435,224852409663494),(436,127007620407462),(439,1085467571928875040),(445,5829819707767073800222),(448,1117021365884354671),(449,9150566958534241140768),(451,10671595673),(452,113813212414094),(453,544983387358937113),(458,1080992564033536030),(460,100066162573335),(462,8670789456645277466654),(463,981884779694047264),(465,1080990365010223134),(468,7600761169943890346016),(469,47758178099355256726175766),(470,720663361889640494),(472,9150620975343839592478),(482,131956831281199),(483,131957099716655),(495,103915459821614),(497,4353895502947090292758),(509,14295916658),(510,14698569842),(511,128658297176175),(513,50583642505248),(517,87421443252270),(519,136903292002418),(520,1058466322915647630),(522,932343539492151411),(523,1085494517078237230),(524,547234787217611054777789235344),(525,119861063303371),(528,1058459725644046478),(532,216056316641286),(533,8855256894083166822423),(534,531473140380483606),(535,132505379938511),(536,531472590289027094),(542,544983388365709337),(544,1040428282355720238),(552,66527836168217),(554,4501419935184466886730),(555,549502382632558618),(561,932332544376094766),(569,128653062004760),(570,1040432130646196270),(571,8634112174271025635374),(576,72544220164525770350887084),(578,128656685883470),(579,9150512887854747279392),(580,1085494518957285422),(585,4026990617),(586,391843406298734606),(587,1117012566570066030),(588,93468958605373),(590,549502384041549871),(595,222657816272968),(598,194621209395299),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(603,113254932422687),(611,409845160357371918),(615,3837386685927263756335),(623,63229099958319),(629,69520835506141545387188306),(630,1121523315976249390),(637,8633846428353745231919),(639,69820004526785198222139414),(641,136901614207129),(643,8597218666330316947502),(650,67078330368103),(656,72846451511323793389076526),(664,131957301805228),(669,69823066920517207906476078),(678,932333094467485742),(682,1053969320223490163),(683,128657491148910),(686,63229301317719),(687,136905640812658),(688,1085494515199189038),(692,1040432681274720302),(694,134154512908402),(695,4243233072146943696927),(696,1040455772025569327),(697,132503232192558),(698,30238717501454),(699,1099002567986659442),(705,13893034107),(707,581879575498367804711490551838),(709,1040455770146414638),(717,1040432129639333934),(722,72544035661036440865660960),(725,7919722543),(727,1085494518957351078),(734,69823509664851186986246167),(736,1040424433326628910),(737,62126433763345),(739,67078330368055),(742,124259109585010),(745,8855491084562996314142),(746,596757828733772546724601143342),(748,981870488257683488),(750,927842139223859247),(751,72544035498868365467181078),(754,833264898251276334),(759,12349530278),(760,986375740105891982),(763,8855148791199837839393),(764,16375799922),(765,729113),(766,67625871147040),(773,1116992771334234222),(776,119854485848151),(777,15089887040847405711394),(778,136351656657006),(790,47834259185689),(793,136354072559709),(797,2474738728081042623336534207889439),(799,1080990362594361391),(800,33549720847840844401811478),(801,1080993118353580239),(806,8523382166934332252302),(811,5030631847935097577176814313537567),(812,134704403030131),(813,66524144877606),(816,1058466322848104590),(818,391843406298734618),(820,62127709175822),(823,71032915316054894205812850),(830,1058466323519627468),(833,1917051),(837,7785057480492148449302),(841,134705007009907),(860,1117016964482875506),(865,8671014676764458287218),(878,1053962723153625202),(883,9150580471538992431218),(889,932332544577454225),(902,1053968764830138415),(905,67078128984111),(906,1085496717980852429),(907,11878760480),(909,1116979579207491614),(910,129207382008015),(912,12282405017),(914,1117019159613300846),(916,15436529783),(925,6715326495136432775194),(930,72544183072846247602348055),(936,1080992563899260956),(938,128650780237934),(941,1053929182142521374),(947,67078128787503),(949,16643973235),(951,15436013683),(955,12415631392),(959,136354877857907),(960,1117005965272440910),(971,136354877882478),(978,1053968768856678506),(980,136351656632435),(989,15704973435),(997,30789479956497),(998,3800470679781707800623),(1007,1053955570690605103),(1008,126452025417838),(1009,5906235423),(1010,17594266599438),(1011,1080950781651853342),(1013,1121511768352768114),(1016,119854687215726),(1018,16644243545),(1023,1080992567254794358),(1025,128658296397910),(1028,1058472920119394418),(1029,1080949676234367008),(1030,131952066551855),(1032,114363101986887),(1035,1085481321059459118),(1036,69520835334965726346870798),(1038,113809185431598),(1042,1117009268505239666),(1043,981871588105109534),(1044,16644882551),(1045,120960977617055),(1048,14630740083),(1049,132503030603822),(1050,16644489335),(1051,136354878374007),(1053,531454995149824022),(1055,34155843964615892427595790),(1056,15704481907),(1057,62128581632032),(1058,66528171753532),(1060,136355885252793),(1061,15704342561),(1062,85772242960417),(1063,30238650343438),(1068,66528171712568),(1076,128650578870327),(1077,1080993118353195178),(1080,1117005969500332110),(1081,100066162303006),(1084,136351656902713),(1085,136351656386614),(1087,101712409255968),(1089,119857237147736),(1091,136350046019614),(1092,1116992773750186014),(1095,132503030833198),(1099,974963),(1101,1080983764853260320),(1102,131955220938833),(1107,1121523314097201198),(1109,4501523518525920698394),(1112,1080992564033478686),(1119,8633630217082751082527),(1123,66194370752548790237134870),(1125,66524144861215),(1126,131957100691567),(1128,8855491047726470709262),(1132,129206173802669),(1135,55011880658551818038984735),(1136,1085462629361762350),(1137,4501419935184130924573),(1140,8486484158688973414439),(1141,14161477815),(1148,66524480462880),(1151,55616786528941771532173456),(1152,1117021357562339383),(1154,62129588371516),(1155,100615985512481),(1163,1117012560395837527),(1164,945841693990191136),(1166,136349642858551),(1173,16644776141),(1178,119858982215770),(1179,66524144861216),(1184,455612715171317528545010548880),(1186,120410617757855),(1187,1053962723153674399),(1189,30239791251481),(1197,1058466323049865370),(1198,7416487435123968778406),(1200,131951059410991),(1202,14765744330),(1206,120407194779790),(1207,1080992568060010586),(1209,1080992565644091446),(1210,120410617782426),(1213,129207314800791),(1222,126456052007022),(1224,510086307623567408304021045279),(1226,103916131229862),(1227,8634058124475138752542),(1230,62128312811537),(1236,6715263390866586460175),(1237,9150404794860983148576),(1251,160629894382547443879281153818676974141446),(1253,36876296263881448235851818),(1258,6107627552),(1264,549489738181656602),(1265,134152365236338),(1271,355801964828868625),(1274,1053962723422486682),(1276,1085494518957400233),(1284,128655075270710),(1286,67077994807387),(1297,1245217),(1298,3357699264821437128733),(1299,927827294809686048),(1309,15705260155),(1315,130307833036989),(1319,1116992773615460380),(1323,103916131229846),(1325,549489738181656650),(1326,1058472916629209118),(1335,981868287489605664),(1336,508936997617008665),(1341,9150404802557564420126),(1342,124802153930826),(1350,1058445978594369566),(1351,67077994676253),(1355,8043600154838469697559),(1360,120960977641626),(1362,1035947773277429850),(1366,534850550051423518200377278608),(1385,62126165450784),(1386,5368971293),(1395,65893172189211917665165338),(1402,7785373756),(1403,100066027610166),(1404,66526560649241),(1405,1053962171786944566),(1408,62126433886240),(1421,1053962173465280654),(1431,720925),(1438,103915862761628),(1451,6174736416),(1457,120410684514446),(1459,66528171491357),(1471,1116992773749678110),(1479,14631010397),(1504,126457662529583),(1511,10604380193),(1513,1080977172481056822),(1517,7600878300365559554063),(1518,355810211233259542),(1521,50583642439712),(1522,495422350444281870),(1530,1080950781651591198),(1535,8855148772505522798622),(1549,120408805466254),(1567,62129588371485),(1572,136899801776158),(1573,1040418382992457758),(1575,127004197216286),(1576,72542264503315162554679321),(1580,463918595744325646),(1583,544997681010171936),(1584,119857371635742),(1585,927840490828922958),(1587,128658296397871),(1588,119860592615502),(1592,66526628208672),(1608,8855473096552094556231),(1615,128656685785135),(1626,131955220668463),(1633,1080990366620901488),(1634,6107562016),(1635,119856431865872),(1637,8855419025868774957083),(1638,6174670880),(1644,127005942538409),(1647,981884780364947479),(1649,770176012641493006),(1651,3758489631),(1653,66526561099808),(1655,1080977170870444062),(1661,10470162465),(1662,131957099815024),(1664,131956026073200),(1666,1117005969499996217),(1667,32988570443808),(1672,819742001586921502),(1673,126456051982451),(1674,119856968982552),(1681,128653464657950),(1690,119856432111632),(1691,126458467934310),(1694,10604445729),(1695,1117024661198004336),(1696,1035927980054863896),(1701,136349911810141),(1702,113260167405646),(1708,8043708236831480209423),(1726,131951596798041),(1741,1053968771272532058),(1748,8855364996969582411823),(1752,544997680473178137),(1766,10604478497),(1767,113260301500449),(1768,126454441230369),(1771,136354072584312),(1773,136355146326136),(1776,8855473083357954695207),(1782,136350046027809),(1784,1117021364273741935),(1807,67078129041455),(1809,62125561348125),(1812,67078129066031),(1822,508954591950536729),(1835,508936997617000473),(1842,62128581246993),(1869,8855419053359652667422),(1871,85771571142672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda015c0a70055 0x119c4ba8507076e 0x2042b9815b0036 0x87c030821d01a6) (w 0x24420802101db 0x5c015806f002e 0x2ac03181ba802f 0x87c049800f1b9a)) (q (w 0x20cc2ea40218012 0x373c34589f48057 0x2ac01480970056 0x846e68bcf1ba2) (w 0x20dc00b8023046a 0x2200bc009043e 0xe0200bc0170c02 0x1dfc3aa802181d6))) (q (q (w 0x564300839b02da 0x1c92031c009002e 0x5643dd83ff0c02 0x9240b986b880df) (w 0x564258806f0c02 0x5c004806300df 0x84404140098152 0x155a00bc8310966)) (q (w 0x2f4c1cf4063919a 0x2ae06581788107 0x8f207ec29b0399 0x2ec0acc101005a) (w 0x6162ae86e282e7 0x5e0048d13002d 0x2ec0ac83a30739 0x8c05d8ae682b3)))) (q (q (q (w 0x40c0ac8c610b9e 0x5e00b80090126 0x2400b872900c5 0x18e0938230802f) (w 0x3f43954017802e 0x5642c08a0c82b3 0x894259851b0a46 0x5cc08141898126)) (q (w 0x5ce00481890126 0x240b985cf02b1 0x161a0acc093044a 0x8940ac86d916fe) (w 0x56600b86010126 0x5c0ac8817179d 0x12cc09141598126 0x62607e878e82e7))) (q (q (w 0x3f641b80fd0341 0x20dc07e835f0e61 0x62439540fd82b2 0x180400480fd0b9e) (w 0x31c00e40fd802e 0x5640b980fd1b9a 0x61c0ad40fd8012 0x2407e855682b3)) (q (w 0x10e44014189906e 0x27546cd41a18702 0x3f400481890342 0xac5e780170c02) (w 0x62607e8017043e 0x6241ff80090aad 0x5c300883701fa 0x48c0758224802f))))) (q (q (q (q (w 0x5c00484b30126 0x212420d852081d7 0x1fc145817104c2 0x5741cd860300ee) (w 0x3ac0b682490366 0x3ae00b80090126 0x3ac01082c102f1 0x863bf80170012)) (q (w 0x85207ec4390c75 0x5c07584b10042 0x3ae30082108043 0x1f82091c81d031d) (w 0x12cc07588cd1062 0x3ae00480210c02 0x7ec0ad82a90bdd 0x17620aec2f301aa))) (q (q (w 0x47c0b680930476 0x12c410a411f8c02 0x840758009023e 0x31c11c4009802e) (w 0x3ac0048dcd042a 0x2600b802105e6 0x20ac08880e90425 0x6ec0db808100f2)) (q (w 0x1eaa00bc0ad037a 0x3b40cd8c71027e 0xd8c23084690c06 0x13c231834d00f6) (w 0x12cc00b80ad0046 0x210441482810012 0x8600484b3002e 0x8408c854d128d)))) (q (q (q (w 0x2425980ad002e 0x5cc027823c802f 0x2400b84770043 0x20c4010828081d7) (w 0x2400b80eb1052 0x12c419b8462802f 0x2400b80ad003a 0x3ae1ff87968043)) (q (w 0x24056801d0042 0x2b400e8259002e 0x72010c009002e 0x5e00b8009018a) (w 0x3ac004802108ee 0x5c0108a3b002e 0x4e40378602802f 0x8600b8009015a))) (q (q (w 0x2401080c50001 0x18044664017802e 0x3c00b8683131a 0x6f4300886a801f) (w 0x5c049801d0966 0x54a010c009015a 0x10cc05a80150642 0x140c0d58a2702a2)) (q (w 0x95c316805701c2 0x1d45b1830d005a 0x27d40e183eb0102 0x8c00b806101aa) (w 0x3c0108009015a 0x13c11f8114801f 0x840b9801c8043 0x741ff8556803b)))))) (q (q (q (q (q (w 0x3c00487290042 0x4d2007c009018a 0x24007801d8232 0x306a007c009018a) (w 0x35c113402182ba 0x28423140218042 0x1dbc1408009001e 0x65416084b1042a)) (q (w 0x3c00480170042 0x2a5a004c009018a 0x1ad2007c7e5098e 0x5e37881290626) (w 0x1b9a010c0c71b99 0x25ba02bc18d07fa 0x884220406f817e 0x2fe24a8a7a816b))) (q (q (w 0xa5c0a685270bd1 0xc40178357061e 0x1ec46a58695092a 0x210447c87a10e0e) (w 0xbc08386f0805f 0x61c127802b0026 0x24c25a848902b6 0x1aea017c2d901aa)) (q (w 0xbc018c73916ce 0x12d4244815b030e 0x8c16c80d50126 0xbe06880090c06) (w 0x24c10084d71635 0x3ae48b888281c3 0x12240ad8067005d 0x12d406a86030012)))) (q (q (q (w 0xe94218402f8126 0x1dc404b8ad50fca 0xc400988f90de2 0x56c03582d90f52) (w 0x35404984b50912 0x244fa83eb0046 0x3b6049802f0c06 0x2114083cdf102f1)) (q (w 0x1ac42087a9171e 0x56c06882d901da 0x24c25a802f0912 0xbe06a80090c06) (w 0x1ccc39388df0e55 0x56a08ac6d901db 0x180c25a848900ce 0x24c01780d50012))) (q (q (w 0x47e2b7835a805f 0xbc6e6848902b1 0x2404980d5096a 0x23e4018402f8c06) (w 0xb640ad824b1b9a 0x15840ec81b7043a 0x4a601780090c06 0x36c01180bf0061)) (q (w 0x4b416c815b005a 0xc62b080cf043a 0x1cb437a80fd0045 0x240188602817f) (w 0x18408f4031805e 0x2f3c01480af096e 0x464011884b1b9a 0x180c01781290062))))) (q (q (q (q (w 0xe643fa842c805f 0x15b42fc83eb11fe 0x8e413482670282 0x86c06a815b056a) (w 0x1caa018c8350046 0xc64016849519d6 0x354049802b0062 0x4a015c0570046)) (q (w 0x1e3c18c823905de 0x86c01580650e72 0xb6453d80570046 0x240178121014e) (w 0x24c36e802b8c06 0x23e40834031805e 0x291c2ad4057822a 0xcec190836900c3))) (q (q (w 0x5ac27a8223082e 0x20d402b806b02b6 0x32c06882d90062 0x35404986030012) (w 0x272c1ad402b8056 0x12dc36e84a50a7a 0x1ac01480af0d72 0x4646e6884b179e)) (q (w 0x29c06580d10056 0x180c017819b0126 0x612014c02f0206 0x2a4014402b9162) (w 0xa1c2ae85bc805f 0x2fc39540318046 0x5c01186650e72 0x2c406580bb018e)))) (q (q (q (w 0x8401780930052 0xba457a40178052 0x15fc54740578e56 0x2a40928013171e) (w 0x2c406580dd0346 0x5e00b80930052 0x22aa057c25502f1 0x8c41880eb171e)) (q (w 0xa401780bb018e 0x8c24a8056805f 0xb642b68a7b0afe 0xb4053807f0026) (w 0x2a40ff80c7020a 0x15e0148017005e 0x56c12180f113c5 0x180c2b08057111e))) (q (q (w 0xa400b802f0012 0x38a00bc0290042 0x5fc25a809301ae 0x2092014c009002e) (w 0x56c0f2833b0646 0x57c02e81c9027a 0x5bc06a816d0736 0x924017c0e30b36)) (q (w 0x2400b817f0052 0x7d44ca81ca8053 0x12d44fc84dd02b6 0xa40b7809301aa) (w 0x16ba02bc009002e 0x75c44785690306 0xa40b7805703fa 0x53a014c009002e))))))) (q (q (q (q (q (q (w 0xa41248365005e 0x1a8a00bc009002e 0x20c4278a9711a2 0xa604989970fca) (w 0xbe39a88430e4d 0x15e2d080ed1a21 0xf0c19583f91231 0x7ec07083bf0712)) (q (w 0x56c0c384db09c6 0x5c02380d509da 0x2fe04984b50012 0x1724195834f1541) (w 0xd3426b83b506e2 0x1f92065c0090402 0x174c2e280b90732 0x207426e80150282))) (q (q (w 0x24c065802d03f6 0x9a4133813d030e 0x13b40ad806701a2 0x2400b804701aa) (w 0x38e0b380228197 0x5042e980b9001d 0x384016881d002a 0x167c06580e30b92)) (q (w 0x11c05f832d0046 0x61c009813d1082 0x19c068826904ce 0x24c25a84ed02b6) (w 0x3e06a8009002e 0x3c00ac8410099 0x167c3aa400f8126 0x25bc5128750809b)))) (q (q (q (w 0xc2a05cc17912e6 0x19c06880bf85b2 0x24c25a84ed02b6 0x81406a8009002e) (w 0x15c3ff400f801e 0x61c6e640579082 0x24c25a84ed02b6 0x3c00b80d50012)) (q (w 0xc2033c0a9001f 0x8c015866512e6 0x2c405d809300ce 0x3c0108009001e) (w 0x1f943a28178801f 0xb420a895b0ba6 0x1722015c59f0102 0x120c26a84130eee))) (q (q (w 0x2d40ad81c70a76 0xac4fa80530422 0x11844ba86930046 0x33c096808105b2) (w 0x2400b821d01a6 0x36c067402b801e 0x59c2e4403182b6 0x3d429883270cb2)) (q (w 0x229c27c832d0772 0x6dc12581c70306 0x1b8a029c211047e 0x33a033c6ed06f6) (w 0x14c25a858b038e 0x3c00480170046 0xfc447140538056 0x24e41882450e56))))) (q (q (q (q (w 0x8c0498bf50615 0x4c40e82d9171e 0x14c015823f036e 0x20c405c85d28197) (w 0x14c06580230b3e 0x94c0ad40538056 0x162c01840b98496 0x3c00480b9096a)) (q (w 0x3a6a018c0530056 0x4c5c780230126 0x24e01880530056 0x14c015803100ad) (w 0xae007821d0126 0x40437187e717c5 0x2e3c09183df005a 0x31c08280a905e2))) (q (q (w 0xc601580bb001e 0x14e4b986651161 0x20744a083990755 0x1dc011871703aa) (w 0x52416c8267171e 0x54405d800f036a 0xac01880a9018e 0x15e30880228063)) (q (w 0x2a4018802300a6 0x337a018c02b0176 0x2ec74d828708ae 0x2a40638b8f1062) (w 0x56a015c02b0062 0x21345e7824b016a 0x6a018c1bb00f2 0x2f3c00dc123103a)))) (q (q (q (w 0x3c0158031002a 0x87401580210012 0x3e0158021001e 0x5640e82210401) (w 0x125401687170401 0xb641ca817912e6 0x9c49a40218046 0x8c15e8021004f)) (q (w 0x5c453816b0672 0x2400782330d06 0x24d4237802e8057 0x140c0168029092a) (w 0x8c06a81990402 0x22744c880208053 0x3540ad80290442 0x21cc1ca40218046))) (q (q (w 0xcec1a980210053 0x1a0c178802b0dba 0x5ac00782330242 0x56c453832d09f2) (w 0x86004801701aa 0x25c63489ef198d 0x22740338083199a 0x1ffc2d3802e8057)) (q (w 0x3c0108102805f 0x19c059873a8043 0x2a40a087eb0b7e 0x1dc03f8071024a) (w 0x37405d80150346 0x5c00780b102d6 0x8844ae40158012 0x1fac011833b0056)))))) (q (q (q (q (q (w 0x229c058807f0152 0x54004816b002e 0x8406a815b001e 0x32406382f0802b) (w 0x404033402b814e 0x2ec1ef802d0152 0x3c00d802b02ea 0x8a00ac0150042)) (q (w 0x2a451d8b8f005e 0x840048233018e 0x56031800f002a 0x17242198a5b1105) (w 0x2c6c0f984d306c6 0x8cc0f8855f103a 0x2e3c1fd813d07d6 0x54411c840f07fa))) (q (q (w 0x5c00780150212 0x9c011401b8012 0xe6403781788043 0x840a088ff00ce) (w 0x9c00d80ae804f 0x7c41fe807b0042 0x99c09e840f0466 0x54411c8013034e)) (q (w 0x3c00b80150212 0x5c00a81c50012 0x1ac072401b801e 0x157c00d8dcd1a7a) (w 0x5c00780150486 0x2cf2007c0170c02 0x3e40dd81b702ae 0x5740d982f303fa)))) (q (q (q (w 0x5bc2f782a90bca 0x560078009002e 0x3c00a80770431 0xf7c067400f8012) (w 0xb6447c4015809e 0x33ea00bc10504ae 0x118a00dc119075a 0xae057802780f6)) (q (w 0x2462017c0c5001d 0x8fc0408049113a 0x35400a81bb0496 0x1240c740318322) (w 0x167c01881808093 0x35401780150046 0x74004800f0322 0x2fa00ac00f005e))) (q (q (w 0x118c1008155040a 0x240b5800f009e 0x95406c80aa803b 0xbc41c3826f003a) (w 0x8cc0ad85c10242 0x2400a82570b4e 0x7606a800f0046 0x7420781f10055)) (q (w 0x95c2d382330c06 0x3c0118009002a 0x3c06280150206 0x64406a8016802b) (w 0x64406a88e100ca 0x33c06d812a802f 0x180400b811901be 0x64406a802f0092))))) (q (q (q (q (w 0x5e00a800f0012 0xc841b480610009 0x88c20b804f0676 0x56c0b5831909ea) (w 0x5c300802501aa 0x1600a800f0012 0x3c00280c50205 0x102c2434005802e)) (q (w 0x9c16c830f10f2 0x1ac12182690ada 0x140118151034e 0x5400780170c02) (w 0x5c0d3806b0036 0x3140028151001e 0x13c2aa4005801e 0x3540178475032a))) (q (q (w 0x140b7800f0322 0x3c002810d0012 0x344c31f80058012 0x3e38680048013) (w 0xc1200ac7130e61 0x2200bc3c307c2 0x24dc3d540098c02 0x7ac2ba40098012)) (q (w 0x344c002800902f2 0x344c00287130dd2 0x172c6898005002a 0x5602887388013) (w 0x9f200dc1e704f9 0x168448e860b03da 0x8c02c8734803b 0x9e5ee8004804b)))) (q (q (q (w 0x32d4015c5a10621 0x16846278178805f 0x15d436f85450012 0x18040174031800a) (w 0x172c2e3402f800a 0x14022802f0ee2 0x7ac1b040498062 0xc4022802f0092)) (q (w 0x313c3b3402f800a 0x24002802f0dbe 0x1f7c002402f8b42 0x12624e80048063) (w 0x191423782e70805 0xfc01c85a10852 0xfc404b8703000a 0x14e401180a50f16))) (q (q (w 0xe6c26280050056 0x13e004802f0aea 0x25940a0867d0831 0xf841ec842f00ee) (w 0x3dc03e84110cc2 0x24002801d06ee 0x1e3a00ec02d005e 0xd8c22a40519196)) (q (w 0xcc0168017077a 0x5c49b8632802f 0x180400e805107e2 0xac0f58023012e) (w 0x13c2e580050aea 0x24046734017805e 0x21a400ec53f03d6 0x180401180970fca)))))))) (q (q (q (q (q (q (q (w 0x5e00b804f000a 0x5c0048c4f0091 0x1b82004c0170dda 0x5c017860104a2) (w 0x1804378402b8012 0x1b8c370800919d6 0x5c3ad80170056 0x20fa004c0050b42)) (q (w 0x1439a872d0dea 0xc4430087a8802f 0x143938545002e 0x2436c800517b6) (w 0x142e58024802f 0x180400a40258012 0x33ac10740158046 0x5601180150e56))) (q (q (w 0x9400a84df0e65 0x1400480170046 0x142e58e288013 0x2401180730b3e) (w 0x5e1568cd8802b 0x1465a801500ad 0x1d9a012c601002b 0x1dac002802b8b96)) (q (w 0x7ac0bc402f804a 0x13e2e587e50093 0x2ec18582d90339 0xa1c0028781009e) (w 0x13e004802f004a 0x64c24c8d4d1089 0x8a40ee8c63010a 0x8c045808f0d46)))) (q (q (q (w 0x82c34287710176 0x1240804051800a 0x172c3c0800500a2 0x14614980e68093) (w 0x1d8404786a30542 0xbc012804f0092 0xc4200ac009002a 0x1e040028015193e)) (q (w 0xc4200ac02f004a 0x9400a8bc10efe 0x941444015800a 0x5436f8545189e) (w 0xac36f4025800a 0x94374859d000a 0x225c0444015802a 0xae0048015004b))) (q (q (w 0x2ec66581c70339 0x1df41f8858313c2 0x54039878b08de 0x5c01580050a72) (w 0xf1200bc6010012 0x1401580170c02 0x1406b81ae802f 0x243b580888057)) (q (w 0xa2a017c015002e 0x2a44bd813103b6 0x12606b8209010a 0xaac0ad80850349) (w 0x1fd407387210526 0x5c319878f0806 0x13e00480150092 0x2bd41878051010d))))) (q (q (q (q (w 0x31c00940518b02 0x14416c82e9033a 0x2400b8049009e 0x2a4015404f802a) (w 0x14e675878880a3 0x13c3d8877b00a2 0x1400b802f0a7e 0x4437640178012)) (q (w 0x5400b8583000a 0x12437140118012 0x180437886e119d6 0x5400480170022) (w 0x1400b806c8013 0x1c840ad40098012 0x4669e8dcd0326 0x17da00ac1270011))) (q (q (w 0x242e580230b3e 0x2dfc0d44017800a 0x180437884390b3e 0xbe00a8023002e) (w 0x8a400881df0629 0x1430086f1005e 0x2469e8bcf002a 0x167c00280fb002e)) (q (w 0x262e580150046 0x512008c0550225 0x2400282570b96 0x5e23c8c3e802b) (w 0x6fc050887f0515 0x54004800501ae 0xd8c3348da8802b 0x6fc0cb807b128a)))) (q (q (q (w 0x44c01680050022 0x15c00481190222 0x1260258132805f 0x13e0cb80550235) (w 0x2f9416c819b021d 0x31401740519602 0x241c0248009002a 0x2406281110226)) (q (w 0x1440680150232 0xbe30080158012 0x20ac16c808103c1 0x21e45ab8469061e) (w 0x24027802f0fea 0xbc3d487f1000a 0x177452b81aa805f 0x1406b819d0142))) (q (q (w 0xbe01780498012 0x24ac0a8813d1559 0x120c17883210c02 0x44446c80e90286) (w 0x5a402583f900ea 0x256c4bd83770e3a 0x180424b40558cc2 0x2400a802f00aa)) (q (w 0x22026c023009a 0x9402640578142 0x9600480c5005e 0x1a8c15081e90715) (w 0x1d843938d05009e 0x151400486010ee2 0x9400a8049000a 0x2dc1d48762805f)))))) (q (q (q (q (q (w 0x1d8421c802f015a 0x5400486010ee2 0xbe00280250a8a 0x4ec36982e91355) (w 0x8c3fa843901be 0x2d5a024cb8f16ae 0xe1c3fa8879019a 0x2430080490de6)) (q (w 0x1540178005002a 0x12601780150012 0x180448088590f61 0x5401180490e66) (w 0x9600280250a7e 0x56c10189f90001 0x1540698a57010a 0x15c30080d7033a))) (q (q (w 0x9401780150012 0x22000c0250056 0x288a000c001018a 0x240008005009e) (w 0x44c0258018802b 0x5400cc22b0232 0xc3a000c0090002 0x582004c7cb1d3e)) (q (w 0x8c0008005095e 0x2b4c05e4015906a 0xae257821a804b 0x5da017cad30009) (w 0x2f74080808b0176 0x114000816d000a 0x116000816d000a 0x1c9a012c0250045)))) (q (q (q (w 0x9c024c6a30532 0xe6452e8005004a 0x963008d3d0002 0xe6401287f50029) (w 0x1a6414c86d8802b 0x12e0038768804b 0x140008bdd0e4e 0x1b641f186e8809b)) (q (w 0x92026c005009a 0x1ca40268049004e 0x5600a8d3d0732 0x12bc404817d11d5) (w 0x262012c0010492 0x9401786ed0c02 0xb6458086ec804f 0xa4c38d82470c02))) (q (q (w 0x469e8045004e 0x1f9200ac015000a 0x387a013c5a717b6 0x1464f8bdd090a) (w 0x540118399004e 0x5e2013cd3d000a 0x21cc3ad402f88e6 0x9e0028015004e)) (q (w 0x5401387bb0061 0x34f40228026802b 0x10ec3008bfe8063 0xc434c86e1110e) (w 0x9c0b68d3d002a 0xb467140158002 0x9e002811701a6 0xc600084af0215))))) (q (q (q (q (w 0xb645118b010009 0x12603c801503c2 0x1abc026cde11075 0x1404580490e6a) (w 0x83402840498e52 0x1408c8cb5009f 0x2b4088896d005a 0x1abc215804c80a3)) (q (w 0x1402480510e6a 0xc439480150046 0xc8427c86c28093 0x424042848102b6) (w 0x136257866f095e 0x7e451183c914dd 0x1ca46d48005196a 0x40118049009a))) (q (q (w 0x40154049800a 0x324421e87b48057 0x1456987350d5e 0x12443c802b1446) (w 0x11cc0e840498046 0x742028ce3d0d3a 0x1460288727090a 0x14465a8cfd0499)) (q (w 0x1465a80491446 0x2b446340498046 0x156504817880a3 0x782024c6010091) (w 0x24424982d904f6 0x15c17286b280af 0x20d401188791446 0x15e00a80490fea)))) (q (q (q (w 0x15c34e84510e71 0x1240158bc10046 0x24413e4057800a 0x21e400288e91a2a) (w 0x12401588350046 0x5e400a825700ae 0x1240158bc1106a 0xa742394057800a)) (q (w 0x20d401181791bb6 0x15c0028c9f0092 0x3452024c01504ae 0x202a02bcd0114e2) (w 0x5dc14580b70526 0x1240008249000a 0x12400a80a1002a 0x2cbc00940599446))) (q (q (w 0x1fd40508177016e 0x16400a80010c02 0x412d40138092 0x1cd46d88738802b) (w 0x190a024c0050d3a 0x17ec0174059895e 0x33f470f4061878e 0x169c00283c714e2)) (q (w 0x169c030811c80c7 0x1400080590046 0xd8c53e810a80cb 0x267435d867f04e6) (w 0x1cd439985fb165e 0xe6c0b680650d3a 0x1a62032c00100b2 0x5b41cc806518a2))))))) (q (q (q (q (q (q (w 0x1400080130736 0x19e71486ae80cb 0x142d3806308e6 0x387c5388d0080c7) (w 0x3454033406b800a 0x1caa033c00500d6 0x1e2a035c69d01fe 0x1e643818d7d0006)) (q (w 0x1ac03385390d5e 0x84011800514ba 0x4c1cd816d00ca 0xf1c2ab40038002) (w 0x1403280210006 0x4009839b02da 0xd240bc40038c02 0x1ae000800c80cb))) (q (q (w 0x16ac399406d8026 0x1b4011872900c6 0x4c1cd816d000a 0x18e30080030002) (w 0x1472b80070d55 0x28c395406f8002 0x1be002806f00e3 0x1cd435782990bbd)) (q (w 0x1a644a586d880e7 0x1ca4039820d00de 0x12037c0050732 0x5b4037407394e2) (w 0xc00080130736 0x376a001c60100c6 0x40028e1f09fe 0x21e41cc806b00aa)))) (q (q (q (w 0x4c1cd816d0006 0x19c02440638002 0x4009839b02da 0x15c42e680c08093) (w 0xe6c0b68005014e 0x124033c7150002 0x155c0008013095e 0x20d2024c00300c6)) (q (w 0x18e000839b02da 0xe6c0b680031069 0x1cca037c0130002 0x1d629f86ad0c82) (w 0xe6403a84af00cd 0x1242f685390cae 0x5b4001800500de 0x12600080130736))) (q (q (w 0x12462588890b55 0xe6c0b68003000a 0x34da024c0010026 0x20dc002806f800e) (w 0x5e4000839b02da 0x41cd816d106e 0x1de142872a80eb 0x12441b806d00ea)) (q (w 0xe6c0b680030732 0x387a036c0010026 0x5b441b8005117e 0x1b402a80010736) (w 0x12441b88790046 0x4c1cd816d0006 0x234320406d8002 0x1b42a187310d56))))) (q (q (q (q (w 0xe6c0b68049000a 0x12036c0010026 0x9f2032c00100ca 0x1b6437481630732) (w 0x21e4024883700da 0xe6c0b680050006 0xe69e80010026 0x38a2024cd7d1135)) (q (w 0x16402480731a2a 0x8c2d38601000a 0x14402440598002 0x169c002809114e2) (w 0x180402c8061005e 0x95c00280230b4e 0x4c1cd816d0006 0x14e40bd402f8002))) (q (q (w 0xc0028601005e 0xac341402f8002 0x85c0bc802f0093 0x41cd816d04ae) (w 0x1a3a028c0130006 0x1b3405b86f3025e 0x14fc35687f5165e 0x95c017802b00a2)) (q (w 0x4c1cd816d000a 0x12017c0030002 0xe6c0b6825700ae 0x4c001806b0002) (w 0xbc00283c502f2 0x35045388cc280a3 0x14300825700a2 0xc009839b02da)))) (q (q (q (w 0x6c2028c001005e 0x15e0008005015a 0x3a02cc00300a2 0xbc02c800f9476) (w 0x1cc6a0406180a2 0xbc03086011986 0x4009839b02da 0x7bc57b890480db)) (q (w 0x1443d285a508de 0x1846618059154a 0xc300839b02da 0x1b401780010026) (w 0x34540e98dd680a3 0x14011806b1a6e 0x166009802f00a2 0x20dc00287130f55))) (q (q (w 0x74c57c878680c3 0x1840358023000a 0x5b4017805100b2 0x18600080130736) (w 0x16403087130d55 0xbc0288837000a 0x4009839b02da 0xe6c0b6800304ae)) (q (w 0x1a0c02cc0010026 0x20dc02c870c80c3 0x5b4017805100c2 0x4c00280010736) (w 0xe00980030032 0x140008bdd0095 0x400380048027 0x19742538842800f)))))) (q (q (q (q (q (w 0x4e04b8012805f 0x67c5f2404b8046 0x12e394804a80a3 0x1cb439a801f0e4d) (w 0xc4002804b0dea 0x12b4274802e803f 0x1bb436f87cd099e 0x7c37286d90dd2)) (q (w 0x140400080230062 0x7e000800d000a 0x4a017c4390bf9 0x142009c023106e) (w 0xa7c1b38613040e 0x25401781470546 0x1c9c5ed8bdd02f2 0x4c37a872d0e72))) (q (q (w 0x20dc0028bc10046 0x4e00f86010062 0x1bc4032802f0045 0xc441b801316fe) (w 0x4006801f0c02 0x1a006c0010316 0x29c0f14013812e 0x17a00fc0050002)) (q (w 0xb40198d350842 0x11c0028d01003e 0x7e00084af009a 0x125401f81ed0481) (w 0x1404b801f02f2 0x4010802314ba 0x1cac1178284803f 0x340008021003e)))) (q (q (q (w 0x14000806e803f 0x141e28179012e 0xf14006802300ee 0x7c3948005003e) (w 0xbc630839c805f 0x34002801f078a 0x1462f8dd6803f 0x3400f80051c52)) (q (w 0xbe006801f057e 0x140178d010cad 0x452e801f001a 0x8a017c01f106a) (w 0x1bb439a87a70026 0x375c0bc4013906e 0xf1441b800518be 0x20dc0028071000a))) (q (q (w 0x3400f802f0026 0xe6c0228e9a8027 0x34000801302da 0xe0a00fc6010027) (w 0x14011809717ba 0xa12017c01f001a 0xbc39587270a8a 0x7c41a800d000a)) (q (w 0x4c00084af00ce 0x25c0038276805f 0xbc41b8023057e 0x19200fc01f001a) (w 0x3400f8c61151a 0xec2017c045003f 0x1514012802f18c2 0x4c00f816d0c02))))) (q (q (q (q (w 0x360008005001a 0x10c0a54013824e 0x14046778c59007a 0x8d452e86e90046) (w 0x1804000800d000a 0x4c006806b1b9e 0x8c11a85a7104e 0x4c0028349001a)) (q (w 0x12942bb401f8002 0x13ac3e6857f07d6 0x169c00080050b72 0x1ac6e7865b045a) (w 0x452e86e902c6 0x10e45bf8005046a 0x34011801f1bda 0x4c1a488270026))) (q (q (w 0x400282350b4e 0xa009c00d0046 0xbf4061401f813a 0x21400f805d0516) (w 0xc00082490476 0x360068dcd0026 0xf1c01185a70029 0x4e0068601000a)) (q (w 0x14016803b1351 0x1f9400ac0030002 0x5c35d8bdd0e4e 0x54005401f800a) (w 0x7c21187e317a6 0x28240bc80170d76 0x14fc3968735041a 0x180401180050e66)))) (q (q (q (w 0x2c39480548017 0x1400987330a7e 0x8470f400b801a 0x3451d8005078e) (w 0x3401486010016 0x9d4438400b8c02 0x1a0c0bc8d3f00c6 0x340058005078e)) (q (w 0x2d5c234818c8027 0x4c005800110f6 0xe440889c6802b 0x21ec41f802d007e) (w 0xf4c1e78023106a 0x1cac13183c317a6 0x1ce439a801515f6 0x2c00986f50e5a))) (q (q (w 0x4e0068005078e 0x1dc4682801b126d 0x5e200acbdd0fca 0x5e04b87e5003a) (w 0x63200ac0150009 0x193405383fd046e 0x5403480010d2a 0x25c3f2802d0066)) (q (w 0x2c0028023106a 0x282429f8614802b 0x3400280150e66 0x20d400b40158016) (w 0x28ec00580050046 0xdba00bc00d002a 0x5400b872b08de 0x1c3d540138026))))))))) (q (q (q (q (q (w 0x8c04b8837006a 0x1a0a003c00b0026 0x1ce43988515001a 0x340028c67000e) (w 0x3a003c00b0026 0x2c0098837001a 0x348c0324007800e 0x1c00686d9042e)) (q (w 0x3122005c045000f 0xb640028d07041a 0x400182af048e 0x15143dd80ee801f) (w 0x3c002800102da 0x1e00680070016 0x8d42d3805b024e 0x1400381df0046))) (q (q (w 0xaac0b2400b801a 0x3e0018001039e 0xaac007804102bd 0x8ec27d816d0006) (w 0x373400680050016 0x3e0038bcf0002 0x37b417181c70395 0x373401180030b32)) (q (w 0x40058249000e 0x2c3dd8179001e 0x34002800703be 0x2e06f8002800f) (w 0x4dc006cb8f1cc9 0x3404005813b1a6a 0x1c00186010062 0x3e01b804e8017)))) (q (q (q (w 0x2e024800b0d05 0x8c2d38e2901e5 0x1c001800504ae 0x4dc0d640138016) (w 0x5e1328256802b 0x5c29f80530f61 0x1804015802300ae 0x1c002800b0026)) (q (w 0x4e08c80de8017 0x2e0058003000e 0x29c001809b004d 0x65c00140178002) (w 0x3c33c401b800e 0x170c40c400f8d82 0x6b42f882d9005a 0x388c001800f026e))) (q (q (w 0x31643b1400f800a 0x331400787871ab2 0x141e280070046 0x3e005801b113a) (w 0x227400783070045 0x3e002800b0036 0x34d200bc0b7002d 0x1ca400b8e29001a)) (q (w 0x2c00d8961078a 0x1c007806b000a 0x3466181f8801b 0x141e2800f00d6) (w 0x54001400d8016 0x28ec2d28178801f 0x6c006800b078a 0x1c0068057000a))))) (q (q (w 0x2e00380030026 0x3c00482e9149d 0x1430089ab05b2 0x2600d800b000e) (w 0x46400c80b70021 0x1400d800919f6 0x3140bb4005800e 0x40038005013e)) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h48 h62 h67 h69 h73 h95 h96 h107 h112 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1180 u95 95) u119 119),Z2117,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u73 (R u65 Z452 65) 73),Z1369,(R (R Z2379 u112 112) u126 126),Z3902⟩,⟨(R Z748 u143 143),(R u63 Z1571 63),Z2700,Z4007⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u62 Z2966 62),(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1214,Z2178,Z3496⟩,⟨(R u73 Z550 73),(R u32 Z1411 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3926⟩,⟨(R u48 Z784 48),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4032⟩,⟨Z1027,Z1962,(R u63 Z3031 63),Z4149⟩⟩,⟨⟨Z318,Z1268,(R u48 Z2240 48),Z3641⟩,⟨Z628,(R Z1470 u157 157),(R u98 (R u82 Z2586 82) 98),Z3949⟩,⟨(R (R Z827 u96 96) u112 112),Z1799,(R u63 Z2823 63),Z4055⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R u128 Z3110 128),(R u18 Z1081 18)⟩⟩,⟨⟨Z397,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨Z671,(R u62 (R u32 Z1504 32) 62),(R (R Z2645 u119 119) u123 123),(R Z3970 u107 107)⟩,⟨Z934,Z1850,Z2916,(R Z4103 u107 107)⟩,⟨Z1130,Z2047,(R u62 Z3187 62),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1187 32),(R u34 Z2132 34),Z3319⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3908⟩,⟨Z755,(R u32 Z1617 32),(R Z2721 u181 181),Z4017⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z2989,Z4128⟩⟩,⟨⟨Z288,Z1227,(R Z2191 u171 171),Z3521⟩,⟨(R Z590 u140 140),Z1424,Z2511,Z3933⟩,⟨(R u32 Z789 32),(R u98 Z1740 98),Z2782,(R Z4039 u107 107)⟩,⟨Z1039,Z1974,Z3042,Z4155⟩⟩,⟨⟨Z334,(R u73 Z1277 73),(R (R Z2270 u107 107) u112 112),Z3661⟩,⟨Z638,Z1479,Z2597,Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),Z2859,Z4060⟩,⟨(R u82 Z1103 82),(R u48 Z2019 48),(R Z3121 u123 123),(R u82 Z1103 82)⟩⟩,⟨⟨Z402,(R u82 Z1332 82),Z2329,Z3825⟩,⟨Z713,(R u62 (R u32 Z1516 32) 62),Z2653,Z3975⟩,⟨Z948,Z1867,(R Z2935 u185 185),Z4108⟩,⟨Z1136,(R Z2063 u112 112),(R (R (R u62 Z3201 62) u64 64) u190 190),Z1136⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1196 32),(R u98 Z2151 98),Z3327⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R u63 Z2398 63),Z3914⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R u32 Z1629 32) u64 64) u160 160),Z2732,(R Z4023 u107 107)⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R Z3016 u126 126),Z4141⟩⟩,⟨⟨Z305,Z1248,(R Z2196 u171 171),Z3559⟩,⟨Z613,Z1436,(R (R Z2537 u81 81) u97 97),Z3937⟩,⟨(R u48 Z795 48),Z1763,(R Z2805 u126 126),Z4044⟩,⟨Z1053,(R Z1983 u167 167),Z3085,Z4160⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1290 18),Z2283,Z3697⟩,⟨Z648,(R (R Z1495 u95 95) u125 125),(R Z2620 u179 179),Z3958⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u128 Z2896 128),Z4079⟩,⟨(R u82 Z1113 82),(R u48 Z2026 48),(R u63 (R u62 Z3128 62) 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1345,(R u48 Z2333 48),Z3857⟩,⟨Z719,(R (R Z1552 u96 96) u126 126),Z2678,Z3979⟩,⟨(R (R Z964 u67 67) u81 81),Z1880,Z2948,Z4112⟩,⟨(R Z1153 u151 151),Z2076,(R u63 Z3240 63),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u32 Z1202 32),(R u98 Z2161 98),Z3488⟩,⟨Z532,(R u32 Z1400 32),(R u48 Z2446 48),Z3919⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z4028⟩,⟨Z1021,(R u98 Z1950 98),(R u63 Z3024 63),Z4145⟩⟩,⟨⟨Z314,Z1262,(R u48 Z2229 48),Z3633⟩,⟨Z617,Z1447,(R u34 (R u18 Z2557 18) 34),Z3943⟩,⟨Z805,Z1778,(R u63 Z2815 63),Z4048⟩,⟨(R (R Z1072 u69 69) u81 81),Z1997,(R (R Z3094 u64 64) u188 188),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z380,(R u18 Z1303 18),(R Z2300 u173 173),Z3765⟩,⟨(R u73 Z656 73),Z1500,Z2636,Z3964⟩,⟨(R u82 Z914 82),(R u98 Z1838 98),(R u128 Z2903 128),Z4093⟩,⟨(R u82 Z1120 82),Z2040,(R u63 Z3138 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1363 u155 155),(R u62 (R u48 Z2345 48) 62),Z3896⟩,⟨Z724,(R u63 (R u32 Z1563 32) 63),Z2682,Z3993⟩,⟨(R u18 Z971 18),(R (R Z1900 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),(R Z4118 u107 107)⟩,⟨Z1161,(R u73 Z2097 73),(R u63 Z3244 63),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨(R u73 Z455 73),Z1370,(R (R Z2381 u112 112) u126 126),Z3904⟩,⟨(R Z749 u143 143),(R u63 Z1572 63),Z2701,Z4009⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R u62 Z2971 62),Z4125⟩⟩,⟨⟨(R u1 Z213 1),Z1215,Z2180,Z3498⟩,⟨(R (R Z563 u67 67) u107 107),(R u32 Z1412 32),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3928⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),Z2753,Z4034⟩,⟨Z1032,Z1964,(R u63 Z3035 63),Z4150⟩⟩,⟨⟨Z319,(R u73 Z1271 73),(R u48 Z2242 48),Z3642⟩,⟨Z632,(R Z1471 u157 157),(R u98 (R u82 Z2587 82) 98),(R Z3950 u107 107)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1800 34),(R u63 Z2824 63),Z4057⟩,⟨(R u18 Z1082 18),Z2011,Z3112,(R u18 Z1082 18)⟩⟩,⟨⟨Z399,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨(R Z694 u142 142),(R u62 Z1510 62),(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨Z935,Z1852,Z2927,Z4104⟩,⟨Z1132,Z2053,(R (R (R u62 Z3198 62) u64 64) u190 190),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1190 32),(R u34 Z2135 34),Z3321⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3911⟩,⟨Z761,(R u32 Z1618 32),(R Z2722 u181 181),Z4018⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2994,Z4129⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1234 u96 96),(R Z2192 u171 171),Z3525⟩,⟨Z594,Z1428,Z2512,Z3934⟩,⟨(R u32 Z791 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z4040⟩,⟨Z1044,Z1977,Z3071,Z4156⟩⟩,⟨⟨Z335,(R u73 Z1280 73),(R (R Z2271 u107 107) u112 112),Z3663⟩,⟨(R Z643 u9 9),Z1481,(R Z2615 u179 179),Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1824 u164 164),Z2863,Z4061⟩,⟨(R u82 Z1107 82),(R u48 Z2020 48),(R u63 (R u62 Z3125 62) 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z403,Z1337,(R u48 Z2330 48),Z3848⟩,⟨Z716,Z1532,Z2655,Z3976⟩,⟨Z950,Z1872,(R Z2938 u185 185),Z4109⟩,⟨Z1139,Z2064,(R u63 Z3237 63),Z1139⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u32 Z1197 32),(R u98 Z2154 98),Z3328⟩,⟨Z529,Z1394,(R u63 Z2399 63),Z3915⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2733,Z4024⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),(R Z3017 u126 126),Z4142⟩⟩,⟨⟨Z308,(R Z1256 u9 9),Z2223,Z3560⟩,⟨Z614,Z1440,(R (R Z2538 u81 81) u97 97),Z3938⟩,⟨(R u48 (R u32 Z796 32) 48),Z1764,(R u63 Z2808 63),Z4045⟩,⟨Z1058,(R Z1984 u167 167),Z3087,Z4162⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1297 18),Z2285,Z3703⟩,⟨(R u73 Z650 73),(R (R Z1496 u95 95) u125 125),Z2623,Z3959⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R u128 Z2899 128),(R Z4081 u107 107)⟩,⟨(R u82 Z1114 82),(R u48 Z2028 48),(R u63 Z3135 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1349,(R u62 Z2339 62),Z3866⟩,⟨Z720,(R u63 (R u32 Z1557 32) 63),Z2679,Z3981⟩,⟨(R (R Z966 u67 67) u81 81),Z1881,Z2958,(R Z4114 u107 107)⟩,⟨(R Z1154 u151 151),(R Z2086 u9 9),(R u63 Z3241 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1205,(R u98 Z2163 98),Z3489⟩,⟨(R u73 Z539 73),(R u32 Z1401 32),(R u48 Z2448 48),Z3922⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z4029⟩,⟨Z1023,Z1958,(R u63 Z3025 63),Z4146⟩⟩,⟨⟨Z315,(R u73 Z1264 73),(R u48 Z2230 48),Z3635⟩,⟨Z618,Z1455,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z808,(R (R (R Z1794 u67 67) u97 97) u107 107),(R u63 Z2817 63),Z4051⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u64 64) u188 188),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z383,(R u82 Z1316 82),(R Z2302 u173 173),Z3769⟩,⟨(R u73 Z657 73),(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),(R Z2908 u119 119),Z4095⟩,⟨(R u82 Z1121 82),Z2041,(R u63 Z3139 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1364 u155 155),Z2362,Z3897⟩,⟨Z728,(R u63 Z1566 63),Z2692,(R Z3995 u107 107)⟩,⟨(R u18 Z972 18),(R (R Z1901 u69 69) u97 97),(R Z2963 u125 125),(R Z4119 u107 107)⟩,⟨Z1167,(R u73 Z2100 73),(R u63 Z3245 63),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1182,(R u34 Z2122 34),Z3317⟩,⟨(R u73 Z486 73),Z1375,(R u63 (R u48 Z2385 48) 63),Z3906⟩,⟨(R Z750 u143 143),(R u63 Z1573 63),Z2703,Z4011⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u62 Z2977 62),Z4126⟩⟩,⟨⟨Z262,Z1218,Z2186,Z3503⟩,⟨Z565,(R u32 Z1413 32),Z2488,(R Z3929 u107 107)⟩,⟨(R u48 Z786 48),(R u98 Z1737 98),(R u62 Z2755 62),Z4036⟩,⟨Z1037,Z1965,(R u63 Z3036 63),Z4153⟩⟩,⟨⟨Z320,(R u73 Z1273 73),Z2265,Z3644⟩,⟨Z633,(R Z1473 u157 157),Z2594,Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R u63 Z2826 63),Z4058⟩,⟨(R u18 Z1088 18),(R u48 Z2013 48),(R u128 Z3114 128),(R u18 Z1088 18)⟩⟩,⟨⟨Z400,(R u82 Z1329 82),(R Z2327 u125 125),Z3820⟩,⟨(R Z695 u142 142),(R u62 (R u32 Z1513 32) 62),Z2647,Z3973⟩,⟨Z938,Z1854,(R Z2933 u185 185),Z4106⟩,⟨Z1133,Z2056,(R (R (R u62 Z3199 62) u64 64) u190 190),Z1133⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1191 32),(R u98 Z2145 98),Z3323⟩,⟨Z518,(R Z1391 u123 123),(R u63 Z2394 63),Z3912⟩,⟨(R Z771 u95 95),(R u32 Z1623 32),(R Z2724 u181 181),Z4020⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z2995,Z4130⟩⟩,⟨⟨Z300,Z1235,(R Z2193 u171 171),Z3546⟩,⟨Z598,Z1429,Z2513,Z3935⟩,⟨(R u48 (R u32 Z793 32) 48),Z1746,Z2789,Z4042⟩,⟨Z1046,(R Z1979 u167 167),Z3075,Z4158⟩⟩,⟨⟨Z336,(R Z1283 u81 81),(R (R Z2274 u107 107) u112 112),Z3665⟩,⟨(R u73 Z645 73),Z1490,(R Z2616 u179 179),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2869,Z4062⟩,⟨(R u82 Z1108 82),Z2021,(R u63 (R u62 Z3126 62) 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z404,Z1341,(R u48 Z2331 48),Z3849⟩,⟨Z717,Z1534,Z2656,Z3977⟩,⟨Z952,Z1875,Z2946,Z4110⟩,⟨Z1148,Z2065,(R u63 Z3238 63),Z1148⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1199 32),(R u98 Z2157 98),Z3388⟩,⟨Z530,(R u32 Z1395 32),(R u63 Z2401 63),Z3916⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2736,Z4026⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R u63 Z3019 63),Z4143⟩⟩,⟨⟨Z309,(R Z1259 u9 9),(R u48 Z2224 48),Z3613⟩,⟨Z615,(R Z1442 u96 96),(R (R Z2539 u81 81) u97 97),Z3940⟩,⟨(R u48 (R u32 Z797 32) 48),Z1766,(R u63 Z2811 63),Z4046⟩,⟨Z1064,Z1985,(R (R Z3092 u64 64) u188 188),Z4163⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1299 18),(R Z2297 u173 173),Z3706⟩,⟨(R u73 Z651 73),(R (R Z1497 u95 95) u125 125),Z2624,Z3961⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R u128 Z2900 128),Z4083⟩,⟨(R u82 Z1115 82),(R u48 Z2029 48),(R u63 Z3136 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1350,(R u62 (R u48 Z2341 48) 62),Z3868⟩,⟨Z721,(R u63 (R u32 Z1560 32) 63),Z2680,Z3983⟩,⟨(R (R Z967 u67 67) u81 81),Z1886,(R (R Z2959 u123 123) u125 125),(R Z4116 u107 107)⟩,⟨(R Z1155 u151 151),(R Z2089 u9 9),(R u63 Z3242 63),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1211,Z2166,Z3491⟩,⟨(R u73 Z541 73),Z1404,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3923⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z4030⟩,⟨Z1025,Z1959,(R u63 Z3029 63),Z4147⟩⟩,⟨⟨Z316,Z1265,Z2233,Z3637⟩,⟨Z621,Z1456,(R u98 (R u82 Z2577 82) 98),Z3945⟩,⟨Z814,(R (R (R Z1796 u67 67) u97 97) u107 107),(R u63 Z2820 63),Z4053⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),(R u128 Z3108 128),Z1076⟩⟩,⟨⟨Z384,(R u82 Z1319 82),Z2307,Z3773⟩,⟨Z660,(R u32 Z1502 32),(R (R Z2642 u119 119) u123 123),Z3967⟩,⟨Z917,(R u98 Z1840 98),Z2912,Z4097⟩,⟨Z1126,Z2043,(R u63 Z3140 63),Z1126⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1366 u155 155),Z2364,Z3900⟩,⟨Z735,(R u63 Z1568 63),Z2697,Z3997⟩,⟨(R u18 Z973 18),(R (R Z1903 u69 69) u97 97),(R (R Z2964 u123 123) u125 125),(R Z4120 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u73 Z2109 73),(R u63 Z3246 63),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1184 32),(R u34 Z2128 34),Z3318⟩,⟨Z497,(R Z1388 u95 95),(R u63 (R u48 Z2388 48) 63),(R Z3907 u107 107)⟩,⟨Z752,(R u32 Z1607 32),Z2706,Z4013⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R u62 Z2978 62),Z4127⟩⟩,⟨⟨Z287,Z1224,Z2190,Z3517⟩,⟨(R Z588 u140 140),Z1423,Z2499,Z3930⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1739 98),(R u62 Z2762 62),Z4038⟩,⟨Z1038,Z1968,(R u63 Z3037 63),Z4154⟩⟩,⟨⟨Z321,Z1274,Z2269,Z3651⟩,⟨Z634,Z1478,Z2595,Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),Z2829,Z4059⟩,⟨(R u18 Z1089 18),(R u48 Z2016 48),(R u128 Z3115 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z401,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z711,(R u62 (R u32 Z1515 32) 62),Z2652,Z3974⟩,⟨Z941,Z1866,(R Z2934 u185 185),Z4107⟩,⟨Z1135,(R Z2059 u112 112),(R (R (R u62 Z3200 62) u64 64) u190 190),Z1135⟩⟩⟩,⟨⟨⟨Z184,Z1192,(R u98 Z2148 98),Z3325⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),(R u63 Z2396 63),Z3913⟩,⟨(R Z772 u111 111),(R (R (R u32 Z1628 32) u64 64) u160 160),(R Z2726 u181 181),Z4022⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z3001,Z4131⟩⟩,⟨⟨Z302,Z1242,(R Z2195 u171 171),Z3553⟩,⟨Z612,Z1430,Z2525,Z3936⟩,⟨(R u32 Z794 32),Z1751,(R Z2804 u126 126),Z4043⟩,⟨Z1051,(R Z1982 u167 167),Z3081,Z4159⟩⟩,⟨⟨Z346,Z1288,Z2276,Z3670⟩,⟨Z647,(R Z1494 u95 95),(R Z2619 u179 179),Z3957⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2875,Z4063⟩,⟨(R u82 Z1109 82),(R u48 Z2025 48),(R u63 (R u62 Z3127 62) 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z405,Z1344,(R u62 (R u48 Z2332 48) 62),Z3854⟩,⟨Z718,(R (R Z1548 u96 96) u126 126),Z2670,Z3978⟩,⟨Z961,Z1877,Z2947,Z4111⟩,⟨(R Z1151 u151 151),Z2067,(R u63 Z3239 63),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1200 32),(R u98 Z2160 98),Z3445⟩,⟨Z531,(R u32 Z1399 32),(R u63 Z2402 63),Z3918⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2745,Z4027⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R u63 Z3023 63),Z4144⟩⟩,⟨⟨Z310,(R Z1260 u9 9),(R u48 Z2228 48),Z3632⟩,⟨Z616,(R Z1446 u96 96),(R u34 (R u18 Z2551 18) 34),Z3941⟩,⟨Z804,Z1769,(R u63 Z2814 63),Z4047⟩,⟨(R (R Z1070 u69 69) u81 81),Z1988,(R (R Z3093 u64 64) u188 188),Z4165⟩⟩,⟨⟨Z353,(R u18 Z1302 18),(R Z2299 u173 173),Z3756⟩,⟨Z654,(R (R Z1499 u95 95) u125 125),Z2630,Z3963⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R u128 Z2902 128),Z4091⟩,⟨(R u82 Z1119 82),(R u48 Z2031 48),(R u63 Z3137 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1356,(R u62 (R u48 Z2343 48) 62),Z3895⟩,⟨Z722,(R u63 (R u32 Z1562 32) 63),Z2681,Z3985⟩,⟨Z970,Z1892,(R (R Z2960 u123 123) u125 125),(R Z4117 u107 107)⟩,⟨Z1156,Z2096,(R u63 Z3243 63),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1212,Z2174,Z3495⟩,⟨Z544,(R u32 Z1407 32),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3924⟩,⟨(R u32 Z783 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z4031⟩,⟨Z1026,Z1961,(R u63 Z3030 63),Z4148⟩⟩,⟨⟨Z317,(R u73 Z1267 73),(R u48 Z2235 48),Z3639⟩,⟨Z622,(R Z1469 u157 157),(R u98 (R u82 Z2583 82) 98),Z3947⟩,⟨(R (R Z826 u96 96) u112 112),(R (R (R Z1798 u67 67) u97 97) u107 107),(R u63 Z2821 63),(R Z4054 u107 107)⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R u128 Z3109 128),(R u18 Z1077 18)⟩⟩,⟨⟨Z385,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3774⟩,⟨(R u73 Z663 73),(R u32 Z1503 32),(R Z2643 u119 119),Z3969⟩,⟨Z922,(R u98 Z1841 98),Z2914,Z4099⟩,⟨Z1129,Z2044,(R u62 Z3184 62),Z1129⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1367 u155 155),(R (R Z2376 u112 112) u126 126),Z3901⟩,⟨(R Z747 u143 143),(R u63 Z1569 63),Z2699,Z4005⟩,⟨(R u18 Z981 18),Z1905,Z2965,(R Z4121 u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2111 u97 97) u107 107),(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
