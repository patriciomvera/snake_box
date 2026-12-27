import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 68723839311925) (lf 62129722712141) (lf 138548935098396)) (node (lf 954862087519248530) (lf 14564335817) (lf 991319) (lf 12483084346)) (node (lf 105563922071696) (lf 14832804051) (lf 3260709) (lf 835685)) (node (lf 15973343398) (lf 68725718605853) (lf 3457393) (lf 15973343398))) (node (node (lf 84122371432583) (lf 139101174472861) (lf 9298240007367613317292) (lf 835619)) (node (lf 48929945346069) (lf 1053954476615417994) (lf 16712106216) (lf 136352327729216)) (node (lf 1876137) (lf 122609976631447) (lf 3473729) (lf 133056611369066)) (node (lf 133603213598867) (lf 14967070935) (lf 3506557) (lf 133603213598867))) (node (node (lf 95118293082253) (lf 581699) (lf 7852679251) (lf 14362722390)) (node (lf 6107389979) (lf 15906480269) (lf 139104060407996) (lf 16241942642)) (node (lf 15637749927) (lf 66526963769369) (lf 3539279) (lf 15637749927)) (node (lf 3691405335) (lf 7047274595) (lf 16644178040) (lf 3691405335))) (node (node (lf 5570453523) (lf 1876173) (lf 112434528969722038816768052) (lf 12214599734)) (node (lf 121508719730843) (lf 102158438002440724053245970) (lf 3277079) (lf 14630559834)) (node (lf 8633913990596238000266) (lf 122610379350227) (lf 3490145) (lf 8633913990596238000266)) (node (lf 1414162721943142426) (lf 1925227) (lf 138548666662936) (lf 1414162721943142426)))) (node (node (node (lf 1597575) (lf 106115557187757) (lf 110016824868412175078228012) (lf 12482723875)) (node (lf 5838675991) (lf 14564270217) (lf 942135) (lf 136351925076026)) (node (lf 417827) (lf 16443482325) (lf 3309867) (lf 16241279077)) (node (lf 1466419) (lf 139103053766869) (lf 3178869) (lf 1466419))) (node (node (lf 10403029131) (lf 9298023808194401697964) (lf 131957436268718) (lf 16107044899)) (node (lf 119307817394327) (lf 7315529805) (lf 1711436585663037532) (lf 14630469699)) (node (lf 1026919682631073954) (lf 999917878962176150) (lf 3178821) (lf 136355548954736)) (node (lf 3825639475) (lf 193520556802136) (lf 1425552) (lf 3825639475))) (node (node (lf 918828892453707914) (lf 1630403) (lf 63228563054643) (lf 1425510)) (node (lf 102814874558603) (lf 6510223437) (lf 3162371) (lf 16913031292)) (node (lf 58827831877675) (lf 136903762043081) (lf 3359063) (lf 58827831877675)) (node (lf 12282282134) (lf 1908841) (lf 100065759117336) (lf 12282282134))) (node (node (lf 10403111059) (lf 5839069255) (lf 136905641320629) (lf 128655075131446)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3375389) (lf 131956025983066)) (node (lf 7315267629) (lf 122610245066955) (lf 3211625) (lf 7315267629)) (node (lf 103366643826858) (lf 1630362445917274154) (lf 102265050841116) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 139104127639757) (lf 1597603)) (node (lf 100615582834823) (lf 7181279307) (lf 13798705061769037660214) (lf 117660629778496)) (node (lf 1859747) (lf 5973401683) (lf 3359035) (lf 16912449637)) (node (lf 102816619602099) (lf 139103053766813) (lf 3342711) (lf 102816619602099))) (node (node (lf 13624369291) (lf 175926223011896) (lf 1657386792259289136) (lf 16643981347)) (node (lf 972865490711117960) (lf 14832738507) (lf 14020088509751603462204) (lf 1876163)) (node (lf 100616656707719) (lf 1777753) (lf 3342661) (lf 138555109113976)) (node (lf 12148170901) (lf 1089996469384528034) (lf 1179715) (lf 12148170901))) (node (node (lf 114359947894920) (lf 11953940565911115726914) (lf 134156727894226) (lf 16644423800)) (node (lf 120409073868939) (lf 62128917192777) (lf 3293443) (lf 15369683030)) (node (lf 96218878664843) (lf 136903761928345) (lf 3473755) (lf 96218878664843)) (node (lf 35737953542169) (lf 66528037642313) (lf 117657945423896) (lf 35737953542169))) (node (node (lf 14161240211) (lf 109964519030918) (lf 139104933028021) (lf 138550679928886)) (node (lf 221207) (lf 8043744303020015894674) (lf 3359007) (lf 827488)) (node (lf 15906218155) (lf 999920078253801626) (lf 3457387) (lf 15906218155)) (node (lf 1548349) (lf 130307900334251) (lf 117658213859356) (lf 1548349)))) (node (node (node (lf 13355786375) (lf 106115557138589) (lf 139104396091565) (lf 14631067738)) (node (lf 118209782145159) (lf 120410282221707) (lf 8120901689) (lf 12885737536)) (node (lf 1384611) (lf 122610110882003) (lf 3326269) (lf 16241279078)) (node (lf 133602810945683) (lf 995415378645057692) (lf 3219847) (lf 133602810945683))) (node (node (lf 95117487743115) (lf 12953551008) (lf 132507124990160) (lf 12215238710)) (node (lf 32437539397651) (lf 15906513101) (lf 139104127525053) (lf 15705071722)) (node (lf 819747502366670982) (lf 53332287348761) (lf 3359055) (lf 819747502366670982)) (node (lf 16443154581) (lf 1876195) (lf 1179750) (lf 16443154581))) (node (node (lf 3422740499) (lf 1679561) (lf 133605831098546) (lf 12214362166)) (node (lf 981886983818403978) (lf 114912656949392) (lf 3514795) (lf 133055269191766)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3375457) (lf 102816082649227)) (node (lf 33539064422427) (lf 132506789159081) (lf 10201382936) (lf 33539064422427))) (node (node (lf 29139004497941) (lf 14027399367) (lf 9298262528114529304756) (lf 117660227125306)) (node (lf 106113677893777) (lf 7852433491) (lf 3490079) (lf 16107044960)) (node (lf 131403384971431) (lf 53332555817037) (lf 3309933) (lf 131403384971431)) (node (lf 68723839311931) (lf 1071986469458493610) (lf 128653330300956) (lf 68723839311931))))) (node (node (node (node (lf 1138823) (lf 68723839311901) (lf 68726792478797) (lf 1425571)) (node (lf 1237015) (lf 15638077641) (lf 991287) (lf 128655343566906)) (node (lf 105563922038928) (lf 16443416787) (lf 3326245) (lf 1876070)) (node (lf 130853629149350) (lf 68725987057749) (lf 3482023) (lf 130853629149350))) (node (node (lf 110511187370119) (lf 139100905971869) (lf 16175194347) (lf 1335398)) (node (lf 48932092846103) (lf 1679437) (lf 16712106200) (lf 138551351017536)) (node (lf 1482925) (lf 118211661586583) (lf 3506497) (lf 136355146301546)) (node (lf 6863008549520194945170) (lf 14967062742) (lf 3539325) (lf 6863008549520194945170))) (node (node (lf 112710479126669) (lf 614467) (lf 64329148424243) (lf 14631157850)) (node (lf 10404369013426366930962) (lf 614471) (lf 1139544861982818492) (lf 16643981379)) (node (lf 15637749897) (lf 103972048106303450790821912) (lf 3162451) (lf 15637749897)) (node (lf 100617327796375) (lf 7047274567) (lf 16912613500) (lf 100617327796375))) (node (node (lf 82814444134824463330082835) (lf 1876181) (lf 112434676543674628493180980) (lf 12214640694)) (node (lf 121508719763613) (lf 120410953392339) (lf 3424537) (lf 15369715802)) (node (lf 1417261) (lf 122610379350219) (lf 3514795) (lf 1417261)) (node (lf 103916399648939) (lf 59930564976683) (lf 10940022812) (lf 103916399648939)))) (node (node (node (lf 1204363) (lf 106115557187741) (lf 139104396091627) (lf 12483584058)) (node (lf 10256777044238889312274) (lf 15638012041) (lf 843863) (lf 138550948364346)) (node (lf 1368227) (lf 14832803989) (lf 3162419) (lf 16242221170)) (node (lf 63225475784723) (lf 121510733455517) (lf 3309941) (lf 63225475784723))) (node (node (lf 11476770955) (lf 9298010295745849426076) (lf 1974385) (lf 16107462768)) (node (lf 720660063086346376) (lf 5436448781) (lf 1711436585663037500) (lf 14631329882)) (node (lf 1324087979945549858) (lf 972895731106496662) (lf 3195205) (lf 138554572243056)) (node (lf 7852171315) (lf 193520556802128) (lf 12214992950) (lf 7852171315))) (node (node (lf 87970662154376) (lf 1663171) (lf 134706483716275) (lf 15704899690)) (node (lf 120407060603019) (lf 6510223433) (lf 3187075) (lf 119861129461846)) (node (lf 1342104577746755618) (lf 119311441666201) (lf 3211609) (lf 1342104577746755618)) (node (lf 100617260679318) (lf 66528037642343) (lf 102264782405656) (lf 100617260679318))) (node (node (lf 12013723795) (lf 6912811079) (lf 139104664576213) (lf 131953610063926)) (node (lf 8117414157133615939724) (lf 120410953375891) (lf 3391773) (lf 133055537627226)) (node (lf 7315365933) (lf 122610245066907) (lf 3342697) (lf 7315365933)) (node (lf 103366643826842) (lf 1630361895557480490) (lf 105563585773596) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 103916399599773) (lf 139104127639725) (lf 14362001443)) (node (lf 118207768879239) (lf 7181393995) (lf 2039929) (lf 119859653066816)) (node (lf 368675) (lf 5973401623) (lf 3391803) (lf 16913309820)) (node (lf 100617462112403) (lf 139103053717661) (lf 3424633) (lf 100617462112403))) (node (node (lf 13624500363) (lf 175926223011888) (lf 132507057856721) (lf 16644333688)) (node (lf 1269787) (lf 15906480331) (lf 139104664527069) (lf 835651)) (node (lf 100617059360903) (lf 53332287348821) (lf 3162439) (lf 100617059360903)) (node (lf 16443154611) (lf 860261) (lf 14362476630) (lf 16443154611))) (node (node (lf 1204243) (lf 1646787) (lf 134156727894194) (lf 16912859260)) (node (lf 837755303000948874) (lf 132505178579089) (lf 3326211) (lf 14362132566)) (node (lf 129204361732267) (lf 977398781112287384) (lf 3490139) (lf 129204361732267)) (node (lf 35737953443865) (lf 108807751456828358694338600) (lf 119856968712216) (lf 35737953443865))) (node (node (lf 14161436819) (lf 1646665) (lf 136905641074869) (lf 105565599039546)) (node (lf 19193348118) (lf 8929206032956583854226) (lf 3408159) (lf 1876064)) (node (lf 12684992653) (lf 999919527894007962) (lf 3506539) (lf 12684992653)) (node (lf 35738222026805) (lf 131407411962027) (lf 119857237147676) (lf 35738222026805)))) (node (node (node (lf 11208417415) (lf 139101174472885) (lf 132507057627309) (lf 786467)) (node (lf 819738705199775878) (lf 129206375243915) (lf 13872496542763149099064) (lf 128655746220096)) (node (lf 1417379) (lf 119311441748167) (lf 3350935) (lf 16643981414)) (node (lf 102816619585683) (lf 1135028616763703452) (lf 3375485) (lf 102816619585683))) (node (node (lf 112709673787531) (lf 12953551008) (lf 132507124957392) (lf 12483674170)) (node (lf 50031738724379) (lf 14027432077) (lf 139104597410012) (lf 16107044931)) (node (lf 1384489) (lf 66526426882073) (lf 3408207) (lf 1384489)) (node (lf 1098981675319574676) (lf 1908965) (lf 15704653930) (lf 1098981675319574676))) (node (node (lf 5570224147) (lf 1745097) (lf 2007157) (lf 13087719478)) (node (lf 981886983751221386) (lf 1728595) (lf 3547567) (lf 136353804124246)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3408225) (lf 129205167055019)) (node (lf 1414163272303001642) (lf 136904835670185) (lf 131951596797976) (lf 1414163272303001642))) (node (node (lf 46731190542357) (lf 14564270279) (lf 9298276040562678857908) (lf 119859250413626)) (node (lf 106113677861009) (lf 7852466261) (lf 3522847) (lf 16241279072)) (node (lf 11745444006) (lf 68725987057755) (lf 3285391) (lf 11745444006)) (node (lf 68723570860085) (lf 1071985919098699946) (lf 131951865233436) (lf 68723570860085))))) (node (node (node (node (lf 1204359) (lf 95509714816837451367415836) (lf 68726792478765) (lf 12214255651)) (node (lf 1677910035) (lf 14027399305) (lf 942183) (lf 131953878499386)) (node (lf 319523) (lf 14832836821) (lf 3309863) (lf 16107044965)) (node (lf 62126769446957) (lf 68725987057741) (lf 3506545) (lf 62126769446957))) (node (node (lf 92919001391241) (lf 139100905906333) (lf 16175194287) (lf 15704342563)) (node (lf 31337759285257) (lf 6241755211) (lf 16712007896) (lf 14362001475)) (node (lf 1876141) (lf 122609976533143) (lf 3522881) (lf 138554169589866)) (node (lf 8929061900174174208146) (lf 53332555800657) (lf 3383707) (lf 8929061900174174208146))) (node (node (lf 112711552966797) (lf 680003) (lf 7718330451) (lf 1425504)) (node (lf 102814874558611) (lf 183623811153990) (lf 1958111) (lf 16644595832)) (node (lf 127554691580040) (lf 136903762043093) (lf 3277139) (lf 127554691580040)) (node (lf 12282380454) (lf 6913024071) (lf 85772107743256) (lf 12282380454))) (node (node (lf 12013707411) (lf 1026937276964864194) (lf 139104933028083) (lf 15369420854)) (node (lf 121508719730837) (lf 133605092925651) (lf 3522841) (lf 14630568026)) (node (lf 3288703019) (lf 122610379350171) (lf 3539297) (lf 3288703019)) (node (lf 103916399648923) (lf 58830516477995) (lf 11678220316) (lf 103916399648923)))) (node (node (node (lf 1335435) (lf 139101174472891) (lf 132507057873101) (lf 12886237248)) (node (lf 100615582834835) (lf 1663051) (lf 843831) (lf 12885450816)) (node (lf 1400995) (lf 16443416725) (lf 3277107) (lf 16643981413)) (node (lf 63225878437907) (lf 139103053766861) (lf 3342709) (lf 63225878437907))) (node (node (lf 13624254603) (lf 9298023808193998979228) (lf 1657386792527921232) (lf 16241279011)) (node (lf 972861642219094152) (lf 7315628109) (lf 1711436585662906428) (lf 786499)) (node (lf 100617059377319) (lf 999917878962077846) (lf 3227973) (lf 136355683172466)) (node (lf 7852204085) (lf 193520556769360) (lf 12483428410) (lf 7852204085))) (node (node (lf 114358941221000) (lf 1728707) (lf 134706483585203) (lf 16107552880)) (node (lf 120409073885339) (lf 7583965257) (lf 3227907) (lf 14362083414)) (node (lf 1342130966025822242) (lf 136903762043033) (lf 3359067) (lf 1342130966025822242)) (node (lf 35737953558553) (lf 62129454243913) (lf 105563317338136) (lf 35737953558553))) (node (node (lf 14161207443) (lf 12027736550504451858498) (lf 139104664576181) (lf 133053121708086)) (node (lf 8117414155484147122316) (lf 133605092909203) (lf 3490077) (lf 136354072559706)) (node (lf 12684992683) (lf 999920078253867210) (lf 3359083) (lf 12684992683)) (node (lf 103366643761306) (lf 131407546245347) (lf 10469531676) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 139100906021037) (lf 130307900154029) (lf 14362632278)) (node (lf 118209782161559) (lf 12175328519691929477186) (lf 8121131097) (lf 12885688384)) (node (lf 368681) (lf 5839151127) (lf 3506491) (lf 15704342630)) (node (lf 133602945179827) (lf 139103053652125) (lf 3449251) (lf 133602945179827))) (node (node (lf 909820593553113227) (lf 175926222979120) (lf 1085498367919587536) (lf 16912449571)) (node (lf 3959660571) (lf 13758980237) (lf 139104664527037) (lf 1597542)) (node (lf 819750800968704162) (lf 53332287348809) (lf 3375433) (lf 819750800968704162)) (node (lf 12685058197) (lf 893029) (lf 14630912090) (lf 12685058197))) (node (node (lf 1543675923) (lf 1679555) (lf 134156727763122) (lf 102266795671606)) (node (lf 981870491076804746) (lf 132505178546321) (lf 3350935) (lf 128657222615126)) (node (lf 102815948431499) (lf 1117012018828214424) (lf 3539291) (lf 102815948431499)) (node (lf 66524816023577) (lf 136905372803273) (lf 10201333784) (lf 66524816023577))) (node (node (lf 1220629) (lf 5973352521) (lf 9298276040563618513076) (lf 12482797626)) (node (lf 88521223381137) (lf 1744981) (lf 3440927) (lf 835680)) (node (lf 15906349229) (lf 1810525) (lf 3178861) (lf 15906349229)) (node (lf 35738222026797) (lf 1071986469458690250) (lf 10469769244) (lf 35738222026797)))) (node (node (node (lf 13355901063) (lf 106115557073053) (lf 8855504637150434525356) (lf 1335392)) (node (lf 963853893275631750) (lf 129207314768011) (lf 136905641238745) (lf 131954281152576)) (node (lf 1417385) (lf 119311441748119) (lf 3375425) (lf 16912449638)) (node (lf 133603213631667) (lf 1135028616763637916) (lf 3391869) (lf 133603213631667))) (node (node (lf 95118293049483) (lf 1581216) (lf 132506990739664) (lf 1425475)) (node (lf 3959644179) (lf 15906611405) (lf 139104597409980) (lf 16107724912)) (node (lf 3825606697) (lf 53332287332377) (lf 3457359) (lf 3825606697)) (node (lf 1499191) (lf 1941733) (lf 16107307120) (lf 1499191))) (node (node (lf 3422773267) (lf 1876169) (lf 68727597867123) (lf 117659958689846)) (node (lf 10478164998020038606868) (lf 63228026200147) (lf 3383707) (lf 138552827412566)) (node (lf 129204361715851) (lf 1558296054712582170) (lf 3440993) (lf 129204361715851)) (node (lf 1414163272303001626) (lf 1080992018976014504) (lf 133051108442136) (lf 1414163272303001626))) (node (node (lf 86321931657363) (lf 15638012103) (lf 991347) (lf 12483035194)) (node (lf 88521156264080) (lf 7852433429) (lf 3178789) (lf 16643981408)) (node (lf 130853629149350) (lf 53332555816989) (lf 3375473) (lf 130853629149350)) (node (lf 68723570860077) (lf 1941613) (lf 133051376877596) (lf 68723570860077))))) (node (node (node (node (lf 1335431) (lf 106115557187765) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 3691192343) (lf 15638143177) (lf 942167) (lf 133053390143546)) (node (lf 352291) (lf 16443449557) (lf 3244331) (lf 16108003440)) (node (lf 62126769446953) (lf 68725987057693) (lf 3539313) (lf 62126769446953))) (node (node (lf 900812294652502150) (lf 7084401006900703232156) (lf 16040943791) (lf 15704809578)) (node (lf 10330573028832560988180) (lf 6241787981) (lf 2072701) (lf 14362894422)) (node (lf 1876149) (lf 999917878962176198) (lf 3547567) (lf 133057014022256)) (node (lf 1482805) (lf 1585320401323098192) (lf 10201727000) (lf 1482805))) (node (node (lf 918828891648401546) (lf 811075) (lf 7718199347) (lf 1876142)) (node (lf 120407060603027) (lf 1712209) (lf 1949918) (lf 16912449603)) (node (lf 1400875) (lf 119311441764505) (lf 3342675) (lf 1400875)) (node (lf 12282380438) (lf 13208337187768711561254) (lf 10939990040) (lf 12282380438))) (node (node (lf 14161191059) (lf 1630279) (lf 136905641320661) (lf 12214648886)) (node (lf 8117288054694580748428) (lf 133605361361107) (lf 3244315) (lf 128657491050586)) (node (lf 4094009387) (lf 121510733373595) (lf 3359079) (lf 4094009387)) (node (lf 102816351084699) (lf 1630362445917470794) (lf 100066027552796) (lf 102816351084699)))) (node (node (node (lf 1597579) (lf 103916399665309) (lf 132507057873069) (lf 1335363)) (node (lf 118207768879251) (lf 6107537483) (lf 712759) (lf 13087801408)) (node (lf 1466531) (lf 1761367) (lf 3326259) (lf 16644874360)) (node (lf 92487031301390908245950482) (lf 121510733389981) (lf 3252619) (lf 92487031301390908245950482))) (node (node (lf 11476885643) (lf 1581121) (lf 1657386792527724592) (lf 16241680498)) (node (lf 972865490711134344) (lf 14027432139) (lf 1711436585126035516) (lf 1597536)) (node (lf 96218610196615) (lf 999917328870719638) (lf 3293509) (lf 138554706460786)) (node (lf 12685058227) (lf 1053967672365564066) (lf 12886081600) (lf 12685058227))) (node (node (lf 114359947894924) (lf 1859779) (lf 133605898215603) (lf 16241770610)) (node (lf 120409073868947) (lf 7584096337) (lf 3260675) (lf 14362124374)) (node (lf 102816082665643) (lf 136903762026649) (lf 3391835) (lf 102816082665643)) (node (lf 66524816023607) (lf 62129454243881) (lf 13087473688) (lf 66524816023607))) (node (node (lf 12013756563) (lf 118210990497927) (lf 139104933028053) (lf 136351656640566)) (node (lf 8117414157133615890572) (lf 133605361344659) (lf 3522845) (lf 138553095848026)) (node (lf 11611234445) (lf 999920078253867162) (lf 3391851) (lf 11611234445)) (node (lf 102816283967642) (lf 130307900334283) (lf 13087506460) (lf 102816283967642)))) (node (node (node (lf 11208302727) (lf 139100906021021) (lf 139104396091597) (lf 14630469667)) (node (lf 118209782145171) (lf 129207314784459) (lf 8121131065) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 12617969311018801217558) (lf 3522875) (lf 16107044966)) (node (lf 133603213615283) (lf 1135028616763703500) (lf 3187075) (lf 133603213615283))) (node (node (lf 86321394720907) (lf 1581244) (lf 132507124990184) (lf 16912769148)) (node (lf 6107144219) (lf 14832771277) (lf 139104664395965) (lf 15704342595)) (node (lf 783718705347707014) (lf 66526963769431) (lf 3162443) (lf 783718705347707014)) (node (lf 16443220149) (lf 958565) (lf 1179744) (lf 16443220149))) (node (node (lf 1812111379) (lf 1745091) (lf 1099011914909499570) (lf 105565330604086)) (node (lf 981886983818403986) (lf 131955422757064) (lf 3482023) (lf 131955757547606)) (node (lf 129204227498123) (lf 1794139) (lf 3318163) (lf 129204227498123)) (node (lf 1531963) (lf 136905372803241) (lf 15369175064) (lf 1531963))) (node (node (lf 29138736029715) (lf 99135754527527676485877768) (lf 9150688575524852891828) (lf 13087752250)) (node (lf 106113677893785) (lf 5973385299) (lf 3473695) (lf 15704342624)) (node (lf 15906218125) (lf 53332555817045) (lf 3244397) (lf 15906218125)) (node (lf 35738222026781) (lf 1071986469458690218) (lf 10469818396) (lf 35738222026781)))) (node (node (node (lf 13356032135) (lf 139101174472877) (lf 9298226494919463764140) (lf 1876131)) (node (lf 1253401) (lf 981896882577490058) (lf 136905574121688) (lf 133053792796736)) (node (lf 1482921) (lf 122610110881943) (lf 3408193) (lf 131957099724906)) (node (lf 133602945163411) (lf 1135028616360984732) (lf 3416479) (lf 133602945163411))) (node (node (lf 112710479093899) (lf 1597507) (lf 1990771) (lf 1597614)) (node (lf 6107127827) (lf 14832738445) (lf 139104597278908) (lf 16241279043)) (node (lf 11342766217) (lf 53332287234073) (lf 3490127) (lf 11342766217)) (node (lf 3825655859) (lf 2007269) (lf 16241524850) (lf 3825655859))) (node (node (lf 5570256915) (lf 1745101) (lf 68727329415221) (lf 119858981978166)) (node (lf 10478164998020038606860) (lf 63228026183699) (lf 3424531) (lf 14630518874)) (node (lf 129205167022219) (lf 1558295504352788506) (lf 3473761) (lf 129205167022219)) (node (lf 1414163272302936090) (lf 1117020815994978472) (lf 136349643374616) (lf 1414163272302936090))) (node (node (lf 954862087250813074) (lf 13490512009) (lf 991335) (lf 15369453626)) (node (lf 105563922071704) (lf 14564368595) (lf 3227941) (lf 16912449632)) (node (lf 15973343402) (lf 68725718605909) (lf 3408241) (lf 15973343402)) (node (lf 68723570860061) (lf 68727060930667) (lf 136349911810076) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1022399c2e9064d 0xb3c1624735876a 0x1ce639486fd0e6f 0x159a39dc28104c9) (w 0x169427845678b4a 0x3cc39fc51d0e7b 0x1d0e1a085d88e83 0x1ca437c83410bb5)) (q (w 0x1d1606080f28bb7 0x14923a3c6ed0d12 0x1d0c37a452589b6 0x16542c947438e36) (w 0x1d26060867c8b27 0x15621a5c34b04c9 0x1694288474b8e7a 0xdb23a7c5590e9b))) (q (q (w 0xabc39d475185d2 0x1d562d2857c8ea7 0x15da27dc4db09f5 0x944204852d0b1e) (w 0x14b60ad81828813 0x2443abc1330391 0x1d6e04181c68eb3 0x1d76125824f07e9)) (q (w 0x1d7e23f84810da5 0x1d7c38d848b0db5 0x11fc24186668ec3 0x19bc246871a8ec7) (w 0x68400a47638ec6 0x11fc3724765821e 0x13f42cb850a8ecf 0x9a27ec117031e)))) (q (q (q (w 0xa04196450b802e 0x9e4138476984f2 0x1db60a9817e8ed7 0x12923b7c40b0869) (w 0x119422a4771869a 0x1dd620583f48ee7 0x1dde2ce859f0ab5 0xf5424f47798756)) (q (w 0x1a9c30a80148ef7 0x1dfe2b185608efb 0x160c29e47818a46 0x14fe2b1853e8a7b) (w 0x147a3c1c74b0755 0x15323c2c59d0b3e 0x1e262ac87878b4a 0x144a3c5c4d90a29))) (q (q (w 0x1e3627985138b3e 0x523c5c78b0aa5 0x166a30cc6ab0c32 0x1b2400a478f8f0e) (w 0x183400a46c98c6e 0x1abc00a460d8d1e 0x182c00a461d8c3a 0x1354298460b8cee)) (q (w 0xd2a3c8c50304a2 0x1e041194347868e 0x36400580d68697 0x3c00980d281af) (w 0x99430f801481b3 0x92c126836c8c3f 0x1e560c481dc8f27 0x1e5e1de83bf0975))))) (q (q (q (q (w 0x13c22a4c5a50a91 0x181c00a44f18eaa 0x5440bf46078cb6 0x1e6e1c682648f33) (w 0x16722a4c5490ab1 0x136427c479d8b3e 0x13e61a684a289b3 0x1bf23cfc1410251)) (q (w 0x1e863308695039e 0x185636886150251 0x12f23d1c52904a1 0x4a23d2c3bd077e) (w 0x140a31bc7130c6e 0x128a26ac11709aa 0x82411b450388ca 0xefc234879e8413))) (q (q (w 0x1e7e08584a3094a 0x1e9e0f5802f03d1 0x1ea6124824d065d 0x1a823d5c15b07f1) (w 0x114a3d6c6570906 0x169429c47af88ca 0x153a3d9c5590f63 0x119424f47b58b3e)) (q (w 0xc2c07280808f6f 0x6bc0e240e5836a 0xc2e06b8034836b 0x1ee60fc81f70c01) (w 0x1eee34081f70bed 0x1ef62fe81f70d0d 0x1efe301863f0029 0x11423e0c1b10101)))) (q (q (q (w 0x4da3e1c3b9077e 0xa0c1ef41378216 0x6023e2c439086e 0x121436c47c7825a) (w 0x2d42fb47c98916 0x6440f447cb8d02 0xefc25047cd840e 0xa1c21d47cf8776)) (q (w 0x135c2c047d18502 0x1bfc1c086de8fa7 0x5d41fc47d58bea 0xae421047d782da) (w 0x16942b647d9877a 0x1f763c282308fb7 0x132220fc3bd083d 0x132400047df8b2e))) (q (q (w 0x15b41f444c98996 0x42c09a44cb89ba 0x136e26d8516826b 0xec608883b90761) (w 0xfea28bc74d0b35 0x14e22b6c02f0062 0x135c29045398eaa 0xe243cd44d78b02)) (q (w 0x15c62c185708713 0x15ba2c0c16d02fd 0xc24260456f8b3e 0x92c12683728b07) (w 0x14a42cb85428eab 0x14de2cb85368a87 0xdca3cdc3ff095d 0xffc21747e185d2)))))) (q (q (q (q (q (w 0x6c00f832e8fc7 0x1f9e18282648fcb 0x89a3f4c3fd0871 0x116c24f47eb835e) (w 0x171c00a47ed8792 0x166c25745c78b9e 0x1f7c29444dd89ba 0xeba294c2510002)) (q (w 0x6dc23d45cf884e 0x46400a47df896e 0x1fbe0ce81ca8233 0x45a3f8c19d03dd) (w 0x136c0ee47918f22 0xebe1dc83ae8fe7 0xe721a5c34b0751 0x16121cdc39b04be))) (q (q (w 0xba4194439d8ac6 0x1fde18484508feb 0x127a3fcc2e706de 0x523fdc3db0692) (w 0xea23fec0970132 0xdd43ffc0f30e96 0xe843f0836d0166 0xac41b7480185d2)) (q (w 0x224079480386e6 0x201e0ce8458900b 0x13ca404c193038d 0xa3c294480b8b3e) (w 0x20363c681de851f 0xa82407c1750975 0x20461b7836d0062 0x11da409c2030461)))) (q (q (q (w 0x153240ac1b3089a 0xf9a26ec35909ba 0x202c2a7481787fe 0x3041ae87451017) (w 0xa4c05b835c9033 0x207620d82649037 0x3ca40fc74b0759 0xdec1ae4821816a)) (q (w 0x20963c483a89047 0xe742b0482786b6 0x15860ce8452873b 0x20a61e682d10859) (w 0xb12415c2cf0755 0x20b61d687b38f66 0x128a40fc81f01e5 0x10b2417c467068a))) (q (q (w 0x123431c4831859e 0x20d60af87f09067 0x20de328847f0c91 0x194241cc48b0c81) (w 0x156c1d4483b88fe 0x19244178838907b 0x210609881c8907f 0x20ea298c53104a1)) (q (w 0x12ba41fc649107e 0x9c419347858f0a 0x21163a580f29087 0x204e2b285251025) (w 0xca2423c0fb0479 0xea2424c327003a 0x7fc0ee48139026 0x190424586489097))))) (q (q (q (q (w 0x213e1ce83a6909b 0xcc42524851885a 0xb3c21683a70792 0x210e424884290a7) (w 0x207a42ac8330c91 0xcbc19880830182 0x72242bc63b064e 0x214a00ec01f003a)) (q (w 0x16742cf855b0afe 0x114422d847b0952 0x2142429c6470ca6 0x128c25083310792) (w 0x112c167883b10b3 0xff442a819510a6 0xdec20686490c9a 0x20fc13284110ca6))) (q (q (w 0x1942429c6470c7e 0xcc41e483cb094a 0x15fc16783a7085a 0x12a42ce859f0ab6) (w 0xdec429845508b6 0x1034324864d07fa 0x20fc13284110ca6 0x4da1e5c6470c7e)) (q (w 0x7140e388538036 0x71c08f885290b7 0xf2c3224853838a 0xdb41d088388797) (w 0xaf415983cb0c86 0x18fc41f82650c92 0x113442c43cb8c8e 0x156c19883a6907f)))) (q (q (q (w 0x16742cf81c50f3e 0x20fc229845b0952 0xf2c1fe83ed059e 0x1e241d543ed8c9a) (w 0x21541f684c6907f 0x104420a865306f6 0x994172883887db 0x18fc32383ed082b)) (q (w 0x192441d86490796 0x103420a43ed8c8a 0xf2c31f864707da 0xba441c43ed8c92) (w 0x19241e583ed0c86 0x105621184c687db 0xc64251844d038d 0x190432886390642))) (q (q (w 0xf2c245847f091a 0x71a1e5c3ed0c92 0x65422943ed80da 0xb3c1d3485588d2) (w 0x16762ce859f0ab6 0x9c242cc1b703d5 0x18fc0ce8857003a 0xb3c22c86491066)) (q (w 0x2cc40f485d8c9a 0x215c19788350106 0xcc43018271002a 0x123431c863f1086) (w 0x2640e448578c92 0x215c430c7e510bf 0xb3c324848d0c72 0x30431d48578c9a))))))) (q (q (q (q (q (q (w 0x1a40f7881f10c7 0x9c4197808300d6 0xb3c1988857000a 0x217432683f31086) (w 0x119425d48578c7e 0x215e42b84c690bb 0x9c419780831001 0x218431f88430662)) (q (w 0xa5c324848d0c72 0x18fc13288570c86 0x71a400c6450c8e 0x6240e34857833a) (w 0x18ec06081e110cb 0x18e41d0864310ae 0x219e0a38649091a 0xcac138801f0391))) (q (q (w 0x16942ac83a70662 0x18e431f88670a22 0x19141bd8649091a 0x712288c3a10c86) (w 0x55c22588678f3e 0x144418f87fd0946 0x18fc30183f507f2 0x191416784c50796)) (q (w 0x192424686390c9a 0xcc4133832a8a23 0x156429d83a70e6e 0x15342a785a50b3e) (w 0x215c31d80c106ba 0x1444146829b0ffa 0x190c31f860306f6 0x193432282cf0742)))) (q (q (q (w 0xa6e324848d0c72 0xe9c0a3874f03b5 0x67419883f90c76 0xdd415881f10312) (w 0x217425e84550946 0x18e414d865308ca 0x131432483cb091a 0x20043268645059e)) (q (w 0x20e4323863f04ca 0x5041ee429b8c92 0x153622d84ac8a23 0x153e234819508a9) (w 0xd722d2c5110391 0x2541aa474f8182 0x942400c327065e 0x6cc23d452f8a5e))) (q (q (w 0x20ea434c45108b2 0x10e214dc6490536 0x108c21c486b85a6 0x21b416985a890db) (w 0xf2c31f82650536 0x150c128429b8c8e 0x154e2b185528a87 0xa6a2d4c0d106e5)) (q (w 0xa6e3248839105e 0xdd41bd84bb0ca5 0x192414d883a90df 0x20ee28b84ac8537) (w 0x71c3fe815710cd 0x11fc24686510c72 0x180e324863f0c06 0x1ff60e3801b0389))))) (q (q (q (q (w 0x142a1d8c24f0761 0x1943e0450b827e 0xebe08883ae8f83 0xbc20d2c10f0349) (w 0xefc23b42f1849a 0x11e61df847888ef 0x582179c24d05e5 0x92c14f4161821a)) (q (w 0x4e60858138853f 0x11d2138c24904e1 0x43c0d14475877e 0x11ee1df847a8347) (w 0xa8220ec3bd0839 0x92c3a942a18496 0xf761dd83dc8ea7 0xf7a210c3bd0841))) (q (q (w 0xe843f043df8776 0x173e08885ce8fc3 0x1f7a40ac3bf1029 0x41c0a647df8612) (w 0x118e1db8462829b 0xa52136c24104d9 0xecc1e942958486 0x11861db846087a7)) (q (w 0x4aa0c7c109031d 0xed42034105820a 0xb8612282e08257 0x21020a5c1070295) (w 0x10943b644078122 0x1dae124876a9083 0xa3a084c10909f9 0x1344000428f8486)))) (q (q (q (w 0x134e269800089a3 0x2266c4cd0001 0x137c0314001899e 0x133e27f811680c7) (w 0x94208bc501022d 0x14d413b42518a56 0x12462c8849084ef 0x138a26fc59f09d5)) (q (w 0x165403144e38b2a 0x13ae2b184ec80c7 0x13ba272c52709c9 0x165c29944ed8a4e) (w 0x9462cc825089df 0x133a266c58f0999 0x15ec00044cf8b1e 0x45e2bd81168003))) (q (q (w 0x14ba268c55709a1 0x146c28744fd8aae 0x140628d851889ff 0x52269c51b09a5) (w 0x44400a410b8216 0x43608680148223 0x52087c10f0029 0x183c00a411b8236)) (q (w 0x146631180148a1f 0x5228dc62f0029 0x178c00a45278c56 0x14be31980148a57) (w 0x4a200ac6270029 0x340944007800e 0x460088128801b 0xeba094c6110251)))))) (q (q (q (q (q (w 0xee42e74533849e 0x155e18188148a6b 0x4422b1c3bf0fbd 0x8fc2874111849e) (w 0x4a635881288a1f 0x146a28cc6b50a31 0x1af4293451b8d82 0x14ae2f7852a8a4f)) (q (w 0x52297c6c50a5d 0x1ed429d40158d72 0x4741ef843a8af7 0x212a1efc439083e) (w 0x145c255458f8176 0x1c087451783ba 0xa4c1af4591801a 0x165e1d784508b2b))) (q (q (w 0x20622ccc2bd0871 0x7641f4459f8526 0x8cc26b842e8b9f 0xd741f184b089af) (w 0x144c3da879d03be 0x178e18087f68963 0x17be229830308b1 0x1072307c80b06bd)) (q (w 0xd72308c4bf02ea 0xe0405d84af0f1e 0x9a4294462383fe 0x189e03682f084d3) (w 0x1efa315c07305e1 0x18be0068011000e 0x624319c2db08a9 0xffc14986228d63)))) (q (q (q (w 0x25c04c87be8c47 0xa3e16f828e8fbf 0x13761ff829309b9 0x19223fbc80b06b5) (w 0xd6240ac64f090a 0x1cfc11848198526 0x14e4162484b81e6 0x85c25f4539885a)) (q (w 0x21c60b8842090cf 0x15e23adc1890eb5 0x5ac2bcc12b09fa 0x1a401887be90e7) (w 0xca4424836d06de 0x21d63ce84aa8f7f 0x163a43bc3ff0859 0xe0422384411076))) (q (q (w 0x184630884ba8b1f 0x11bc25d483b88de 0x21ee146836c90f3 0x18ba43ec07307d9) (w 0x150c170462f8c8e 0x206616d88188a87 0x21fe1c9839504c9 0x12a2440c319098d)) (q (w 0x1b4179488387fe 0xd6a442c32d064e 0x9e421a488785b6 0xa0c21b488984fa) (w 0xb94228488b8872 0x254196488d88d6 0x22462368452911f 0xa941624893832a))))) (q (q (q (q (w 0xa5c1fa42a7854e 0xa541624895881a 0x1dbe211876e852b 0xa9615682a507cd) (w 0xf9e1d082e90f7d 0xe7a2b5c4d50ad5 0xea23dfc7e10196 0x226625688978eee)) (q (w 0x1e0611887810751 0xa7412c825b0f7d 0x1f823dfc2e90536 0x1f04056489b8196) (w 0x20c27d80f2913b 0x214e429847a913f 0xc9a450c1b708f5 0x1e0c07948899112))) (q (q (w 0xa04143876e8f07 0x108c20588891147 0x229606481ec9113 0xdbc22a80b30f29) (w 0x22a60ce81c4914f 0x16323fbc7f701e5 0xe2c13248ab89aa 0xaf4438438b871e)) (q (w 0x1282438c3f507f6 0x141c0a648ad88b6 0x9bc19648af899e 0xeac3bb84ae9163) (w 0x128a459c38703fe 0xf5413248b58662 0xd241a28264916f 0xd441a782649173)))) (q (q (q (w 0xc1415b873a869f 0x22ee20882648e77 0x8ca45ec1f90461 0x21ec41648bf83f2) (w 0xe8419882670636 0x21ee23884a08637 0x230619382670e6d 0x1f4c25487ed0859)) (q (w 0x1fb62ad879d0abe 0x7aa461c4730945 0x11e2462c20f0322 0xf5c25248c7836e) (w 0x232e1ed862e9193 0xa3a466c7db102d 0x7e41a5428f85ba 0x220421185a485bb))) (q (q (w 0x12343208639063a 0xa6c32386490916 0x113425045a5850e 0xd2414d831d038e) (w 0x113e22781c69103 0x190424688810c71 0x20dc2d286490916 0x55c4654881902a)) (q (w 0xc843ef829b0a9e 0xa6c13e832a82af 0x131c0ab844f1197 0x113e163843882af) (w 0x232c31d88350fbd 0xd7416d80b30182 0xc9a465c83f06b2 0x232a467c29b04fa)))))))) (q (q (q (q (q (q (q (w 0x11a425148cb859e 0xfd40ab83f891a3 0x232e4658157851a 0x55c469c83f06b1) (w 0xf5414d82db089e 0xeaa0abc8cb0c9a 0x1934167829b8fda 0x55c1fe83cb07aa)) (q (w 0x123431c865306f6 0x180c3f841578c92 0x19242468639033a 0x20fc1ad80b310c6) (w 0x193416788cf05b6 0x22040ab84c50846 0x20dc40a865306f6 0x12b20abc6491072))) (q (q (w 0x55c25243cb8fba 0x20ca0abc881106e 0x1efc19486490fbe 0xf9e1f382e90742) (w 0x2132301c2ef08b1 0x22040ab864307ce 0x12820abc8150c8a 0x119425184650b4a)) (q (w 0x16961c4885c87cf 0x20dc40a83e702ad 0xb3c1ff885082af 0x1efe18e81c687cf) (w 0xb6c3eec82506b1 0x205431f83af08a2 0xcc41bd849d0526 0x15623f6c8370c96)))) (q (q (q (w 0xf9c1d383c1119a 0x7641f543e7859e 0xb141ae84ad078a 0x1ec43c387db0f3a) (w 0xa4c1d385590ab6 0x128441b41d986f6 0x166c3c3874e9067 0xb1c21e83fd0952)) (q (w 0xdec1f3864d03b2 0x6743df41d98526 0x116c0ec863b100e 0x123431c88151066) (w 0x18fc1d783310c92 0x194c42687ed0c96 0x1f720ecc64502ae 0x131a1f3c2db0662))) (q (q (w 0x21bc20b84298852 0xebc228831907ce 0x22e432582930c7e 0x20dc23286470c7e) (w 0x55c0ec884d102a 0x128c41b41d98c8a 0xb3c1ff829a87cf 0x208a3dfc37b0537)) (q (w 0x201c31d80c1107e 0xb6c46947ed86f6 0x18e41bd844f0fda 0x113e20d8649091a) (w 0x71c0e28099026d 0x113c2628843089a 0x18bc1f3846704ca 0xebc246863911a2))))) (q (q (q (q (w 0x19341eb83d50c92 0x2054323863f0f7e 0xf9e3258293106e 0x20da227c39d0755) (w 0x213432983e7094a 0x76441b88150a06 0x165a0ecc1570c8a 0x165a1f3c63f093a)) (q (w 0x156c3ce84a908b6 0x18be16783ff074e 0x179419780cb0fbd 0x77416281ff04ce) (w 0x15942ac84db0f62 0xe8440a82e9074e 0xacc1b645e58166 0xb1c21e47bf857a))) (q (q (w 0x7841f184a88fbf 0x15942ad84db0f3a 0x18ec3ef83a70bca 0x116431c8189033a) (w 0x116c32483af091a 0xf9c317864d0b2e 0x200c05983310c96 0x191c41b88b90f7e)) (q (w 0x205417483a10c7e 0x165e1c6885c87c7 0x22e43df83e30ca6 0x191c31f82e90742) (w 0x19144268815106e 0xf8e0ec864302ae 0xc6c40f8083065d 0xe841b780b30662)))) (q (q (q (w 0xb3c3ef864c8637 0x22e43df83e70636 0x191c31f82e90742 0xf9e3bf85728637) (w 0x20dc40a831b1099 0x76432181570c8a 0x22e20abc3e306ea 0xc6e17483a10f7e)) (q (w 0x210a1f1c77f0759 0xc9c31f85e584fa 0x18ee15b82648c5f 0xba41d0862f0949) (w 0x18fe0ce81ea8c5f 0x20dc40a862f1099 0x55e0ec864302ae 0x165a0ecc2cf10ed))) (q (q (w 0x217218dc8b90636 0xb9c1c48265082e 0x114431584528b2f 0x18be20682648c57) (w 0x12f2237c46f0945 0x103c21c46458826 0x192641d82648c8f 0x192e1c4887904c9)) (q (w 0x8f2326c38b06e1 0x1174256465381fa 0x1efe12d839888bb 0x1f7e0c2818709a9) (w 0x6a408447ed846a 0x8e607c8238902b 0x13f627e858b08c1 0x11822c5c2b10fcd)))))) (q (q (q (q (q (w 0x34441a48339156 0xbb404b8328906f 0x20ee23384509073 0x33c1b9484d85ca) (w 0x6bc0d1485185de 0x6660cc845490c7 0x21be216839d0759 0x7aa43bc2ff05e5)) (q (w 0x1e2c0ef48798eca 0x220623884a28f17 0x11e2455c471097d 0x233625088cb860e) (w 0x20aa467c0bb06b5 0x1b408548d58efe 0x56c1d7406d8036 0x19c410b85e6875f))) (q (q (w 0xb7246bc37b06fa 0xe1c40942dd86f6 0x23660ad81ee9027 0x5fa46dc1ff095d) (w 0xa4c1ae48dd828e 0x1e163c288be91bf 0x23861a081d50f01 0x12b2471c0bd09a5)) (q (w 0x8061008231035a 0x23960f981d10461 0x1994008800d0c0d 0x23a606681ec91cf) (w 0x239a475c37d104d 0xbfc22848e7800e 0xbfc17848ed860e 0x23c60d784be91df)))) (q (q (q (w 0x12aa479c0610211 0x189a47ac3ad0eee 0xa4c1f5462785fe 0xfdc159829e87d7) (w 0x199447348f787f6 0x181c3b2860291cf 0x11a422948f98cb6 0x1bc0f448fb832e)) (q (w 0x5cc02348fd83da 0x1752023c0e701d2 0x1e860e687a1069a 0xb6247fc11d0f89) (w 0x70c0f74901855e 0x2416035810e9207 0xdcc1b883010c75 0x11440d981a28c77))) (q (q (w 0x9ec138490788b2 0x242e19783291213 0xba422c42eb85d6 0x11440d98458921b) (w 0x68c22c490f85d2 0x5fa488c2e9121e 0x42c0c14913884a 0x1e843304183821a)) (q (w 0x1f8e42787e28f43 0x12fc25e82bd0731 0x24563e7870e909f 0xcb248bc331093d) (w 0x231a48cc28704fa 0x5d421044b7896e 0x18be3e8862e918f 0x10d248dc4650ac1))))) (q (q (q (q (w 0xacc1fd491d87aa 0x122c34c42b387ee 0x122c38b491f8d22 0x123432b49218dae) (w 0x123437a49238d32 0x123438b49258cc2 0xb3c43749278cd6 0x24a610185f490df)) (q (w 0x24ae245848d0cb9 0x24ac369848f0ccd 0x24be16783ac925b 0x55a498c3870751) (w 0x24d62638933884e 0x24de211840f07ed 0x24e638e848d0ce1 0xacc1fb88c703d9))) (q (q (w 0x52c2688508918f 0x34003851a8297 0x5b40b045098e16 0x34003860a9277) (w 0x1c0c1493d8cfe 0x2506094893f801a 0x250249ec0111279 0x53c0bf49418022)) (q (w 0x34008860c9287 0x72a34bc697000e 0x107a048c1330122 0x107e21b843b0572) (w 0x25160f7816d03d5 0xdce1b988030541 0x23fa23bc58308ed 0x11d22c1c419084a)))) (q (q (q (w 0xdf4300447588ee 0x113c218447786f6 0x180629a8452889f 0x17162ff83410b89) (w 0x23fe37683410ba5 0xb124a3c40b086d 0xbb448549498526 0x72e09981ca9297)) (q (w 0x1bba4a6c42711ed 0x11de23b85f3070e 0x12f24a7c4230a65 0xaec024495188ca) (w 0x1072024c04b00a2 0x56c4a642bb857a 0x14b6213852c883b 0x18ca4a6c15b07f5))) (q (q (w 0x11dc3ea463388b6 0x12f415d84be8fab 0x4be09781808577 0x2414262801b0301) (w 0xe624a9c1c9038a 0xc2443f82b70712 0x255e213817e92ab 0x441d88153126d)) (q (w 0x144249bc19f0326 0x256625084a3050e 0xc1c12d85110949 0xec24adc95908f2) (w 0x83411b495d8896 0x12f44aa84c0841b 0x257e01880d292ab 0xdba4b0c2d504c9))))))) (q (q (q (q (q (q (w 0x88c25f4963819a 0x1de63bc84ac92cb 0xcee19b833b0ba9 0xcec2ef83390df9) (w 0x1b341a085d08677 0x25a603981a492cf 0xf724b5c1b3089a 0x1b6a4b6c2831226)) (q (w 0x1c9219dc33b12ce 0x6cc0e249678526 0x17962f2832692df 0x6924b8c21f046d) (w 0x25ce0e481c500d6 0x233a4bac427098d 0xcb24bbc2db0aa6 0x9c4195497984e2))) (q (q (w 0x25f60ae817e92f7 0x107c25083070c5d 0x5040c0462f894a 0x26061eb841e92ff) (w 0x260e193827d0949 0x6ea4c2c2cf0cd5 0x12b403a818908b6 0x144c3ce80dd03ba)) (q (w 0xd4a0ddc1ff09be 0x14d226fc25904be 0x9340364535849e 0x189e18e862680db) (w 0x144225bc309096d 0xe8439945118776 0x225621188948e67 0x162a3d5c4270f55)))) (q (q (q (w 0x442c8458b8496 0x160e09285828b23 0x251a4c3c15312ad 0x2640e549478846) (w 0x1e8611787a08397 0x25f24c4c4c51215 0xd244c1497d884e 0x20463c988109307)) (q (w 0x150a434c7c310d1 0xedc27e4543848a 0x165e126859689fb 0x52a31dc7550c75) (w 0x1f3c4ac414b820e 0x260608e898092b3 0xfd41fb8033053d 0x16460948590853f))) (q (q (w 0xeba2c7c1ff0b1d 0x19fc49e43af8012 0x17bc23d8452927b 0x263610183ca9317) (w 0xea249dc93b02f5 0x86c11b498f8efe 0x3c009860c9323 0x26561de829e9327)) (q (w 0x26661dc899784c2 0x4da4cdc2db1215 0x10da4cec1a5000a 0x1f124cfc3bb077a) (w 0x1e6a4d0c425025a 0x46a4d1c55b0f3a 0x6540cf869702a2 0x25640e449939326))))) (q (q (q (q (w 0x15ae2b583d2934b 0x12824d3c1330215 0x25640e249a9836e 0x60a4d5c19508d2) (w 0x4429741838022 0x26b63878007001a 0x71a4d7c28b004d 0x106426049b1812a)) (q (w 0x26d61d084c69367 0x1c00680110221 0x6442c849b78772 0x26ee008810a9373) (w 0x1bb223cc30308f1 0x8da4dec5ff0702 0xba422849bf840e 0x270e17488489383))) (q (q (w 0xe1c4d1c9a31055 0x271e27680dc938b 0x128a4e4c29d0b51 0x84c4dc454d8a9a) (w 0x7a24e5c1ef03da 0x6c0e349cd833a 0x71a4e7c19d1152 0x6c09889d19372)) (q (w 0x27563ef853093a7 0xcbc3d4827b0fcd 0x1dfc49747a98652 0xa0c14084a48fcf) (w 0x276621383fa93af 0x12b24edc097038d 0x1172319c35b0c66 0x129222ec3a90eee)))) (q (q (q (w 0x27761eb88cd919a 0x15824efc21103d5 0xcc3f0485990b2 0x442e349e1805e) (w 0x175c00385d7001a 0x175e40784be8b8f 0x23f2407c12d0391 0x1c08648fd829e)) (q (w 0x121428c49e38022 0x199a4f3c51b13cb 0x121437249e9890a 0x27b605a85f293d7) (w 0x22b24f7c4850d01 0x122428448ad8792 0x444db85910f5e 0x86c10f8493122a))) (q (q (w 0x71447349f1846e 0x44003810b13e2 0x124c48a800d0b22 0x8dc10d821f0252) (w 0x1b6424286d293e3 0x27d6212815693e7 0xf5c25084b5086e 0x128225ac9f1046e)) (q (w 0xa4c36f49f188ca 0x27e6242871493ef 0x239a4f6c0c113d9 0x122c38c48e7891a) (w 0x123438c49fb890e 0x123436949fd8912 0x280624685d893ff 0x1872501c48d0dc9)))))) (q (q (q (q (q (w 0x28160068011000e 0x206a503c0b70bd1 0x1bcc5024a098f6a 0x4400385188de7) (w 0x1422502c703001a 0x1ea41b745098022 0x282e1d082e91006 0x283613e82870e65)) (q (w 0x283e13c82810e65 0x1f84506858b0bc9 0xba41d0836f0eaa 0x284e0e682309423) (w 0x10820a6c14d03b5 0x24c0864a158582 0x13fc2c64093811e 0x6ae0d5818f08c2))) (q (q (w 0x12b41d4845b1169 0xefc1dd849e89ff 0x93412b8868942f 0x67422a4a19849e) (w 0x1e2e3c5835c9437 0x163250ec1d50461 0x6b427e458d8fbe 0x12ac11883850706)) (q (w 0x14c250fc3ff0f36 0x1182510c3850706 0x12ac1c181ad0b1a 0x15fc3bf879d0756) (w 0xfea216c42d0b0a 0x65430a457f853a 0x163609686148b0b 0x1162156c2ad0811)))) (q (q (q (w 0x17c21f6c19f07da 0x12644c74409870e 0x126625683cb0b42 0x126424b84950f01) (w 0x125e4ff865c892b 0x1266206829707f1 0x53626785070299 0x141e22c85ef05e1)) (q (w 0x18ce3ce87b50c65 0x131a32ec8dd03bd 0x3dc11e4781884a 0x27fe2ac882a931f) (w 0x14a2511c4db0cb9 0xaac17e805504ea 0x3cc1d483ab095a 0x1dfc2cd80df01ba))) (q (q (w 0x14543a684eb09b2 0x7fc05a838703ba 0x3041bd878280ab 0xaae0d7823681bf) (w 0xbf611182250c29 0x13ae251828707b9 0x233a294c36108a9 0x2d40ee4a2586fa)) (q (w 0x1fae0ba87ea944f 0x131a3f9c7f30ac9 0x2172514c4650c02 0x12fa3f5ca290fd6) (w 0x6fc0ee4a2b88ca 0x87c30a4a2d8462 0x1f4415e8264945f 0x2f42644a318872))))) (q (q (q (q (w 0x28d61bd84ac9467 0x28ba51bc3c913e1 0x178c3244a2f8436 0x68a324c25b04be) (w 0x102c436407380e6 0x28c61828a309473 0x28ee1bd80c10c65 0x28ea36cc47d0db1)) (q (w 0x1d3a51dc0c10f2a 0xf2448b4a3d8526 0x12ac41883ad08b6 0x148c3ce87d30efe) (w 0x1486167851f0a42 0x287c19883e30b41 0x10b41e483cd094a 0xffc2908231117e))) (q (q (w 0x1b4c36b86d5059e 0x1a942638425084e 0x1b740fc86130d9e 0x10fc3b084930cf2) (w 0xb1c3f443e38d9a 0x20ac1d584af0dae 0x148c3bf851f0f3a 0x18540d384fc8fd3)) (q (w 0x10ec1fe83d70956 0x1a9416382cb0872 0xf5c30a49178926 0xeb419888d1094a) (w 0x1e7421f876d122e 0xe14291877f0a3e 0x254a48bc7e90706 0x25f40bf81530f3e)))) (q (q (q (w 0xeb419884c50d4e 0x1dfc48b86d7059e 0x288248bc4c50a46 0x1b3c35282cb11c6) (w 0xb4c2d94a1f8c26 0x12ac13283fd0872 0x129422d846707aa 0x287c1d683310946)) (q (w 0x1d3435386d10cba 0x1dfc28f879d0a3a 0x1fa633c87e90a46 0x1fa436b83ff0a41) (w 0x8c4290c9170daa 0x1d8433c86dd03f2 0xf8c26286cd092e 0x131429084968fd3))) (q (q (w 0x1854173854e8a43 0x10341eb83d504ca 0x1b4421c843b081e 0x54c1fc49178d4e) (w 0x10cc1328615052e 0x128c252846707ae 0x275c35386d111a2 0x5a4084814c8867)) (q (w 0x22fc0fc84af0402 0x53629b82948213 0x4ac2bc857504d6 0x5342c4412b82d2) (w 0x6b427e846104d6 0xe141c1812b0956 0x1ec43ce80bd0212 0x15642ad84db1446))))))))) (q (q (q (q (q (q (q (q (w 0x10cc19883ad0aca 0x1a941f08917058e 0x124c0de86130d9e 0xd5c2628497087e) (w 0x1fa421586d3027a 0x7e41f18521117e 0x1d8433c86cd0dba 0x1e7c233881c8213)) (q (w 0x106c2c2412b8946 0x23b424e826508a6 0x10ec0c083d50256 0x125c35386d10872) (w 0x119c47684a28257 0x275c2d982d304ca 0x4244c085330256 0xf8c26286a70da2))) (q (q (w 0x152c1a141098ec2 0x54c2c6412b84a2 0x1a9c4be817f12a6 0x22b4255414d898a) (w 0x26ac0a683e2835b 0x53624b87610212 0x1284198845b11e9 0xffc21683c9094a)) (q (w 0x1b5c167814d0daa 0x1fa429088bf0212 0x184c36783e30746 0x124c33c86dd03f2) (w 0x426366843f0ec2 0x10e421d841b116d 0xa561698960829b 0x424320414d829a)))) (q (q (q (w 0x76c02e88148213 0x4244f9405d83be 0xf8e04187448213 0x256a084c1090d21) (w 0x772216c9590366 0x1d343a284338eb6 0x304119851d0e7a 0x26844be895288c3)) (q (w 0x1a9c36884150816 0x14cc4484521892e 0x1f1c30a4537832a 0x148436c85370b06) (w 0x42436b86db092e 0xec444a864a8a43 0xcc41be85030d96 0x71c041881f0f06))) (q (q (w 0x1df42f88937016a 0x254c4aa813305fa 0x25f444582c707ae 0x10542058a39128e) (w 0x125c33c86a70da2 0x1f442cb82f08a6f 0x140c22888ed033e 0x1f24368846508a6)) (q (w 0x14dc24b86d30a66 0x42436685210dae 0x28ac143887e85e3 0x602290c50313e2) (w 0x11c4275453792b2 0x119429b44eb90f6 0xbc43b0842b13e6 0x140a178c1090c82))))) (q (q (q (q (w 0xff443745378662 0x163621386408b0b 0xa1c43783fd0b49 0x27c431583310792) (w 0x25cc23286490a06 0x1b4417e8223025a 0xbf636b84970d4e 0x20ac2b284db144d)) (q (w 0x28a43f5818906ea 0x7c417e85f10f92 0x1b4c29a86790d4e 0x424262858d0ec2) (w 0xbc421286d70d9a 0x1f4c51b883085fb 0xff41ba882b0abe 0xbf44f989511456))) (q (q (w 0x1d8436684250dae 0x426320810905e2 0x25ca178c1a911e5 0x18bc21b42fd825a) (w 0x1cc41bd86ec8b1b 0x184e09981808b2f 0x30a317c1591149 0x1c6a061c4cd09ce)) (q (w 0x1e7427f44cd890a 0x139e39e855909e6 0x211227fc3d70875 0xc5641383a9062a) (w 0xc5418883130fed 0x16361eb858c862b 0x16f2320c17f02ad 0x2dc3ff45bd859e)))) (q (q (q (w 0x192e28881c88c93 0x1284182828706a5 0x344f146798946 0x119431546918252) (w 0x4400680d48d9f 0x19261be86488da3 0x5c42eb836503d9 0x14a442e4365842a)) (q (w 0x1c2c284452988ca 0x26dc34883f68a13 0xf6421d45d7898a 0x1b6608581c48dab) (w 0x1a723adc007001a 0xe643cb47e9859e 0x1bd23f5c26104c6 0x205637d87f7890a))) (q (q (w 0xe76415839d1061 0x208a227c2cf089d 0xdec2da481d8526 0xc343e048918b86) (w 0x1f061ba80ec861b 0x22562d5848d0b71 0x229637684830cbd 0x22b639884830ce1)) (q (w 0x1bd245bc4830bfd 0x23d637e88f388fe 0x1a8448bc47f0d31 0xc560608314926f) (w 0x26ca4a9c48b0e39 0x6a40ee4961844a 0x144c0fc8a3a8353 0x268624686809303)))))) (q (q (q (q (q (w 0x21ca45bc8b70bcd 0xaa625484ad0552 0x3aa439c9b910b5 0x26e44ef40eb8082) (w 0x89407549b3801a 0x1d6e2c8875a81d7 0xc524efc10f0db1 0x280c32f49e386f6)) (q (w 0x1cb2501c3a113e7 0x11fc38c44cd899a 0x14745164a1f88fa 0x288e279873d0a26) (w 0x28a6209822512a1 0x1a02516c1951361 0x1ff40864a3788fe 0x17e251cc1e90f4e))) (q (q (w 0x131447b45f98526 0x1f244fd86d291ef 0xd74147835a8f93 0x1314206886a851f) (w 0x27ee1bd871c90d7 0x149a51fc19d0f91 0x290600680070022 0x39a521c3770a61)) (q (w 0x114a073c22902e6 0x1142039c45100e6 0x11944ac41738a66 0x291e0ba83f6948b) (w 0x206a524c37d0bd5 0x1e3c254481b86fa 0x27a624489e89497 0x26da526c3a10d99)))) (q (q (q (w 0x26b2527c21f0436 0xaea528c21f0436 0x1d6a529c1230436 0x26c23adc1290022) (w 0x8da44ec095113a 0xe843724a5583e2 0x29663b8876294af 0x131447b89970d21)) (q (w 0x23408548f7936e 0x1ff60e381c50ffa 0x1e9e0f587a701a9 0x18624cbca010b91) (w 0x2806008800d000e 0x28be5288481145d 0x2802520c7071481 0xd0434446e38dc6))) (q (q (w 0x17041a085a69403 0x88411b45a78752 0x2976242869894b7 0x17862f083410e61) (w 0x23fa2e5ca010b95 0x1b7247fc33b0742 0x10263ea83a10812 0x13fa500c47d0a11)) (q (w 0x1d9c37644ff898a 0x298616785da94bf 0x1b92531c3a90756 0x1b72365c6cb0916) (w 0xce42ec495392a6 0x87610e823694cb 0x1eba533c9150b21 0xf6c1a94a698b22))))) (q (q (q (q (w 0xf6e4f8850311da 0x724197801f1215 0x29b6476886894d7 0x26b4537c47f0e05) (w 0x22442d34a718b22 0x1a2c06086ee8b4f 0x1a0423f868894e7 0x25c04c811094eb)) (q (w 0x29e610c823694ef 0x16e453dc47f0b81 0x29fe15581c694fb 0x1c3439880550bfd) (w 0x2a0634486c30c62 0x21ca266ca1f0999 0x2772439c7cf0412 0x121438b4a83823e))) (q (q (w 0x1642543c727150b 0x1c4dd4a8994de 0x11424ddc00d0252 0x2a2e23285030c4e) (w 0x2a362fb86490dc9 0xd52322c21f0c89 0x9ee194832f04f6 0x2022547c0c103b9)) (q (w 0x6dc11b4809811a 0x1f3c4ad89729523 0x2a5604a87609527 0x724172813f1139) (w 0x25ca44ec0950652 0x299a4b9c85b133a 0x12142ec499d9512 0x2a5e17486e49513)))) (q (q (q (w 0x2a6641087450be5 0x17c254dc79b0dd1 0x22ca2f8c5f70916 0x11fc38a48b387fe) (w 0x2a7e23f871c953b 0x11fc38b4aa18e62 0x9a552c7291547 0xa16025804f050a)) (q (w 0x28520a1c143135d 0xe844e1417782ee 0x270e1dd8a10935f 0x2162508c4c50c25) (w 0x13140c048598322 0x2a0e25a8a82942b 0x15aa3e2c99f0f89 0xed42bc43b38766))) (q (q (w 0xab61da82ac8ad7 0x5321dac7550c99 0x1f3c4ad414d824a 0x10b63e7842c8af3) (w 0x28c22c6c4b50b19 0x4842c6464d933e 0x256e23f85188b1b 0x23aa4cfc1710d21)) (q (w 0x25a453548eb8176 0xffc37b4969838e 0xdb40cf895e9463 0x20824afc45906de) (w 0x9342284aa78112 0x23a610588e89553 0xea2555c19b021d 0x1f344c54aad86f6))))))) (q (q (q (q (q (q (w 0x131c0ce88a902f2 0x55c4ba8533099a 0x2abe0ce84cc8f9b 0xf3e1e783cd0f21) (w 0x10ce41080b50865 0x1b923c8c45b1381 0x116c4e086f506f6 0x2ac61ff879b0956)) (q (w 0x24c42dc80fb0e85 0x16e2559c5f70dea 0x1dfc5598ab581f2 0x8dc0f88ab10b42) (w 0x11fc38e8715047a 0x2a8c26685330ec2 0x12ac3c889bc9563 0x1e462ff81ff11b6))) (q (q (w 0x1cc42ff81ff0865 0x2a0437e44338d12 0x136c27d8432937b 0x1c8c1ff87910b46) (w 0x1d8439886890e52 0x1e4605d88de8867 0x8f4559c0f90b81 0x13345588433156f)) (q (w 0x10ce49a87cd0a66 0x1e1c0ee86b1119d 0x47c17e47cd8e9a 0x2ac60dd84f285fb) (w 0x282255cc47d0d0d 0xf8a504c4f30702 0x178c43443e389f6 0x55a55dc2e912be)))) (q (q (q (w 0x10ce2198abd8f02 0x1f2c0ee4abf841a 0x8dc0c481f10442 0x2812560c12d038a) (w 0x159426d8ac112e2 0x14cc44982cf075a 0x10cc0ab8975099a 0x9ea560cabf14ea)) (q (w 0x20c2e082e901f6 0x2b0e40d88210dda 0x2b0c559cab30bfd 0x15942ac84fb0f0e) (w 0x11fc39182cf075a 0x1334299888d1582 0x10cc3b0815712ea 0x2a9447a8abf14ea))) (q (q (w 0x25c42c84ac1847a 0x3dc4d8889d1587 0x3de19887030e86 0x283413f81450b21) (w 0xca40e1827112e2 0x24344d787330f86 0x237a0a2c89305d2 0x2ec1be882b0f12)) (q (w 0x1c8c37e86ed1566 0x3dc0a28a7508fe 0x14cc55f84cd1126 0x10cc0ab876112ea) (w 0x1c9a07bcac10662 0x4b42428a411126 0x176c04a89710392 0x8f20a2c5330e2e))))) (q (q (q (q (w 0x25d4560814501ee 0x3de21981570ec2 0x3da0a2c8210bed 0x66c4ed40f7957a) (w 0x176e0cf89da8867 0x9ea44ec9e102fd 0x67c04b8455060e 0x3fa41cc2ed1072)) (q (w 0x146028804d006e 0x20d429988591315 0x11dc3ff4835833a 0x20d405980d10192) (w 0x11fc3a1447792b6 0x71c04184770fff 0x1d84266819d1072 0x28743f3852288ef))) (q (q (w 0x1a6438b85d903f2 0x3dc53a847f0e3a 0x215a23bc7ff08ee 0x20d623b84cd152a) (w 0x20e61bd88971469 0xdec37282e91215 0x1d7c23f8495012a 0x245c54f8a3703f2)) (q (w 0x3dc23b8835099a 0x20d6167894888ef 0x21660f682151365 0x344368812d1151) (w 0x27340f78211042a 0x26ca368c19d02b2 0x1f020aac85902aa 0xb44521407580ea)))) (q (q (q (w 0x2141d683a909a6 0x3d405543418682 0xca4084407d80fa 0x7ba3e0c331066e) (w 0x1d242cc159155e 0x8c405383a903e2 0x138c28e8559006e 0x13d439e8a7d03aa)) (q (w 0x25454680f30bb2 0x27c13d40758106 0x1384170808b05ea 0x16c26980010a8e) (w 0x159416d84fb0e8a 0x22e06083a9104e 0x147429888e50fd9 0x3cc40f873d05a2))) (q (q (w 0x2394231849a813f 0x1e8c292859307a2 0x13242b2855d0b12 0x75404f80850682) (w 0x94006409f8182 0x281407a80ea83ab 0x11fc0e4812d0b72 0xb463af8a1f145a)) (q (w 0x3d407581d50095 0x12e38185b9006e 0x17dc04f82d10bb1 0xdd41bc837d06ee) (w 0x1b9406080750116 0x11f43af84a7037a 0x1c0435986210902 0x1eec470407588fe)))))) (q (q (q (q (q (w 0x2541ba83910bb2 0x1c0c1748a0b06de 0x3ae3c389fe813f 0x17da0eac0c106b6) (w 0x7541ba837d0096 0x25451687c105b6 0x27c37280750e86 0x1d7c50f8a7508fe)) (q (w 0x12e42c80f7122e 0x11da03ac15d0afd 0x1332025c1570096 0x32423f87030da2) (w 0xb6c161835e813f 0x2a5c41a8267065e 0x5fc21389890e2a 0x156404187b10f0e))) (q (q (w 0xeb440f875f143e 0x1da402742c38166 0x35c2dc80f504e2 0xca41968a1f05d2) (w 0xcdc3a18109012a 0x11fc16782c30662 0x55c23b80f7013e 0x12e025802f0052)) (q (w 0x287a04fc2e508a9 0x11fc28c87610bb6 0x2924349404b8096 0x1a448587608587) (w 0x12c55142d180e2 0x14bc219876085eb 0xf4617a86508683 0x14bc3b085db0999)))) (q (q (q (w 0xd0442c83d088c7 0x7cc1e7434185ea 0x1f4c119843103ea 0x1e1c443890a83e7) (w 0x20ac3c185590106 0x57439141f5859e 0xd7c1468293006a 0x1e1c485803705b6)) (q (w 0x207c2ac80830b82 0x7cc27b4035875a 0x27520f9c73d0a3a 0x13a1e7c33f11ca) (w 0x25407a832d0ed6 0x170401b83cf0bbe 0x18c439e851d03e6 0xb3c38d870d0d86))) (q (q (w 0x2141a143cf8662 0x944298854b09a6 0x20c196827104e6 0xd419883cf0e8e) (w 0x1a8438686c30c62 0xb3c38d848b01ee 0xdf42ff837706f2 0x1d841e880c103ea)) (q (w 0x1bb439483410d12 0xe442ff403585ea 0x1fe43c1847b016a 0x14cc167890f1382) (w 0xdbc041829d06ea 0xd41748a0b0fc2 0x1ca43878761099a 0xd617a83410d12))))) (q (q (q (q (w 0x118a1a0c19f0c05 0x1d8201ac2f5006a 0x17fc376837d03ea 0xbd439480c901a2) (w 0x1bb21a1c0350166 0xd4059876103ea 0x2522231c2f50e52 0xf3c40f44778af6)) (q (w 0xf3e16786890e8e 0x20c4858557038d 0x26b411284bf079e 0x224c1e8817b025a) (w 0x1d8401780b30a66 0x1ca407b86a10686 0x17fc1bc837706ea 0x1cc4266803506fa))) (q (q (w 0xbd4376846306f6 0xf3c4ab8650879f 0xf3e17a8035005e 0x145404a877f14c5) (w 0xdd41c681dd0f52 0x243455d895f0312 0x1c3c29984cd05d2 0x1a8434485ff03ee)) (q (w 0x25d432843d181ee 0x1d841e780cb07a2 0xd405982f50686 0xd0c168852e8687) (w 0x25e201ac2f5006a 0xb46179825b05fe 0x266a17ac0f5009d 0x9402643438106)))) (q (q (q (w 0xb46168890a804b 0xd21e7c1f90929 0xf8c2b243d1957a 0x242a045c3a90116) (w 0x4b40be446390fa 0x126e0d988f08903 0x11fc34c83cf0e39 0x27ec37243cf94ea)) (q (w 0x116225fc47f079e 0x210a038c06f00e2 0xbfc13244e1860a 0x145443281dc89c7) (w 0x155e10185e88a97 0x27a2aec15903dd 0x1e64006409f88d6 0x15ee03f80ec88d7))) (q (q (w 0x67c2bfc2ed08b1 0xbae04b82ea8b13 0xc9a2c9c29906d9 0x10d2301c24d0492) (w 0x9c21ddc3bb077a 0x164c408465184fa 0x132e0a384ca8b27 0xc9a05cc0b90991)) (q (w 0x4c483427984f2 0x1fa193c24f049a 0x11dc46f406780ce 0x1c9446f86ee88ef) (w 0x1d1e4d086548e37 0xd6c3b4ca9b0dcd 0x1dae3ce87b50e36 0xedc2a2813d022d)))))))) (q (q (q (q (q (q (q (w 0xb8445f820102ca 0x45e11884ad05f2 0x1a4c34d86230d45 0x45a2a2c69d0bd6) (w 0x167c30c462380c2 0x1f060418099002a 0xd6a3f6c4830e45 0x1d1440588358182)) (q (w 0x1fb63f686689017 0x19a6334848d0e29 0x1e6a23bc0c108ed 0x27dc0fc874f0f1e) (w 0x1a5437c86df0dee 0x20c2a9854a90b3 0xfa446e8156910f 0xffc3a785510ae2))) (q (q (w 0x1be436f86f713ee 0x2ec0ff878a8ae3 0xb3c3f1478b8526 0x20ca16ec2dd0d3a) (w 0x18a438282f9080a 0x1e6c51a84af027a 0x1f8e0fc8201117a 0x1a743cd83ff0b9d)) (q (w 0xa4c1ac82dd0fc6 0x1e1c2b2852511be 0x156c3ce85590fb6 0x7e43b442dd8752) (w 0x1ba42ce85cf8d26 0x15643c38a3c8b3b 0x16c08b47e38752 0x1d1441a81f903be)))) (q (q (q (w 0x1f8c312869b0182 0x13ec26d87870f3a 0x15942ac855b0a4a 0x1ba208bc59d0752) (w 0x38c11b459d947a 0x120e2418606912f 0x1d02391ca9d0e45 0x26523a0ca13010e)) (q (w 0x1e5431948dd8772 0x96412d839691cb 0x166615b859891e3 0x27d429985e3072e) (w 0x136c3ca8454922f 0xe5c2d183010612 0xdd41fe82bd095e 0x147c3a688e48f2b))) (q (q (w 0xc24251474d8a3a 0x21ac4abc39711cb 0xadc4ab495b8f02 0x25e650a815692bf) (w 0x5041cb83011086 0x10e421b87c5056e 0x257c21c47c591e2 0x108c06087950f8a)) (q (w 0x55a3cac1f9122e 0x11fc35087c592b6 0x1e5448b86990b5e 0x1bb42cc89568b5f) (w 0x1b7c34981f9092a 0x245c21183750b5e 0x1e5607b87628b5f 0x255e15b82bd10d9))))) (q (q (q (q (w 0x256e1cd88970479 0x1ac4bd45af8b5e 0x123432f495f800a 0x11fc3e28730932b) (w 0x16bc2e189170e3a 0x11fc25f86f48b5f 0x156c41544bf83ae 0x1ca435089810f8b)) (q (w 0x16bc1ba84bf0dfa 0x266e17681a2897f 0x2ada4d0cab50479 0x12fc1cd89a108fe) (w 0x188c0ee44bf94be 0x156c26d876b03be 0x20ac3bb882b0aca 0x26ce16585428c47))) (q (q (w 0x1e1c3bf83590756 0x20ca291c51d0a46 0x22f445f8201027a 0xa4c16e82fb0a46) (w 0x12bc2568403080a 0xbdc16489b28403 0x1e1c3bf83590756 0xb74100859b0b42)) (q (w 0x1640ee42018526 0x13cc3a2820109b6 0x167406089810aaa 0x16621f86290e0a) (w 0x1a6c060874d0c45 0x80621f86250e3e 0x237a16ec2db1069 0x162201c3ff1496)))) (q (q (q (w 0xc3c42c82010536 0xdd416e40598926 0x51c06081de8403 0x80442184c507f2) (w 0xaf415884db0f0e 0x12b41cb85a30b36 0x164478845b0612 0x128c1ba85af097e)) (q (w 0x1e3c46f4059897e 0x23542d042018f36 0x128c1ba845b095a 0x12fc02c869d0d2a) (w 0xa8c27e40598b5e 0x100c17d839704d6 0x1a6c08b85e308ee 0x1a3421f83750a66))) (q (q (w 0x1a5434e82cf0d32 0xb6c0ea429b8182 0xcaa17dc37505bb 0x72c0ae827114ee) (w 0xfe41fa81570896 0xac417d8843098a 0x23c41848397057a 0x128c34a85af0d3a)) (q (w 0x1a6424686570536 0xc3c02c81f903f6 0x16625f84930b5e 0x16ea0fdc5131475) (w 0x15643c380c111be 0x3e42b885bd0756 0x12342d5429b847a 0x16217dc0f9156a)))))) (q (q (q (q (q (w 0x116c3bc405992b6 0x7e436f82cf0946 0x1ba425f83750d26 0x1664ad85af00b2) (w 0xa4c202c83f0e9d 0x13f60e58156897f 0x23c437f82dd1085 0x16439586ef06ea)) (q (w 0x72c4bd42dd8b5e 0x128c225815705b6 0x1cc43388871106a 0x123404187250f0e) (w 0xa34149855908fe 0x30420283ab0f06 0x131447886ff059e 0x1bbc1ba871d05ba))) (q (q (w 0x16602c85af0e56 0x216216eca6f0e1d 0x260441e4117822e 0x1be2225c6a10dfa) (w 0x75c1e745239462 0x19321e7c44b11e6 0x2af408b444b93ea 0xcc421f8375061e)) (q (w 0x108c326457180b2 0x76c0df805c8b5f 0x51c49983f88b77 0x12bc09e81690b76) (w 0x149426d879d117a 0x22642b2855b076e 0xaf40fc83a90696 0xd2e1ba83310562)))) (q (q (q (w 0x28121dbc9350ae1 0x256c1db44af91ce 0x15c616786e8876f 0x297a027c04f0b55) (w 0xdd41aa898f079e 0xc14478839b0662 0x127422843cf80b2 0x45a21ac4350a66)) (q (w 0x167438f4117887e 0x16ee14988168b3b 0x1e7411d81f10ed1 0x1b7c1d4855b112e) (w 0x45c1cd829b06ea 0xc141cb82bd086a 0x131418c87c30e76 0xf3c18783750662))) (q (q (w 0x16ba08bc059076e 0x269211dc7c30e76 0x198414dc1c712ba 0x17540fc80c10e82) (w 0x195a21ac6df0d2a 0x30424681e110ca 0x1594349869909b6 0x8ec21a83a90696)) (q (w 0xc7c198843f06ea 0x51c1fa83cf069a 0x1f0c2c5811707f2 0xaf426288f10632) (w 0x16418283b7072e 0x37c043804e8477 0x265c16789f305f6 0x16bc14d8925124e))))) (q (q (q (q (w 0xd3408b83f50476 0x162c15e82bf079e 0xe6c47883970e76 0x131418c831f0f86) (w 0x13e02c8305076e 0x2a8208bc8250e9d 0x30438d423b809e 0xea42ac87870dde)) (q (w 0x184a14dc3750662 0x3040fa8157084e 0x19c437784150e56 0xa6c38e8375091a) (w 0x7d602780590dfe 0x55c40781530bad 0xc6418f83f90a9e 0x123433881f5098a))) (q (q (w 0x1bfc11d829b0e3a 0x13c38988f10b16 0x1641828397057a 0x7dc23f85fe809f) (w 0x75c2a580598f76 0x8ee04181f58ec6 0xd6c405829b8aa6 0x237c14d859e85f7)) (q (w 0x22dc3c887ec8537 0x11621a5c787114a 0xede194890700d6 0x11fc37a87370e2d) (w 0xcb429e82670e72 0x167c46f80830aa2 0xdd439180c10526 0x1c8a1e7ca5f157a)))) (q (q (q (w 0xdd406089370536 0x15941f1832a8537 0x30441383a905b6 0xeec2c1893e87c7) (w 0x55c4078aa5098a 0x101404182c7059e 0x224c2c482930b3e 0x23d429987630e46)) (q (w 0x297c1e7804f06ea 0x1660eb80588777 0xf3e20584231115 0x24da21ac2590f7d) (w 0xb6c52f80c105f6 0xbee1ba84351086 0x21fc1e880991161 0x13c17d876305ba))) (q (q (w 0x6243f942fb91ea 0x255404f83ab03e2 0x255c4368399058e 0x27e21a83750816) (w 0x20ac04a877f03e9 0x11fc47087170bb2 0x8ea02cc0590ec6 0xb3c41587830efe)) (q (w 0x27b404f80590e52 0x13c1ba87eb126e 0x1e0c53083e280b3 0x3040418325012a) (w 0x54c23689b6813f 0x7d614f83f9097a 0x114422a8195136d 0x7d60fa84130966))))))) (q (q (q (q (q (q (w 0x7c40ab82db101e 0xa343c3854b106a 0x20ac20285590efe 0xf3c04f8aa5059e) (w 0x9941ba87630182 0xe5426288dd0726 0xeec47a82fb00b2 0x13c2818a5f009e)) (q (w 0x178a17dc7950477 0x13142cc83990a66 0x251c0a08978864b 0x21b414f8955149e) (w 0x131419289570816 0xc9621a804f0fd6 0x28b44078ac3038d 0x7c0c04393812a))) (q (q (w 0xb6c00fc32b04e2 0x27c2ac878706b6 0xdd41c988f514c6 0xc9421a87eb098a) (w 0x304027823b0ec6 0x296c52f815705f6 0x1c8a04fc04f0476 0x268211dc0c111be)) (q (w 0x13c110823914f6 0x13c281809e8473 0xea41a58558813f 0x237c312808a85f7) (w 0x209c2ac82450f0e 0x10fc18780c10752 0x23d419882fb037a 0x1642045c09f06ea)))) (q (q (q (w 0x28b420383f902a6 0xd40ab84270122 0x2af404588f50ec6 0xaf4130843506aa) (w 0x27c18283990562 0x724099804a8117 0x8c40e7865f012a 0xea42b281570a4a)) (q (w 0x1b7c2f986e903ee 0xd5404586ed0d26 0xc141988375086a 0xd1a025cabd013e) (w 0x1e1c41a408b85ba 0xe9c3d4855905b6 0x2a9401a82cf0132 0xdd41aa825d0ec6))) (q (q (w 0x23d404583050662 0x12c1ca8abd013e 0x23d2025ca5f009e 0x16652f829b00b2) (w 0xea42ac87870475 0xdd404f88f50662 0x203c0f881f48117 0x304146854b02ae)) (q (w 0x1dfc0458763022e 0xcc41ba88f50752 0x1641ca831f098a 0x27c0258319009e) (w 0xe4c3b1404b94be 0xe641aa826102ae 0x27c182804f086a 0x12e02582390096))))) (q (q (q (q (w 0x7740c485330f5d 0x2ec46f855509b6 0x114202cc6f70bea 0x22e29986691032) (w 0x30454786b106b5 0x15643c3856509b6 0x233c2fc8358839f 0x1e1c299845105b6)) (q (w 0x16419883a90ab2 0x1194182884f03e2 0xdd4027809f0096 0x5ce18c817280b3) (w 0x7d62998a8b1349 0xc141cc82b70895 0x197c0fa8239813e 0x15942928231039a))) (q (q (w 0xcc41ba86930752 0x1194182884f03e2 0x1b7c1a685d3009e 0x7d604f804b00b2) (w 0x123454581c90cbd 0x27c40a086e50a66 0x12d4529821f0dc6 0xc14427805903ea)) (q (w 0x13c0258465013e 0x1643e7887e80b3 0x27c0258349009e 0x11544bb851480b3) (w 0x1bcc0a381af03be 0x108c1eb83f90fae 0x2ec0f884650ede 0x9ac1e6827683bf)))) (q (q (q (w 0x1f7c0528531059a 0x77c37c82330462 0x13a406e807900f6 0x1a5405d87cd0a3a) (w 0x186c2ea85f50dea 0x119419886f10d5a 0xea203dc1f1069a 0xcc403d80a5839e)) (q (w 0x25fa03dc1f108ca 0x1bcc4f88157084e 0x86c05284650c8a 0x7c4232833100f6) (w 0x197c0da822680f7 0x109c0e687d7148a 0x159429281570462 0x75c34982390752))) (q (q (w 0xd342e981f10662 0xaf4158807b0dbe 0x213c1cc82a3056e 0x13c02c8465060a) (w 0x29604f804b06ea 0x133c03c80b901b9 0x5a439a85750aee 0x1f4c1e48831089e)) (q (w 0x15942af89f109da 0x1ba4371882b0276 0x29425a86450436 0x185c36f85d30be6) (w 0x7c403d86a90dc2 0xa8c15b82bd0562 0x129c1ba8399109e 0xd340278465060a)))))) (q (q (q (q (q (w 0x1641f0809f0096 0x21fc49988dc80f3 0xd2402c8079072a 0x12e027809f0096) (w 0x13e12a8257072d 0x1f041958331022d 0x4c0078249049a 0x1aac35c82930d5e)) (q (w 0x119440084c507ea 0xc9c228804f0966 0x93412482570496 0x75c025824f04a6) (w 0x674429404b86ea 0x1e63b180598ac2 0x71a03dc04b14e9 0xf5c439409f8c4e))) (q (q (w 0x18bc43c40a5894a 0xbc062810c8173 0x44206ec9cd0c7e 0x23542b9413b818a) (w 0x31408681e882d3 0x2e631780b90eca 0x1bfa09dc0c90275 0x273c3b141cd8a46)) (q (w 0x12c1cd8a750172 0x77e2b08762839f 0x1e20fac5330ac6 0x178c53a81f5039e) (w 0x16ea03cc04b0a66 0x1ec43ed8737078a 0xa4c1ba882b0ab2 0x19f434586850d06)))) (q (q (q (w 0x56408641cf8d02 0x166c26581ec83eb 0xa4c20184a90166 0x1564497423987fe) (w 0xcc40458787124a 0x20ac11986948117 0x91402f814b02ca 0x1f6c3bf84dd07d2)) (q (w 0x166c2d081f10a4a 0x100c25482390b46 0x249c1ff808b08b6 0x17e33489390526) (w 0xa4c1ac80eb124d 0x210c16d89250cd2 0x12c0e788f100be 0x5f202fc375122e))) (q (q (w 0x1f6c1f481470f3e 0x8e425482130b36 0x19a4149892707fe 0xf2a045c4a308b6) (w 0x7c441c86950f42 0x1144493845b0472 0x22c19883190cd2 0x14cc02f84c51272)) (q (w 0x245c03c804b039e 0x128a02fc3750736 0x17c0ab40798632 0x3840fa81ee80bf) (w 0x22e0ce81cb01ba 0x3ae29985890852 0x3ac0b2c32110ad 0x245c0e7805f100e))))) (q (q (q (q (w 0x17e299804b0736 0x73c02f820b046d 0x17e48b839b0096 0xe6c4ca85890115) (w 0x12c02f867b0dca 0x17e02f86430a66 0x22e15e82b10f55 0xc041848a1b0ec5)) (q (w 0x1ec02f808b072e 0x72e18084e081d7 0x7bc10783f31315 0x20ac33041cf83d6) (w 0x98c1cb420b8cd6 0x29dc42b421384c2 0x273211cc3f902be 0x8e40e783f301c2))) (q (q (w 0xe5c02c82bd0562 0x17c478839b0396 0xc2450d4059833a 0x59402c40e18602) (w 0x67407088531436 0x16603d80eb0ec6 0x55a075c04b0e8d 0x22e4472408b8116)) (q (w 0x22c0b2c213072e 0x17c02c804b0e8e 0x176c4d381c88397 0xfe40ab815d14ee) (w 0xac449a84c507ea 0x17c02c8165057a 0x29140bd40598396 0x1804446884f03c6)))) (q (q (q (w 0x3ac3c084c70a66 0x17e02c876308ca 0x27c20b2c30511c9 0x14cc3d7859107ae) (w 0x213c10882150852 0x119407587cf02ca 0x17e02f80590ec6 0x128a0b2c9b714d1)) (q (w 0x1d8c02f846502e6 0x5ce49a805f80b2 0x128c0e5c3190ee5 0x12e415883f903c6) (w 0x1314232884f0732 0x73c18284a2839f 0x1194075805f02e6 0x148202fc0590ec6))) (q (q (w 0x1d8c02f82170f4a 0x273202fc05901d6 0x354075c63f005e 0x16242b085630c7e) (w 0x35602f807b0a66 0x37610b89cf01b9 0x17c02c807b01aa 0x384045839881ab)) (w 0x37402f807b01aa 0x1ee02c805f00f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(14,13356163207),(15,71939056228899660450095254),(18,936841641494454412),(26,9150666046528579223649),(35,544755278406032920444406988938),(36,6346400623068103917704),(37,1094496220117393467),(39,138553297944771),(40,7674710309364244242568),(42,309515236545801054768156917789),(44,9298253509369731408066),(46,52174511276858908223245567086349860904),(47,8966113035201688387766),(49,127242468005662085500534803),(51,954879131560116373),(54,116009685147786),(56,133605830647955),(57,9003105606937009897652),(58,8781708649257690849419),(60,1121530462600880339),(61,9150679556780054995138),(62,5792966772361025167496),(72,824256600088977543),(73,7932973744041330139274),(79,981904029939851442),(82,75264524574537829064302766),(92,73449401725068867697614982),(97,27203266172774358056132626),(107,119859250954395),(108,107214867234971),(111,4612122917624391098390),(114,121508719665298),(115,41875144472763757057525538908229812372),(117,1094478076094898315),(123,136354341593271),(130,161631833489447),(132,117660630597718),(133,873790146729820294),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(139,3579082731499056349243),(140,873791246241448070),(141,873793445264703622),(148,107214464712872),(149,2434136767347830231678982132613144),(151,130853629141127),(154,100067236446375),(155,95668787273862),(156,100066833784966),(157,1022419930287661190),(161,128103306305670),(162,1288115262180515862),(165,297269464196800530),(166,75264524673627466696597649),(170,76472970648196653763477643),(171,174),(176,1053944578930204810),(178,76473745663674068514472104),(180,199568944537692),(187,138554573168781),(193,4827778044966555561705354283794566),(199,11289920813158069854226),(204,1099011913835520147),(209,837769598330101906),(210,1089973376486105234),(212,11584825526706659303450),(213,36272091640008663909163026),(214,14020646961053199835196),(218,103916131229862),(221,1032498818955813392054854328346),(229,76473745663671322218782898),(230,1135039063197065312),(234,4169401060405856059451),(236,13577366650333239771233),(239,1117026864315777211),(249,3200310760734831579685125968665060945470816290),(250,7158178969948368552070),(253,126039482375448200147861563),(256,37783101309053563839152154),(260,12953542829),(261,1585399022444314678),(262,16980123835),(270,12953428125),(296,14499591248083033849922),(308,247614305093047990156351782930),(310,1468229559387750471),(312,13423403142),(316,8191327264458147504329),(317,74961592138866218084008086),(322,6198826668279404265606),(327,856689267492560266759206354970),(330,8892357580805304238225),(335,8781713157805590659276),(336,128656552321162),(338,1630361895557636173),(339,183624683593798),(340,517249969260297448407461202620828797698114),(341,12953493683),(342,307042076882487431396084695084),(345,1071985919098724522),(349,9335151511563211866284),(353,8043645193034236928064),(360,73148203422956718444920966),(366,2031845),(368,12470512451469814947858),(373,8191340775255217168518),(376,282280555164973319511150526504),(377,1089990970819895442),(378,936835044424687756),(382,1089973376687399081),(389,65893910491366068329742475),(390,134702188167317),(394,436899747497435195),(397,626472924476817990714052501698),(403,133603750527158),(413,136353804386393),(416,1094498968963309715),(417,999917323769503767),(419,8412692696941886718105),(423,9187505488733100589209),(434,76473561169208987493032109),(441,8634076146023963771018),(452,9335079443522806939842),(453,8412710713539151020189),(462,508966138500882524),(471,1022419931495751815),(472,1982691),(473,297137347494716228791800496162),(474,68916963058801972490772634),(475,601707171592830304607492587702),(488,1117014765660586081),(489,13282196222757367775272),(493,76473745663672971284521112),(494,131957033337000),(495,623996742093050394454129213640),(499,2974049),(501,1630361895557619754),(502,133605830877331),(513,37783212016547850265255962),(514,3579082731498519478331),(516,9298163401634934923350),(522,16175161566),(526,8670987648018593210506),(527,9298244511517399384236),(528,1135039063399170220),(534,9298280542513843822759),(537,118210050842771),(538,121510666248348),(551,508963939007823920),(558,37783396492990289057349692),(560,6751918194281941524528),(561,8191322743262307049606),(565,8781677098768578969739),(567,139104932790485),(570,9150688575525389566132),(571,3948017612972710477883),(572,1135041812513841332),(573,1135043461982617780),(576,1071957328373563561),(577,819735405792379001),(584,15053083658781287170102),(586,4612231007314788229180),(587,14362787926),(588,8892402629446632841386),(589,139102986346675),(599,100067639132328),(600,8458074324795364698291946002014234),(602,139104932995265),(603,134706416558269),(607,3948040131521341423675),(612,213859441066002),(614,2031858),(616,222655534088210),(617,224854557343762),(618,15089887040847405711394),(619,4169450593402942357552),(620,3514655),(621,3547451),(622,37783101309053563839332412),(623,119311374590104),(625,8412692694742863511746),(626,3547417),(627,10589552563342484930620),(629,1139547611030003880),(631,3187015),(632,3023135),(636,136905573982361),(637,3547423),(638,118209782366343),(639,1121528813333381289),(640,3350845),(641,139104933011672),(643,8966135553199758000274),(644,1089970077414260850),(645,109962371203209),(647,80273610948675),(648,131957033336999),(649,3416379),(651,37783211994004011390222362),(652,80273610948710),(653,1089951383434608754),(658,3547457),(659,1080944184179867760),(660,76473745663678469447049394),(661,702641815480746012),(662,129205167055014),(663,1116972981198831736),(664,15052993570294320398402),(665,1917155),(666,16040878255),(667,139104933011545),(668,4169450606598088638534),(670,3481935),(671,3514703),(673,282280555275775397087943393298),(674,623994323983066653078063677499),(676,2892119),(677,15791237168294584082458),(678,14020647011082119643196),(679,1121529911972389045),(681,3514715),(683,6862891425685662310458),(686,842270998598467723),(688,1099011914909311159),(691,3383655),(693,277331515939597768003812868140),(694,1071985919098314891),(695,3416427),(696,1080983763846643793),(700,9298280542513843830951),(701,4462655056206179551408873255616652),(703,1094498968694833299),(704,130854568714413),(706,1067415241073893464),(708,1094498968694874259),(709,1026942225639629000),(710,75264524673617571024830633),(711,4612203982417885093917),(712,1026919683100868776),(713,8634076146574324023435),(714,1558304301049856026),(715,9298276025712023183453),(716,132507124867277),(718,104580938887782971285930043),(719,481935743770910742),(722,626472924476854024459007885506),(723,106394770402113081545195617),(724,8191340772507713495179),(733,13356005721448725102683),(734,131951059804241),(738,9150287705671201398812),(739,810742502202212376),(741,9150422813660022513722),(743,7707909931336695836263705259753531),(749,133605092679827),(752,9298275989428407902297),(753,133605831188693),(754,8597182656227613229250),(759,133605831123122),(760,14362574876),(769,122060287959235),(771,819735405792378934),(773,837749804301860922),(774,864771402066083904),(775,1292583126337929242),(776,9335151511563212128460),(778,963869287847886934),(780,981864992377716826),(782,80273610948704),(783,64080595611984007657504902),(789,9003105606939157643476),(793,1032515441575152628765896966170),(795,1135006073687965820),(797,68916963058805820916039834),(799,1094478076094898330),(800,1949866),(803,1085498367852282029),(804,436899197539819542),(805,1080992017096827030),(808,15637995654),(809,106113342308496),(814,11585627231212207038490),(820,15704965226),(828,1121530462466654360),(840,1026919682631098536),(843,864790096045736000),(868,1134987379708313724),(869,14631485530),(871,76473745663672971553325268),(872,626471110534501579180253347979),(874,1085498366040285353),(876,7158160957197448724614),(881,981883686357368922),(889,98967590600800),(909,104581381609640741120475162),(913,16644915306),(921,1094495120471548102),(923,1504264404458881094),(925,1026942225639678146),(926,3383583),(927,2629919),(929,136349643227225),(930,157236270161942),(931,12483739706),(932,102261024579611),(933,2892063),(936,8966117539901095993546),(937,1026940026280878283),(938,122060489121946),(939,100617059221639),(940,100617059246215),(941,1026921332435419304),(942,130857723322563),(943,1753209),(944,2031830),(945,2031798),(946,8965991420966902775942),(947,14630723674),(949,8458388799046729633384101302468634),(950,130857655722157),(951,1139543212648366288),(952,136904768675993),(953,1139547611231568050),(954,9335137999664885547210),(955,3121505),(957,1121530463808848073),(958,963850593868234838),(959,3514721),(960,16175055023),(961,436899746758737942),(962,37782916774043986845720624),(963,3383643),(964,2892123),(965,37782879880570133010530333),(966,2580767),(969,122060556427459),(971,16980418780),(972,130853629173899),(974,3416445),(975,1121529912374952103),(977,14315123807345938333762),(979,8043627195683594010770),(980,68916963067816319242567830),(982,136352328237120),(983,1139547611231699122),(984,3383631),(985,194069171617862),(986,3416411),(987,1139547611231748312),(988,1134992872366907451),(989,837755299443515453),(990,8929061886975671803965),(993,16309330130),(994,228706002673756),(995,130854166061225),(996,1982678),(997,102265051201563),(999,2040037),(1000,132507124834505),(1001,3481969),(1002,138553096110173),(1003,1071985917487980717),(1004,1135039063399211180),(1005,3383659),(1006,3579082731499056414794),(1007,123616834470152191827386402),(1008,1094495120404332698),(1009,3948040131521341489211),(1010,999917328870465671),(1011,235852828254296),(1012,1080969470195408960),(1013,139103590629532),(1015,1094477526070509718),(1016,1094477526070542490),(1018,8966117539351138853014),(1019,942176),(1020,8966135555399117086874),(1021,1121530462063894697),(1022,873798944970449034),(1023,136349643382873),(1025,999919527894032538),(1026,157236001456153),(1027,1094498968359362743),(1028,100617461899411),(1029,414381199000559638),(1030,1292566082363932698),(1031,100617059377302),(1032,8634076146574324023500),(1033,4612122915974116999197),(1034,1982560),(1035,13356005721448725102666),(1037,1558304301452582941),(1038,12765709907790813421594),(1039,436897547735482390),(1040,157234122432534),(1041,12765709902292852490266),(1044,13577312604388663763017),(1045,193521630584924),(1046,436897547735875654),(1047,136905506873557),(1048,1657386792527921249),(1050,1558296054712647739),(1051,8966176086144348250251),(1052,4612208489316584456252),(1053,1121529913046376658),(1056,132506923163821),(1057,8191327264458147430594),(1058,23689642006),(1059,12953264273),(1060,999917878962176135),(1061,292766964886224918),(1062,1121529913046393045),(1063,9335151499467107565724),(1064,8966117539350199099539),(1066,1121529913046130869),(1067,133603213631638),(1069,100617260744872),(1070,1139547611231781084),(1071,118209782268039),(1072,999917328870596743),(1073,851282596369686674),(1075,1139544860908806301),(1076,9298276039463033012434),(1077,1085496717779509393),(1078,132506990764240),(1079,508966138500882520),(1082,1878069771875745852),(1083,1089990971155439762),(1085,139104932921525),(1086,14161469587),(1087,9335079443521531822237),(1088,139104932790453),(1089,14020088509751939129436),(1090,73148203422957272563351750),(1091,12802864578875546091543),(1092,76473450479736795956920521),(1093,132507124990153),(1094,1139544311555875029),(1095,8191327264457341984921),(1096,1135026962529263709),(1097,1139544311555612853),(1098,1491088),(1100,4612208489316651565116),(1101,8966104026352293486731),(1102,8966189596945109344395),(1103,29059375130),(1104,1135043461982617789),(1105,1139543212648243401),(1107,6369280803736230665563365718851643),(1108,133603213631654),(1109,1139547609687883957),(1110,138555109589116),(1111,32040223802813787805122594),(1113,37783101309056311880015901),(1114,16712106073),(1115,136351656935452),(1116,9187505488733838868674),(1117,76473302905787504613982402),(1118,1441220604597854264),(1120,827011049595584464770527141962),(1121,136903694917813),(1122,842273747780214938),(1123,623994324130717185555184304282),(1124,136905372663977),(1125,1135041812513890484),(1126,1135044011537268916),(1128,136905506881717),(1129,3579082731498653745226),(1131,57128644878783260614418486),(1132,1058448728716075162),(1133,14020088505352482938909),(1135,1558304301117038618),(1136,4464548965583463874585),(1137,1842008535437951003),(1140,986394433816969373),(1141,3579078226249758760989),(1142,133605831155925),(1143,981904030141407378),(1146,2031712),(1147,71032620132100024831377546),(1148,601707171482019217629267410998),(1149,1121529913046163637),(1150,846779546028318867),(1151,9150589446846235230297),(1152,114912589840528),(1153,6899906535768877908119),(1154,873796744135131270),(1155,8966135548799832473746),(1156,14564253830),(1157,999917328870326406),(1158,1094498968963571890),(1159,1094498968963571893),(1160,73450582456316567458594962),(1161,16174669994),(1162,1876088),(1164,1049460773398061206),(1165,9335174031210079281335),(1166,9187564047075276095689),(1167,14362869824),(1168,16107880560),(1169,12886392896),(1170,1491040),(1171,16107618416),(1172,702630267789516861),(1173,14362787943),(1174,1753270),(1175,193521630584920),(1176,1585335794821431325),(1178,1925342),(1179,16644571200),(1180,16912924796),(1181,8633927509091969974410),(1182,837768498281513018),(1184,8781677098768579002536),(1185,130854434496685),(1186,102816283992218),(1188,1504261105521393734),(1189,8966117537147685855366),(1190,8781708649256550097071),(1191,16175194339),(1192,1139547611231781052),(1193,16913186940),(1196,136905574187175),(1199,7969961829224555110547),(1200,1139543211641249949),(1201,8191345281055680061597),(1202,1139544860908757149),(1203,1135035757280059467),(1204,73148203409429978859077782),(1205,134704335896755),(1206,1049453623887872168),(1207,134702456807590),(1208,16980123821),(1209,8929061901823508857000),(1210,15772401839),(1212,1826982),(1214,15772016779),(1215,130857521504425),(1216,126039482375448200147902523),(1217,1121518367436062921),(1218,1080963972637270070),(1219,15772016813),(1220,1076478522535624838),(1221,9298276039463032750258),(1222,4612208486566060294173),(1224,16980123829),(1225,4929100957977402469016370397888576),(1227,12215058456),(1228,130857656164570),(1229,73450176591902205642440883),(1230,98968060395688),(1231,1067478468093370536),(1233,4612194984015663169596),(1234,1121530463741468822),(1236,136904768463029),(1237,1121529913985654965),(1238,1116991675178483832),(1239,1094495120471548039),(1240,118209782366361),(1242,15973703895),(1243,124806650757288),(1244,8412557571359201657000),(1245,1026919682631073959),(1246,9298276008122253246514),(1247,12953542837),(1248,1099011914909573335),(1249,1094502817254269082),(1250,4612194984015662907421),(1251,15975294731985484988436),(1252,8670969634171383144587),(1253,68915671624569631903293594),(1254,1094478076094898346),(1255,133603213631623),(1256,8412557571358731862166),(1257,8412557571358731853959),(1259,16711819465),(1260,1058470170803429546),(1261,118209782366355),(1262,9298280542513910939817),(1263,873798942822842502),(1264,1094495120404078731),(1265,563003285842878523),(1266,80273610948723),(1267,133050705985670),(1268,1491059),(1269,14630674522),(1270,119857236893723),(1271,12483190842),(1272,139104933011688),(1273,14631223386),(1275,119853948862539),(1276,15704416362),(1277,1134963187700703323),(1278,1982519),(1280,1089970077414260857),(1281,122609976393818),(1282,98967590600806),(1283,837755298705260571),(1284,1292601819713462301),(1285,8966144560948835467414),(1287,1094495120404390089),(1288,122607828852871),(1289,1441187618913443865),(1290,14966710438),(1291,16711983320),(1292,138555110088899),(1293,1099011913835569335),(1295,1982585),(1296,123315045737123898500644930),(1297,10588723865274370416666),(1298,12765583798204147130397),(1299,1414163272303001629),(1300,9335174031210683146397),(1301,1139547611231649980),(1302,1094492919233421465),(1303,9335169511665318731944),(1305,1751936542890541083),(1306,14020088509750865256508),(1308,7158183480145871257746),(1311,117660295028915),(1312,1080962878159519856),(1315,8781708649255677567146),(1318,122610244124758),(1320,9335169500120178032760),(1321,9335151511563211907253),(1322,1581117),(1323,122609975738458),(1324,127557778718873),(1326,12885844032),(1329,12987624852550708895836),(1330,684603224963620951),(1331,810746350761476216),(1333,999917328870596758),(1334,9298276039463033053394),(1336,1116991675648278696),(1337,1135026965348057115),(1338,16644522042),(1339,1022435325195247754),(1340,12953493661),(1343,106115154485398),(1344,76171477058537498595827762),(1345,1121529364297031849),(1346,16107069552),(1347,16242311280),(1348,10201489432),(1349,9335174031210079535255),(1352,16443252917),(1353,76171514204273409065935028),(1356,1288149350664855574),(1362,16644964464),(1363,1288077326143430681),(1364,134156727894211),(1365,7158178974346951868550),(1366,1585335794821455960),(1368,710634408741614520581082030106),(1371,136352395141240),(1372,133053390200890),(1374,1974494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114416d85370fb9 0xa4c23283750a66 0x1ec33e867b0d06 0x24d4045c04b00b2) (w 0x1fec468893c81ab 0xe54514887f1172 0x89a06ec67f08ca 0xc6442787d70a9e)) (q (w 0x10d425183050b16 0x22c06e80d5098a 0x119402f804b0cfe 0x140a045c05900f6) (w 0x11940ce8a1b013e 0x29dc4be853281ab 0x12d40ab89a51516 0x1ec23280d50116))) (q (q (w 0x120a02cc05900be 0x240078013100e 0x1194362824f049a 0x93433b804f08a2) (w 0x12e0258059049e 0x994027c24f1551 0x1e5c42e8465082e 0x17e04f845680b3)) (q (w 0x1ee2fb81ff0d01 0x25ca045c0d90ea9 0x27e251885b0366 0x281a06ac1390301) (w 0xeca06cc0f30e8a 0x376218842f02d6 0x3861be89b50dd5 0x14c20b5c0ed0bf9)))) (q (q (q (w 0x284a0b9c33d067e 0x29404f41cf8a4a 0x25bc251409f9192 0x84626c854a814b) (w 0x84e19483030945 0x14404f88c308d5 0x26404b81430a36 0x22e41328213012a)) (q (w 0x27f433686c10e16 0x27e21d83d707aa 0x128c28581b31361 0x142c42f40a5814a) (w 0x1424052834d0286 0x27c160841b009a 0xf5421c89fd0cda 0x276a04fc43b07ae))) (q (q (w 0x25c23140a58326 0x5ec0ac82fc8427 0x1342858027044f 0x19b4109851b0076) (w 0x2643ab403b93fa 0x22e41a4803b0427 0x19b4360870b069a 0x12dc1b8403b93fa)) (q (w 0x1440168029046e 0xa2c4428095009a 0xf7413e89190606 0x1b0425284a30bca) (w 0x89a11cc9fd0cda 0x27f43368239025a 0x25c43e8328844f 0x19b410982270a36))))) (q (q (q (q (w 0xee212803b13fa 0x8e617b83110a85 0x8ee16483790755 0x1a7a124c9710a11) (w 0x92446542539522 0xd241ee84a104a6 0x92634f842b0f92 0x25c410682fd0a11)) (q (w 0x94e4fe866d02ae 0x15e423c8a150bc9 0x128c0ab86c104a6 0x128c2158a91094a) (w 0x5ea129c7c90d3e 0xbf411b81c503c6 0x55c1298249025a 0x13344fe866d0d3e))) (q (q (w 0x3f4169809e8493 0x71c4d888b9063e 0x6dc10c82ab0946 0x1094385816d0a12) (w 0x2a0c36087c9047a 0x55c1248727046e 0x27f4336869f099a 0x924393842502fe)) (q (w 0x1dfc2a5409f82ae 0x38405a83a90493 0x166407685fd0f7a 0x6c425183311172) (w 0x1c2c0e181af0366 0x1a1c4fe866d0d82 0x1e02129c6fb013e 0x3840b54255863e)))) (q (q (q (w 0x9940fc88990b32 0x11c40dc84730e5e 0x128c1ea845b036e 0x1f243858255094a) (w 0x27c34384250d82 0x2ac4410416b8df6 0x3b42fe80e1016a 0x11cc39782650b32)) (q (w 0xf540db84710372 0x5ac19884a50946 0x1a1c12981c70106 0x42c0ac802b005e) (w 0x1f2437d870b014a 0x19b409984250d82 0x1cba015c91313fa 0x3b426185fd00aa))) (q (q (w 0x6244af873b093a 0x276c43e806f00ca 0x10e421b86870216 0x5bc0b681511116) (w 0xac284899f029e 0x1c2c09681331226 0x1bec31686bf0e12 0x1b044fe866d0f92)) (q (w 0xae2128181084a 0x19615383c50549 0x1940b987df03e5 0x15bc29e85590756) (w 0xcf427984f70e7a 0xf0c4184065859e 0x1f6c29f857d058a 0x100414883e90ae6)))))) (q (q (q (q (q (w 0x19407988e30a62 0x1c2419e833f059e 0x27c37d862d0d7e 0x69c0a387270e32) (w 0x1cbc23882ba80cb 0x63c0ed81f103f2 0x2f426d80010a1a 0xb3c1d6881f0aca)) (q (w 0x1c8428481a700ca 0x5640ae81510d0e 0x604096817f028e 0x25c28d862d0d7e) (w 0x177437d809f0132 0x27f433687c9012a 0x601587270106 0x275c31d82af05ad))) (q (q (w 0x1c2c06086eb0076 0x16fc40f80b3098a 0x40158727059e 0xee37d87c90106) (w 0x564032c90302f5 0x207c059803b0d0e 0x1f2404c80970a36 0xb3c04189fd0cda)) (q (w 0xee01587270df6 0x1960ac80d100c9 0xf742df89d7044d 0xc0c442806505fa) (w 0x129425185e50646 0x4262803b0662 0x1f2404c80970a36 0xac36089fd0cda)))) (q (q (q (w 0x6940d989588003 0x40e381c90056 0xee00589fd0cda 0xb4421680d102a9) (w 0xec0ac817f098a 0x1f240e3802b0e16 0x40e48133025a 0x2e00589fd0cda)) (q (w 0x13043758375097d 0x25a416783a1085a 0x71c0e487270df6 0x1a1c4fe866d0f92) (w 0x16044cf81530e42 0x64c4c4850902fe 0x2c085843310fa 0x4cc096802b0e16))) (q (q (w 0x1f2400081c70392 0x64fe866d0d82 0xbaa005c08509a5 0x3344e5402b8742) (w 0x193c00084cc8077 0x29c02b80f28003 0x9f43254057810a 0x56c0bf406f894a)) (q (w 0xa2401340a7884e 0x66c03481ee804f 0x5560cd81c701c3 0x71c099819b0215) (w 0xc6c281416b8392 0xf9c2dd418f9516 0x3400381828327 0x180c3534183930e))))) (q (q (q (q (w 0x76e2f2849e834f 0x36654c80d90cf5 0x7ce1fa82af053d 0x1152113c12d1429) (w 0x291a0d7c1b7035e 0x14c2129c4c502a6 0xeb212ac333066a 0x273454342578672)) (q (w 0x4b438389d084bb 0x98e0f281c684c3 0x5b413187f1150d 0x18fc543426184c2) (w 0xbc12e426384c2 0x98c13086bd02d6 0xbc3f78a86805f 0x1b42998806805f))) (q (q (w 0x1b60ac815b1152 0x273c03680e10a4d 0x264293415b805e 0x121c36b4261812e) (w 0x56c393802f04c2 0x9864548a8682b7 0x8540798a090e55 0x1ba40db85fb1482)) (q (w 0x256438f80b30192 0x5fc21381ef00ca 0x56c0ac8aa50106 0x984096802f0386) (w 0xbe0ad815904ba 0xd7a032c4850001 0x8c056415b85b6 0x50c4b6804c8047)))) (q (q (q (w 0x976213894c8287 0x66e0cd819d13cd 0x66e0cd8099147d 0x98626287d903e5) (w 0x98e45c834f0139 0x66c0ac81c302f5 0x9de18182f28337 0x128a0cdc19b02ad)) (q (w 0x1a5213bc87704ee 0x3243ea427d9252 0x15b4463428981a2 0xa120afc4c502be) (w 0x722142c0030072 0x2774001819b026e 0x244a09bc19d0322 0x72209bc13702b2))) (q (q (w 0x674216828b8336 0x11f45334137826e 0x67426284810a12 0x8dc0f181570322) (w 0x4b43ad41e38412 0xa461048157137e 0x78c0e28493122a 0x78c14881c48537)) (q (w 0xee42b08a0083c7 0x1c3c0908127077e 0x49e14d81e30412 0x78e25e846d143d) (w 0xa4626289b50095 0x13040f184750ebe 0xd8431541e3897a 0x28ba14dc5e308a2))))))) (q (q (q (q (q (q (w 0x89c3ad87eb0742 0x78c10f82210436 0x86c113875a83c7 0x78c11b83bd043e) (w 0x8dc1138a5083c7 0x1d2c49841e383c6 0x1b6c2ef88ff154e 0x170442386ed0742)) (q (w 0x86c55b85fe8437 0xbe422181aa8437 0xdec475889900c2 0x156c11d41ab83fe) (w 0x163c39682390c66 0x7fc1bd870d00c2 0x271a030c1890176 0x289440585550142))) (q (q (w 0x177c0d5833f00c2 0x6f42e080fb137a 0x17fc05d81ff06f6 0x78c398821b156e) (w 0x18611e81270d12 0x28611382dd0eb5 0x11f404f8a2d0ec1 0x2ee030822f013f)) (q (w 0x20c0e38195143d 0xea42b284fb0e8a 0x28405d80610ffe 0x3e42e140bb82ae) (w 0x2ec1bd87d5047a 0x2ee0ab81e306ae 0x6ae0ab8a790141 0x6540e3808301b1)))) (q (q (q (w 0xd5c0d58ab9024e 0xea42b284fb0142 0x18405d868b06f6 0x6ae093815703c6) (w 0x2ec0d5809f0b95 0x55c030822f0142 0x160411b409f824e 0x55c04f80a1898a)) (q (w 0x11fc52b875e813f 0x6ae04f80610177 0x78e1d582cf0e55 0x86e37a848b1499) (w 0x13143e38a790de5 0xe8c04a80fd0142 0x144c32e40fd8436 0x7c405a882109e6))) (q (q (w 0x3f407c82370bea 0x20c093867d098a 0x71c0ca8814816b 0x89c379823d016a) (w 0x3f60d580b58142 0x156403083371261 0x1b4c1c3873d09ce 0x1a0438e85f7028a)) (q (w 0x192093c0b5024e 0x2a41a982ff035e 0x26a44ac84a307aa 0x29fc04181270ec2) (w 0x6d410c81f11322 0x1172093c237036e 0x27c37786eb11fe 0x10240d784a300c2))))) (q (q (q (q (w 0xe84190831f012a 0x8640db8127061e 0x2d44c8823703e2 0x1d6a030c23d14fe) (w 0x184050809f8f9e 0x55c030c0fd044e 0x201c43e85068143 0x17c46840b5833a)) (q (w 0x250202fc19508d2 0xa2c0e240fd8f8e 0x4441268806824f 0x4c409341ab821a) (w 0x7161de899e8263 0x1d4203ac42700e9 0x119422842198742 0x886148829a8437))) (q (q (w 0x1262015c0050055 0xe043c5422f8846 0xa2e21186468473 0x210a142c11d0509) (w 0x180c2f2429b8c06 0x41e08388ae8547 0xf420c1c4230305 0x4742c642a58926)) (q (w 0xaae068855c854f 0xfaa07bc0a101ed 0x12ea158c35f0892 0xefc1de870b0096) (w 0x23dc4cc800c8577 0x27c07b42bd898a 0xa1c0c78352813f 0x27c447681c90152)))) (q (q (q (w 0xbf409685330a06 0x24544b88975013e 0x13a054c0f70926 0x1762054c0a908ca) (w 0x81c04f418f8916 0x2a417e4207846e 0x87c050809f02ae 0x8dc11e8991041a)) (q (w 0x1844ba40a981ee 0x24ec11b421f82ae 0x87e0ab8127043e 0x182c29582cf1165) (w 0x18743648527002a 0x27c10e820907da 0x4b405480f71356 0x55c299821f0266))) (q (q (w 0x8745488578843b 0x87c07b89590152 0x1860ab806112ea 0x724485896b12b1) (w 0xe3c329421d838e 0x260c2c9809504ca 0x2454174884d1216 0x3c00180f70926)) (q (w 0x3da10fc53300c2 0x8760308003043a 0x194245821f0b65 0x1960ab89750b72) (w 0xc54041821d0b65 0x1942da889101be 0x2a42db85bd0b86 0x81a032c0a10b5a)))))) (q (q (q (q (q (w 0x49c0ab8209025a 0xc2a032c065040f 0x1cec3a983530432 0x1294013804d0502) (w 0x119c0bc80390286 0x6dc549846b013e 0x124c48a8959025a 0x81c00780030152)) (q (w 0x3ec07c823700c2 0x9e03280f7047a 0x6d40bd81510455 0x8dc11e80f9004e) (w 0x81c03280610152 0x28455e402782ae 0x57c20e4027804e 0x10340f984388073))) (q (q (w 0x10840b8864080c3 0x97c1d0829f111a 0x89c0ab4065898a 0x19420782bd013f) (w 0xe84262825f053e 0xf7a032c84d0ec6 0x2861d58a63058e 0x1f8a054c84d0ec5)) (q (w 0x2ec3a1871d06f6 0x12c42ad40bb88fe 0xdec06081f90142 0x29d405d86ed0e62) (w 0x28626289370e46 0x2840ab8095003d 0x2a4013819d11ea 0x23b412f825b098a)))) (q (q (q (w 0x114422d85ef109a 0x22341d0806505ca 0x12543dc8556803f 0x29cc38d4065915a) (w 0x35c01480ee8143 0x39c074402981b6 0x2ee06085948153 0x100a06bc37b11c1)) (q (w 0x1a0c34285e9016e 0xa7a073c67b0d16 0xaf2077c04302ee 0x3e626280f78eda) (w 0x206186857f0101 0x3e207ac0f50b6d 0x13141d0815712fe 0xb0415a83f481f7))) (q (q (w 0x13444a4143898a 0xacc0a982610286 0x13144cc84a51172 0x142c0c041438742) (w 0x12943b881430692 0xe8401c8327098a 0x3ee3b180fb02ae 0x156425481e30dfd)) (q (w 0x50e279873d0f3a 0xaf4086812d10bd 0xfdc3ae815302ba 0xe84262814307fa) (w 0x3de40780f68287 0x13140a180d90106 0x55c01c80fb0b12 0x15b406d41438742))))) (q (q (q (q (w 0xe843ea814282bf 0x5c612982288287 0x2a408180ef01d9 0x7c148807f0286) (w 0x5c4262858902be 0x9c0ab83a10072 0x25407b40a981f6 0x131407d81570152)) (q (w 0x13140bf40a98742 0x54c40782bc81df 0xc8401c807301de 0x2a422d84510742) (w 0x68422c403982ae 0x1f4425240a985da 0x1cc132847b07b2 0x55c053801f064e))) (q (q (w 0x18414f840f057a 0x13141d080391332 0x103c15e81570f8e 0x131401c8061053e) (w 0x3f40ab40398742 0x484030c11d098a 0x3ee096815681ef 0x11408180db008d)) (q (w 0x116201ec041007a 0x71c022c1c30642 0x1e64538404792f2 0x128c0ab813313be) (w 0x1314126831912d6 0x5411c860a81fb 0x54429586c90c32 0x55c099817f028e)))) (q (q (q (w 0x11c07e87c30b22 0x3dc2c48039098a 0x29c2023c3a112f2 0x42c27c80ef02a2) (w 0x3dc2c4804f08a6 0x3be4bc81570266 0x1dc422686510655 0x3bc23d89b1069a)) (q (w 0x11400f81570266 0x54406d40ef92f2 0x36e2c0817f01da 0xc643e1403d807a) (w 0x9c01e40fd942e 0x3f44dd803d82ae 0x3dc14883a1098a 0x3bc03f804712f2))) (q (q (w 0xf207ec589003e 0x7e406b403d898a 0x24f43718697135a 0x23d401e86370b8e) (w 0x11c077807f01fa 0x16241d0801f0522 0x11442b80f7004e 0x13144a1403d92f2)) (q (w 0x15143dc876a808b 0xeac073855b13da 0x249406d85bd0faa 0x160411b829100fe) (w 0x13140bf816f009a 0xc6425285110506 0x11ec002890705b6 0xe84022807308b6)))))))) (q (q (q (q (q (q (q (w 0x5c00f8039026a 0x11e08e803d0272 0x1e1c3e981d90141 0x249c33485590abe) (w 0x3d42de88910756 0x11c01180af0102 0xf240bf816f009a 0x12942888283098a)) (q (w 0x11ec00289070632 0xe8400d804500e6 0x47409a8139002e 0x6e00f8039007a) (w 0x2252011c37b13e5 0x1cc23d801b029a 0x4d409c8009008a 0x47401e801f098a))) (q (q (w 0x7e0b686408037 0x1bba00dc01b12f1 0x1234303404592ce 0x24e40118882808f) (w 0xcc41d6855b0f3a 0x25643cf82cf08b6 0x107c3b18669124e 0x249425784c50282)) (q (w 0xf401c83a112f2 0x11943b1401b8036 0xa5436a402380e6 0x203a01cc4c504ca) (w 0x18201ec157012a 0xe8421f801b0576 0x21740ba859080c3 0x7a039c7af1456)))) (q (q (q (w 0x1314320401f898a 0x7c26081c500ff 0xaec03082910eb6 0x8c1d0843f0036) (w 0x1e410d401f8036 0x7a00dc01b08ca 0x1d8a011c01b03be 0x11340e3801b8036)) (q (w 0x6a011c3210046 0x6e011801f100e 0x3e40ab401f8a66 0x8e00d85330742) (w 0x186515817510b9 0x8a03cc08701bd 0x13140974081844e 0xfc442e87628143))) (q (q (w 0x20414884c502fa 0x23c03e40d78036 0x5044f8876280fb 0x35e011808101ae) (w 0x37c0fc80870cad 0x27cc3a389971072 0x10c02682c71272 0x1d8c4ac88b908b6)) (q (w 0x10e1dc824f0662 0x2494021879f0ec5 0xe8408e801b00fa 0x3fa021c023027e) (w 0x4fc021804914b2 0x13144bf80a70302 0x28408c8081023a 0x8c4be801b049e))))) (q (q (q (q (w 0xfc4489404381ae 0x20bc3b1404990da 0xee4021886b0072 0x8c00d824f0102) (w 0x20bc3fd88ba8073 0x93c148846510ba 0x1d8c011801b0772 0x89c01c88948087)) (q (w 0x7e00f81570046 0x93c26282a70ec5 0x7c01380230036 0x7c01380428047) (w 0x25e200dc01b0a66 0x7c451a845b12b2 0x20ac2ad879d046e 0x9c0118763124e))) (q (q (w 0x27ca011c37b003e 0x8c49c4039804e 0x7c01383a10072 0x7c01389250036) (w 0x126c0e588808037 0x234200fc01b0522 0x6c23484550632 0x249201cc8f50047)) (q (w 0xe600d8039032a 0x8da021c4690ec5 0x1d8c4688319035e 0x13e43b1407d8036) (w 0x2ac18f80b08103 0xc6419080ae8143 0x2840dc81b108aa 0x80c44c40a18036)))) (q (q (q (w 0x2ae45687ad116e 0x35426280170301 0x6c08f84c50142 0x5e03e810102ae) (w 0x28600d82ed0331 0x17fc54081bf1319 0x1eb445680650cde 0x1e9c29980a880cb)) (q (w 0x1f540db81b300ca 0x11b422d83a108d2 0xe403e801b0102 0x2b401080d480cb) (w 0x1944be817f0126 0x28643ea80ab0662 0x116c23481b908da 0x13140ab80170102))) (q (q (w 0xe400d811f0742 0x8c3b1401780fa 0x27cc0fd87468043 0xcc41d4855b1272) (w 0xe401081970946 0x7c3ea801b08d2 0x1a2a010c3a10ec6 0x8e3dc85e90406)) (q (w 0x7c401181970f4d 0x28400f83a10042 0x7e00d876308d2 0x17ac04388b50c91) (w 0x11a432b86930b9a 0xe8400b8763003e 0x5e03e80390036 0x156a00fc46d12c9)))))) (q (q (q (q (q (w 0x248c55687471302 0x1d8c25183311272 0x7c03e80391406 0x65c0d98291002e) (w 0xa407440218036 0x23ec1d781568047 0x1d8c47d813b03d2 0x5c010820f03d6)) (q (w 0x20d43a340298036 0x14cc024892680cb 0xeac41582c702ae 0xb6c03287870ab2) (w 0xe4010845308aa 0x27cc00d80430052 0xdec49c40218742 0x7c01c80211406))) (q (q (w 0x5e148801b002e 0x165c23f89fb0ecd 0x65419081c6803f 0x362010c0170036) (w 0x169c011856509f6 0x2dc0dd40238206 0x171447f85cb0bc2 0x13cc39e85590752)) (q (w 0x15aa014c7d501b2 0x12a412282f703fa 0xd6c51a823b0b3e 0x23fc2e585e10856) (w 0x1e0c1d48a6304ea 0x1564279879d0f6a 0x2cc00f80f30e7a 0x8c014803701da)))) (q (q (q (w 0x71c51c808314ee 0x6e42368a190bb6 0x11542a7845908b6 0x6545168021035e) (w 0x6c01c8017004e 0x1e0400bc3a10522 0x7e0fc87848037 0x861fa81c507f5)) (q (w 0x8e404875913bd 0xa60848027092d 0x254201cc29d1135 0x1a12021c4130fae) (w 0x44422c4049859e 0xca41b7890500d2 0x8641748849053a 0x138c22a4065802e))) (q (q (w 0x1f6236849b009e 0x4409485ef0c3d 0x342c88007136e 0xb2c510400780fa) (w 0x1d8a03ec3a9075a 0x22e4183827b14ee 0x14cc0328297068e 0x2cc0ee8189121a)) (q (w 0x8641b788a70062 0xba41d086b50e06 0x1d8c45c89ae8103 0xa740358a77021e) (w 0x2cc3f08a0b1006 0x1154299818903ba 0xdd4256845b08a2 0x1c0c1d082e90102))))) (q (q (q (q (w 0x2063ce85130d6a 0xa2049c4850d69 0x1f8402540a18916 0x1400b894a8157) (w 0x2b600b84c6800b 0xdb2057c76511b1 0xba416c8901056e 0x80c2fb40d5941e)) (q (w 0x1cfc3a240d78e3a 0xffc1ce40d9917a 0x39e16785fa81b7 0x2074ca6d1091) (w 0x3be24480ad815a 0x288a00dc01b0001 0x260c1c540f583f2 0xba435a8703002e))) (q (q (w 0x96c444839e81ef 0xedc299829b04b2 0x3e607b82e9002e 0x1ee03d80810ab5) (w 0xc6c37a871d0752 0x75c07b80f90662 0x1d8c24686b50e06 0x6f4247849706ea)) (q (w 0x125c02584890002 0x6f42448001091e 0x23244688a048103 0x6f43b184890002) (w 0xa4c3ee40f7891a 0xb6c17489f306f6 0xd1402c871d0662 0xd2404084890002)))) (q (q (q (w 0x12343b1848f092e 0x1660de84230cd2 0x241c22c806b0009 0x125c4a78059000b) (w 0x75c2448001091e 0x1bd40778059837a 0x12340de848f092e 0x16e207bc0f701df)) (q (w 0x51207cc48d108e 0x1f2c02a80f50382 0x1c0435981d70bee 0xbd202ac48d0c42) (w 0x1a6402a85b90082 0x3dc030871d01f2 0x20437a84890002 0x10624681bd0ec6))) (q (q (w 0x3bc00280650a65 0x4247849705d2 0x1ad40de81d70912 0x19a202ac081091a) (w 0xdec043859f0516 0x1044cb805513e6 0x1bd407b80610e3a 0x6f43b184890002)) (q (w 0xa6a020c48d0102 0x1054334405584f2 0x15643c383590526 0xdec02a82db0756) (w 0xb1c00b85030e3a 0x122400087630dea 0x6f4020848f092e 0x1642634081891a))))))) (q (q (q (q (q (q (w 0x123437a80170102 0x123c24b84890002 0x3544f94059837a 0x104417829500b2) (w 0x12343b187030d6a 0x6f42478497002e 0xe9a020c4890002 0x8641ba838f00f6)) (q (w 0x22e418d82970e3a 0xb3c35a87030662 0x14cc0208927091a 0x75c3b182e9000a) (w 0x123c24b84890002 0xa343d94059837a 0x146406380ab1056 0x9643db839f0072))) (q (q (w 0xa6c151826706ea 0x16439989af00ca 0x5c00282cf0a66 0x1d8c020892703ae) (w 0x123c24b82e90d6a 0x1bd42448001037a 0x125c3b1882f091a 0x122400081bd091e)) (q (w 0x1bd41bd81d4800b 0x1c744f98041124e 0x424680050a06 0x1660de87630912) (w 0xb6c194808301bd 0x1c744f9801700b2 0x123c24b80050a06 0xb3c3b184890002)))) (q (q (q (w 0x6f402089270dea 0x1e44cb4059891a 0xb3c00289f3069a 0x16437a8041124e) (w 0x6f424784970ec6 0x26a44cd4079891a 0x14cc1e4821b08a6 0x11941fe841110de)) (q (w 0x1e449c885d1456 0x16419888b90dea 0x424784970096 0x10449381d70912) (w 0x1ad438181bd0ec6 0x218a002c005091a 0x119410d845305da 0x299437a40419456))) (q (q (w 0x1e60a3817a80b3 0x183203dc00b02e5 0x2060138099012e 0x1742043c1f90a99) (w 0xde43d14097831e 0x243400040c786ee 0x3be0fd800081ab 0x207ac0271259)) (q (w 0x11b452940f788b2 0x3f63b9800081f3 0x772080c8b91101 0x2081c0c103f2) (w 0x10fc0d2410985d2 0x46623480008217 0x2090c4510001 0x1d94000412988aa))))) (q (q (q (q (w 0x4d62328000825f 0x209cc2e70001 0xbb4000413f85de 0x5360ce80008287) (w 0x20a9c1a10001 0x1f84000415f833e 0x5be21f83b082db 0x20b8c8070001)) (q (w 0x21a400041758ff2 0x5e642e800082ef 0x20bec7ef0001 0x10fc442417f8a9e) (w 0x6562f18000831f 0x20cbc5ef0001 0xc6c00041998e66 0x67e4688000833b))) (q (q (w 0x20d0c8510001 0x244400041a591da 0x6c64878000835f 0x20d9c91b0001) (w 0x23e400041b591f6 0x6e63d78000836f 0x20ddc98b0001 0x26bc00041bf9326)) (q (w 0x7164e080008383 0x20e5c9cf0001 0x273400041d58ac2 0x78e4f8800083bf) (w 0x20f5c9e10001 0x270c00041f38b4a 0x7f6507800083f7 0x2101ca0b0001)))) (q (q (q (w 0x140c00042079456 0x83e44980008413 0x10b210ec8550001 0x14a4000421f887e) (w 0x8ae21f87c88453 0x211cc43f0999 0x10fc17e423b87b6 0x94e42b8000847b)) (q (w 0x212cc5890001 0x176c000425b8682 0x98621f82d084bf 0x213ac6d10001) (w 0x1c40004279913a 0x12e025800080e3 0x205cc0b90001 0x3ac00042198432))) (q (q (w 0x9ee193800081d7 0x2140c7f10001 0x86c00042838d9e 0x13e02780008437) (w 0x2036c06d0001 0x10fc46642218442 0x9de21f82768517 0x20d5c1ab0001)) (q (w 0x20ec000405f80be 0x18603080008523 0x2021c0430001 0x194000416582ca) (w 0x2ae055800080cb 0x2039c0730001 0xe40004017802e 0x2a605480008073)))))) (q (q (q (q (q (w 0x2003c0070001 0x2bc00040418082 0xa5641b8000815f 0x214dc7f50001) (w 0x20bc00040e981d2 0x2d605a8000853f 0x1d82000c0f90001 0xac207cc239002e)) (q (w 0x4241b942a78526 0xace08f84ea8563 0x199a15dc2cf1059 0x4a215ec66f08fe) (w 0x21d428f42cd8312 0x71409a876285a3 0xf5416a843c85a7 0xb5443f896085ab))) (q (q (w 0x80a092c419024a 0x6bc06a807100d6 0x1c645c876280d7 0x42440186650cb6) (w 0x1342d541af802e 0x181c13f802d05ab 0x7f40d781c10332 0x5d40b6880304ca)) (q (w 0x54c08480170cb6 0x1994299806b01aa 0x19c44228930805b 0xdbc2f380b305a6) (w 0x5c197808312c6 0x66433083310212 0xb20bac66500d6 0x22e40e086071392)))) (q (q (q (w 0x42400b865b1006 0x199403580d502a6 0xcbc00c82d4805b 0x156439e80f30106) (w 0xafc0e083310752 0x3441cf81b7056e 0x5dc01680b3019a 0x19940358109002e)) (q (w 0x1ea20bbc19506ea 0xea41c68565113e 0x704198866102ee 0x42400b80d1036e) (w 0x5de1ba866500d6 0x5da016c02d0579 0xb52016c02d0166 0x6943a98265056a))) (q (q (w 0x6dc0e0826f0032 0x8641b7817501a2 0x199432d806b005a 0x1c2016c109002e) (w 0x199432d8533052e 0x70410c8071805a 0xcbc484829a82eb 0xc40ba860700d2)) (q (w 0x42400b821906de 0x77422d82cc8063 0x19c432a81ff1132 0x18e4296853282eb) (w 0x68406881110fca 0x179c05580b302ea 0x5c1c583890b16 0x136c1ba802d0212))))) (q (q (q (q (w 0xc4330892f0aca 0x2ae198865b0cca 0x19ac05583490579 0xe340ba85e68157) (w 0x3cc04187a9071e 0x13ec08480170166 0x19841d4856509b6 0xc41ba83310cca)) (q (w 0x5d40fd843a82eb 0xc432d86650e76 0x5d601680ab129e 0x4443f281810c71) (w 0x5d403881a10b52 0x42400b80ab129e 0x1dbc1054071805a 0x1e742ac88db0ce2))) (q (q (w 0x20841fe84f30e7a 0x7ac32a85e707f2 0x1a430389c90072 0x704018837506ce) (w 0x154151829b0106 0x1a6084801700e2 0xea416484d302e5 0x1cf429e8559058a)) (q (w 0xcf415440ab89ee 0x166c1d583a91056 0x247433541758ab2 0x5d43d887370ec6) (w 0x20842f383910ce2 0x2ac31c80af0caa 0xdd432c86050cc6 0xf8404182670062)))) (q (q (q (w 0x664138827300aa 0x172402983ef051a 0x116c0168111011e 0x5b414e89050252) (w 0x5c14d865b00d2 0x198408480710382 0x18e2018c02d0a66 0xb601680310a6a)) (q (w 0x1dea018c6671256 0x102c0f981351146 0x7641ff81ac80a7 0x156c3ce855f0fa6) (w 0x1c62cd808680d3 0x183a043c7cf05b9 0x1a2c047c7450182 0x143a340ab8dde))) (q (q (w 0x19cc45986a2815f 0x17ac34a869b0d3a 0xeb42a483168253 0x5de0bd815682eb) (w 0x420c0c08704c9 0x21c0064011810e 0x68604388b8801b 0xe2a0cec0870339)) (q (w 0x21c1a741ad810e 0x7660438940835f 0x272a0eec0871371 0x21c4e941f3810e) (w 0x7f604387a883f7 0x1a420ffc0870405 0x21c1da4203810e 0x60e04381828417))))))))) (q (q (q (q (q (q (q (q (w 0x98a01dc0870075 0x21c0b24263810e 0x1ce043807282cb 0x9d2003c087000d) (w 0x21c0804265810e 0x1ae043806a8203 0x2492029c08700a5 0x7ec0934087804e)) (q (w 0x1aca091c12303f7 0x6f40574267891a 0x9be23f86c2815f 0xa4213ac47f0d65) (w 0x122c35942918272 0x20842f6429b8d4a 0x20c14a80390cea 0x42400b890b0a1e))) (q (q (w 0xe613386590056 0x9040e083310575 0x1aec14d86ad0486 0x205c10d86c6852b) (w 0x91c01c86b70a66 0x150427d829b0212 0x1ab439b853b0ade 0xa5412086bb0486)) (q (w 0x91e13a86c28073 0x244c31e40398072 0x9ba01cc1eb0072 0x19414b86b30342) (w 0x16c2032c219047e 0x6415782b5009a 0x196404c832f0542 0x42410c803904ce)))) (q (q (q (w 0x143a00cc065002e 0x99c32c80190056 0x97c32c40198072 0xe3c069404d84ce) (w 0x2640ff817d03fa 0x99c32c850f0fca 0x6401c8109002e 0x234a00cc29b009a)) (q (w 0x18f201cc2450486 0x13614d80170f02 0xcc41bd82090d8d 0x1ab4167882d0072) (w 0x1aec35482430482 0x661238019009a 0x1aca01cc1f7144d 0x80a00cc019090a))) (q (q (w 0x2042026c1230262 0x297400b4065873e 0x6400540d3923e 0x48e00b83a28017) (w 0x4ec07b824d0db1 0x72c0a680c9018a 0x3261718180818b 0x9f209dc80d01e5)) (q (w 0x7c435786ff0172 0x5f6299823a8173 0x7b20d2c1a50505 0x16436941eb842a) (w 0x12940a0812680b3 0x85c01f857a83ef 0xa2c0d08345072a 0x10cc28c8141094a))))) (q (q (q (q (w 0x1ad401e8131024e 0x53c0ab403d918a 0xf450281f3007f 0x2dc34085f7118a) (w 0x27a41d086e50182 0xf6059822b0472 0x1df205bc01904d1 0x4bc0db80d504b6)) (q (w 0x35412c810e8263 0x12340988029005a 0x5a098c48b090a 0x4dc5554017950a) (w 0x8c409e805c826f 0x17629284db0466 0xe209ec3a10561 0x3ca0a0c8210f1a))) (q (q (w 0x64268414f8016 0x7ce00c84d2836f 0x14c20fec0190f45 0x6412842178032) (w 0x8ee00c84c88433 0x52a11fc01911c5 0x64510414b8032 0x90e00c8a328483)) (q (w 0xaa2122c0190559 0x6406142478032 0x5ce00c81728187 0x952095c0190255) (w 0x6403e42518032 0x31e00c80c680fb 0xa0200cc01900f5 0xbc0ab407b818a)))) (q (q (q (w 0x6fa062c927005f 0x13ec0a241bf804e 0x24b20a2c3ab0aca 0x254a12ac9e900d6) (w 0x4241b742598742 0x1ae054806a84cf 0x24e2054c7571271 0x1b72054c0a90132)) (q (w 0x6e38e848b0036 0x14cc022815b01ed 0x13cc37787b5014e 0x2cc36480f30556) (w 0x20c036828101c2 0x55c0a681cb038e 0x38611d80c6814f 0x82058c1af0161))) (q (q (w 0x6ac0234021936e 0x11e28c84850a32 0x24bc36481f900d1 0x1b14198821b0c3a) (w 0x6fc245847f034e 0x4744f2827b01ee 0x10940b080150a4e 0x4341268111084e)) (q (w 0x11c30584c50a32 0x2b43be401582ae 0x5428c848b090a 0x1e4c1c8808a802b) (w 0x22ac1ca8100808f 0x2fc11d408b8446 0x13fc0458a04815b 0x8e435a85f712c2)))))) (q (q (q (q (q (w 0x1c741d08123090a 0x5c1d08123090a 0xea4556837506fa 0x214070828e8117) (w 0x1214310803d01e6 0x156427d87870596 0x48c163808b0aca 0x121401e40858742)) (q (w 0x16e2045c3a10246 0x207438e40e1890a 0x28140c181250e2a 0x78434041018d6a) (w 0x4040e381890322 0x38448980f9028e 0x3cc0418157101e 0xe8409184850116))) (q (q (w 0x1e1c2b284db09f6 0x1a02045c3ad0ab2 0x111c146825d0072 0xd6c1ae871502ae) (w 0xf42fb837d1036 0x5c045848502de 0x15942ac84db0f0e 0xe840918085075a)) (q (w 0x78200bc02701a6 0x1a0438a8147054e 0x28144a1898700fe 0x71a01cc157098a) (w 0xe415981c9043e 0x3cc0418157101e 0x1e1c3ed80f9007a 0x15942ac84fb09b6)))) (q (q (q (w 0x121400b842b125e 0x10ba00bc3a10246 0x15042c38949048a 0x28c3a282048073) (w 0x13ec119823503a2 0x3ca01cc0390a4a 0xf4c05f843109e2 0x44c08a800b03e6)) (q (w 0x14042b4826d0072 0x31c0b9821909de 0xcf41bd837d06f2 0x372005c2cf067e) (w 0x7440e984a50c62 0x14943e98233046a 0x113c2b2855f0792 0xcfc198800b0756))) (q (q (w 0x1e241474039859e 0x18c27a407f8756 0xb7c0c5806380ee 0x6411d84d501e6) (w 0x1fc1bc80c702e6 0x61c0c28621007a 0x11f424282cf0072 0x1dd438a4039867e)) (q (w 0x1de0b787170e3a 0x14f41af8949051a 0xb7c27984f70f6a 0xdec00c823b01e6) (w 0x2b419f80c706f2 0xcfc06384ef04da 0x34c01c8485098a 0xc3c1d08123004e))))) (q (q (q (q (w 0x48c2428621002e 0xf414740858742 0xeac2ac87870c42 0xe840918485010a) (w 0x1da042c017067e 0xd74220828d048e 0x1ed43ce835b11be 0x131401e814f09e6)) (q (w 0x9c0698039090a 0xe9418783a10246 0xb240b9833f067a 0x12143108017010a) (w 0x48c4f483a10246 0x48c24286e50742 0x48c24287010742 0x21f413b40178742))) (q (q (w 0x1dc41a686510656 0x2a240ab80950eb2 0x3e400b83a10246 0x5e1d0812313d2) (w 0x5c1d087f70245 0xe614c820a802f 0xf6088810f0375 0x1de11282230019)) (q (w 0x223a042c34d0411 0x1be04a806f002e 0x19a2045c41102f1 0x5c1d140a3804e) (w 0x1662458058815b 0x8aa06ec0170ba2 0x34408d40e1802e 0x72c09b8945019e)))) (q (q (q (w 0x185410480ad0203 0xa4353819f03ee 0xcec1988339092e 0x37607080dd002e) (w 0x5c06e80590d99 0x376357810080b3 0xd9412981fb0139 0x4d407e8229027e)) (q (w 0x125c014814d01f2 0x1b40ab40fd802e 0x7ec0e3809d02aa 0x5c24b8029029a) (w 0x3e405680fd0202 0x5c24b80290d4e 0xa1c003406d81c2 0x5fc43d84df06c2))) (q (q (w 0x3e400b8165033e 0x5e42c28920800f 0x78c33c80530792 0x16400b817d0dea) (w 0x13e07c8135009e 0xd8c11080430a65 0x4d4027800700c2 0x602003c0f9098a)) (q (w 0x137c2508139050e 0x1ad40cf811902fe 0x10e07c8017140a 0x22f402b86090185) (w 0x159429284fb09ca 0x204c0448257103e 0x14640a88912809f 0x2104299825b1422))))))) (q (q (q (q (q (q (w 0x41a029c15701c2 0x1740e981d100d2 0x24bc1678565009e 0x1c040fc80531242) (w 0x10c0b186f50d02 0x3e402c8017013e 0x9640698357091e 0x384036848b000e)) (q (w 0x3ec093404f815a 0x17c2021c48b0086 0x201439e85591262 0x3744a280b3019a) (w 0x964027814d0086 0x16400b80ad000e 0x1b424580e101f2 0x10e034892e800f))) (q (q (w 0x3d400b80071259 0x5c04b4007802e 0x1d2436f4007800e 0x92c00a83fa809f) (w 0x14e26280090026 0x2674010836901ed 0x8607084c5136e 0x574250822f07b9)) (q (w 0x8c08c8351035e 0x55c070811f033e 0x1ff2011c007015a 0x3844be811b02be) (w 0x8202bc0070eb2 0x55c0118057044e 0x3c0294021815a 0x8407c4023849e)))) (q (q (q (w 0x8600b892d0046 0x13143e3879903b1 0x5c014848b0a32 0x84299825b043a) (w 0x3e43ac80ad01c2 0x5c496800702ae 0x5c41b582808043 0x8e07081110356)) (q (w 0x244011808d04a5 0x55c070814d0556 0x8449680ad000e 0x5e3c08007802e) (w 0x1052010c00712e9 0xe141d54023800e 0x5cc03e40538592 0x14e02981d109aa))) (q (q (w 0x32202bc02102ad 0x1c065836f0072 0x16616882308073 0x55a030c0071579) (w 0x1bf400380350426 0xd63b1876100c2 0x1c37a82130549 0x1d8401a847f02ae)) (q (w 0x7cc2a340358ec6 0x164c087406985c2 0x182a036c00701ee 0x5b40158099053a) (w 0x20c535407d83fe 0xb7c0c680628113 0x6411d814f0fbe 0x2c1bc80c7042e))))) (q (q (q (q (w 0x2e19f833d00fe 0x18e1d587770b9d 0x92200dc01b02ad 0x9cc138407f8106) (w 0x23600c832d0256 0xb3c415807f01bd 0x1d141a180ba8123 0x25e003873d0f0e)) (q (w 0x9cc138846f031d 0x24bc198800b0256 0xddc1bc80970ab2 0x18841678293080a) (w 0x121454289f90e02 0x1c060830f0926 0xa4c1bd84048017 0x2c38e82cf013b))) (q (q (w 0x27bc2428a8513f2 0x15c0ab8213006a 0x2e4f5822b00c2 0x22e04581a10411) (w 0x72204fc9e312a5 0x1cc10d812d063a 0xf040c940ad8412 0x1a2c1bd80db0756)) (q (w 0x55c014804b015a 0x1a1402486830916 0x30e299805f0d02 0x13dc16d853d1181) (w 0x2ae00387450156 0xcc405580830119 0xc3c04b8559125e 0x2a400386350e22)))) (q (q (q (w 0xb3c202837706f2 0x11639280450e56 0x1c7c2ce88870b3d 0x7e41bd80910182) (w 0x17c24980ad008a 0x12c06180c10a66 0x694104404582ae 0x30c0228029013e)) (q (w 0x18401a80570a66 0x1f1c0ec40458016 0xf941e3408d930e 0x161c2be805d0ace) (w 0x9ac41481050a72 0x6dc0fe8505079a 0x135c0c281870486 0x14c2e94091817a))) (q (q (w 0x1cf41088559012a 0x1b8430b80f31096 0x74138405383f2 0x64196812b04e6) (w 0x152c3bf892f0662 0x61404880530106 0xe141c184d7030e 0x1bbc0fc806307fe)) (q (w 0x124c187804b015a 0x1ba40ab867b037a 0x1b9430b86e10ae2 0x15c299805f0dce) (w 0x1143658007006a 0xbc2005c0610016 0x144c2308103030e 0x4ec04784f30292)))))) (q (q (q (q (q (w 0x7e40de874501b2 0x2ec02d80688033 0x64041854b0aa6 0x1bfc0fc820106fe) (w 0xc3c378861b015a 0x17c4fb86df0096 0x18437c81570142 0x15c29986f70fee)) (q (w 0x2c33e86f5009e 0x664f4800b806a 0x7e41bd80ef0f89 0x12c04589271272) (w 0x27cc3a3827b125a 0x2c01a80190046 0x1e1c1988070803b 0xa4c1bd8823022e))) (q (q (w 0x1d1c06086690036 0x24b4299804b0082 0x261404e401b93e6 0x10400286691272) (w 0x6c3a385330096 0x7400c89f3125a 0x2c492800b006a 0x117c0e88058800b)) (q (w 0x90403787df0bb2 0x2e01c82730692 0x1eec3e5807f0289 0xb3c1ba83911056) (w 0x1dc096817a8033 0xdc1b880ed0066 0x19c07f80070196 0x164c4d8828505c6)))) (q (q (q (w 0xacc00c810b001a 0x84c28c8075150a 0x1c11e816f090a 0x17dc1ba800a801b) (w 0xffc45989a309ae 0x16e4006871d03f2 0x84c28c807513f2 0xac4f7816f006a)) (q (w 0x12143108701000a 0x55c0308a85059e 0x14ca005c0930456 0x142006c21b0042) (w 0x6040cc805504fe 0x26404a8263027a 0x97c0ff807d1006 0x6e0038109053e))) (q (q (w 0x1b200ec4270119 0x207c1ba83310382 0x224011c1090f06 0x2cc015c01d0a66) (w 0x97c0bf85ad0036 0x12424580290212 0x1c01a80170d02 0xb3c11f802a8037)) (q (w 0x124c31087170922 0x97c1878017037a 0xae003810902fe 0x200c1cf89830359) (w 0x424006829f06de 0x39c011400d800e 0x4c404180cb0282 0x62405981091216))))) (q (q (q (q (w 0x2184003853301aa 0x5fc015800d003a 0xd400b810904be 0x1c002800b0036) (w 0xae401284de803b 0x82430880730582 0x8400c84bb0a66 0x6600b81350566)) (q (w 0x62422d80b30a2d 0x1c07b812106de 0x2dc12881748047 0x9605e80f1047e) (w 0x13cc3ef85130351 0x207c079884b04a2 0xc4c3f3854a8057 0xb6c012802b0106))) (q (q (w 0xdd41c183850046 0x1c541ff89a309ae 0x254c0fc80210a66 0x1c0431085b90032) (w 0xa4490848b059e 0x2c00b801b003a 0x1ae2005c035000a 0x27641ba81f91346)) (q (w 0x11c35e86c9002a 0x4c12586770f26 0x2c1278009001e 0x260038005002e) (w 0x42409a819d03b5 0x240ab400b800e 0x1872007c7f70013 0x4e109842704f2)))) (q (q (q (w 0x29ac02e81c300f1 0x12ac00f85a3030a 0x354011845b06ea 0x4c29981cd038a) (w 0x42437c86f1037a 0x2c37f81f904be 0x55c003867d0d5e 0x3c37a80610142)) (q (w 0x2600280350012 0x24002816f04a9 0x14cc0138254801f 0x6e40a181a28027) (w 0x29544d140158436 0x4c32f808706f6 0x9c33580a30ce2 0x4c00080148027))) (q (q (w 0x199c2428763125a 0x25d40578533004e 0x55c00b8157000e 0x4e00388028003) (w 0x98200ac0070549 0x1c2c94017800e 0x6e00380e88033 0x99a00ec00700c9)) (q (w 0x4cc0ab4007800e 0x860ac8156803f 0x55a011c8fd02ad 0xaac0ab402582d6) (w 0xce13281568057 0x55a01bc1f502ad 0x2b40ab40398172 0x3600681568083)))))))) (q (q (q (q (q (q (w 0x195a022c8ef0411 0x3e0578001001e 0x432b80310009 0x452e4005815e) (w 0xc400080088063 0x12c020400f801e 0x83c24580290016 0xc600086990d1e)) (q (w 0x1834040801f0391 0x1a3c01a800d0196 0x36000800904be 0xdec06d83c308ed) (w 0x122c014800d0d26 0x14cc01886a30252 0x1a5434d87e90d32 0xd400486730d3a))) (q (q (w 0x3c00280570002 0x5430e400180c2 0x260eb8000800b 0x2006c8e90001) (w 0x4bc000400f841a 0xa60688000802b 0x2018c0cf0001 0x79c0004035819a)) (q (w 0x11e0f280008083 0x2024c1e90001 0x7bc000404f83da 0x14e0a6800080a3) (w 0x201fc03f0001 0x54c00040218042 0x16610a800080ab 0x202dc1710001)))) (q (q (q (w 0x6cc000405d91ae 0x18e0da800080bf 0x2004c0090295 0x754000406583ba) (w 0x1a60ef800080cf 0x2011c0230001 0xa04000406d81d6 0x96012800080df)) (q (w 0x201dc03b0001 0xac000402f805e 0x1c609380008057 0x2039c19b0001) (w 0x219c00040758512 0x1e605a800080ef 0x2019c0330001 0x1340004037806e))) (q (q (w 0x1ee03d8000809b 0x201cc0390001 0x29c000407d83d6 0x6062800080ff) (w 0x24b406a80410279 0x27a402b85330042 0x6c400d803c8043 0x1d8a00dc10900d6)) (q (w 0x2e4f4892d0016 0x6c23d81950031 0x660d881c50212 0x740098047046d) (w 0x9fc058400d801a 0x6840c080e30332 0xc04d80e5003a 0x4f40ff80070026))))) (q (q (q (q (w 0x10a001c109009e 0x24e4334869901ae 0x7041988925091a 0xc01a8029002a) (w 0x35400c8291001a 0x4016810900d6 0x844f480570a66 0x1d82001c92d0016)) (q (w 0x14cc11c805301aa 0x1c2003c0570006 0x294115400b81f6 0x13401b825b0406) (w 0x2c02b8533007e 0x13f428c400d8006 0xac018822b090a 0x4e001800d00a2))) (q (q (w 0x1f40f889c50e39 0xa40124015809e 0x12144fc85f7002a 0x15c009807300ca) (w 0x34005803b005e 0x7c0bb40138006 0x4e00987f6802b 0xac11680150235)) (q (w 0x17c12d8069043a 0x3401d801300a6 0x15c29980070016 0xe0308003004e) (w 0xb0a002c0050a5d 0x1f742b2805d039e 0x27cc4cb892f0526 0x1dc0f883310cd2)))) (q (q (q (w 0x21402582070412 0x15416d80450002 0x27a40dc81350436 0x1d8c00780570a66) (w 0x59c00440018006 0x1f6c41183e9017e 0xeac4d185590f0e 0xb3c1ff829306f6)) (q (w 0x249c334893913e6 0x2494001800100ae 0xcc450400180c2 0x1401b806d00f6) (w 0x19c0cb84fd04be 0x14cc11c805300f2 0x16000800300ae 0x1e01f804d006d))) (q (q (w 0x2600880590045 0x1240398015002d 0x1c2428a0500b2 0x8ac00582b30012) (w 0x1e1c22283588013 0x20ac0b485590b76 0x1b9438e829306f6 0xbc004848513f2)) (q (w 0x400280570006 0x1f12004c7f700c2 0x2cc0f887d50ed6 0x1c037806900f6) (w 0x1e402d825f05b6 0xc02b85330372 0x24030802f00a6 0x1372003c001000a)))))) (q (q (w 0x46c01c806f00ea 0x97c27e82db007e 0x1e402d86f300fe 0x14cc37b80630372) (w 0xc00386df00ae 0xbc029800b004e 0x4002800900c2 0x2001c24f0003)) (q (w 0x16c32d4005849a 0xc0028485091a 0x86b50002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h16 h39 h59 h79 h88 h92 h95 h112 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1513,Z2756,Z3960⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R u63 (R u59 Z3024 59) 63),(R Z4059 u115 115)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2148 98),Z3493,(R Z4141 u115 115)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),Z2339,Z3829,(R (R (R Z1180 u71 71) u88 88) u95 95)⟩⟩,⟨⟨Z172,Z1542,Z2805,(R Z4005 u115 115)⟩,⟨Z569,(R Z1901 u103 103),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4077⟩,⟨(R u82 Z909 82),Z2209,Z3617,Z4159⟩,⟨Z1280,(R u127 Z2420 127),Z3878,Z1280⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1663 1) 34),(R u59 Z2915 59),(R Z4023 u23 23)⟩,⟨(R u15 Z634 15),(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4098⟩,⟨(R u82 Z1000 82),Z2242,Z3688,(R u82 Z1000 82)⟩,⟨(R u59 Z1357 59),(R u59 Z2596 59),(R Z3916 u8 8),(R u59 Z1357 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1740 98),Z2989,(R Z4041 u112 112)⟩,⟨Z707,Z2088,Z3427,Z4125⟩,⟨Z1074,Z2303,Z3762,Z1074⟩,⟨(R (R Z1473 u31 31) u61 61),Z2700,Z3939,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1528,Z2778,Z3985⟩,⟨(R u15 Z519 15),(R u98 Z1840 98),(R u63 (R u59 Z3031 59) 63),Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3524,Z4147⟩,⟨Z1235,Z2361,Z3842,Z1235⟩⟩,⟨⟨(R u65 Z225 65),Z1548,(R (R Z2855 u103 103) u115 115),Z4009⟩,⟨Z598,(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),Z4083⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2219 u123 123),Z3632,Z4163⟩,⟨(R u18 Z1290 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z3900 u8 8) u23 23),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R u65 Z1689 65) 98),Z2932,(R (R Z4028 u23 23) u115 115)⟩,⟨Z652,(R u39 Z2013 39),Z3317,Z4102⟩,⟨Z1032,Z2257,Z3716,Z1032⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2647,Z3923,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1751 39),Z2995,Z4045⟩,⟨Z720,Z2102,Z3451,Z4129⟩,⟨(R u18 Z1089 18),Z2313,Z3794,(R u18 Z1089 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3945,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1533,Z2787,Z3992⟩,⟨Z546,(R u39 Z1855 39),(R u59 Z3042 59),Z4068⟩,⟨(R u82 (R u65 Z866 65) 82),(R u59 Z2173 59),Z3589,Z4151⟩,⟨Z1262,Z2365,Z3857,Z1262⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4013⟩,⟨(R Z617 u92 92),(R u98 Z1936 98),(R Z3202 u61 61),Z4090⟩,⟨Z951,Z2223,Z3641,Z4167⟩,⟨(R u82 Z1322 82),(R Z2538 u115 115),(R Z3904 u8 8),(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z404 u71 71) u88 88),(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),(R Z4032 u23 23)⟩,⟨Z664,Z2028,Z3325,Z4117⟩,⟨Z1052,Z2269,Z3738,Z1052⟩,⟨Z1406,Z2664,Z3929,Z1406⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1795 u103 103) u115 115),Z3004,Z4049⟩,⟨(R u15 (R u7 Z735 7) 15),Z2112,Z3460,(R Z4133 u112 112)⟩,⟨(R u82 Z1109 82),(R Z2326 u125 125),Z3806,(R u82 Z1109 82)⟩,⟨Z1500,Z2733,Z3950,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1538,Z2794,Z3998⟩,⟨Z558,Z1887,(R u59 Z3081 59),(R Z4073 u115 115)⟩,⟨(R u82 Z901 82),Z2197,Z3604,(R Z4155 u115 115)⟩,⟨Z1271,(R Z2377 u112 112),Z3868,Z1271⟩⟩,⟨⟨Z276,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2909 u88 88) u128 128),(R Z4017 u23 23)⟩,⟨Z624,(R u98 Z1943 98),Z3223,Z4094⟩,⟨(R Z967 u115 115),Z2230,Z3680,(R Z967 u115 115)⟩,⟨(R u82 Z1334 82),(R u98 (R u82 Z2577 82) 98),(R (R Z3912 u8 8) u115 115),(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨(R Z668 u79 79),(R (R Z2059 u103 103) u112 112),Z3337,Z4121⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3758,Z1063⟩,⟨Z1455,Z2692,(R Z3934 u115 115),Z1455⟩⟩,⟨⟨Z471,(R u98 Z1826 98),Z3016,Z4054⟩,⟨Z817,(R u34 Z2125 34),Z3465,(R Z4137 u112 112)⟩,⟨Z1168,Z2331,Z3816,Z1168⟩,⟨Z1504,(R Z2750 u125 125),Z3956,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1516,Z2761,(R Z3982 u23 23)⟩,⟨Z512,(R u98 Z1837 98),(R u63 (R u59 Z3025 59) 63),Z4060⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2151 98),Z3496,(R Z4142 u115 115)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2341,Z3830,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨Z176,Z1545,(R u127 Z2834 127),(R Z4006 u115 115)⟩,⟨Z575,Z1905,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4078⟩,⟨(R u82 Z910 82),Z2211,Z3618,Z4160⟩,⟨Z1282,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3879,Z1282⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1666 1) 34),Z2922,(R Z4024 u23 23)⟩,⟨(R Z643 u5 5),(R u39 (R u7 Z1971 7) 39),(R Z3229 u128 128),Z4099⟩,⟨(R u82 Z1012 82),Z2247,Z3697,(R u82 Z1012 82)⟩,⟨Z1381,(R u59 Z2602 59),(R Z3917 u8 8),Z1381⟩⟩,⟨⟨Z429,(R u98 Z1742 98),Z2990,Z4042⟩,⟨Z713,Z2091,Z3434,Z4126⟩,⟨Z1076,Z2304,Z3763,Z1076⟩,⟨Z1478,Z2710,Z3942,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1529,Z2781,Z3986⟩,⟨(R Z536 u3 3),(R u98 Z1841 98),(R u63 (R u59 Z3035 59) 63),Z4064⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2161 98),Z3553,Z4148⟩,⟨Z1245,Z2362,Z3848,Z1245⟩⟩,⟨⟨(R u65 Z226 65),Z1551,Z2859,Z4010⟩,⟨(R Z612 u92 92),(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),Z4084⟩,⟨(R (R Z938 u3 3) u23 23),(R Z2220 u123 123),Z3633,Z4164⟩,⟨(R u18 Z1297 18),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3901 u8 8),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),(R u98 (R u65 Z1692 65) 98),Z2947,(R Z4029 u23 23)⟩,⟨Z653,(R u39 Z2016 39),Z3318,Z4114⟩,⟨(R (R Z1044 u5 5) u23 23),Z2258,Z3726,(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2652,Z3924,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z1752 39),Z2997,Z4046⟩,⟨Z721,Z2103,Z3452,Z4130⟩,⟨(R u18 Z1094 18),Z2315,Z3800,(R u18 Z1094 18)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3946,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1534,Z2788,Z3995⟩,⟨Z547,(R u39 Z1866 39),Z3071,Z4069⟩,⟨(R u18 Z886 18),(R u59 Z2180 59),Z3591,Z4152⟩,⟨Z1264,Z2374,Z3860,Z1264⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2897,Z4014⟩,⟨Z618,(R u98 Z1937 98),Z3220,(R Z4091 u115 115)⟩,⟨Z960,Z2224,Z3642,Z960⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),(R Z3907 u8 8),(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R u98 Z1730 98),(R (R Z2960 u123 123) u125 125),(R Z4033 u23 23)⟩,⟨(R Z665 u79 79),Z2053,Z3327,(R Z4118 u115 115)⟩,⟨Z1053,(R Z2271 u112 112),Z3739,Z1053⟩,⟨Z1411,Z2671,Z3930,Z1411⟩⟩,⟨⟨(R u65 Z452 65),Z1799,Z3007,Z4050⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2115,Z3462,(R Z4134 u112 112)⟩,⟨(R u82 Z1119 82),(R Z2328 u125 125),Z3808,(R u82 Z1119 82)⟩,⟨Z1501,Z2739,Z3951,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1539,Z2795,(R Z3999 u112 112)⟩,⟨(R Z559 u79 79),Z1888,(R Z3097 u64 64),Z4074⟩,⟨(R u82 Z902 82),Z2198,Z3613,(R Z4156 u115 115)⟩,⟨Z1273,(R Z2378 u112 112),Z3873,Z1273⟩⟩,⟨⟨Z277,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2910 u88 88) u128 128),(R Z4018 u23 23)⟩,⟨Z628,(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4095⟩,⟨Z970,Z2233,Z3682,Z970⟩,⟨(R Z1337 u92 92),(R u98 (R u82 Z2583 82) 98),(R Z3913 u8 8),(R Z1337 u92 92)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),Z2965,Z4037⟩,⟨(R Z670 u79 79),Z2064,Z3339,Z4122⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3759,Z1064⟩,⟨(R (R Z1469 u31 31) u61 61),Z2693,Z3936,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z472,(R u98 Z1827 98),Z3017,Z4055⟩,⟨Z820,(R u34 Z2131 34),Z3467,(R Z4138 u112 112)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),Z2332,Z3823,(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨Z1507,(R Z2752 u125 125),Z3957,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1525,Z2762,Z3983⟩,⟨(R u15 Z513 15),(R u98 Z1838 98),(R u63 (R u59 Z3029 59) 63),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3505,Z4145⟩,⟨Z1197,Z2343,Z3831,Z1197⟩⟩,⟨⟨Z184,Z1546,(R u127 Z2841 127),Z4007⟩,⟨Z579,(R u34 Z1910 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4081⟩,⟨(R u82 Z912 82),Z2214,Z3619,Z4161⟩,⟨Z1286,Z2446,Z3881,Z1286⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1668 1) 34),(R u59 Z2926 59),(R (R Z4025 u23 23) u112 112)⟩,⟨Z650,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3260 127),Z4100⟩,⟨(R (R Z1021 u88 88) u92 92),Z2252,Z3703,(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u59 Z2608 59),Z3918,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R Z1745 u66 66) 98),Z2992,Z4043⟩,⟨Z716,Z2093,Z3439,(R Z4127 u115 115)⟩,⟨(R u18 Z1077 18),Z2306,Z3764,(R u18 Z1077 18)⟩,⟨Z1479,Z2719,(R Z3943 u23 23),Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1530,Z2782,Z3988⟩,⟨Z541,Z1852,(R u63 (R u59 Z3036 59) 63),Z4065⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2163 98),Z3559,Z4149⟩,⟨Z1254,Z2363,Z3849,Z1254⟩⟩,⟨⟨(R u65 Z227 65),Z1552,(R (R Z2880 u55 55) u64 64),Z4011⟩,⟨(R Z615 u92 92),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),(R Z4085 u112 112)⟩,⟨Z948,(R Z2221 u123 123),Z3635,Z4165⟩,⟨(R u18 Z1303 18),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3902 u8 8),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R u98 (R u65 Z1694 65) 98),Z2948,(R Z4030 u23 23)⟩,⟨Z654,(R u39 Z2017 39),Z3321,(R Z4115 u112 112)⟩,⟨(R (R Z1046 u5 5) u23 23),Z2259,Z3733,(R (R Z1046 u5 5) u23 23)⟩,⟨Z1400,Z2653,Z3925,Z1400⟩⟩,⟨⟨(R u65 Z447 65),(R Z1770 u3 3),Z2998,Z4047⟩,⟨Z722,Z2106,Z3456,Z4131⟩,⟨(R u82 Z1107 82),(R Z2323 u125 125),Z3801,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2727,Z3947,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1535,Z2789,Z3996⟩,⟨Z548,(R Z1877 u5 5),(R u59 Z3074 59),(R Z4070 u112 112)⟩,⟨(R u18 Z890 18),(R u59 Z2186 59),Z3595,(R Z4153 u115 115)⟩,⟨Z1265,Z2375,Z3861,Z1265⟩⟩,⟨⟨(R Z244 u71 71),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2906 u128 128),Z4015⟩,⟨(R u15 Z621 15),(R u98 Z1938 98),Z3221,(R Z4092 u115 115)⟩,⟨(R Z965 u115 115),Z2228,Z3652,(R Z965 u115 115)⟩,⟨(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),(R Z3908 u8 8),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1731 98),(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨(R Z666 u79 79),Z2056,Z3328,Z4119⟩,⟨Z1057,(R Z2275 u112 112),Z3741,Z1057⟩,⟨Z1413,Z2690,(R Z3931 u112 112),Z1413⟩⟩,⟨⟨Z459,(R u34 Z1810 34),Z3013,Z4051⟩,⟨Z814,Z2117,Z3463,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u82 Z1120 82),Z2329,Z3810,(R u82 Z1120 82)⟩,⟨Z1502,(R Z2747 u125 125),(R Z3952 u112 112),Z1502⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1540,Z2802,(R Z4000 u112 112)⟩,⟨(R Z560 u79 79),Z1898,Z3111,Z4075⟩,⟨(R u82 Z906 82),Z2200,Z3614,(R Z4157 u115 115)⟩,⟨Z1274,(R Z2379 u112 112),Z3874,Z1274⟩⟩,⟨⟨Z281,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),(R (R Z2911 u88 88) u128 128),(R Z4020 u23 23)⟩,⟨(R u15 Z630 15),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4096⟩,⟨(R u18 Z981 18),Z2236,Z3684,(R u18 Z981 18)⟩,⟨Z1341,(R u98 (R u82 Z2586 82) 98),(R Z3914 u8 8),Z1341⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1737 98),Z2966,Z4039⟩,⟨(R Z694 u16 16),Z2070,Z3341,Z4123⟩,⟨Z1065,(R (R Z2300 u47 47) u61 61),Z3760,Z1065⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2696 u115 115),Z3937,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z486,(R u98 Z1828 98),(R u63 (R u59 Z3019 59) 63),(R Z4056 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2137 34),Z3488,(R Z4139 u112 112)⟩,⟨(R (R Z1177 u88 88) u95 95),Z2333,Z3826,(R (R Z1177 u88 88) u95 95)⟩,⟨Z1509,Z2753,Z3958,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1527,Z2776,Z3984⟩,⟨(R u15 Z518 15),(R u98 Z1839 98),(R u63 (R u59 Z3030 59) 63),Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3521,Z4146⟩,⟨Z1200,Z2345,Z3832,Z1200⟩⟩,⟨⟨(R Z191 u66 66),Z1547,(R u127 Z2847 127),Z4008⟩,⟨(R Z588 u16 16),(R u34 Z1916 34),Z3177,Z4082⟩,⟨(R u82 Z914 82),(R Z2217 u123 123),Z3620,Z4162⟩,⟨Z1288,(R (R Z2456 u47 47) u64 64),(R Z3895 u8 8),Z1288⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1669 1) 34),(R u59 Z2928 59),(R Z4027 u23 23)⟩,⟨Z651,Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4101⟩,⟨Z1023,Z2253,Z3706,Z1023⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2617 u55 55),Z3921,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z1746,Z2994,(R Z4044 u115 115)⟩,⟨Z719,Z2096,Z3445,Z4128⟩,⟨(R u18 Z1081 18),Z2311,Z3784,(R u18 Z1081 18)⟩,⟨Z1490,(R (R Z2721 u55 55) u61 61),Z3944,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1532,Z2783,Z3991⟩,⟨Z542,(R u39 Z1854 39),(R u63 (R u59 Z3037 59) 63),Z4066⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z3561,Z4150⟩,⟨Z1259,Z2364,Z3854,Z1259⟩⟩,⟨⟨(R u65 Z237 65),Z1606,(R (R Z2883 u55 55) u64 64),Z4012⟩,⟨(R Z616 u92 92),(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),(R Z4086 u112 112)⟩,⟨Z949,(R Z2222 u123 123),Z3639,Z4166⟩,⟨(R u82 Z1319 82),(R Z2537 u115 115),(R Z3903 u8 8),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z403 u71 71) u88 88),(R u98 (R u65 Z1695 65) 98),Z2958,(R Z4031 u23 23)⟩,⟨Z663,(R u39 Z2019 39),Z3323,Z4116⟩,⟨Z1051,Z2265,Z3735,Z1051⟩,⟨Z1401,Z2654,Z3927,Z1401⟩⟩,⟨⟨(R u65 Z449 65),Z1781,Z3003,Z4048⟩,⟨Z723,Z2109,Z3458,Z4132⟩,⟨(R u82 Z1108 82),(R Z2325 u125 125),Z3803,(R u82 Z1108 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2732,Z3948,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1536,Z2793,Z3997⟩,⟨Z554,Z1886,(R u59 Z3075 59),Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2192 u47 47),Z3596,(R Z4154 u115 115)⟩,⟨Z1268,(R Z2376 u112 112),Z3866,Z1268⟩⟩,⟨⟨Z275,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R Z2907 u88 88) u128 128),Z4016⟩,⟨(R u15 Z622 15),(R u98 Z1942 98),Z3222,Z4093⟩,⟨(R Z966 u115 115),Z2229,Z3661,(R Z966 u115 115)⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),(R (R Z3909 u8 8) u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1732 98),(R Z2962 u123 123),Z4035⟩,⟨(R Z667 u79 79),(R (R Z2058 u103 103) u112 112),Z3335,Z4120⟩,⟨Z1059,Z2276,Z3756,Z1059⟩,⟨Z1447,Z2691,Z3933,Z1447⟩⟩,⟨⟨Z462,Z1824,Z3015,Z4052⟩,⟨Z815,(R u34 Z2119 34),Z3464,(R Z4136 u112 112)⟩,⟨(R u82 Z1121 82),Z2330,Z3813,(R u82 Z1121 82)⟩,⟨Z1503,(R Z2748 u125 125),(R Z3955 u115 115),Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1541,Z2804,Z4004⟩,⟨Z565,(R Z1900 u103 103),(R (R Z3118 u123 123) u128 128),Z4076⟩,⟨(R u82 Z907 82),Z2203,Z3615,Z4158⟩,⟨Z1277,(R Z2381 u112 112),Z3875,Z1277⟩⟩,⟨⟨Z282,Z1659,Z2912,(R Z4021 u23 23)⟩,⟨(R u15 Z631 15),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4097⟩,⟨(R u82 Z999 82),Z2241,Z3686,(R u82 Z999 82)⟩,⟨(R u59 Z1345 59),(R u98 (R u82 Z2587 82) 98),(R Z3915 u8 8),(R u59 Z1345 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1739 98),Z2972,Z4040⟩,⟨(R Z695 u16 16),Z2083,Z3405,(R Z4124 u112 112)⟩,⟨Z1069,(R (R Z2302 u47 47) u61 61),Z3761,Z1069⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2697 u115 115),Z3938,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1829 98),(R u63 (R u59 Z3023 59) 63),Z4058⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2145 98),Z3491,(R Z4140 u112 112)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),Z2335,Z3827,(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨Z1510,Z2755,Z3959,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
