import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s1142415 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906611405) (lf 3391869) (lf 141838208024582)) (node (lf 972878684850651272) (lf 123709890977949) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15637881001) (lf 132506990543024) (lf 15637881001) (lf 15637881001)) (node (lf 1396149972701069334) (lf 3440927) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 11476787339) (lf 1080978823225868432) (lf 85772107743256) (lf 11476787339)) (node (lf 120407194820747) (lf 123709823844560) (lf 120407194820747) (lf 120407194820747)) (node (lf 1450157) (lf 13724936103172250435636) (lf 1450157) (lf 1450157)) (node (lf 1414164371814563866) (lf 3473719) (lf 1414164371814563866) (lf 1414164371814563866))) (node (node (lf 87420906365063) (lf 14564368533) (lf 1425454) (lf 87420906365063)) (node (lf 10671571086) (lf 1908841) (lf 10671571086) (lf 10671571086)) (node (lf 62125695688749) (lf 2072701) (lf 62125695688749) (lf 62125695688749)) (node (lf 4228341791) (lf 3490127) (lf 4228341791) (lf 4228341791))) (node (node (lf 14161207443) (lf 12765570287955624935450) (lf 128657893703776) (lf 14161207443)) (node (lf 12081004712) (lf 129207784521898) (lf 12081004712) (lf 12081004712)) (node (lf 3959840787) (lf 8658034801) (lf 3959840787) (lf 3959840787)) (node (lf 14564335817) (lf 3391851) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 9799024774) (lf 1712209) (lf 3359103) (lf 9799024774)) (node (lf 50031738724379) (lf 139103322218653) (lf 50031738724379) (lf 50031738724379)) (node (lf 58827831894059) (lf 1666395641519685682) (lf 58827831894059) (lf 58827831894059)) (node (lf 3825541145) (lf 3178789) (lf 3825541145) (lf 3825541145))) (node (node (lf 13624500363) (lf 133605361344659) (lf 123155503644696) (lf 13624500363)) (node (lf 990878240020267148) (lf 1859683) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 25841409253391) (lf 2040051) (lf 25841409253391) (lf 25841409253391)) (node (lf 1532085) (lf 3440955) (lf 1532085) (lf 1532085))) (node (node (lf 96217938911367) (lf 66526963769369) (lf 131953878499386) (lf 96217938911367)) (node (lf 18144022470673) (lf 66528037642281) (lf 18144022470673) (lf 18144022470673)) (node (lf 62125695672337) (lf 1711438235534458972) (lf 62125695672337) (lf 62125695672337)) (node (lf 1507504) (lf 3490139) (lf 1507504) (lf 1507504))) (node (node (lf 1677910035) (lf 120960977551514) (lf 138554572243056) (lf 1677910035)) (node (lf 3154436103) (lf 68727060930605) (lf 3154436103) (lf 3154436103)) (node (lf 133052988022930) (lf 3187075) (lf 133052988022930) (lf 133052988022930)) (node (lf 1663051) (lf 3457393) (lf 1663051) (lf 1663051)))) (node (node (node (lf 4764917767) (lf 62127843418129) (lf 3473791) (lf 4764917767)) (node (lf 50031738707987) (lf 6510338079) (lf 50031738707987) (lf 50031738707987)) (node (lf 129205167055019) (lf 2007157) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416524441) (lf 3359023) (lf 12416524441) (lf 12416524441))) (node (node (lf 918828892453707914) (lf 6241820755) (lf 102265050841116) (lf 918828892453707914)) (node (lf 52228882882575) (lf 15705358563) (lf 52228882882575) (lf 52228882882575)) (node (lf 11142112669538808283150) (lf 2039929) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1482909) (lf 3350935) (lf 1482909) (lf 1482909))) (node (node (lf 792713258540826760) (lf 136904298930389) (lf 1884262) (lf 792713258540826760)) (node (lf 18143888220177) (lf 136904835670185) (lf 18143888220177) (lf 18143888220177)) (node (lf 16174686383) (lf 139104597410012) (lf 16174686383) (lf 16174686383)) (node (lf 1745101) (lf 3162467) (lf 1745101) (lf 1745101))) (node (node (lf 87421443301523) (lf 53332555816989) (lf 87421443301523) (lf 87421443301523)) (node (lf 126455112851590) (lf 1135039063399170220) (lf 126455112851590) (lf 126455112851590)) (node (lf 1482931) (lf 3449251) (lf 1482931) (lf 1482931)) (node (lf 129207314768011) (lf 3424627) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 13355835527) (lf 123709085556881) (lf 86871082516496) (lf 13355835527)) (node (lf 120407194837147) (lf 1843297) (lf 120407194837147) (lf 120407194837147)) (node (lf 1053944578930204810) (lf 68727329415221) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1531963) (lf 3522863) (lf 1531963) (lf 1531963))) (node (node (lf 3154239499) (lf 14564368595) (lf 138548935098396) (lf 3154239499)) (node (lf 86441664369572064459407374) (lf 1612345848116297766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 96768768688270) (lf 13872528070710125068344) (lf 96768768688270) (lf 96768768688270)) (node (lf 2072733) (lf 3342661) (lf 2072733) (lf 2072733))) (node (node (lf 5570256915) (lf 136904298930329) (lf 2031736) (lf 5570256915)) (node (lf 160532187676712) (lf 129207851638955) (lf 160532187676712) (lf 160532187676712)) (node (lf 16174686353) (lf 210015311609918) (lf 16174686353) (lf 16174686353)) (node (lf 1646665) (lf 3424615) (lf 1646665) (lf 1646665))) (node (node (lf 828746454143238280) (lf 68725718556701) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524455) (lf 13577380161131920359472) (lf 12416524455) (lf 12416524455)) (node (lf 2007221) (lf 3383707) (lf 2007221) (lf 2007221)) (node (lf 14832738507) (lf 3424633) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1138823) (lf 1504246260973486094) (lf 3416479) (lf 1138823)) (node (lf 1269787) (lf 139103322218709) (lf 1269787) (lf 1269787)) (node (lf 1400875) (lf 132506722107568) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 3473695) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 1728595) (lf 86871619387416) (lf 13624270987)) (node (lf 120409073901723) (lf 15101296856) (lf 120409073901723) (lf 120409073901723)) (node (lf 1417357) (lf 139104664576213) (lf 1417357) (lf 1417357)) (node (lf 11584834533905444192282) (lf 3522871) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 96216999387271) (lf 16443482325) (lf 1523770) (lf 96216999387271)) (node (lf 10671538318) (lf 66528037642343) (lf 10671538318) (lf 10671538318)) (node (lf 26941189333009) (lf 14020102025498824900700) (lf 26941189333009) (lf 26941189333009)) (node (lf 516143) (lf 3293523) (lf 516143) (lf 516143))) (node (node (lf 14161240211) (lf 121510733439131) (lf 131956428636256) (lf 14161240211)) (node (lf 1368103) (lf 1941613) (lf 1368103) (lf 1368103)) (node (lf 7718002739) (lf 8658034785) (lf 7718002739) (lf 7718002739)) (node (lf 15638077641) (lf 3285391) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1105927) (lf 7584096337) (lf 3383707) (lf 1105927)) (node (lf 32437673615379) (lf 9298154428528259072156) (lf 32437673615379) (lf 32437673615379)) (node (lf 10994736874783114616842) (lf 1666395090623021106) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8120639529) (lf 3309861) (lf 8120639529) (lf 8120639529))) (node (node (lf 15944059559947) (lf 119860996235410) (lf 128653061865496) (lf 15944059559947)) (node (lf 52229017165851) (lf 194620672491619) (lf 52229017165851) (lf 52229017165851)) (node (lf 11142112670088899674150) (lf 2040039) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1532077) (lf 3473723) (lf 1532077) (lf 1532077))) (node (node (lf 783705509597364358) (lf 66526426767385) (lf 138550948364346) (lf 783705509597364358)) (node (lf 53328528793629) (lf 13282160193960348811304) (lf 53328528793629) (lf 53328528793629)) (node (lf 11879702701) (lf 16980549869) (lf 11879702701) (lf 11879702701)) (node (lf 178126521466952) (lf 3318163) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 2080579607) (lf 120410617757850) (lf 138555109113976) (lf 2080579607)) (node (lf 6912598055) (lf 139104396091627) (lf 6912598055) (lf 6912598055)) (node (lf 1482805) (lf 3293443) (lf 1482805) (lf 1482805)) (node (lf 6107537483) (lf 3482023) (lf 6107537483) (lf 6107537483)))) (node (node (node (lf 11208302727) (lf 62127843385361) (lf 3506559) (lf 11208302727)) (node (lf 50031738707979) (lf 778331) (lf 50031738707979) (lf 50031738707979)) (node (lf 129204361715851) (lf 68727597867123) (lf 129204361715851) (lf 129204361715851)) (node (lf 16711622825) (lf 3408175) (lf 16711622825) (lf 16711622825))) (node (node (lf 1171471) (lf 7852433491) (lf 1277980) (lf 1171471)) (node (lf 86441664369572614550798358) (lf 16242229475) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97318524510351) (lf 66528306077753) (lf 97318524510351) (lf 97318524510351)) (node (lf 2072757) (lf 3547567) (lf 2072757) (lf 2072757))) (node (node (lf 936845489248239752) (lf 123709622493337) (lf 1917034) (lf 936845489248239752)) (node (lf 53328528777241) (lf 1117020816129196200) (lf 53328528777241) (lf 53328528777241)) (node (lf 16174686381) (lf 1056863) (lf 16174686381) (lf 16174686381)) (node (lf 14228750536) (lf 3309923) (lf 14228750536) (lf 14228750536))) (node (node (lf 87421443301511) (lf 68725718605853) (lf 87421443301511) (lf 87421443301511)) (node (lf 1384489) (lf 13577380161132188991568) (lf 1384489) (lf 1384489)) (node (lf 1515701) (lf 3482023) (lf 1515701) (lf 1515701)) (node (lf 119860459298954) (lf 3342709) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 11208417415) (lf 132506252353737) (lf 102264245534736) (lf 11208417415)) (node (lf 102815008776339) (lf 106390194929471084095471648) (lf 102815008776339) (lf 102815008776339)) (node (lf 7315267629) (lf 68727597867093) (lf 7315267629) (lf 7315267629)) (node (lf 32439015923739) (lf 3359031) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 3154239495) (lf 14832804051) (lf 102265185058846) (lf 3154239495)) (node (lf 87421577519247) (lf 1612345848116068390) (lf 87421577519247) (lf 87421577519247)) (node (lf 96768768655502) (lf 13872528070709319761976) (lf 96768768655502) (lf 96768768655502)) (node (lf 1135009372759752860) (lf 3359055) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 10134659219) (lf 1117012018828214424) (lf 2064508) (lf 10134659219)) (node (lf 1417385) (lf 129758144512202) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 8658067577) (lf 1466419) (lf 1466419)) (node (lf 5973286983) (lf 3457383) (lf 5973286983) (lf 5973286983))) (node (node (lf 972861642219094152) (lf 123709890978005) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416589993) (lf 132507057856721) (lf 12416589993) (lf 12416589993)) (node (lf 1396149973103820838) (lf 3457297) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 15906480331) (lf 3449251) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1204359) (lf 1504253957957566478) (lf 3441021) (lf 1204359)) (node (lf 32437673631771) (lf 123709890928797) (lf 32437673631771) (lf 32437673631771)) (node (lf 32438747504683) (lf 1990771) (lf 32438747504683) (lf 32438747504683)) (node (lf 3825639449) (lf 3490079) (lf 3825639449) (lf 3825639449))) (node (node (lf 11476885643) (lf 1522266157712302098) (lf 1245208) (lf 11476885643)) (node (lf 120409073868947) (lf 15101296848) (lf 120409073868947) (lf 120409073868947)) (node (lf 1941677) (lf 1117027414004367540) (lf 1941677) (lf 1941677)) (node (lf 12550758555) (lf 3359035) (lf 12550758555) (lf 12550758555))) (node (node (lf 96217938927759) (lf 14832803989) (lf 119859250413626) (lf 96217938927759)) (node (lf 87421510402190) (lf 66527500754985) (lf 87421510402190) (lf 87421510402190)) (node (lf 62125695688745) (lf 1711438235534524524) (lf 62125695688745) (lf 62125695688745)) (node (lf 516127) (lf 3277145) (lf 516127) (lf 516127))) (node (node (lf 954862087519248530) (lf 120960977617098) (lf 138553498501216) (lf 954862087519248530)) (node (lf 3154452519) (lf 68727060930667) (lf 3154452519) (lf 3154452519)) (node (lf 133603213598867) (lf 8657969249) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027399305) (lf 3375473) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 1543626759) (lf 6510223377) (lf 3408255) (lf 1543626759)) (node (lf 32437673615371) (lf 6510338139) (lf 32437673615371) (lf 32437673615371)) (node (lf 102816082665643) (lf 16309313747) (lf 102816082665643) (lf 102816082665643)) (node (lf 8120639513) (lf 3326245) (lf 8120639513) (lf 8120639513))) (node (node (lf 24740957921293) (lf 133055135768722) (lf 131951596797976) (lf 24740957921293)) (node (lf 17044242358287) (lf 194621209362531) (lf 17044242358287) (lf 17044242358287)) (node (lf 11142112670088899674126) (lf 1990887) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1532061) (lf 3506491) (lf 1532061) (lf 1532061))) (node (node (lf 1187857) (lf 12691900407449987481672) (lf 1785946) (lf 1187857)) (node (lf 18144022437905) (lf 132506789404841) (lf 18144022437905) (lf 18144022437905)) (node (lf 11879702697) (lf 16980549853) (lf 11879702697) (lf 11879702697)) (node (lf 1679561) (lf 3375457) (lf 1679561) (lf 1679561))) (node (node (lf 2080563219) (lf 1810525) (lf 2080563219) (lf 2080563219)) (node (lf 127005338443943) (lf 132507057873069) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852204085) (lf 3326211) (lf 7852204085) (lf 7852204085)) (node (lf 7181393995) (lf 3539313) (lf 7181393995) (lf 7181393995)))) (node (node (node (lf 10134610055) (lf 62128917192721) (lf 3539327) (lf 10134610055)) (node (lf 87421711769747) (lf 6376087583) (lf 87421711769747) (lf 87421711769747)) (node (lf 129205167022219) (lf 66528306159669) (lf 129205167022219) (lf 129205167022219)) (node (lf 16711622809) (lf 3440943) (lf 16711622809) (lf 16711622809))) (node (node (lf 2080514063) (lf 6241853525) (lf 119857237147676) (lf 2080514063)) (node (lf 86441664369572614550798350) (lf 16242262243) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 792729753094504590) (lf 13872528070710125199448) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1417373) (lf 3260741) (lf 1417373) (lf 1417373))) (node (node (lf 1204243) (lf 136904298930377) (lf 1966192) (lf 1204243)) (node (lf 53328528777233) (lf 1925227) (lf 53328528777233) (lf 53328528777233)) (node (lf 11879653521) (lf 1056831) (lf 11879653521) (lf 11879653521)) (node (lf 1630279) (lf 3342691) (lf 1630279) (lf 1630279))) (node (node (lf 83573018345606) (lf 68725987057741) (lf 83573018345606) (lf 83573018345606)) (node (lf 3825541159) (lf 13577380161132188991536) (lf 3825541159) (lf 3825541159)) (node (lf 16443187381) (lf 3514795) (lf 16443187381) (lf 16443187381)) (node (lf 128656552321162) (lf 3375481) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 92919001325703) (lf 123709085524113) (lf 1179664) (lf 92919001325703)) (node (lf 120407194820755) (lf 106390194929471083827036192) (lf 120407194820755) (lf 120407194820755)) (node (lf 11879686315) (lf 68727597867061) (lf 11879686315) (lf 11879686315)) (node (lf 1414164371814629418) (lf 3408183) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 3154370575) (lf 14832836821) (lf 1294366) (lf 3154370575)) (node (lf 87421510402190) (lf 1612345298024710182) (lf 87421510402190) (lf 87421510402190)) (node (lf 96218677297294) (lf 16712114393) (lf 96218677297294) (lf 96218677297294)) (node (lf 516155) (lf 3408207) (lf 516155) (lf 516155))) (node (node (lf 10403111059) (lf 52233044189267) (lf 123159932829786) (lf 10403111059)) (node (lf 1482921) (lf 129758144512170) (lf 1482921) (lf 1482921)) (node (lf 3959857203) (lf 8658067569) (lf 3959857203) (lf 3959857203)) (node (lf 7047159881) (lf 3539303) (lf 7047159881) (lf 7047159881))) (node (node (lf 972878684850667668) (lf 123709890977997) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11879653513) (lf 132507057660081) (lf 11879653513) (lf 11879653513)) (node (lf 1396149973103820822) (lf 3522833) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 14832771277) (lf 3187075) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1204363) (lf 1504253957957533710) (lf 3539325) (lf 1204363)) (node (lf 32437539397651) (lf 139103322218701) (lf 32437539397651) (lf 32437539397651)) (node (lf 32438747488267) (lf 1666395641519816754) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120639541) (lf 3522847) (lf 8120639541) (lf 8120639541))) (node (node (lf 13624369291) (lf 133605361361107) (lf 119856968712216) (lf 13624369291)) (node (lf 14832345237) (lf 15101264080) (lf 14832345237) (lf 14832345237)) (node (lf 1433647) (lf 1135043461982617780) (lf 1433647) (lf 1433647)) (node (lf 102816283967642) (lf 3391803) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 96217938911371) (lf 1777753) (lf 128655343566906) (lf 96217938911371)) (node (lf 18144022470681) (lf 66528037642313) (lf 18144022470681) (lf 18144022470681)) (node (lf 62125695688721) (lf 1711438235534524508) (lf 62125695688721) (lf 62125695688721)) (node (lf 1515697) (lf 3391835) (lf 1515697) (lf 1515697))) (node (node (lf 1237015) (lf 120960977617050) (lf 136355548954736) (lf 1237015)) (node (lf 6912548903) (lf 68727060930637) (lf 6912548903) (lf 6912548903)) (node (lf 102266662445202) (lf 3162371) (lf 102266662445202) (lf 102266662445202)) (node (lf 15638143177) (lf 3408241) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 4764852231) (lf 7583965201) (lf 3441023) (lf 4764852231)) (node (lf 50031738740763) (lf 794719) (lf 50031738740763) (lf 50031738740763)) (node (lf 96218878664843) (lf 1099011914909499570) (lf 96218878664843) (lf 96218878664843)) (node (lf 12416622745) (lf 3326251) (lf 12416622745) (lf 12416622745))) (node (node (lf 918828891648401546) (lf 1744981) (lf 138548666662936) (lf 918828891648401546)) (node (lf 52228882915343) (lf 194621209395299) (lf 52228882915343) (lf 52228882915343)) (node (lf 11142112670088899641358) (lf 16644980966) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 2072763) (lf 3522875) (lf 2072763) (lf 2072763))) (node (node (lf 82209907429036952849072140) (lf 12691792317210304249880) (lf 1835104) (lf 82209907429036952849072140)) (node (lf 53328528793625) (lf 136905372803241) (lf 53328528793625) (lf 53328528793625)) (node (lf 11879702673) (lf 16980484317) (lf 11879702673) (lf 11879702673)) (node (lf 1745097) (lf 3514795) (lf 1745097) (lf 1745097))) (node (node (lf 2080563207) (lf 68725987057755) (lf 2080563207) (lf 2080563207)) (node (lf 127005338427527) (lf 1135037413930401964) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416622771) (lf 3350935) (lf 12416622771) (lf 12416622771)) (node (lf 129207314784459) (lf 3391859) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 11208351879) (lf 132506252353741) (lf 83572547584016) (lf 11208351879)) (node (lf 102815008792731) (lf 778271) (lf 102815008792731) (lf 102815008792731)) (node (lf 837765199746654346) (lf 68727329415253) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1116994424494424216) (lf 3457327) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 3154255887) (lf 7852466261) (lf 123155772080156) (lf 3154255887)) (node (lf 86441664369572614550765582) (lf 1892455) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96768768688294) (lf 13872528070710125199416) (lf 96768768688294) (lf 96768768688294)) (node (lf 2072749) (lf 3293509) (lf 2072749) (lf 2072749))) (node (node (lf 1812127763) (lf 123709622395033) (lf 1982578) (lf 1812127763)) (node (lf 53328528744465) (lf 1630362445917470762) (lf 53328528744465) (lf 53328528744465)) (node (lf 16174686377) (lf 778303) (lf 16174686377) (lf 16174686377)) (node (lf 6912794631) (lf 3359079) (lf 6912794631) (lf 6912794631))) (node (node (lf 1253401) (lf 68725987057693) (lf 1253401) (lf 1253401)) (node (lf 11879653543) (lf 13577380161132188794928) (lf 11879653543) (lf 11879653543)) (node (lf 1482901) (lf 3547567) (lf 1482901) (lf 1482901)) (node (lf 14027432139) (lf 3408249) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 10403045515) (lf 132506252353681) (lf 123154966773776) (lf 10403045515)) (node (lf 102815008776331) (lf 123709890961617) (lf 102815008776331) (lf 102815008776331)) (node (lf 1417387) (lf 13724936101522781667380) (lf 1417387) (lf 1417387)) (node (lf 1414164371814629402) (lf 3424567) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 87420906365067) (lf 16443449557) (lf 102266258800686) (lf 87420906365067)) (node (lf 10671571094) (lf 1044962122311188646) (lf 10671571094) (lf 10671571094)) (node (lf 1450033) (lf 1121530463204868280) (lf 1450033) (lf 1450033)) (node (lf 4228341807) (lf 3457359) (lf 4228341807) (lf 4228341807))) (node (node (lf 12013723795) (lf 52232909905947) (lf 138553095848026) (lf 12013723795)) (node (lf 1482925) (lf 129758144315562) (lf 1482925) (lf 1482925)) (node (lf 7717953587) (lf 8658067553) (lf 7717953587) (lf 7717953587)) (node (lf 14027399367) (lf 3309929) (lf 14027399367) (lf 14027399367))) (node (node (lf 972878684850667656) (lf 139103322218715) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416524425) (lf 132506990739632) (lf 12416524425) (lf 12416524425)) (node (lf 1396149973103722518) (lf 3408159) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15906513101) (lf 3375485) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p1142415 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a236c1e103a5 0xfec1fc43d78816 0x11c6205839088df 0x11ce1bc840906b1) (w 0xf3423ac40b0811 0xa7614e847786b2 0xf6a1d2c40b0749 0x11d41fa43db86e6)) (q (w 0x11b60fb846c88eb 0x1026204840b07c9 0xf921c3c377070d 0x104c1ac447988e2) (w 0x11ee1c283750827 0x11f61ac83770829 0x4b223fc08f0169 0x5d419344818212))) (q (q (w 0x33c03580b682eb 0x5bc0b340b7838a 0xa9411c846c82cf 0x5be13482670546) (w 0xa9a11cc18f01c1 0x11c004448384ae 0x121e1bc83fe890b 0xa9a1dfc3eb077d)) (q (w 0xf3c1e044898436 0xe7e1b8839e8783 0xe9a21dc1bd0875 0x12361bf848b8806) (w 0xe340e5836f0771 0x103e2078358891f 0x74a23ec47d0745 0x8e2143c2870506)))) (q (q (q (w 0xa4c22642398322 0x124e1b983968923 0x4ba24ac28f089d 0x5fa1bcc3790722) (w 0xa5c21e43918306 0x12660508008892f 0xa4e149844d013a 0xe021cdc40b0735)) (q (w 0xfac208449b873e 0x4bc1cbc359072e 0xe661bb8398893b 0xe12200c4030801) (w 0x534070437586ea 0x110c22081a9070b 0x52c070449f8242 0x112c0db80e08943))) (q (q (w 0xe32225c18f0322 0x3021b7c0d906de 0x1c405f438d808e 0x312252c09b0947) (w 0xe72253c09f008e 0x6040cf84a98916 0x121e24383ba8957 0xf341ddc40b0775)) (q (w 0xf1e20183c6879b 0x5dc12280a700c9 0xa5422640a780b6 0x78c169440b887a) (w 0xc0a169c30105fe 0xfa20f3c1e103ce 0x9cc22e437386e6 0xb7a1f4c43708ca))))) (q (q (q (q (w 0xbc221bc11f024a 0x37c0cb44ad83fe 0xfec1f840df81b6 0xbfc0ff82ee832f) (w 0x8406043f18606 0xfbc201839c895f 0x12ce0b981ba8963 0x101225ac3f50675)) (q (w 0xdc61fc834706e2 0xfe6228832d08ad 0x41c483fd06cd 0x100c1f7440581b2) (w 0xc1c258817c87df 0xcac22c44b786ae 0xfe422d84510626 0xc1c25881808973))) (q (q (w 0x90403244b186ae 0x12ee04e80088483 0x12f622c832b08a1 0x12fe22c832908ad) (w 0xd9e1b483670001 0x12fa04cc0990181 0x5fc0c0818d02c6 0x130620083e686d3)) (q (w 0xe4a08ec11d0231 0x4ea261c3a70806 0x68a08ec13d023a 0x4c2262c35702c6) (w 0xddc1d744c781d6 0xebe08181a086ef 0x8e010802305c1 0xbe2264c2c30675)))) (q (q (q (w 0x5ea265c2c3042a 0xbac1a844cd8952 0x13460c68424899f 0xaca257c025095d) (w 0x131a269c32b0652 0x18405f44d586ae 0x296052826689af 0x4e226cc4a90339)) (q (w 0x3c2090c11f0242 0x4e409e80f70036 0x474012813c81ef 0x136e0b1819e823b) (w 0x6721f0c40307c1 0x11e409644dd86ee 0x137e07182be88f3 0xd22264c3530991))) (q (q (w 0xb9417b44e185ca 0xf661fd83d889c7 0x74a1fdc27d03a5 0x9ec1fd44e584aa) (w 0x44e089813c87f7 0x722256c1250959 0xffc1a444e782e6 0x5740b0840489d3)) (q (w 0xd340bc832689d7 0x13b610d81d2864f 0xa8a01fc03f0181 0x96c277c2a703fa) (w 0x1312278c1cd03a2 0x17406144c58986 0x123c06c44f38182 0xa940f082a2891f)))))) (q (q (q (q (q (w 0xd4227ac27f03c3 0x224219423f847e 0x18403a44f7889a 0x13ee175822089f3) (w 0x99a27ec14f0271 0xa920fcc26b03f2 0x11d419c44ff8432 0x7d223ac31306b2)) (q (w 0x9e1338265004e 0xbfa280c20105dd 0x704059450382ae 0x94c0e94505811e) (w 0x944272425784ae 0x139610b84ec84a3 0x3b4004810f01c1 0x9bc130410f81de))) (q (q (w 0x11f623e817c89db 0x2ca208c41106b1 0x126c0be450788f6 0x10341ac449b8166) (w 0xee61dc81ca881b 0x1052284c3ff0689 0x68e1ac81a306ee 0x4fc285c1830391)) (q (w 0xe8e1d983a28a1b 0x2fa287c1010391 0xe8c0c0451180ce 0x102620483588a27) (w 0xe9e1d384030819 0x7a416f44038342 0x99228bc1030a2b 0x72a132c1ef04fa)))) (q (q (q (w 0xf3414d43b7876e 0xf3c1e443cd840a 0xf3e0de843e8793 0xb7416d802903e5) (w 0x7ce1d3819e8053 0xa0e191828306a1 0xa9a14dc4770535 0x2fa21fc2a5047a)) (q (w 0xd405a447780be 0x90e1218326806b 0x141205bc291016d 0x11c0894291852a) (w 0xa3614684ec8227 0x12aa193c1bd06d1 0xdac0004369837a 0x61b6800086d7))) (q (q (w 0x3621b6c38901b1 0xed40e540d98716 0xd6620a83588397 0xdf21bdc3eb06f5) (w 0xff41e8437d8766 0x72e1f181ca8713 0xdaa1c5c3cb0785 0xf2c1db436b8796)) (q (w 0xe3e1d8838e8767 0xef2000c3b10001 0xf1c20643b1878e 0xede00a8074876b) (w 0xef623983ff068d 0x3021e1c40905ed 0xbca1e3c0330106 0xed413043cb8812))))) (q (q (q (q (w 0xf0e17283c2876b 0x126a1e8c401068d 0xb8c17943e382c6 0xff6051826887d7) (w 0xb9e17482e7091d 0xccc0e4813f05f1 0xf941fa833b0306 0x1442199c3f5066a)) (q (w 0x5e419243358106 0x8f411f432586a2 0xef2192c325047f 0xb941a143bd8626) (w 0x105618983468813 0xbfa247c2ab060d 0xc0a24dc30103c6 0x6cc07044ab82b2))) (q (q (w 0x1026189840889db 0x8b20b4c17102d1 0x7bc132826900c6 0x202031c1d104fa) (w 0xc22040c07f014e 0x202053c2670446 0x6540e44171832a 0x99603580b2845b)) (q (w 0xae2282c1b709d9 0x140a162c2c501ce 0x5940d34511859a 0x14660ab850482cb) (w 0xa9c1528255050d 0x14760d480e08a37 0xc6c173451f8356 0x40c09c4521863a)))) (q (q (q (w 0xb1c16482e68a47 0xb2608a81a6858f 0x1496045808d0001 0x722293c0970181) (w 0x3b409b45298322 0x2a4091802e81db 0x14ae0b183068247 0x14b6189818d096d)) (q (w 0x11e6271810908f1 0x67a297c05f0011 0x130c0ce44cd899a 0x131409644c3825a) (w 0xb8c16f44c586ae 0x58c0bd453183d2 0x130e1ab84c28a67 0x1d2224c3010891))) (q (q (w 0x672001c003000e 0x101229ac1bd02ba 0xb82015c02b005a 0x10620fdc2dd03f6) (w 0xbe220cc037007a 0xe5c0984537841e 0x1276075849c8a73 0x7be0f7827d04d1)) (q (w 0xd62105c20b0409 0x53425044dd89ba 0x14ee0c880e08943 0x2fc06080730909) (w 0x1cc02480c28a7b 0x11160de84448a7f 0x126629e853f0931 0x1264251c09d0945))))))) (q (q (q (q (q (q (w 0xf3a24cc1c50876 0xec410243cf8386 0x1122130c35704c2 0x111a1d8c209041e) (w 0x9840f481ed086e 0x2fc13980830762 0x1c422584310836 0x11c0228009037a)) (q (w 0x111429f81390066 0xf3c0e284990876 0x6ac0da811f024a 0x6ac07042618472) (w 0x9860e382608763 0x1c6038809b0189 0x11c062c0490011 0x8340f683cc879f))) (q (q (w 0x4da1e6c35706aa 0x8aa20dc0fb01f2 0x7e40fa422b8476 0x9c421c41f584d6) (w 0xbb416941f984de 0x9c617582fe8477 0x4dc02480f901e1 0x47406042d38272)) (q (w 0x10d413b845e823b 0x70c22041f983f2 0x10c60aa851e85db 0x7403f824100f1) (w 0x69409a401d80e6 0x5340a5851c80ff 0x30c00d807f034b 0xbb402480c100ff)))) (q (q (q (w 0x9840d281c88483 0x9040e282618846 0x984176424185da 0x27c0604261838a) (w 0x1c603884238012 0x1c425283cf05d9 0x10d606a83cc80e3 0x83c27084870409)) (q (w 0xbbc17f842d086f 0x7b421a842909e2 0x1840fa842704e6 0x10bc019835706aa) (w 0x69c08880bf0856 0x6bc07081010326 0x72402381730356 0x11420b809b034a))) (q (q (w 0x105c29780be882f 0xbb402380090136 0x90413080710842 0x105e04d80c080e3) (w 0x1c4120842304c1 0x6b41308071082e 0x12403a80be80e3 0x304038807705da)) (q (w 0x24024807e8483 0x1fe120809f05da 0x90615a82bf065d 0x6a4130c41b01c1) (w 0x105c03f44218356 0x8fc19e825a882f 0x135c0fa423f86a2 0x78411f41f5800e))))) (q (q (q (q (w 0x73c145423f8546 0x7e41f441cf839a 0x11940f6843683f3 0xcc2308463083e) (w 0x114c06b83cc84b7 0x782145c44d083a 0x88421f41cf839e 0xbbc17f81cf03a6)) (q (w 0xfc412d41cf89e2 0x3840808193039e 0x64c0e7845c84b7 0xa2c070825b0202) (w 0x1c403b835706aa 0x6ac0d780450066 0x4440fa81a9035a 0x4cc0e4807f0136))) (q (q (w 0x73a12dc2ed082e 0x7e407081010326 0x4cc0fa81c904b6 0x11403880770222) (w 0x6b40d5809b035e 0xbb403f84170352 0x1c423b81a680e3 0x722038c07f0136)) (q (w 0x71421e40778326 0x98c115407180e2 0x8740e9407f861e 0x6c09d41c58432) (w 0x8408c41cf802a 0x3e406d841b0276 0xb0c17a40fb81f6 0xd7417283ca83f3)))) (q (q (q (w 0x8ae08482d68433 0xed212dc3f3063d 0x882044c1bf0112 0x92421241bf808a) (w 0xdcc29b4221889e 0x98e11084588493 0x382010c021026d 0xb5e0da828b8362)) (q (w 0x1222010c0210275 0xfc2177c1cd04ae 0x31c132431f859e 0xcf608182de84cb) (w 0x5ba1aac03d0171 0xcf409643578502 0xed61ae84e2867b 0x13821e5c35b0829))) (q (q (w 0xa5c01a43cd86ba 0xa5614a847e806b 0x7211dc0db0475 0x2740fa401d81ba) (w 0x7d606d831e81bb 0xcca14bc35b08e9 0x70414a431f86c2 0x82e147820a8383)) (q (w 0x72147c3610811 0xd7423c4005800a 0xcc071813a803b 0xcce1ea82ae852b) (w 0xbc2105c1e90415 0x116a1f4c2dd03f6 0x722204c4570626 0x13041da44158862)))))) (q (q (q (q (q (w 0xef61ad83bc882f 0x20220fc2c30571 0x3f60e482a301fa 0xd1c1a4831905cd) (w 0x58c0be442386ba 0x5ce0b98260884f 0x1da130c2a70929 0x10ae282842982ae)) (q (w 0xa72035c06b0849 0x6f4299442d86c6 0x6f41ae8410885f 0x7ce0de81f28863) (w 0x60221ac015017d 0x10de0de805702c2 0x3d607a816d01b1 0xb0c0758379063d))) (q (q (w 0xd7410783c282db 0x6f403583e2863f 0x103429083d086f3 0xa1422a81d303b2) (w 0x114091850304da 0xc004811700b6 0x6f405f80c1002a 0xd6c07982e30332)) (q (w 0x62c0c3836e822f 0xa1601e843c8247 0xf4622b84090a55 0x10ca1f1c045092d) (w 0x10e60d683cd04ee 0x8a418782d904d5 0x102c04781f28453 0x13a16cc43d089a)))) (q (q (q (w 0xeba015c1d70056 0x30c06080f70106 0x9400440f7837a 0x11c2518008804b) (w 0x73c01241d78092 0x13f2012c05d0272 0x684019841d0206 0xe1c1bb81c1006a)) (q (w 0x6f425f835b06b2 0x38201ac08f060a 0x132c20e41c1836a 0x4fc0a8814f08aa) (w 0x6840198522839f 0x14ea187c1bd016a 0xebe0d881c9036a 0x1ac1938295016d))) (q (q (w 0x21421983af084a 0xe8c1c381cf061e 0x10441b9835906ee 0xd5c21941cf837a) (w 0x1e214ac083010a 0x3c40c7801302ee 0x40c0a684a1027a 0xc3c033806b0066)) (q (w 0xa5428380b50342 0xddc25f81cf089e 0xc140de8359070e 0x12fa009c32d08a2) (w 0x4e182801306b6 0x11ec0de83a7061d 0x92c073852080f3 0x132419b817f05ea))))) (q (q (q (q (w 0xd4c1fb839d07ce 0x38c09b40e78586 0xd4009844c827b 0x4e21e84970886) (w 0xd627380770381 0xebc0e481210965 0xa44116806a82ef 0x116422a837502a2)) (q (w 0x67c1ad835d075a 0x113404781bd05b2 0x6c425041c1887a 0x702148c3af039f) (w 0xe3c08541c182c6 0x9d40ee82e90772 0xbe417b819d046a 0xddc14e829b076a))) (q (q (w 0xd6410a808d06e6 0x125422781f30862 0x7ca085c35d037a 0x42c14a81dd892e) (w 0x53c22a841d06ba 0x58c093813f02a2 0x110c22b843d0382 0xcc07181348217)) (q (w 0x109403580b70302 0x10cc0ce82910206 0x2141c383a306ee 0x113c1af81f306b2) (w 0x115c0b181bd092a 0x1ac1168458826b 0xdd40f980b306b6 0x125c0de819f075a)))) (q (q (q (w 0x58c0858135052a 0x110c22b843d0382 0x5ec08f813c8167 0x42e0e481830966) (w 0x1092009c0130165 0x32c06784330522 0x68424680b88167 0x6c421940cb837a)) (q (w 0x107407080c9019f 0x4d60a6814f0296 0x4dc021832d01e1 0x12cc08f852902ee) (w 0x10741a081c9075e 0x4d41d784330192 0x1132021c43d0026 0x32a047c08f052a))) (q (q (w 0x4ec081803307c6 0xb5c07c808f026e 0x334063841d0866 0x110c021842500d6) (w 0x4d40e480b3089e 0x772021c013087a 0x10cc22c808506b6 0x10f422183af045a)) (q (w 0xd6c055847c8197 0xd42458459033e 0x31c2138433073a 0x58c065842500d6) (w 0x7240c1804308ae 0x6f421e8013026a 0x9dc14d40138886 0x10e24a844f042a)))))))) (q (q (q (q (q (q (q (w 0x2ae1ae82490861 0x13dc065c1d70181 0x44c08e41358106 0x124425183cf0012) (w 0x12fc07882c30156 0x4fc196853f08a2 0x110c22a8305083a 0x534009814f02a2)) (q (w 0x1164131842c8227 0xca409ec44f092a 0x39a0e0c44f042a 0xb1401540e78916) (w 0xdf41dd83d70406 0xfb41f281e90552 0x83c29b82df07d2 0x4cc1e7805501ba))) (q (q (w 0xb0c0b5813f0066 0x39a015c45108aa 0xac06180f700ce 0xb0c17880ab0922) (w 0xca425f84f1031a 0xc141ae813f0682 0x73c219832d08a2 0x5340a580e10382)) (q (w 0x54422a814f083a 0x4c0898425037a 0xd74021402b8886 0x124414980ca8087) (w 0x6c409a81f30a7e 0x2ae1ae844300ab 0x108a065c043019d 0x74c0c4831703b2)))) (q (q (q (w 0x9f413d847d068e 0x2fc0b7806704da 0x11cc04184f707fe 0x58c1ae81bd03e6) (w 0x19c296845881cf 0xfa405f82a909a6 0x4cc1e780dd013a 0x3de0a581510682)) (q (w 0xb040bc8251067d 0x60c0c6853708b2 0xdcc1cf8063084e 0x6c1d583a9023a) (w 0x19c0418075033e 0x3dc06180c109e6 0x32c14580e70922 0x4c0de80ab084a))) (q (q (w 0x3840a7841d027e 0x11541ae814d0296 0xac22b816302a2 0xcb4169401b8886) (w 0x724015c1bb023e 0x139c1a080ab875e 0x4f2065c0130036 0x13a2073c44f041a)) (q (w 0xa042488473022e 0xbc02d80a904da 0x39c017c4f1017e 0xd6c20e8009012a) (w 0x4ec22c80450092 0x64c20d81010042 0x6f416b81b501f2 0xd04015805b8392))))) (q (q (q (q (w 0x4c06581c909ce 0xd62015c01b0886 0x42c1d181d70922 0x58c1a081bd02ee) (w 0xd6c1d7844308ae 0xb4a054c22d08b2 0x6ec08f80df0656 0x724221834100b6)) (q (w 0x6c01580a909ce 0x344067401b8026 0x107400d8113084a 0x5340a580e1029e) (w 0x34414584328057 0x58c02a841d084a 0x3841ae802b08ae 0x5340a7814b08aa))) (q (q (w 0x6c009844302a2 0x15627380aa8057 0x35c04a802f089d 0x1241ad841d0012) (w 0x8409d8459008a 0x3e40c9841b0202 0x7240de82d7036a 0x11420e402f884a)) (q (w 0x10cc0dd80d10242 0x154017c425005e 0x139c00983410886 0x124202ac01b0056) (w 0xd6c00483590946 0x116402480470746 0xebc11681770216 0xbc2218341037a)))) (q (q (q (w 0xac27380130682 0x15422b81630036 0xd5c22640138886 0xae03783668037) (w 0xbe02280e70839 0x1e2022c2cd04e1 0x13941804047837a 0x95a024c3230696)) (q (w 0x8cc190405583fe 0x1e6133844c80b7 0x7cc1f78083014d 0x29e0de82d9081a) (w 0x302054c1030805 0x136a012c0c3004a 0x5427c40ab837a 0x13dc05f80c104ce))) (q (q (w 0x52c27640cb8106 0x33e009845b029a 0x35e080827101f5 0x39e00981b908b5) (w 0x12540428363008d 0x10cc22c844f0166 0x11e22180cf01ce 0x7240128191005d)) (q (w 0x110c0db80e1037a 0x384294842501a6 0x11c21e81b3036e 0x116c0dc8433019e) (w 0x462012c44f0026 0x4dc0108049099e 0xd4410483ea8043 0xcdc12383110542)))))) (q (q (q (q (q (w 0x11541b082c30676 0x11440bf80e30042 0xcb4237839f06e6 0x99422b83810706) (w 0x110c04281bd06f2 0x6e421980c700d6 0x3842948425031a 0x4c22d81b3036e)) (q (w 0x125c22c8025019e 0x6fc09d4021887a 0x14a407c80d709e2 0x78415281b701c2) (w 0x9401084e70392 0x86067801308b6 0x7240de80a90835 0x35c22a83610922))) (q (q (w 0x6cc0db80e10392 0x9fc27b80cf08b2 0x116c01282890886 0x382010c0210026) (w 0x960d981b700ee 0x3840c982d1067d 0x9540d981b7069a 0xe14012402f850e)) (q (w 0x116c01081b3036e 0x87c15340138026 0x58421b81f28043 0x960de83590746) (w 0xdb41e982af0589 0x2023c36706d6 0x3a402b83d5020e 0x109c05582ab033a)))) (q (q (q (w 0x115c1e88163085e 0xcb42284049837a 0x79c10081d28153 0x9ec24840b38602) (w 0xc6418340cf89ca 0xdac1ea80d90556 0x3a407280570002 0x58c0de842f084e)) (q (w 0x35e07584bc80af 0x39e0de84d902f5 0xfe207bc18b0809 0x6f409880f981d6) (w 0x1bc02340fb860a 0x6f40ae819b0172 0x1bc0c380f6808f 0x94023818102f6))) (q (q (w 0xe8c209837501d6 0x6f420783d906b2 0x11e1fc8105020e 0x1164220803d01f6) (w 0xd7c24a83590732 0xc140de845b089e 0x4fc1d740f785aa 0x62c072817a8217)) (q (w 0x110c00980f68227 0x2b4285817e81ef 0x3ac0958131027e 0x46c115411788a2) (w 0xd9c1ea836d055a 0x4c407480e50a4a 0x45c15b803d0902 0x6f40d0808b011a))))) (q (q (q (q (w 0x114c0848535060a 0xe64009844101ee 0xf841ac83770746 0x116c227835f081a) (w 0x23622181bd092a 0x29a07bc1bd09b9 0x58c0de83bd04da 0x23422b8409014f)) (q (w 0x125421e844308b2 0x23622d844f06be 0x10cc1cc810b025d 0xd641bb80ab010a) (w 0x123a042c43d037a 0xdac1ea80f581ea 0x3ac07480570a4a 0xf405b8425010a))) (q (q (w 0x104c1ba80ab0116 0x65c1ac83770746 0x41408381bd081e 0xd7c0b180f70212) (w 0x2341948457087a 0x4c2208495089e 0x103202bc44308b6 0x6f40d0848b092e)) (q (w 0x110c21e8057011e 0x21622d845906b6 0x11a045c1430839 0xf41ad8109060a) (w 0xae036802a808f 0x11640428497008d 0x4c21e845b0882 0x39427540478886)))) (q (q (q (w 0x216082810701d2 0x115a023c329008d 0x102422d835b014e 0x23c0f9408d892e) (w 0x115c0b1843d014f 0xa9c12284e4816f 0x9640ca807d0546 0x1f605c806700d6)) (q (w 0x1f41bf848b033d 0x2dc1ae8455011e 0x115c0b1845b037a 0x10f40468459007a) (w 0x15c02384970882 0x682023c0130886 0x103424580fb078e 0xd7c24a83590732))) (q (q (w 0x60202bc1bd089e 0x2fc228806701d6 0x20c0cd807d865a 0xd7c24a83590746) (w 0xd22046c1bd089e 0xf24137828d0a62 0xd7c20684010826 0x10404584ea816f)) (q (w 0x7c04e80090016 0x1134045c0bf0186 0x60c0bf8067016e 0x214097813f0392) (w 0xd641d1839903e6 0x6f4227835f092a 0x114c08281070206 0x110c22d80470212))))))) (q (q (q (q (q (q (w 0x109204ec0130882 0x5fc004818d00e6 0x304033805d0142 0x6f405b405d8186) (w 0xcc094805d089a 0x424229808d013a 0xd641d180570206 0x110c0098441037a)) (q (w 0x113c1af8495008e 0x1e202bc45908b6 0x20c1de826d04de 0x88c0de844f092a) (w 0x122c1f783090156 0x115c2048163081a 0x110c0de845900ae 0x116c227835f092a))) (q (q (w 0xd40ab82d680af 0x1e61948056806b 0x2360de810909b9 0x1144075851306b1) (w 0x20c05f832b00ce 0xd7c22b8163037a 0x12540f98495089e 0x115c0b1844f06be)) (q (w 0x1104221805700f2 0x15e023845b0026 0x1f4228819b098d 0xe6404181bd065a) (w 0x6f41ac80798746 0x11641ad849100fb 0x27604180c10066 0x115203ec35b00f9)))) (q (q (q (w 0x10940c582ef0a42 0x7640de832702fe 0xaa420f8454816f 0x40c09f82dd0936) (w 0xe8424984d5025e 0xd241a382e3016e 0x6f403c83dd080e 0xc141fc80eb06b6)) (q (w 0xd2405b834680f3 0xe4c1ca8401073e 0x1e422981090262 0x74c03e83f901d6) (w 0x5bc136827d04f6 0x2fc0198067013a 0xc140de80830182 0x5fa03cc45906b6))) (q (q (w 0xcc033812f0a1a 0x13aa03ec0c1017e 0xb5c00480f30016 0x49428a4095812a) (w 0x10cc25982730112 0x19c061801f012a 0x40c0e4818302fe 0x4242298105020e)) (q (w 0x122c0d0808500fa 0xe8c03c81f3081a 0x11641ad83590732 0x1104023805708b6) (w 0x22622181bd0026 0xf5400782af0579 0x5fc0c5812309d6 0x6f401980c300ce))))) (q (q (q (q (w 0x5fc033808a812b 0x7240448183089a 0x114404a812f027e 0x41c0828085065a) (w 0xe8c1ec81a10212 0x103c0f9848b0732 0xc140de840d06b2 0x15c03c845906b6)) (q (w 0x4c220845b008e 0x60c0be40858886 0x256019812e8113 0x17204ec4910109) (w 0x124c1cf84d50066 0x6f40d083ab0752 0x51429040b981d6 0x8ec0ec845501ef))) (q (q (w 0xd241a384b303a6 0x9b4140827b0802 0x5fc0b781ef073a 0x110c0de80670176) (w 0x3ac22d845906b6 0x60c009844108a2 0x11c02b813f0392 0x3ee0de84cc8177)) (q (w 0x24259807301bd 0x30427980990142 0x60c07d808b0176 0x11c221813f0392) (w 0x4c220845101d6 0x419982c48117 0xf6c000c16109d6 0x241d083690016)))) (q (q (q (w 0x13cc02e80670142 0x1760de80c30182 0x74a04cc01f0975 0x9ec1a48347016e) (w 0x5bc0f7806704da 0x40058099017e 0x10041cf83d9033e 0x4bc1c983950916)) (q (w 0x414045805d0066 0x3ac04e80b9020e 0x6f416a832d08a2 0x1e422c835b060a) (w 0x110422d804700ae 0x2e04284430026 0x30c0e480670721 0x1760958033027e))) (q (q (w 0x4c2045c0eb09aa 0x22c1fc405d80ba 0xeac1d48493073e 0x2c22981090342) (w 0x110c0de8079010a 0x1104023830500ae 0x682005c45b0026 0xe74060848b0106)) (q (w 0x6f4098805d0066 0xca4005405d8212 0xe7c045840c8017 0xeac1d4848b0926) (w 0x1f203cc1bd033a 0xd640f983a30106 0x22e0758085837a 0xe7c05583350301)))))) (q (q (q (q (q (w 0x2661c983950916 0x21204ec2b7065d 0x116c1ad845702c6 0x8c41c58224810b) (w 0xf2c1e9825f00b2 0xfbc20082ab0612 0x1f4033839d0962 0x25203ec083017e)) (q (w 0x19c0e480c3027e 0x25607d83690306 0x6f4042805d00fa 0x102422b816308b6) (w 0x61c02c840480fb 0x1241848107020a 0x122c1f783a3033a 0x234206835903e6))) (q (q (w 0xd6c22b8163037a 0x394074840908b6 0xe7c04481c88093 0x67426183a9027e) (w 0x6c2194059837a 0x6e04180870122 0xf4c0c382ab096d 0x6c1b3836b06da)) (q (w 0x19c02c8107020a 0x20c06080bf0066 0x134419c405982c6 0x18c042c24704ae) (w 0x974136844d0546 0x65c1ff83090796 0x2ac1d483a508de 0x115c0b1845300b2)))) (q (q (q (w 0x94c268408986b6 0x115412384e50672 0x9b417282a3054a 0x11bc1ff83cb068a) (w 0x4240ce83a9074a 0x2461ad8163037a 0x58c0de809900f9 0x224024407d88ae)) (q (w 0x24403e80e901ca 0x102422d8457013a 0xe5c045404988b2 0x33c256407d837a) (w 0x7ec12882a3054e 0x6f404c408985ba 0x40c044408b82c6 0x174229807900fa))) (q (q (w 0x84025407981d6 0x18c011801504a2 0x20c27b80c1017e 0x115404a80350886) (w 0x174229807906ba 0xadc07582b30116 0x115c0b1845b037a 0x110c220800b0092)) (q (w 0x86009804700ae 0xf4c08280f508f9 0x2fc1b5819d00ce 0x6c0498377032e) (w 0x7cc1ac840f0106 0xd60748163037a 0x12419880210979 0x15c22184410016))))) (q (q (q (q (w 0x1152005c013008e 0x16c185402184e2 0xe241f982ab060e 0x13aa023c36d06de) (w 0x2f421e40398072 0xcc0418067015a 0x6dc29480e08093 0x63421280578366)) (q (w 0x4c409f804902fe 0x6f402dc1a10256 0xb0c010406381d6 0x4bc15d813f0582) (w 0x9c2006c00d0022 0x3c22a812f027e 0xae415e82c10586 0x5fc09183d5055e))) (q (q (w 0x41c0828001001a 0x3ac0de845300c6 0x6f4084805a8003 0x61c0068404801f) (w 0x5ec0c08107020a 0x3ac0de819d0226 0x340b18000801b 0xe8c1ec800f08a6)) (q (w 0x103c012848b0732 0x6f4075840d06b2 0x4bc09f8056801b 0x6040c68049084a) (w 0xd8c00680a8801f 0x58c007842e8023 0xc54183400f837a 0x861e980d90556)))) (q (q (q (w 0xdac04381b90865 0x41400780e90042 0x2340ce8113020e 0x4422b81630156) (w 0x122c1f783990746 0x6f4006840d06b2 0x2c00984410886 0x113c22c8363092a)) (q (w 0x11540ab8270801f 0x4628282c10586 0x114c081820b05c1 0x2340ce81810092) (w 0x115c15981630156 0xf0424583a30652 0x3ac209840d06b2 0x11541b281bd056e))) (q (q (w 0x125422184bd0856 0x3c00984410662 0xc02007c44f0016 0x2fc21e402585d6) (w 0x87c152405b80ce 0x1e6035843c80c7 0x5fc041808f00b5 0xe54245839f0342)) (q (w 0x5fa02dc1bd0726 0x122c1d181a10092 0x1260de840d06b2 0xbac012828309c9) (w 0x51401d8038804b 0x4fc01284550282 0x6f402d81310256 0xfe201cc16308ae))))))))) (q (q (q (q (q (q (q (w 0x1464012403b801a 0xe941eb8000804b 0x60b184710736 0x13241048247054d) (w 0x41f283f505f2 0x114c01284550022 0x96a03ec16308ae 0x132419b836f046e)) (q (w 0x403e83f5028a 0x9422a83f90022 0x3e401c81050076 0x115c0ae834108a6) (w 0x12a40bf400182c6 0x10f405780b10342 0x16c098805d0092 0x407c8109037a))) (q (q (w 0x174142400182c6 0x4240de805b0262 0xee11e80b28073 0x114c01c80eb0151) (w 0x41b08455004a 0x622c816308ae 0x83c01b816d07f1 0x3f422a841d048e)) (q (w 0x141409f815702aa 0x60c01cc1bd0392 0x40b1818d084a 0x2c00984410886) (w 0x39a000c459001e 0xa8a024c30501f2 0xaa412382dd069e 0xf6c1fa82b90992)))) (q (q (q (w 0x440bd83a10736 0xcb422880eb001a 0x114c012845506c2 0x6f402481030212) (w 0x10f424b80a6801b 0x60c18280388023 0x110c006818d084a 0x3c00580130882)) (q (w 0x82006c00108b2 0x44c0bd836b01d6 0x1b40848107020a 0x68c1f783a300de) (w 0x6f4206835908fa 0x5ac015836c804b 0x4b40708107020a 0x15c09f815702a6))) (q (q (w 0xe7c0be806b007a 0xeac1d480e50926 0x11540de80ab01f6 0x23c24b802506c2) (w 0x9622c8457087a 0xae065827f09ed 0x4bc09f81b900ae 0x6f404180c10066)) (q (w 0xe8424980fb0073 0xf622081bd02f6 0xa9415180550649 0x23401a404984fe) (w 0x124226849101d6 0xcd40f9403588ae 0x90202ac1bd08fa 0xa940f0823f09f6))))) (q (q (q (q (w 0xa4c13f80190082 0x72428281010922 0xcc04184c5027e 0x5f403380c3017e) (w 0x6f40ce83a9073e 0x16e01284f108ae 0x5f4010806906d5 0x36202ec39f032e)) (q (w 0x6c02c836b062a 0x41402e83a90156 0x15402d8109020e 0x9422b8459037a) (w 0x3a40728035084a 0x9401e80e301d6 0x22c01c40358882 0x6c1b5403981f6))) (q (q (w 0x42408381050042 0xe7424583ef033a 0x20c05f806702fa 0x146402b401b837a) (w 0xafc00c804a8043 0x11418182b5043e 0x660e485050202 0x1204083810500b9)) (q (w 0x109400c813f025a 0x2fc019801f0042 0xe7c0be80670186 0x67c1d583a90926) (w 0x3a407284510036 0x6f401c80e301d6 0x1154220802508ae 0x6622c803506c2)))) (q (q (q (w 0x7cc0ab836108a9 0x12427b85050922 0x63421281b90392 0x400680190306) (w 0x2c009844308b2 0x361948001801e 0x11a008c1630021 0xbc151401981d6)) (q (w 0x1ac1aa401b84b2 0x2ac1d683750036 0xd4c21e808f037a 0x35c01c40118022) (w 0x115c00881630662 0x12040168018803f 0x34401b804f025e 0x10741bd8493032e))) (q (q (w 0x2ac0aa83ab0752 0x4fc219802b0a0a 0x6140c481c90372 0x6c212801f0306) (w 0x58c008851b0412 0x4198800d08ae 0x4c2208443037a 0x6007800b0682)) (q (w 0xfc2005c0370839 0xd1a006c2ff024a 0x3e22d84590812 0x9dc008c1ad0865) (w 0x6623984b48027 0xb341f8401b8586 0x860c880fc803f 0x72012c36103f1)))))) (q (q (q (q (q (w 0x70c24e401d837a 0xb61ae83c28057 0xb9a017c417051d 0x84c1d940358496) (w 0xc6c13c83428073 0x3641088038807b 0xbe407b82f28073 0xa9c10482c3066e)) (q (w 0x12541a98084808b 0x7441138026808f 0x1261fd82a4804f 0x2027c4950922) (w 0xc3413540558146 0x11a011c1f10046 0x8a40b24047839a 0x5403a852f01ba))) (q (q (w 0x30405f82430006 0x4001c4970146 0x13c0f0848300af 0x11a02cc491092a) (w 0x16422b831306e2 0xd4c13081e104da 0x116c22c804f092a 0x1244027849509ea)) (q (w 0xa9c12a8048808f 0x11e2488495008e 0x1252024c38d092d 0x15c248404f8546) (w 0x1661d8816680af 0x11040a3801d0885 0x12bc0248033034e 0x1cc03f80090182)))) (q (q (q (w 0x63c032807b00b2 0x15c010808102ea 0x79414f832d0562 0x71420e80dd07f6) (w 0x116c13d84e508aa 0x824140845304fe 0x11c24a8491092e 0x4e40778484803b)) (q (w 0x51c2738441021e 0xcbc15f802f027e 0x37400e82b508ae 0x78c0ef8455083a) (w 0x116c1fd84e5038a 0x82424b845308b2 0x9ec13f804704da 0x5ba00ec491092a))) (q (q (w 0x124424b849500aa 0x3741db401d803a 0x125c05180c1017e 0x5c2017c0010922) (w 0x13bc02381d303ca 0x7412c82a304f6 0x762488495005e 0x9a4113846d009d)) (q (w 0x1244051800304ce 0xe0008047092e 0x5a40d381150011 0x444025402f803a) (w 0x1c02f81a7038a 0x2fc0608015005e 0x28c023849504f6 0x28c0b7801d092e))))) (q (q (q (q (w 0x125400180078922 0x1c1948001092e 0xe24b84950002 0x125c05080230181) (w 0x1cc0178009003a 0x405184a5017e 0xe24b80030922 0xd6c234400788e6)) (q (w 0xd74233401586c2 0x3ac29c401d86b6 0x5423540238006 0xbe001829a802b) (w 0x7a00ac01d0029 0xc207401d81b6 0x11e00180b4803f 0x81a024c0030409))) (q (q (w 0xc14b404b8006 0x1560018358809f 0x104202bc0030825 0xc14e40598006) (w 0x176001821880b7 0xc7a02fc0030779 0xc01640658006 0xae001802a805b)) (q (w 0x6200dc0030035 0x5c07840038006 0xbec01440178272 0x55c01d4019842e) (w 0x1a604f82c88077 0x4da035c00707fd 0x7dc0144017802e 0x10840e4402985b6)))) (q (q (q (w 0x140a036c11102a2 0x3841a4810105c6 0xcf2037c4e70392 0x7a4037813f05fa) (w 0x1b422080370092 0x1c1e0839907fe 0x6ac104805700aa 0x6ac0ab851c80e7)) (q (w 0xbfc08080e080eb 0x140403a84e70392 0xd6c039407b8356 0x10a4039c2ed08b2) (w 0x1b40d584e701c2 0xa4269807280fb 0x1ec036807d05fa 0x312039c45b04da))) (q (q (w 0x1ee05f80c30136 0xfec10f80730839 0x1ac1e64073850e 0xc741a3407d86ba) (w 0xa42698459058e 0xdcc1ff82f705f2 0x11541048059000e 0x1484125801a8053)) (q (w 0xcb41a4834708a2 0x17c003845707fe 0x6440c9842508b2 0x724070818301e6) (w 0x114c014813f09ce 0x8bc178845b00fa 0x7140d583fb050e 0x11540fe826d043a))))))) (q (q (q (q (q (q (w 0x12e416184588053 0x72407083470326 0x1f622d835d09ce 0x11e21e8419008d) (w 0x87c031803b054d 0x64421280d3089e 0x7240d680e10866 0x40ac81ab09ce)) (q (w 0x18e0d480008077 0x1c00183ff00f9 0x294123844d04e6 0x14c03080290546) (w 0xfc02080310012 0x60c03880c1017e 0x115422c836101fe 0x13c40d7845b0076))) (q (q (w 0x113c03b80c7087a 0x10940d6843301a6 0x3840aa81c90322 0xe00081ab00c6) (w 0xc4004804100a1 0x13c4001809f0136 0x34c063844f087a 0x64407f8433084a)) (q (w 0x55403b81c9035a 0x40d5806301c2 0xa60d680008007 0x113c20e80d50866) (w 0xac05440318006 0x3840c880048077 0x10f400081a90356 0x107401484330192)))) (q (q (q (w 0x10d429340058006 0x10cc21e8001012e 0x1421280d1019a 0x5a2002c003083a) (w 0x19422980690076 0x115400a80c10066 0x127c0ab8259013e 0x14a40108009027e)) (q (w 0x34421e8425094a 0x10cc070845b0192 0x6b40d481ab035e 0x107400080710332) (w 0xe00280310006 0x116a002c0070a11 0x10540054009835e 0x2005c0010882))) (q (q (w 0xd740044015882a 0x840a3802a8043 0x40058015083a 0xd04007400b8882) (w 0x9b4195800707fe 0x114a00ac2ed054a 0x4b402482e30a2e 0x51c01b82f7005a)) (q (w 0xefc1b980550732 0x105420e402980b2 0x400a82090052 0xbb40058451065a) (w 0x2400080210882 0x6bc000400b8002 0x10740218010802b 0x2c00a845b082a))))) (q (q (q (q (w 0x2e17680030002 0x91c110824b0089 0xdcc00f846f0036 0xd2008c35d00b2) (w 0x13c0af8345046a 0xcb422b8409001e 0xffc0bd801108a2 0xbb402a80070746)) (q (w 0x116c1ae81830882 0x1dc22c80f3002a 0x8e421281c70a3e 0x3e00580010356) (w 0x9b412382a30441 0xcb422b805f009e 0x116400780eb08a2 0x6ac28f80770472))) (q (q (w 0x11041768001038e 0x5422d800b0306 0x3e253807a8017 0x96422c804f0011) (w 0xf3413682a3048e 0x4622981af08b6 0x440048439089d 0x5fc033800f00f2)) (q (w 0x7c1cf800b0002 0x3e00383ff08a6 0x724008c1a50001 0x3e005800f0306) (w 0x200dc0210001 0x1c4007401f80e2 0x10e2007c0010036 0xd940d7845b00d6)))) (q (q (q (w 0x6e00f84530002 0x13fc01381e103a5 0x1164161805c8043 0x9b415280770412) (w 0xd7400383ff079a 0x127c0d7851f08b6 0x114422981270332 0x40058457065a)) (q (w 0x6c227800f003e 0x5cc24f81c8801f 0x6ac08881270332 0x3e000800b001e) (w 0x664088849f026d 0x38c000800b024e 0x1dc28f400f801e 0x6640058127093e))) (q (q (w 0x52401c400b8002 0x1074161802500ba 0x1134196802108a2 0x9b41398409063a) (w 0xf341a2803d089e 0x1c1b983ff0872 0x2c22c801f00b2 0x10cc079835d05ca)) (q (w 0x6bc0d6851f08b6 0x2e000800f08a6 0x2007c331065d 0x6e00880ed0a3e) (w 0x38200fc0010222 0x434008801d09ce 0x1154000801f0036 0x3c008c0150016)))))) (q (q (q (q (q (w 0x4440fa851e801f 0x1dc00b401b82a2 0x3c22c81510036 0x5400584550002) (w 0x20c023400f8022 0x10241ad80048023 0x144419582e308b2 0x3c17680010a3e)) (q (w 0x116c159800b08aa 0x4c22d4005802a 0x87c227802f035e 0x2c22a80030002) (w 0x5e007820905da 0x113c009c013005d 0x4200dc2090006 0x46001826907fa))) (q (q (w 0x4b419b81430595 0x40c204818d0046 0xf14170824d049e 0xecc0e5845307be) (w 0x4422681eb03da 0x86c2728073045e 0x115422d801b0532 0xe1c1cc800707ea)) (q (w 0x76c02481e900aa 0xf0420e80370096 0x6e0d7820900ae 0x8c09884df08a1) (w 0x114c17080190206 0x1cc008844d03da 0x7a420e80370436 0x113c00d805a8023)))) (q (q (q (w 0x12402581d50022 0xf0400b841d006e 0x15402b8399070e 0x2c22a80030002) (w 0x14007844105da 0x28c02340058412 0xd12008c0030106 0x147c16784590812)) (q (w 0xc04171830308b6 0x115403a8000802f 0x115400b80198016 0x1c1ff80050016) (w 0x6bc000800f05da 0x10a428f40058002 0x24007c35b08b2 0x2c22a8001000a))) (q (q (w 0x147c0ab850e800b 0x26000800b08aa 0x1541d1850b02f5 0x115400a845b001e) (w 0x3ac0e180190016 0x4a00bc00102b6 0x3c00183030412 0x2c22a801508b6)) (q (w 0x70c00c80090002 0xcc06084188007 0x4e0d381030262 0x1c13983ff00dd) (w 0x11340d684330356 0xe641c380130022 0x3c0268055001e 0x107410f84aa800f))))) (q (w 0xc227845b000e 0x2c22a8015002e 0x70c00c80090002 0x1418283f901d6) (w 0x24036800c8007 0x2c22a8019002a 0x80030882 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1142415 : (runProg 5 (evenMask 217) (s1142415,get4 s1142415 0) p1142415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h43 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s1142415 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1948 98),Z3874,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z617 u80 80),Z2359,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u82 Z1011 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R u27 Z1367 27) u59 59),Z3463,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2060 u103 103),Z3918,(R u65 Z232 65)⟩,⟨Z659,(R (R Z2482 u111 111) u128 128),Z659,Z659⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2991 u50 50),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3577,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨Z331,(R u98 Z2158 98),(R (R Z4023 u43 43) u107 107),Z331⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2647,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1186,Z3177,Z1186,Z1186⟩,⟨(R u63 Z1569 63),Z3686,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2300 u61 61),Z4136,(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2752 u119 119) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u27 Z1247 27),(R u63 Z3269 63),(R u27 Z1247 27),(R u27 Z1247 27)⟩,⟨(R u98 Z1836 98),Z3803,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2011,Z3880,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z628,Z2371,Z628,Z628⟩,⟨Z1038,(R (R Z2935 u59 59) u61 61),Z1038,Z1038⟩,⟨(R u27 Z1402 27),Z3488,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨(R u65 Z239 65),Z2109,Z3931,(R u65 Z239 65)⟩,⟨(R Z719 u80 80),Z2488,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1141,(R u127 (R u123 Z3045 123) 127),Z1141,Z1141⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3593,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨Z343,Z2242,Z4061,Z343⟩,⟨Z779,Z2665,Z779,Z779⟩,⟨Z1198,(R (R Z3201 u30 30) u61 61),Z1198,Z1198⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3739,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z2326 u111 111) u125 125),Z4164,(R u27 Z515 27)⟩,⟨(R u27 Z934 27),Z2768,(R u27 Z934 27),(R u27 Z934 27)⟩,⟨(R (R Z1285 u81 81) u91 91),Z3318,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,⟨Z1852,Z3829,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2027,Z3884,(R u1 Z103 1)⟩,⟨Z637,(R u63 Z2392 63),Z637,Z637⟩,⟨Z1064,Z2965,Z1064,Z1064⟩,⟨(R u96 Z1437 96),Z3536,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z2122 34),Z3945,(R Z298 u66 66)⟩,⟨Z742,(R (R (R Z2537 u81 81) u97 97) u114 114),Z742,Z742⟩,⟨(R Z1155 u55 55),Z3071,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3613,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R Z400 u80 80),Z2261,(R (R Z4118 u43 43) u107 107),(R Z400 u80 80)⟩,⟨Z788,Z2693,Z788,Z788⟩,⟨(R u96 Z1217 96),(R (R Z3224 u125 125) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u98 Z1739 98),Z3765,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z539,Z2333,Z539,Z539⟩,⟨(R (R Z967 u81 81) u91 91),(R Z2805 u114 114),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3333,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨Z1898,Z3837,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2052,Z3897,(R u65 Z127 65)⟩,⟨Z648,Z2435,Z648,Z648⟩,⟨(R Z1074 u81 81),Z2972,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1447,Z3543,Z1447,Z1447⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z2145 98),Z3960,(R u39 Z316 39)⟩,⟨Z750,(R (R Z2616 u55 55) u59 59),Z750,Z750⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3094 u59 59),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3641,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R u1 Z424 1),Z2268,(R (R Z4122 u43 43) u107 107),(R u1 Z424 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2745,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1228 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1799,Z3787,Z1799,Z1799⟩⟩,⟨⟨(R Z612 u80 80),Z2348,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u82 Z998 82),(R Z2884 u55 55),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3341,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨(R u98 Z1936 98),Z3860,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u39 Z1981 39) u55 55),Z3875,(R u65 Z24 65)⟩,⟨Z618,Z2367,Z618,Z618⟩,⟨Z1023,(R (R Z2910 u119 119) u128 128),Z1023,Z1023⟩,⟨Z1394,Z3464,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),Z2064,Z3919,(R u65 Z233 65)⟩,⟨Z660,(R (R (R Z2484 u80 80) u111 111) u128 128),Z660,Z660⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2997,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R Z1473 u61 61),Z3579,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z332,(R u98 Z2160 98),(R (R Z4054 u43 43) u107 107),Z332⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2652,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1188,(R Z3198 u61 61),Z1188,Z1188⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3704,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨(R u65 Z450 65),Z2309,Z4137,(R u65 Z450 65)⟩,⟨Z917,Z2753,Z917,Z917⟩,⟨(R u27 Z1248 27),(R u63 Z3270 63),(R u27 Z1248 27),(R u27 Z1248 27)⟩,⟨(R u98 Z1837 98),Z3823,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨Z88,(R u39 Z2019 39),Z3881,Z88⟩,⟨Z630,Z2380,Z630,Z630⟩,⟨(R Z1046 u17 17),(R (R Z2938 u59 59) u61 61),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u27 Z1403 27),Z3495,(R u27 Z1403 27),(R u27 Z1403 27)⟩⟩,⟨⟨Z249,(R (R Z2112 u97 97) u107 107),Z3935,Z249⟩,⟨Z728,(R (R (R Z2511 u17 17) u33 33) u50 50),Z728,Z728⟩,⟨(R Z1151 u55 55),(R u127 (R u123 Z3049 123) 127),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3594,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R Z349 u103 103),Z2243,Z4064,(R Z349 u103 103)⟩,⟨Z781,(R Z2670 u50 50),Z781,Z781⟩,⟨(R u96 Z1210 96),(R u94 Z3221 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3756,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z2328 u111 111) u125 125),Z4167,(R u27 Z518 27)⟩,⟨(R u27 Z935 27),Z2781,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1288,Z3325,Z1288,Z1288⟩,⟨(R u39 Z1854 39),Z3830,(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2030,Z3885,(R u65 Z117 65)⟩,⟨Z638,(R u63 (R u39 Z2396 39) 63),Z638,Z638⟩,⟨Z1065,Z2966,Z1065,Z1065⟩,⟨(R u96 Z1438 96),Z3538,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z300,(R u34 Z2125 34),(R (R Z3950 u43 43) u107 107),Z300⟩,⟨Z747,(R (R (R Z2538 u81 81) u97 97) u114 114),Z747,Z747⟩,⟨Z1158,Z3086,Z1158,Z1158⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3620,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨(R Z405 u80 80),Z2262,(R (R Z4119 u43 43) u107 107),(R Z405 u80 80)⟩,⟨Z790,(R Z2697 u114 114),Z790,Z790⟩,⟨(R u96 Z1223 96),(R u63 Z3235 63),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3773,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z543,Z2339,Z543,Z543⟩,⟨Z970,(R Z2880 u55 55),Z970,Z970⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3335,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨(R (R Z1900 u97 97) u103 103),Z3849,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2054,Z3902,(R u65 Z128 65)⟩,⟨Z656,Z2459,Z656,Z656⟩,⟨(R u18 Z1089 18),Z2977,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1464,Z3572,Z1464,Z1464⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z2148 98),Z3965,(R u39 Z319 39)⟩,⟨Z761,(R (R Z2619 u55 55) u59 59),Z761,Z761⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3096 u59 59),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u94 Z1551 94),Z3680,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2273 u107 107),(R (R Z4123 u43 43) u107 107),(R u65 Z434 65)⟩,⟨(R u82 Z906 82),(R (R Z2747 u119 119) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R u63 Z3265 63),Z1235,Z1235⟩,⟨(R u34 Z1801 34),Z3789,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R Z613 u80 80),Z2356,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u82 Z1007 82),Z2897,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R u27 Z1363 27) u59 59),Z3395,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u98 Z1937 98),Z3861,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u39 Z1982 39) u55 55),Z3876,(R u65 Z25 65)⟩,⟨Z621,Z2368,Z621,Z621⟩,⟨Z1025,Z2912,Z1025,Z1025⟩,⟨(R u27 Z1397 27),Z3465,(R u27 Z1397 27),(R u27 Z1397 27)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2086 u33 33) u43 43),(R (R Z3929 u43 43) u107 107),(R u65 Z237 65)⟩,⟨Z663,(R (R (R Z2485 u80 80) u111 111) u128 128),Z663,Z663⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z3015 u114 114),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1481 94),Z3589,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨Z334,(R u98 Z2161 98),Z4055,Z334⟩,⟨(R (R Z776 u95 95) u111 111),Z2656,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1189,(R (R Z3199 u30 30) u61 61),Z1189,Z1189⟩,⟨(R u63 (R u27 Z1572 27) 63),Z3729,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2323 u111 111) u125 125),Z4140,(R Z510 u66 66)⟩,⟨(R u27 Z922 27),Z2755,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1280,(R u63 Z3272 63),Z1280,Z1280⟩,⟨(R u98 Z1838 98),Z3826,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z2020 39),Z3882,(R u1 Z99 1)⟩,⟨Z632,(R u63 Z2385 63),Z632,Z632⟩,⟨Z1051,(R u123 Z2952 123),Z1051,Z1051⟩,⟨(R u27 Z1404 27),Z3496,(R u27 Z1404 27),(R u27 Z1404 27)⟩⟩,⟨⟨Z261,(R (R Z2114 u97 97) u107 107),Z3936,Z261⟩,⟨Z735,(R (R (R Z2512 u17 17) u33 33) u50 50),Z735,Z735⟩,⟨(R Z1153 u55 55),(R u127 (R u123 Z3055 123) 127),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3595,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨Z353,(R Z2244 u43 43),(R (R Z4114 u43 43) u107 107),Z353⟩,⟨Z782,Z2680,Z782,Z782⟩,⟨(R u96 Z1213 96),(R u94 Z3222 94),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u98 Z1735 98),Z3758,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u27 Z524 27),Z2329,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z950,Z2783,Z950,Z950⟩,⟨(R u18 Z1303 18),Z3327,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u39 Z1866 39),Z3832,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2031,Z3886,(R u65 Z125 65)⟩,⟨Z645,(R u63 Z2398 63),Z645,Z645⟩,⟨Z1069,Z2969,Z1069,Z1069⟩,⟨(R u96 Z1439 96),Z3539,(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u39 Z309 39),(R u34 Z2128 34),Z3951,(R u39 Z309 39)⟩,⟨Z748,(R (R (R Z2539 u81 81) u97 97) u114 114),Z748,Z748⟩,⟨(R Z1176 u95 95),(R Z3092 u59 59),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3637,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨Z406,Z2266,(R (R Z4120 u43 43) u107 107),Z406⟩,⟨Z792,Z2700,Z792,Z792⟩,⟨(R u96 Z1225 96),(R u63 Z3236 63),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1746,Z3774,Z1746,Z1746⟩⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z2343,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,⟨(R u18 Z972 18),(R Z2881 u55 55),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z3337,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3858,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨Z175,Z2055,(R (R Z3907 u43 43) u107 107),Z175⟩,⟨Z657,Z2460,Z657,Z657⟩,⟨(R u82 Z1103 82),Z2978,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3574,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z2154 98),(R (R Z3970 u43 43) u107 107),(R u39 Z320 39)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2620 u55 55) u59 59),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z3100 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3682,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u65 Z443 65),Z2277,Z4124,(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R (R Z2748 u119 119) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u27 Z1236 27),(R u63 Z3266 63),(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨(R u34 Z1813 34),Z3792,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R Z614 u80 80),Z2357,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1008 82),Z2901,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R u27 Z1364 27) u59 59),Z3399,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R u98 Z1942 98),Z3866,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u39 Z1983 39) u55 55),Z3879,(R u65 Z28 65)⟩,⟨Z624,Z2369,Z624,Z624⟩,⟨Z1037,(R (R Z2934 u59 59) u61 61),Z1037,Z1037⟩,⟨(R u27 Z1398 27),Z3467,(R u27 Z1398 27),(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z238 65),Z2096,Z3930,(R u65 Z238 65)⟩,⟨(R u94 Z716 94),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1129,(R Z3017 u114 114),Z1129,Z1129⟩,⟨(R (R Z1499 u95 95) u125 125),Z3591,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z340,Z2223,Z4060,Z340⟩,⟨Z778,Z2664,Z778,Z778⟩,⟨Z1192,(R (R Z3200 u30 30) u61 61),Z1192,Z1192⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3735,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩,⟨⟨Z512,(R (R Z2325 u111 111) u125 125),Z4163,Z512⟩,⟨(R u27 Z926 27),Z2767,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R Z1282 u81 81) u91 91),Z3317,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨(R u98 Z1839 98),Z3827,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u39 Z2021 39),Z3883,(R u1 Z101 1)⟩,⟨Z634,(R u63 (R u39 Z2390 39) 63),Z634,Z634⟩,⟨Z1052,(R Z2963 u125 125),Z1052,Z1052⟩,⟨(R u96 Z1432 96),Z3525,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R Z296 u66 66),Z2117,Z3939,(R Z296 u66 66)⟩,⟨Z739,(R (R (R Z2513 u17 17) u33 33) u50 50),Z739,Z739⟩,⟨(R Z1154 u55 55),(R u123 (R (R Z3068 u91 91) u107 107) 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3596,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨Z377,(R Z2245 u43 43),(R (R Z4115 u43 43) u107 107),Z377⟩,⟨Z784,Z2691,Z784,Z784⟩,⟨(R u96 Z1216 96),(R u94 Z3223 94),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u98 Z1736 98),Z3763,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u27 Z529 27),Z2332,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z962,(R Z2804 u114 114),Z962,Z962⟩,⟨(R u82 Z1316 82),Z3328,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1886,Z3835,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2051,Z3895,(R u65 Z126 65)⟩,⟨Z647,(R u63 (R u39 Z2402 39) 63),Z647,Z647⟩,⟨(R Z1070 u81 81),Z2971,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1444 u91 91),Z3540,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z2131 34),Z3952,(R u39 Z310 39)⟩,⟨Z749,Z2594,Z749,Z749⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3093 u59 59),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3639,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨(R u1 Z417 1),Z2267,(R (R Z4121 u43 43) u107 107),(R u1 Z417 1)⟩,⟨Z795,(R (R Z2722 u55 55) u61 61),Z795,Z795⟩,⟨(R u96 Z1226 96),(R u63 Z3246 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u39 Z1765 39),Z3784,(R u39 Z1765 39),(R u39 Z1765 39)⟩⟩,⟨⟨Z565,Z2345,Z565,Z565⟩,⟨(R u82 Z997 82),(R Z2883 u55 55),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z3339,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R u98 Z1932 98),Z3859,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2057,Z3909,(R u65 Z231 65)⟩,⟨Z658,Z2472,Z658,Z658⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2990 u50 50),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3575,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z328,(R u98 Z2157 98),Z4018,Z328⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2643 u119 119),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1182,(R Z3123 u128 128),Z1182,Z1182⟩,⟨(R u63 Z1568 63),Z3684,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2289,Z4132,(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R (R Z2750 u119 119) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u27 Z1239 27),(R u63 Z3267 63),(R u27 Z1239 27),(R u27 Z1239 27)⟩,⟨(R u98 Z1826 98),Z3799,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z616 u80 80),Z2358,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u82 Z1010 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R u27 Z1366 27) u59 59),Z3462,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,⟨(R u98 Z1943 98),Z3873,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1142415 ok1142415)
