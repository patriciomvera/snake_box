import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1598298 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63229100089443) (lf 141838208024582) (lf 141838208024582)) (node (lf 1482925) (lf 139104664576181) (lf 1482925) (lf 1482925)) (node (lf 16443154611) (lf 3391835) (lf 16443154611) (lf 16443154611)) (lf 58829979639883)) (node (node (lf 11476787339) (lf 136904835915945) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 139104664395965) (lf 12416589993) (lf 12416589993)) (node (lf 106115288719529) (lf 3187075) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353737)) (node (node (lf 12013723795) (lf 139104127639757) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 3326211) (lf 15906349229) (lf 15906349229)) (node (lf 103366643761306) (lf 1785946) (lf 103366643761306) (lf 103366643761306)) (lf 14564384919)) (node (node (lf 50029725442067) (lf 132506722107568) (lf 50029725442067) (lf 50029725442067)) (node (lf 8855301943827497320592) (lf 3440955) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1679561) (lf 123159127523406) (lf 1679561) (lf 1679561)) (lf 139103322218701))) (node (node (node (lf 9799024774) (lf 16242262243) (lf 9799024774) (lf 9799024774)) (node (lf 100617059377319) (lf 1135043461982863540) (lf 100617059377319) (lf 100617059377319)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 14832771277)) (node (node (lf 24740957921293) (lf 136904835670185) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 139104060407996) (lf 1400875) (lf 1400875)) (node (lf 136902151184565) (lf 123154966773776) (lf 136902151184565) (lf 136902151184565)) (lf 63227757748243)) (node (node (lf 15944596496403) (lf 132507057627309) (lf 15944596496403) (lf 15944596496403)) (node (lf 96768768688270) (lf 3547567) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557187757) (lf 1966192) (lf 106115557187757) (lf 106115557187757)) (lf 136904298930391)) (node (node (lf 10478164998020038606868) (lf 1666395641519685682) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834058006599) (lf 123159664394326) (lf 47834058006599) (lf 47834058006599)) (lf 1843419))) (node (node (node (lf 11208417415) (lf 127558852821190) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 136905641238745) (lf 127005875364007) (lf 127005875364007)) (node (lf 100617327796375) (lf 3391851) (lf 100617327796375) (lf 100617327796375)) (lf 1504246261309063182)) (node (node (lf 927820697673220230) (lf 129758144512202) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 129205167055019) (lf 1024065) (lf 129205167055019) (lf 129205167055019)) (node (lf 136901614182553) (lf 138548666662936) (lf 136901614182553) (lf 136901614182553)) (lf 16443449557)) (node (node (lf 47832447000599) (lf 1135037413930401964) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 3178789) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472885) (lf 105565330604086) (lf 139101174472885) (lf 139101174472885)) (lf 1794139)) (node (node (lf 15101075609) (lf 134156727894194) (lf 15101075609) (lf 15101075609)) (node (lf 133602810945683) (lf 3457359) (lf 133602810945683) (lf 133602810945683)) (node (lf 1035945575865450695) (lf 131956025983066) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15101305049))) (node (node (node (lf 22541666230281) (lf 1908841) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981128999046) (lf 136905573990584) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1515577) (lf 3424627) (lf 1515577) (lf 1515577)) (lf 62127843434513)) (node (node (lf 10035389090457605750792) (lf 1941613) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12684992683) (lf 925793) (lf 12684992683) (lf 12684992683)) (node (lf 1414163272302936090) (lf 1523770) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1540279456911474710)) (node (node (lf 963870386017198226) (lf 132507057660081) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106114751733905) (lf 3424567) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953559217) (lf 117660629778496) (lf 12953559217) (lf 12953559217)) (lf 139103322218715)) (node (node (lf 123158188458128) (lf 139104933028083) (lf 123158188458128) (lf 123158188458128)) (node (lf 1089971177462849682) (lf 3424599) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564335817) (lf 138553498501216) (lf 14564335817) (lf 14564335817)) (lf 1843417)))) (node (node (node (node (lf 1138823) (lf 133606435250403) (lf 1138823) (lf 1138823)) (node (lf 12081004712) (lf 139104933028053) (lf 12081004712) (lf 12081004712)) (node (lf 12685090997) (lf 3440987) (lf 12685090997) (lf 12685090997)) (lf 129206375243915)) (node (node (lf 13624270987) (lf 136905372803273) (lf 13624270987) (lf 13624270987)) (node (lf 15637815465) (lf 139104597410012) (lf 15637815465) (lf 15637815465)) (node (lf 136902151184567) (lf 3416479) (lf 136902151184567) (lf 136902151184567)) (lf 1728595)) (node (node (lf 14161207443) (lf 139104127639725) (lf 14161207443) (lf 14161207443)) (node (lf 1360113478899417102) (lf 3449251) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1548349) (lf 1835104) (lf 1548349) (lf 1548349)) (lf 119311441649815)) (node (node (lf 50031738724379) (lf 1085497268139327664) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 3473723) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1745097) (lf 126457662455886) (lf 1745097) (lf 1745097)) (lf 139103053717661))) (node (node (node (lf 10134560903) (lf 1892455) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 1117027414004367540) (lf 127005338443943) (lf 127005338443943)) (node (lf 1396146674501730326) (lf 3424615) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906513101)) (node (node (lf 42333143965709) (lf 1080992019110232232) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831894059) (lf 1024121) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115288604825) (lf 138548129792016) (lf 106115288604825) (lf 106115288604825)) (lf 981902380739747986)) (node (node (lf 46731190542357) (lf 139104127393965) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768768655502) (lf 3490065) (lf 96768768655502) (lf 96768768655502)) (node (lf 139101174472891) (lf 1982578) (lf 139101174472891) (lf 139101174472891)) (lf 136904298930389)) (node (node (lf 10478164998020038606860) (lf 1666395090623021106) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 63225878437907) (lf 3178821) (lf 63225878437907) (lf 63225878437907)) (node (lf 56630687948871) (lf 138552827412566) (lf 56630687948871) (lf 56630687948871)) (lf 1843415))) (node (node (node (lf 13355901063) (lf 127558852821158) (lf 13355901063) (lf 13355901063)) (node (lf 819750800968704134) (lf 136905641238713) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 101167352135846) (lf 3457387) (lf 101167352135846) (lf 101167352135846)) (lf 1504246261309030414)) (node (node (lf 927837190414786698) (lf 129758144512170) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1053937981860438154) (lf 991345) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7084382990303170461848) (lf 1277980) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16443482325)) (node (node (lf 100615582834823) (lf 7584161873) (lf 100615582834823) (lf 100615582834823)) (node (lf 132504104607919) (lf 3408175) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472877) (lf 113261912113206) (lf 139101174472877) (lf 139101174472877)) (lf 1558296054712647706)) (node (node (lf 15101075601) (lf 134156727763122) (lf 15101075601) (lf 15101075601)) (node (lf 102816619585683) (lf 3490127) (lf 102816619585683) (lf 102816619585683)) (node (lf 963883583378350214) (lf 138553095848026) (lf 963883583378350214) (lf 963883583378350214)) (lf 15101305041))) (node (node (node (lf 900812294652559497) (lf 136905372803303) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653543) (lf 136904768684216) (lf 11879653543) (lf 11879653543)) (node (lf 66524279136281) (lf 3506547) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353743)) (node (node (lf 7674638247921714299016) (lf 139104396091627) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 15906218155) (lf 925761) (lf 15906218155) (lf 15906218155)) (node (lf 1414162721943142426) (lf 1572928) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1540279456911376406)) (node (node (lf 963870386017198214) (lf 132506990739664) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 132504104607913) (lf 3473719) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953526449) (lf 119859653066816) (lf 12953526449) (lf 12953526449)) (lf 139103053766869)) (node (node (lf 160532187676712) (lf 136905641320661) (lf 160532187676712) (lf 160532187676712)) (node (lf 1089973376486105234) (lf 3473751) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15638077641) (lf 138553901154406) (lf 15638077641) (lf 15638077641)) (lf 1843409)))) (node (node (node (node (lf 1204359) (lf 15705358563) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139104933028021) (lf 1368103) (lf 1368103)) (node (lf 16443187381) (lf 3490139) (lf 16443187381) (lf 16443187381)) (lf 981897982156300426)) (node (node (lf 11476885643) (lf 136905372803241) (lf 11476885643) (lf 11476885643)) (node (lf 15637881001) (lf 139104597409980) (lf 15637881001) (lf 15637881001)) (node (lf 136901614297257) (lf 1179664) (lf 136901614297257) (lf 136901614297257)) (lf 63227757764691)) (node (node (lf 12013756563) (lf 139104396091597) (lf 12013756563) (lf 12013756563)) (node (lf 1360113478899384334) (lf 3482023) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 68723570860061) (lf 1884262) (lf 68723570860061) (lf 68723570860061)) (lf 1777753)) (node (node (lf 981870491076804746) (lf 1990771) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1466419) (lf 3522875) (lf 1466419) (lf 1466419)) (node (lf 14228750536) (lf 138552290541646) (lf 14228750536) (lf 14228750536)) (lf 139103053652125))) (node (node (node (lf 10134610055) (lf 1612345848116297798) (lf 10134610055) (lf 10134610055)) (node (lf 100616656707719) (lf 1135041812513849524) (lf 100616656707719) (lf 100616656707719)) (node (lf 1396146124410372118) (lf 3457383) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 8707854109071898132620)) (node (node (lf 95118293082253) (lf 1630362445917470794) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 1024113) (lf 129204361732267) (lf 129204361732267)) (node (lf 136902151184553) (lf 1245208) (lf 136902151184553) (lf 136902151184553)) (lf 14564368595)) (node (node (lf 1237015) (lf 1135039063399416012) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 3391763) (lf 1450033) (lf 1450033)) (node (lf 139100906021045) (lf 2031736) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930377)) (node (node (lf 14832345243) (lf 133605898215603) (lf 14832345243) (lf 14832345243)) (node (lf 102816619602099) (lf 3342661) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834057990151) (lf 123159932829786) (lf 47834057990151) (lf 47834057990151)) (lf 1843407))) (node (node (node (lf 13356032135) (lf 127558852591782) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531660455) (lf 136905574121688) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 101167352135830) (lf 3482023) (lf 101167352135830) (lf 101167352135830)) (lf 1504245711217672206)) (node (node (lf 927837190414786694) (lf 129758144315562) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1053944578930204810) (lf 991329) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9150418326558640242840) (lf 1425454) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1761367)) (node (node (lf 118209782145159) (lf 7584161841) (lf 118209782145159) (lf 118209782145159)) (node (lf 106114751766673) (lf 3506479) (lf 106114751766673) (lf 106114751766673)) (node (lf 9298010295745849426076) (lf 138550679928886) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1558295504352788506)) (node (node (lf 123155772539024) (lf 2007157) (lf 123155772539024) (lf 123155772539024)) (node (lf 133603213631667) (lf 3539279) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973286983) (lf 126458870415456) (lf 5973286983) (lf 5973286983)) (lf 1843421))) (node (node (node (lf 11476770955) (lf 132506789404841) (lf 11476770955) (lf 11476770955)) (node (lf 12416524455) (lf 139104664527069) (lf 12416524455) (lf 12416524455)) (node (lf 106115288719541) (lf 3539315) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595473)) (node (node (lf 82814444134824463330082835) (lf 132507057873101) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 794689) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826858) (lf 1687630) (lf 103366643826858) (lf 103366643826858)) (lf 1540278906820018198)) (node (node (lf 1269787) (lf 132506990739632) (lf 1269787) (lf 1269787)) (node (lf 132504104607889) (lf 3506487) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115490054320) (lf 126456722931776) (lf 106115490054320) (lf 106115490054320)) (lf 139103053766861)) (node (node (lf 1417385) (lf 136905641320629) (lf 1417385) (lf 1417385)) (node (lf 12416622771) (lf 3490135) (lf 12416622771) (lf 12416622771)) (node (lf 15638143177) (lf 138554169589866) (lf 15638143177) (lf 15638143177)) (lf 15101305049)))) (node (node (node (node (lf 1204363) (lf 16242229475) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 136905641074869) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443220149) (lf 3539291) (lf 16443220149) (lf 16443220149)) (lf 15906480331)) (node (node (lf 15944059559947) (lf 132506789159081) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118009301034123400) (lf 139104597278908) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288703129) (lf 119856431841296) (lf 106115288703129) (lf 106115288703129)) (lf 63228026216531)) (node (node (lf 14161436819) (lf 139104396091565) (lf 14161436819) (lf 14161436819)) (node (lf 96768768688294) (lf 3514795) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115557187765) (lf 1917034) (lf 106115557187765) (lf 106115557187765)) (lf 66526426882073)) (node (node (lf 1286173) (lf 1666395641519816786) (lf 1286173) (lf 1286173)) (node (lf 63225878454323) (lf 3350935) (lf 63225878454323) (lf 63225878454323)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (lf 8265136760400524181660))) (node (node (node (lf 11208351879) (lf 1612345848116068390) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 2039929) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717107957911) (lf 3539303) (lf 101717107957911) (lf 101717107957911)) (lf 1695823)) (node (node (lf 43433863553039) (lf 1630362445917274154) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816082649227) (lf 1024097) (lf 102816082649227) (lf 102816082649227)) (node (lf 136902151184537) (lf 105563317338136) (lf 136902151184537) (lf 136902151184537)) (lf 14832836821)) (node (node (lf 47830433718291) (lf 1080994218401956012) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 3522845) (lf 106114751783085) (lf 106114751783085)) (node (lf 139100906021037) (lf 2064508) (lf 139100906021037) (lf 139100906021037)) (lf 136904298930329)) (node (node (lf 15101075613) (lf 134156727894226) (lf 15101075613) (lf 15101075613)) (node (lf 133602945179827) (lf 3440975) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630687883271) (lf 126458467762266) (lf 56630687883271) (lf 56630687883271)) (lf 1843297))) (node (node (node (lf 7305658333200028598407) (lf 127008761233574) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 136905574121656) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101167352037526) (lf 3391859) (lf 101167352037526) (lf 101167352037526)) (lf 62128917192783)) (node (node (lf 10035389090457605750796) (lf 129207784521898) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686315) (lf 991297) (lf 11879686315) (lf 11879686315)) (node (lf 1414163272303001626) (lf 1490998) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1540279456911474758)) (node (node (lf 963853893275631750) (lf 132507057856689) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132504104607917) (lf 3522863) (lf 132504104607917) (lf 132504104607917)) (node (lf 12953559225) (lf 113262583201856) (lf 12953559225) (lf 12953559225)) (lf 68725718605853)) (node (node (lf 123158188490904) (lf 64329148440629) (lf 123158188490904) (lf 123158188490904)) (node (lf 837769598330101906) (lf 3408215) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564270279) (lf 133055940280416) (lf 14564270279) (lf 14564270279)) (lf 15101272273))) (node (node (node (lf 10403045515) (lf 136904835915977) (lf 10403045515) (lf 10403045515)) (node (lf 15637749927) (lf 139104664527037) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297269) (lf 3449251) (lf 136901614297269) (lf 136901614297269)) (lf 132506252353741)) (node (node (lf 10403111059) (lf 132507057873069) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 3162371) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826842) (lf 1753174) (lf 103366643826842) (lf 103366643826842)) (lf 119311441748119)) (node (node (lf 32437539397651) (lf 132506990543024) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855234388183685070992) (lf 3522871) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 178126521466952) (lf 128655746220096) (lf 178126521466952) (lf 178126521466952)) (lf 139103322218709)) (node (node (lf 1482921) (lf 139104664576213) (lf 1482921) (lf 1482921)) (node (lf 12685058227) (lf 3539287) (lf 12685058227) (lf 12685058227)) (lf 1663051) (lf 1859683)))))
set_option maxRecDepth 65536 in
private def p1598298 : Prog := (q (q (q (q (q (q (q (q (w 0x4fa1bfc17902c9 0xb141864381807e 0xb2e18482ca8707 0x3da1c2c0ab0185) (w 0x49c041438781fa 0xe261118294824f 0xcea178c31505e1 0xe361a1838b857a)) (q (w 0xb62179c30905e5 0x77c0b242c38586 0x4ac09342d983c2 0x4ae16382dc824f) (w 0xb5a163c31f05f1 0x7740b242d78592 0xb76067808283bb 0xb7217cc2790531))) (q (q (w 0x9409e42dd81a2 0x34c0ae438f827e 0xc0619183008723 0xcec1c9c2b70699) (w 0xad615a834c872b 0xe0c17d43978686 0x51c076813c8707 0x2e406082348733)) (q (w 0x1f404081348173 0xc6618f83188737 0x98412e818b04a1 0x94605b80828317) (w 0xb4415fc321057d 0xc5a03dc07b0002 0xc8c16942d18646 0x36c0aa815c862f)))) (q (q (q (w 0xb92190c07d00fe 0xb1416d42c98592 0x840118236858b 0xb6e11d82a28047) (w 0xa9a0edc1db03b9 0xc5418941dd8202 0xa8a171c2e305cb 0xc32189c2a9020e)) (q (w 0x3a409b42c5858a 0x8bc1718138861b 0x4840ae41398156 0xc4618b831085c7) (w 0xc2a18ac1b30551 0x7340b2430b863e 0x38c03e80e0862f 0x83c162810a81c3))) (q (q (w 0x3f607e813281c7 0x57c00082bf05d5 0xb160d08164857f 0xa8a175c1490281) (w 0x5dc0b9431f8362 0xa54052829882e7 0xe7606d825c82ef 0xb1218bc1cb062d)) (q (w 0x41c09e42c5833e 0x4ac17e439f8202 0xe8609680828257 0xbf20afc2ed02bd) (w 0xba416f42ed8612 0xbf616c82a685bf 0x25a1d1c0db02b9 0xe9608981150022))))) (q (q (q (q (w 0xa6a1d3c17f046d 0xea61108213013a 0xa8a1d5c21b0529 0x27c11543ad84f2) (w 0xec60fc8298875f 0x97a182c3090609 0x77c151430983f6 0xb6415143b384fe)) (q (w 0xede0208008876b 0xa621dcc21b04b5 0xb0400043bb8246 0xc8c166803c8003) (w 0xb0617482ce807b 0x832000c2e70001 0x11c13842cd8706 0x9141da42cf8356))) (q (q (w 0x9601280b285cf 0xba606b80db0105 0x6aa191c27b0755 0x52c15440438086) (w 0xc8e0e583228357 0xa8a1c1c1290741 0x41c15443a18506 0xc6618c8302876b)) (q (w 0x78e0f181e502c9 0x9720f2c1af063d 0x50218fc25f02f6 0x48c0ae43bd8296) (w 0x84400a8092877f 0x88c0b240158426 0x6bc0c4837e8127 0x84e11e825a8423)))) (q (q (q (w 0x2e612180b90551 0xdfe142811f052d 0x90e121814f0551 0x536142814d054d) (w 0x4f40a0804501f1 0xf06092808281f3 0xa6a092c1250535 0xa1404143c38142)) (q (w 0x84e1628212878b 0xa921e3c0c1054d 0x9141d643c9848e 0xb3c13743cb82ca) (w 0xf360a4815c859f 0xa621e7c0a30455 0xe840b24287850e 0xf4605082608743))) (q (q (w 0xc6a10ec21d0739 0x69c0dc42ed85da 0xf4e1428298873b 0xa8a1eac383052d) (w 0xa0415343d78482 0x42e16f810a8503 0xa6a1ecc2470705 0xa4415143db82b6)) (q (w 0xa6a1eec24504b6 0x6c414643df825a 0x74a1f0c2970363 0x77c15441d380c6) (w 0x72c109831683bf 0x10e0d680428427 0x8dc11981870309 0x27e04f8098830b)))))) (q (q (q (q (q (w 0x20a0c3c08b018d 0x4f20a4c149028e 0x97a022c141008a 0xb5c06140bd817a) (w 0x8be188822e835b 0xf32119c0e904d1 0x55c099423781ae 0xc4614c81770206)) (q (w 0x1ea125c24b0551 0x1a2014c0270052 0x96a030c0610092 0xbc192407b8446) (w 0x64a1f2c33d07c7 0xae41a443e782d6 0xd3a1f5c34307d3 0xcea157c343055e))) (q (q (w 0x11400443ed8562 0x324063800f003e 0x5ac1ac401f8282 0x59c10b404586ba) (w 0xfc60a780f887df 0xa8a145c3150515 0xa2c1444315878e 0xa2e16282608513)) (q (w 0x32a1e3c2790549 0x2c40c243f3813a 0x3400880ca830b 0xfde05d808287eb) (w 0x45c08983f5076d 0xd3c0ef82c487eb 0x77e15e82b10686 0x62416c81db03cd)))) (q (q (q (w 0xeba0c4c1b303c6 0x6ce14b829902fa 0x2d20f1c2bd0685 0x5720f3c0cb0042) (w 0xed416d42bd8296 0x62415442db8476 0x86c12e4189854a 0xd0c06b838a875f)) (q (w 0xc7e123831f0342 0xc7c0c481530719 0xa0c1ca43b5848e 0xed416c82c50546) (w 0x91c18f818902a6 0xcec0ef82628313 0xa74150812d0142 0x77e11281770536))) (q (q (w 0xa86108822507a1 0xa8414b829d04b5 0x77e11281df0422 0x84614b812d0715) (w 0x28419d828b03c5 0x5dc14d8283025a 0xa1414a42a1844a 0xcec17e81e2863f)) (q (w 0x88c14281030252 0x20c142831f0532 0xb9c18b42a18542 0xbf60a8838a85cf) (w 0x88c1738343054e 0xbf4152431f8522 0xc7c0d78165048a 0xa4404182e70686))))) (q (q (q (q (w 0x6be15082250446 0xa14173c103052d 0x91418b81e285fb 0xa1414b81290676) (w 0xbf614282fd054a 0xa8417e81df0105 0x36c1c641df835e 0xbf61ee8261062e)) (q (w 0xcec0f282c503c5 0x78e17e80db04b2 0x5941a182830421 0x78c12e8245062e) (w 0xa8404182fd02f2 0xa9a0f1c1df035e 0x77c0f1828505ce 0xab41a741af835e))) (q (q (w 0xd24159834c83bf 0x79615c834283c7 0x97a108c2ad0691 0x8441a742598312) (w 0xa86155834c8423 0xa6a155c1230799 0x54c0ae42b38246 0x8406340cf819e)) (q (w 0x44c02080fa8043 0x8406542e7822e 0xe74176826a8043 0x8940c542fd834e) (w 0x81404580828317 0x50405783b68117 0x6fc02140af827e 0x62e03e818a8087)))) (q (q (q (w 0xce01980030069 0xd602c800500b5 0x57202cc0bb049d 0x5440ae405b8736) (w 0x4740ae41bf823a 0x3ec0028096823b 0xd940b5837a812f 0x36006811681f7)) (q (w 0x45c0d9c0910365 0xd0c0398324863f 0x65e0cb81990717 0xca6194819906c1) (w 0x1d212cc24704b1 0xaaa0cec19d0336 0x9409f436181ae 0x51c0408399004b))) (q (q (w 0xb8e06d82e2872b 0xf221ccc2470551 0x20a144c2470512 0x35406c839b81da) (w 0x2341cd8114873b 0x3c00640118022 0x5ec0bc829a801b 0x5e60e78056811b)) (q (w 0x5ee07a80ed0519 0xaca048c0910225 0xcf2146c22507c2 0x6c414d43b582d6) (w 0x3a408441b1852e 0xf0608f83c0876f 0xd4e1b1808706a5 0xd8e1528257052d))))))) (q (q (q (q (q (q (w 0x2ae055822f0709 0xe8c1e2836302b9 0x6ba117c15d01ae 0xa5a117c22f02a6) (w 0xf64117436384f2 0xe8e1c1822e870b 0x98a00ac21b0029 0x54c15282930312)) (q (w 0xe141d180d7045e 0x38e04380e28313 0xc00780b50191 0x98e0318332845f) (w 0x8ca149c1230225 0x86c14b4233834e 0xe160e78298852f 0x27a0c3c1e7030d))) (q (q (w 0x3fc0ee41e7801e 0x776111828a81ff 0xa9a1d1c279054d 0x11c07b41db83b6) (w 0xf1611d825e81ef 0xe120cdc19b04c1 0x924049412f825e 0xa92049c25f04c2)) (q (w 0xfd2152c1050206 0x80413543858042 0xd8c0be83ce8403 0x5f414c43c985f2) (w 0x8ae1bf82850456 0xe92113c22702c9 0xf3e091821b01a6 0xbae1e680b705d5)))) (q (q (q (w 0x20a1e6c0510659 0x221e8c27902ee 0x9409e43d9871e 0xe660a78398804b) (w 0xb9a1fac2b1069d 0x14032408f811e 0x89414d43f98006 0x9f414c41318262)) (q (w 0x3a40d3826a87f7 0x9c4023838684d7 0x3dc138404784de 0x2141f740f784de) (w 0x6960d282be84e3 0xe3415a818907d1 0x54c14442b58686 0xafe15a82ae8513))) (q (q (w 0xe341c3c189072d 0x1fc04080de87d3 0xa86150834e87df 0x1921c3c387055d) (w 0xaa2032c13f071e 0x67412f438f80da 0xa260408288833b 0xe52047c07f011d)) (q (w 0x1fc146439581da 0x10c137428d8242 0xe6a021c27905f2 0xaf408a81170136) (w 0x4c0e1817287fb 0x5ce05f80de8027 0xb9a0e1c21b0565 0xa2204bc3a5012e))))) (q (q (q (q (w 0x1041c042898312 0xace11283ce8083 0x772146c1890519 0x1c41a141dd82c6) (w 0x5441f7811c8703 0xe961da8344823b 0x220ccc19907cd 0x1cc19543b581e6)) (q (w 0x23e090808e8657 0xfe02b803f015d 0xd5a057c1a70401 0x6a40d24045808a) (w 0x6a61e6833e834b 0x80613c83110745 0x20a188c27d0755 0xeae06b815b07f6))) (q (q (w 0xd6a1e6c3ed069d 0x4fa1adc3730562 0x2841e4413f87f2 0xf3e1ee831686e7) (w 0xa1a1eec22507bd 0xf841ee42878252 0x62403f8225025a 0xf0405080fc87bf)) (q (w 0x86c14b826107aa 0x3f6124823d040a 0xf860e683cb0799 0x60c0c6801d0469) (w 0xcc01a80170012 0x20c07780f1012a 0x37406980d70036 0x8940f6817107c2)))) (q (q (q (w 0x97c1dc825b040a 0x9bc162831701fa 0x73c0e681c904e6 0x5e0d483368013) (w 0x5fc0ca816b0689 0x3140548353046a 0xbec16b82f10186 0xcfc1f281b905fe)) (q (w 0x34c1598335002e 0x73c0e481c501ba 0xac41ac401b819a 0xb340db401d86d6) (w 0xd607d837b0067 0xac4022803306b9 0x97c00d801d006a 0x84c0f6823d0432))) (q (q (w 0x7fc0e481c5040a 0xd6a00dc317058a 0xb94116818103d2 0xce02881b905f6) (w 0xcbc1af835706a2 0xd540198364806b 0xd4158837d0662 0xf541e0801d03da)) (q (w 0xa5c10182390492 0xc5c00d83b90436 0x7140ff826d058a 0x7341e581cf0392) (w 0xb3a004c0090346 0x260e4800903d2 0xfd404180db0675 0xc5c145825b0492)))))) (q (q (q (q (q (w 0x9f40e683cb058a 0xf6a004c0090522 0x97a00dc1dd0446 0x6c0b2823d0756) (w 0x24a00dc3dd03f6 0x9f4041401d81ae 0xc440414033859e 0x7a400e8033040a)) (q (w 0x6c1ee82c503d6 0xe241e5401b8012 0x2400d83cd04f2 0x91c08183d08013) (w 0xcda00dc3ad0746 0xcfc1a283a501c6 0x814023801f066a 0x97c1fb8083047e))) (q (q (w 0xeec0ad8157002e 0x6c1e68287025e 0xa5410c81770646 0x7ac13d82990232) (w 0x7ec00481cb03da 0x88c16c40098696 0x42c17f401b852a 0xe9419b81bd010e)) (q (w 0x7d4004401d868a 0x86c0fd82608013 0xce05d8308803f 0xe0c01ac1490721) (w 0x3c0648033045e 0x6240c5801f0132 0x2d40948034808b 0x8406380330106)))) (q (q (q (w 0x860c4818b008a 0x1bc0aa81070761 0x8405881890722 0x66c01181848067) (w 0x3c04c809f0642 0xcc03780c70192 0x7c10381890706 0x2413281e90042)) (q (w 0x31c0f380c8801f 0x3c11f80ad04ba 0x72007c01f0042 0x7619f8341034e) (w 0x57c1a2816f0001 0x6f40e281750386 0x48c08a804d0372 0xac02580e5066e))) (q (q (w 0x1a409b830d004e 0xb24163806b00c2 0x74c18383030582 0x69c13181d7028a) (w 0xccc1a7832d0672 0x1bc0c48341064a 0x7a4004807300e2 0xcfa00fc1eb067e)) (q (w 0x51c020402183d6 0xa4c00880570106 0xd84146839b022a 0x2cc1cf40238246) (w 0xcfc1d281948067 0x5fc05481ad05ea 0xcf40198231027a 0x994103833507ca))))) (q (q (q (q (w 0xa6c14c825703da 0x20c0ae80cd03d6 0x8dc004826507be 0x7e40398007003e) (w 0xa6c10982088067 0x8c019821b002a 0xf7c038801f03d6 0x7c1ec800904ca)) (q (w 0x7c0f4806f027e 0x20c08083b0802b 0xf7c00f8237002a 0xf7c0a4800904ca) (w 0x5600f800904ca 0xfdc1d7819d0039 0x3e408c80170012 0x4b4094815b02ae))) (q (q (w 0x7a40378335002a 0x99400f81eb0046 0x3a00ac0710012 0x7ac011801501a6) (w 0x1c40048265003e 0x4cc050828a8013 0x3e08281890506 0x5601d802d00ed)) (q (w 0x6f200ec2470179 0xb0c163810d04e2 0xa54007829a803f 0xf3a007c225024a) (w 0x3e00781f103ee 0xa1414c8103054d 0xa141528298805b 0xd60fc829a8067)))) (q (q (q (w 0x59c13382ed0379 0x2741d4821503fe 0x6bc1a6403b8536 0x3c0e78130808b) (w 0x9740fb83c2801f 0xb2023c22504b6 0x112016c083062e 0x12e19d82b70182)) (q (w 0x20a030c3130105 0xce03081f10066 0x7cc0cf81a10741 0xe4c0238033003a) (w 0x76025838d0676 0xaa40f9807b05b1 0xb414e801a8067 0x914123800f062e))) (q (q (w 0xe341c9801d0066 0xcec15d83490676 0x4e419a400f879a 0x760f6833c8037) (w 0x92a016c2dd0195 0xf5c18b4033829e 0x78a023c29903e2 0x7d415480bf0556)) (q (w 0xafa025c00f029e 0x874041406180e2 0x1ae038801680d3 0xd2c0d3818103a9) (w 0x1ee19e8341068e 0x1440dd812b076d 0x7ac02b4051838e 0x7040bc82be80af)))))))) (q (q (q (q (q (q (w 0x3b4016800e810f 0x43c1da800d0222 0xa3c02280e0805b 0x1140c483ea808b) (w 0x11406c800e808b 0x1160be807d014e 0x504154806d00ed 0x53c00a8251017e)) (q (w 0x541ce82bc802b 0xe3c03a401581da 0x62417582bd02e6 0x20c00a8079029e) (w 0x5f40d88045002b 0x2c006811101ea 0x14c087808d005a 0x52022c0ed076a))) (q (q (w 0xa6414d817b0452 0xb4005800d008a 0x14c0b1810f011a 0x20a005c0ed076a) (w 0x5ec11482230096 0x2c18b82990536 0x43c076816102c6 0x361cc804a8017)) (q (w 0x5615e80a30069 0xb640068083001e 0x842016c10f01da 0x3d4016800f0046) (w 0x2c1da805500a6 0xae401183488017 0x1540298343001e 0x2e1da800b01ea)))) (q (q (q (w 0xddc1b482fd06d9 0xb60f080328047 0x3cc02b8071001d 0xe15f800b0006) (w 0xafa005c14b001d 0x4841c2401d803a 0xb9a019c0d10112 0xefa01ac09b06e6)) (q (w 0xb6a022c15301aa 0x45a025c38703ea 0x48c14980038006 0x15604083f080a7) (w 0x93a02bc2270515 0x44a02ac05900aa 0x2400740038006 0x14608d80508013))) (q (q (w 0xea02ac0550499 0x47c115403b8442 0x1b60f4839680b3 0x12c03bc2e90789) (w 0x12e1cb81fb0542 0xcd419c80630271 0xb8c01982bd0286 0x97c04182390242)) (q (w 0x740c081bf04b2 0xbc05583388067 0xaa419a83950472 0x3340ac80d305d2) (w 0xd1c0c082a10066 0xd0400e81fb0096 0xccc0f7838b00da 0xe5c0fa839700de))))) (q (q (q (q (w 0x544140402f83c6 0xdc40cc836e8067 0xe9a025c367064e 0x21400140638152) (w 0x3341e480c5012e 0x54c067815d066a 0x1f4040802f0246 0xab416b834f00db)) (q (w 0x10c195837880f3 0x214029811705ce 0x94c106820f03fe 0xbd418783e70332) (w 0xab415c81d100f2 0x20400e816b0416 0xca2021c02f0246 0xf9c02581ab03b2))) (q (q (w 0xb541e482f3012e 0x33c036815d02e6 0x10c0ef804502a6 0x740c7808100fa) (w 0x6d415c802f0246 0x65c00e40438416 0x26c01f80de8097 0xaf40a583fd0022)) (q (w 0xfe01781230006 0x82c01780590105 0xbc091803480a7 0x7140dd403580fe) (w 0x45c173804d05f2 0x312036c02f0246 0x224107833504aa 0x14c03f806d010a)))) (q (q (q (w 0xb5c163830b007e 0x12c1f382f505de 0x5ac0da807100e6 0x77c15c8343003a) (w 0x22419a40438086 0x8841b1808e8097 0xfc041834500a7 0x14a01fc02f0246)) (q (w 0xfa029c02f0246 0x14a01fc061036a 0x1cc06c8375057a 0xbc0918083007e) (w 0x1cc15f403f8572 0x824023802280c3 0x3bc10b81db03fe 0x244026801301ca))) (q (q (w 0x18408e831f0366 0x54402c821f038a 0x1fc142837f07a6 0x48c00e818f007e) (w 0x4e0da82b9005e 0x77a011c0530069 0x1ea009c0430026 0x5fc11a834303b2)) (q (w 0xc0417981970322 0x17406282d305aa 0xc0d583bd010a 0xbc091801d031e) (w 0xe0403a40358572 0x9dc134403f8572 0x4014815f01ce 0xf2000c0270056)))))) (q (q (q (q (q (w 0x13c02f804901d6 0xac01381a50002 0xdc0b681690032 0xe2c1a581930072) (w 0x1c419c832d032e 0xb4416582f3007e 0x21406282d305aa 0x2dc1e3803505ce)) (q (w 0x57419a8173019a 0x740228153019e 0x1f404082b900ce 0xd3c01781230026) (w 0x60f28021055a 0x48c17382790761 0xcd2009c02f037e 0x74067804507c6))) (q (q (w 0x12a00cc02f0246 0x63c039801307ca 0x3fa009c023003a 0xf4c02c809103fa) (w 0x4c1f28083066a 0x48c00e818f00e6 0xd3c00c8343005e 0xf4a009c2ad0572)) (q (w 0x440418041010e 0x52c00c809b07fa 0x4c001834f057a 0xbc09182ad0002) (w 0x1bc19940018692 0xd2415c83430002 0xafc004802e8003 0x3fc04140018002)))) (q (q (q (w 0x1400380308007 0x97c051825a800b 0x460528260800f 0x1f4102808b030d) (w 0xb6c034401381a2 0x1ac00f40198476 0x7603d82090606 0x7d40f682890032)) (q (w 0xcfc0f48341034e 0xce41a580e903d6 0x7200cc001066e 0x7a41a081a703da) (w 0xd2c07481eb067e 0x7600083370672 0xc0c09d806303a9 0x1c400b801f05c2))) (q (q (w 0x7ac19f81a70002 0xec041401f81d2 0x90413a8285062e 0xaa415380b9002e) (w 0x78c0a1817f00e2 0xb24182813703aa 0x7fc135831d0636 0x7d400c801d003e)) (q (w 0xcfc0f48341034e 0xce41a580e903d6 0x11a00cc001066e 0x424119811904ea) (w 0xbfc17b82df05a2 0x5c02881bd069a 0x7a41a081a7065a 0xce407481eb067e))))) (q (q (q (q (w 0xd2c0008071066e 0xce41318019074a 0xcfc00781e90682 0x2ba00bc1ed03d6) (w 0xd041a3807b0632 0x641a280170696 0xcfc0f6834b01d2 0x3c000833703d6)) (q (w 0x7a41a0833904c6 0xecc1628076802f 0x660fa823b05b6 0x1c40fc820103c5) (w 0x6600c800103ea 0x20c0a180130035 0xc5415380f70472 0xcc19c80010546))) (q (q (w 0xb140034013868e 0x54c14f808303c6 0xba412280568037 0x760fa82a903c6) (w 0x7e03880bf00b5 0x6c154801d0106 0x604009827904fe 0x5c0198019068e)) (q (w 0xd0419e833904c6 0x40fa81e903da 0x400f4013801e 0x3a00bc1f50552) (w 0x52009c01300de 0x534041800f025a 0x78c00ac01303ea 0x4141f981348033)))) (q (q (q (w 0x1cc1c880d3000a 0x7a40f6802500ca 0x7ec00840018002 0x7d400180db02ba) (w 0x49c03780008007 0x4c00180250722 0x7d415380150032 0x6009800b001e)) (q (w 0xb6c04181fb000d 0x7d400c80010476 0x7d4009800d0003 0xe8c00b800e8007) (w 0x90c1cc802d00aa 0x40fa814f0552 0xaba000c0030026 0x16000800387d2))) (w 0xc00280090541 0x415a40038422 0x6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1598298 : (runProg 5 (evenMask 217) (s1598298,get4 s1598298 0) p1598298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h80 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s1598298 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2499,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z910 82),Z2998,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),Z3735,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1866⟩,⟨⟨(R u65 Z232 65),Z2682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1007 82),Z3222,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1425,Z3866,Z1425,Z1425⟩,Z2054⟩,⟨⟨(R u65 Z446 65),Z2787,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1120 82),Z3327,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3971 u15 15) u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u111 Z2203 111)⟩,⟨⟨Z625,(R (R Z2910 u119 119) u128 128),Z625,Z625⟩,⟨Z1232,Z3593,Z1232,Z1232⟩,⟨(R u98 Z1735 98),Z4105,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2369⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z948,(R Z3013 u114 114),Z948,Z948⟩,⟨(R (R Z1364 u31 31) u59 59),Z3763,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u98 Z1942 98)⟩,⟨⟨Z261,Z2693,Z261,Z261⟩,⟨Z1023,(R (R Z3227 u125 125) u128 128),Z1023,Z1023⟩,⟨Z1433,Z3909,Z1433,Z1433⟩,Z2080⟩,⟨⟨Z460,Z2795,Z460,Z460⟩,⟨(R (R Z1179 u95 95) u119 119),Z3339,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1528,(R (R Z3977 u15 15) u79 79),Z1528,Z1528⟩,Z2255⟩,⟨⟨(R Z694 u16 16),(R (R Z2935 u59 59) u61 61),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1248,Z3620,Z1248,Z1248⟩,⟨Z1751,Z4115,Z1751,Z1751⟩,(R u127 (R u111 Z2411 111) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2641 u119 119) u123 123),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,Z3111,Z961,Z961⟩,⟨Z1381,Z3803,Z1381,Z1381⟩,(R (R Z1982 u47 47) u55 55)⟩,⟨⟨(R Z348 u79 79),(R (R Z2747 u119 119) u125 125),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1064,(R u64 (R u63 Z3268 63) 64),Z1064,Z1064⟩,⟨Z1440,Z3939,Z1440,Z1440⟩,(R u98 Z2157 98)⟩,⟨⟨Z522,(R Z2804 u114 114),Z522,Z522⟩,⟨Z1213,Z3488,Z1213,Z1213⟩,⟨Z1539,Z4035,Z1539,Z1539⟩,Z2276⟩,⟨⟨(R u80 Z822 80),(R (R Z2960 u123 123) u125 125),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1271,Z3684,Z1271,Z1271⟩,⟨(R Z1793 u97 97),Z4129,(R Z1793 u97 97),(R Z1793 u97 97)⟩,(R u111 Z2462 111)⟩⟩,⟨⟨⟨Z158,Z2647,Z158,Z158⟩,⟨(R Z967 u81 81),(R (R Z3120 u123 123) u128 128),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1394,Z3837,Z1394,Z1394⟩,Z2021⟩,⟨⟨(R Z378 u16 16),Z2753,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u82 Z1107 82),(R u64 (R u63 Z3272 63) 64),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3965 u15 15) u79 79),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R Z561 u79 79),Z2901,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1225,Z3575,Z1225,Z1225⟩,⟨(R u80 Z1646 80),Z4068,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2358⟩,⟨⟨(R u80 (R Z828 u79 79) 80),Z2992,(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨(R Z1285 u81 81),Z3719,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1836 98),Z4140,(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u111 (R u80 Z2468 80) 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3003,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1325 82),Z3737,(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z1888⟩,⟨⟨(R u65 Z233 65),Z2690,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1009 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1427,Z3875,Z1427,Z1427⟩,Z2064⟩,⟨⟨(R u65 Z447 65),Z2788,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3333,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1500,(R (R Z3972 u15 15) u79 79),Z1500,Z1500⟩,Z2205⟩,⟨⟨Z628,(R Z2911 u128 128),Z628,Z628⟩,⟨Z1233,Z3594,Z1233,Z1233⟩,⟨(R u98 Z1736 98),Z4108,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2374⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2594,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z950,(R Z3015 u114 114),Z950,Z950⟩,⟨(R (R Z1366 u31 31) u59 59),Z3787,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u98 Z1943 98)⟩,⟨⟨Z262,(R Z2696 u114 114),Z262,Z262⟩,⟨Z1038,(R u64 (R u63 Z3265 63) 64),Z1038,Z1038⟩,⟨Z1437,Z3917,Z1437,Z1437⟩,(R Z2112 u97 97)⟩,⟨⟨Z472,Z2799,Z472,Z472⟩,⟨(R (R Z1180 u95 95) u119 119),Z3397,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1530,(R (R Z3978 u15 15) u79 79),Z1530,Z1530⟩,Z2261⟩,⟨⟨(R Z695 u16 16),(R (R Z2938 u59 59) u61 61),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1254,Z3632,Z1254,Z1254⟩,⟨Z1763,Z4123,Z1763,Z1763⟩,(R u127 (R u111 Z2414 111) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2642 u119 119) u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z964 u81 81),Z3112,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3806,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R Z1983 u47 47) u55 55)⟩,⟨⟨(R Z350 u79 79),(R (R Z2748 u119 119) u125 125),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R Z1072 u81 81),(R u64 (R u63 Z3269 63) 64),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1441,(R (R Z3940 u15 15) u79 79),Z1441,Z1441⟩,(R u98 Z2160 98)⟩,⟨⟨Z546,(R u64 Z2876 64),Z546,Z546⟩,⟨Z1217,Z3538,Z1217,Z1217⟩,⟨Z1541,Z4038,Z1541,Z1541⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u80 Z823 80),(R (R Z2961 u123 123) u125 125),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1273,Z3686,Z1273,Z1273⟩,⟨(R Z1794 u97 97),Z4132,(R Z1794 u97 97),(R Z1794 u97 97)⟩,(R u111 Z2463 111)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2678,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 Z997 82),(R (R Z3122 u123 123) u128 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1404,Z3840,Z1404,Z1404⟩,Z2045⟩,⟨⟨Z402,Z2781,Z402,Z402⟩,⟨(R u82 Z1109 82),(R u64 (R u63 Z3273 63) 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3966 u15 15) u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R Z563 u79 79),(R (R Z2906 u119 119) u128 128),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1226,Z3577,Z1226,Z1226⟩,⟨(R u80 Z1649 80),Z4069,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2361⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2994,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1286 u81 81),Z3721,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1837 98),Z4157,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R u111 (R u80 Z2470 80) 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z3004,Z917,Z917⟩,⟨(R u82 Z1329 82),Z3739,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R Z1900 u97 97)⟩,⟨⟨(R u65 Z237 65),Z2691,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1011 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1429,(R (R Z3897 u15 15) u79 79),Z1429,Z1429⟩,Z2067⟩,⟨⟨(R u65 Z449 65),Z2793,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3335,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1510,(R (R Z3975 u15 15) u79 79),Z1510,Z1510⟩,Z2223⟩,⟨⟨(R Z666 u79 79),Z2912,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1235,Z3596,Z1235,Z1235⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4113,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,Z2375⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2615 u55 55) u59 59),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z951,(R Z3016 u114 114),Z951,Z951⟩,⟨(R (R Z1367 u31 31) u59 59),Z3789,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,Z1955⟩,⟨⟨Z287,(R (R Z2721 u55 55) u61 61),Z287,Z287⟩,⟨Z1053,(R u64 (R u63 Z3266 63) 64),Z1053,Z1053⟩,⟨Z1438,(R (R Z3919 u15 15) u79 79),Z1438,Z1438⟩,(R u98 Z2145 98)⟩,⟨⟨Z512,(R Z2800 u114 114),Z512,Z512⟩,⟨Z1182,Z3403,Z1182,Z1182⟩,⟨Z1533,(R (R Z3979 u15 15) u79 79),Z1533,Z1533⟩,Z2266⟩,⟨⟨(R u80 Z701 80),Z2958,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1262,Z3641,Z1262,Z1262⟩,⟨Z1764,Z4124,Z1764,Z1764⟩,(R u127 (R u111 Z2416 111) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2645 u119 119) u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z965 u81 81),(R (R Z3118 u123 123) u128 128),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3830,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R (R Z1984 u47 47) u55 55)⟩,⟨⟨(R Z351 u79 79),(R (R Z2750 u119 119) u125 125),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R Z1074 u81 81),(R u64 (R u63 Z3270 63) 64),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1444,(R (R Z3963 u15 15) u79 79),Z1444,Z1444⟩,Z2170⟩,⟨⟨Z558,(R u64 Z2877 64),Z558,Z558⟩,⟨Z1222,Z3542,Z1222,Z1222⟩,⟨Z1551,Z4049,Z1551,Z1551⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u80 (R Z825 u79 79) 80),Z2965,(R u80 (R Z825 u79 79) 80),(R u80 (R Z825 u79 79) 80)⟩,⟨Z1274,Z3688,Z1274,Z1274⟩,⟨(R u34 Z1801 34),Z4135,(R u34 Z1801 34),(R u34 Z1801 34)⟩,(R u111 (R u80 Z2465 80) 111)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z998 82),Z3220,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1421,Z3841,Z1421,Z1421⟩,Z2047⟩,⟨⟨Z429,Z2782,Z429,Z429⟩,⟨(R u82 Z1113 82),(R u64 (R u63 Z3274 63) 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3969 u15 15) u79 79),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨Z618,(R (R Z2907 u119 119) u128 128),Z618,Z618⟩,⟨Z1228,Z3578,Z1228,Z1228⟩,⟨(R (R Z1654 u95 95) u128 128),Z4073,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2363⟩,⟨⟨(R u82 Z906 82),Z2995,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),Z3722,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1839 98),Z4161,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R u80 Z2474 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z3007,Z935,Z935⟩,⟨(R u82 Z1332 82),Z3741,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u98 Z1937 98)⟩,⟨⟨Z249,Z2692,Z249,Z249⟩,⟨Z1021,(R (R Z3226 u125 125) u128 128),Z1021,Z1021⟩,⟨Z1432,Z3908,Z1432,Z1432⟩,Z2076⟩,⟨⟨(R u65 Z452 65),Z2794,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3337,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1527,(R (R Z3976 u15 15) u79 79),Z1527,Z1527⟩,Z2233⟩,⟨⟨Z671,(R (R Z2933 u59 59) u61 61),Z671,Z671⟩,⟨Z1242,Z3613,Z1242,Z1242⟩,⟨Z1746,Z4114,Z1746,Z1746⟩,Z2377⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2619 u55 55) u59 59),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,Z3071,Z952,Z952⟩,⟨Z1370,Z3792,Z1370,Z1370⟩,Z1958⟩,⟨⟨Z310,(R (R Z2724 u55 55) u61 61),Z310,Z310⟩,⟨Z1063,(R u64 (R u63 Z3267 63) 64),Z1063,Z1063⟩,⟨Z1439,Z3925,Z1439,Z1439⟩,(R u98 Z2154 98)⟩,⟨⟨Z516,(R Z2802 u114 114),Z516,Z516⟩,⟨Z1210,Z3458,Z1210,Z1210⟩,⟨Z1535,(R (R Z3980 u15 15) u79 79),Z1535,Z1535⟩,Z2268⟩,⟨⟨(R u80 Z819 80),(R (R Z2959 u123 123) u125 125),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1265,Z3683,Z1265,Z1265⟩,⟨Z1766,Z4127,Z1766,Z1766⟩,Z2435⟩⟩,⟨⟨⟨Z139,(R (R Z2646 u119 119) u123 123),Z139,Z139⟩,⟨(R Z966 u81 81),(R (R Z3119 u123 123) u128 128),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3835,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2019⟩,⟨⟨(R Z377 u16 16),(R (R Z2752 u119 119) u125 125),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u82 Z1103 82),(R u64 (R u63 Z3271 63) 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3964 u15 15) u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R Z560 u79 79),Z2898,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1223,Z3543,Z1223,Z1223⟩,⟨(R u80 Z1644 80),Z4067,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2339⟩,⟨⟨(R u80 (R Z826 u79 79) 80),Z2975,(R u80 (R Z826 u79 79) 80),(R u80 (R Z826 u79 79) 80)⟩,⟨(R Z1282 u81 81),Z3718,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1827 98),Z4138,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u111 Z2466 111)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2681,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1000 82),Z3221,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1424,Z3861,Z1424,Z1424⟩,Z2051⟩,⟨⟨(R u65 Z443 65),Z2783,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1115 82),Z3317,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3970 u15 15) u79 79),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2200⟩,⟨⟨Z624,(R (R Z2909 u119 119) u128 128),Z624,Z624⟩,⟨Z1231,Z3579,Z1231,Z1231⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4074,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2367⟩,⟨⟨(R u82 Z907 82),Z2997,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1319 82),Z3724,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z1852,Z2488⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1598298 ok1598298)
