import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 66527500755017) (lf 102264782405656)) (node (lf 7674638256168252850312) (lf 1135011022429847708) (lf 1099011914909499570) (lf 136354072559706)) (node (lf 1417385) (lf 14832771277) (lf 3293443) (lf 1417385)) (node (lf 11879686315) (lf 52232775721043) (lf 3473755) (lf 11879686315))) (node (node (lf 1138699) (lf 170428060852274) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 1761433) (lf 56630151028807) (lf 2039929) (lf 136355548954736)) (node (lf 127005875314855) (lf 113813011087502) (lf 3162407) (lf 127005875314855)) (node (lf 1360112928808026126) (lf 136903761928345) (lf 3457387) (lf 1360112928808026126))) (node (node (lf 112709673787531) (lf 136901614297269) (lf 132507057873101) (lf 119858981978166)) (node (lf 50031738707987) (lf 7047094345) (lf 2072763) (lf 50031738707987)) (node (lf 15637749927) (lf 63227757764691) (lf 3506487) (lf 15637749927)) (node (lf 7583703085) (lf 121510733455517) (lf 3309941) (lf 7583703085))) (node (node (lf 11745239183) (lf 846779546229620890) (lf 132507057660081) (lf 117661569302606)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 16980484317) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 6241820755) (lf 3227973) (lf 96218878664843)) (node (lf 63225878454323) (lf 15705358563) (lf 3473791) (lf 63225878454323)))) (node (node (node (lf 9799024774) (lf 7852204085) (lf 136905372803303) (lf 126454038577176)) (node (lf 1220755) (lf 1441184869865881632) (lf 13724918087124272185396) (lf 1966192)) (node (lf 1368103) (lf 1695823) (lf 3482023) (lf 1368103)) (node (lf 12685025453) (lf 1540282755446358086) (lf 3162467) (lf 12685025453))) (node (node (lf 2885902347) (lf 12416639143) (lf 15906726115) (lf 138548935098396)) (node (lf 14429905043) (lf 118211393167559) (lf 13872528070709319761976) (lf 14429905043)) (node (lf 819750800968704134) (lf 44535523123217) (lf 3309867) (lf 819750800968704134)) (node (lf 96768768688294) (lf 51133398278171) (lf 3244397) (lf 96768768688294))) (node (node (lf 918828891648401546) (lf 833265998702641304) (lf 1135039063399415980) (lf 131953610063926)) (node (lf 10537361547) (lf 15638012103) (lf 1925339) (lf 10537361547)) (node (lf 15637881001) (lf 63227757748243) (lf 3440955) (lf 15637881001)) (node (lf 97318524526737) (lf 1135028616763703500) (lf 3424633) (lf 97318524526737))) (node (node (lf 113811198697611) (lf 4094124061) (lf 132506990543024) (lf 128656685744206)) (node (lf 1319055) (lf 1053955576194228362) (lf 1056863) (lf 1319055)) (node (lf 129205167055019) (lf 14564368595) (lf 3440975) (lf 129205167055019)) (node (lf 63225610002451) (lf 1612345848116297766) (lf 85771570872336) (lf 63225610002451)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 136904835915945) (lf 136349643374616)) (node (lf 1728659) (lf 1441222253261226016) (lf 136905641320629) (lf 128658296356966)) (node (lf 30239724199943) (lf 12322848423588720590862) (lf 3211535) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 14430134471) (lf 3457383) (lf 8707709976289488486540))) (node (node (lf 10403045515) (lf 3825655861) (lf 1941613) (lf 126455514972206)) (node (lf 14429905031) (lf 118211393151111) (lf 136905574121688) (lf 14429905031)) (node (lf 3288670247) (lf 132505178595529) (lf 3506479) (lf 3288670247)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3457393) (lf 1450033))) (node (node (lf 25839664226311) (lf 33539064487979) (lf 62129722695729) (lf 113262180548666)) (node (lf 12550627475) (lf 15638143177) (lf 2072701) (lf 12550627475)) (node (lf 58827026571307) (lf 133605092925651) (lf 3350935) (lf 58827026571307)) (node (lf 132503030849681) (lf 6376087639) (lf 3375485) (lf 132503030849681))) (node (node (lf 13892968591) (lf 8389107765) (lf 64329148555347) (lf 119861129461846)) (node (lf 2214830097) (lf 7315497035) (lf 1056893) (lf 2214830097)) (node (lf 1053944578930204810) (lf 14832836821) (lf 3359063) (lf 1053944578930204810)) (node (lf 100617462112403) (lf 127558852821190) (lf 126453501706256) (lf 100617462112403)))) (node (node (node (lf 1368199) (lf 9002857885867424759956) (lf 1117020816129196200) (lf 113260167282716)) (node (lf 1253523) (lf 1745097) (lf 136905641074869) (lf 138553901154406)) (node (lf 10847144912192706764806) (lf 114363102478534) (lf 3227941) (lf 10847144912192706764806)) (node (lf 26941189316623) (lf 136903762043093) (lf 3342697) (lf 26941189316623))) (node (node (lf 13624369291) (lf 66524279136281) (lf 13429734148749316948012) (lf 136351119769646)) (node (lf 12416458905) (lf 1035941177416278150) (lf 136904768684216) (lf 12416458905)) (node (lf 7046897705) (lf 132505178546321) (lf 3359031) (lf 7046897705)) (node (lf 26941189333009) (lf 120410684874907) (lf 3424627) (lf 26941189333009))) (node (node (lf 9961593089371192508422) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 128655343566906)) (node (lf 14698373275) (lf 58829979639883) (lf 14020102025498824769596) (lf 14698373275)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 3473729) (lf 58827831861259)) (node (lf 1080961228892078224) (lf 63229100089443) (lf 3359103) (lf 1080961228892078224))) (node (node (lf 114910844559501) (lf 103916399599773) (lf 1666395641519816754) (lf 126458467762266)) (node (lf 10805780625) (lf 14027432139) (lf 3162371) (lf 10805780625)) (node (lf 4094009387) (lf 14832803989) (lf 3490135) (lf 4094009387)) (node (lf 133603213631667) (lf 1908841) (lf 138548129792016) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 66527500754985) (lf 113259898847256)) (node (lf 1204243) (lf 4094107697) (lf 2007157) (lf 138553095848026)) (node (lf 1482921) (lf 15906513101) (lf 3326211) (lf 1482921)) (node (lf 12684992683) (lf 12617996333166656897094) (lf 3490139) (lf 12684992683))) (node (node (lf 1812062219) (lf 170428060852262) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 14429659271) (lf 56630687948871) (lf 13872528070710125199448) (lf 138554572243056)) (node (lf 100617059360903) (lf 1712209) (lf 3309863) (lf 100617059360903)) (node (lf 97318524510375) (lf 977398781112287384) (lf 3506539) (lf 97318524510375))) (node (node (lf 95118293049483) (lf 136901614297257) (lf 139104396091597) (lf 1490998)) (node (lf 50031738707979) (lf 7047159881) (lf 1990891) (lf 50031738707979)) (node (lf 12416589993) (lf 63228026200147) (lf 3522871) (lf 12416589993)) (node (lf 3288670225) (lf 121510733389981) (lf 3342709) (lf 3288670225))) (node (node (lf 13892722831) (lf 1548349) (lf 132506789224625) (lf 119860592590926)) (node (lf 8117414155484147122316) (lf 120410416439435) (lf 16980484285) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 7852433491) (lf 3293509) (lf 129204361732267)) (node (lf 63225475784723) (lf 16242262243) (lf 3506559) (lf 63225475784723)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 132506789404873) (lf 128653061865496)) (node (lf 10403094675) (lf 1441222253529727024) (lf 13724936103172250435636) (lf 1982578)) (node (lf 30239724216359) (lf 43435743043599) (lf 3514795) (lf 30239724216359)) (node (lf 11879686285) (lf 119311441748167) (lf 3342691) (lf 11879686285))) (node (node (lf 5033385995) (lf 12282388647) (lf 15906726059) (lf 100067235512366)) (node (lf 1499271) (lf 127007486189767) (lf 136905641238745) (lf 1499271)) (node (lf 1035923583082487942) (lf 62127843434513) (lf 3359023) (lf 1035923583082487942)) (node (lf 96768768688270) (lf 50033349713947) (lf 3342701) (lf 96768768688270))) (node (node (lf 918828892453732493) (lf 1116994424628740248) (lf 1080994218401956012) (lf 133053121708086)) (node (lf 12550643867) (lf 13490512009) (lf 1925307) (lf 12550643867)) (node (lf 15637749897) (lf 63228026183699) (lf 3473723) (lf 15637749897)) (node (lf 132503030849709) (lf 1135028616763703452) (lf 3449251) (lf 132503030849709))) (node (node (lf 11745222791) (lf 8389107771) (lf 132506722107568) (lf 133054732320846)) (node (lf 10738679950) (lf 1053962173263995018) (lf 25636634718) (lf 10738679950)) (node (lf 129204361715851) (lf 14832804051) (lf 3457359) (lf 129204361715851)) (node (lf 63225878437907) (lf 1612345848116068390) (lf 100065222246416) (lf 63225878437907)))) (node (node (node (lf 1171591) (lf 12416622741) (lf 136905372803273) (lf 138548666662936)) (node (lf 117110136348821) (lf 630857) (lf 134706483601589) (lf 131956831289446)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 3490073) (lf 56628540203047)) (node (lf 1433647) (lf 118761685926086) (lf 3506535) (lf 1433647))) (node (node (lf 11476787339) (lf 3825655849) (lf 68727060930667) (lf 128654538260526)) (node (lf 963870386017157254) (lf 127007486173319) (lf 136905574121656) (lf 963870386017157254)) (node (lf 3825541159) (lf 114912858284177) (lf 3522863) (lf 3825541159)) (node (lf 3288719405) (lf 12765570287405265141786) (lf 3482023) (lf 3288719405))) (node (node (lf 43433863553039) (lf 32439015923739) (lf 62129454063665) (lf 119859250413626)) (node (lf 14698111123) (lf 15638012041) (lf 68727329366109) (lf 14698111123)) (node (lf 58827831877675) (lf 118211795902611) (lf 3375425) (lf 58827831877675)) (node (lf 132503030833297) (lf 6376087631) (lf 3391869) (lf 132503030833297))) (node (node (lf 1187857) (lf 8389107757) (lf 64329148555315) (lf 1753174)) (node (lf 2214797329) (lf 6241787981) (lf 8658034801) (lf 2214797329)) (node (lf 1053944579064422538) (lf 16443449557) (lf 3408215) (lf 1053944579064422538)) (node (lf 133602945179827) (lf 127558852821158) (lf 128652524994576) (lf 133602945179827)))) (node (node (node (lf 1630343) (lf 1499191) (lf 1117024664621220008) (lf 119857237147676)) (node (lf 14429659283) (lf 1745101) (lf 1135043461982863572) (lf 131957099724906)) (node (lf 100617059377319) (lf 936862535504150670) (lf 3260709) (lf 100617059377319)) (node (lf 1360113478899417126) (lf 136903762043081) (lf 3359083) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 8120639541) (lf 13429788191944845393964) (lf 138550143057966)) (node (lf 14563942553) (lf 1035945575462789254) (lf 2072819) (lf 14563942553)) (node (lf 11879653543) (lf 941365585509941392) (lf 3408183) (lf 11879653543)) (node (lf 3288719377) (lf 990912328639266970) (lf 3506547) (lf 3288719377))) (node (node (lf 9731956875) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 131953878499386)) (node (lf 1286173) (lf 58829979607051) (lf 14020102025498287898684) (lf 1286173)) (node (lf 10994520702001000833034) (lf 1089990970819895442) (lf 3522881) (lf 10994520702001000833034)) (node (lf 1466419) (lf 194620672491619) (lf 3383707) (lf 1466419))) (node (node (lf 114910844690577) (lf 139100906021037) (lf 1666395641519685682) (lf 128657491050586)) (node (lf 88521156264080) (lf 14832738507) (lf 3187075) (lf 88521156264080)) (node (lf 7315234859) (lf 16443416725) (lf 3539287) (lf 7315234859)) (node (lf 1089971177462849682) (lf 66528037642343) (lf 85772107743256) (lf 1089971177462849682))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 13282196222757367775272) (lf 119856968712216)) (node (lf 3422773267) (lf 4094107681) (lf 68727597867123) (lf 1884262)) (node (lf 1482925) (lf 15906611405) (lf 3350935) (lf 1482925)) (node (lf 11611234445) (lf 1540282755513507922) (lf 3318163) (lf 11611234445))) (node (node (lf 2885804043) (lf 170427993702438) (lf 1630362445917274154) (lf 133051376877596)) (node (lf 1499283) (lf 56630151012359) (lf 13872528070710125199416) (lf 136355683172466)) (node (lf 127005875364007) (lf 62127843434573) (lf 3162411) (lf 127005875364007)) (node (lf 97318524477583) (lf 1794139) (lf 3539307) (lf 97318524477583))) (node (node (lf 112711552966797) (lf 136901614297241) (lf 139104396091565) (lf 126456051843126)) (node (lf 10404368996933625331722) (lf 14027399367) (lf 1990875) (lf 10404368996933625331722)) (node (lf 15637815465) (lf 63227623530515) (lf 3359035) (lf 15637815465)) (node (lf 7583703081) (lf 139103053717661) (lf 3252619) (lf 7583703081))) (node (node (lf 11745222795) (lf 4094124085) (lf 132506990739664) (lf 1687630)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 16980353213) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 6241853525) (lf 3342661) (lf 102815948431499)) (node (lf 32439284424723) (lf 1892455) (lf 3539327) (lf 32439284424723)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 132506789404841) (lf 131951596797976)) (node (lf 1269907) (lf 1441222253529727008) (lf 139104933028083) (lf 2031736)) (node (lf 56628003282983) (lf 12322848423588720623686) (lf 3547567) (lf 56628003282983)) (node (lf 15906250925) (lf 14564384979) (lf 3408231) (lf 15906250925))) (node (node (lf 11476770955) (lf 101167352135846) (lf 130307900137643) (lf 102266258800686)) (node (lf 1761415) (lf 127008023060679) (lf 136905641238713) (lf 1761415)) (node (lf 1035927981128999046) (lf 132505178595533) (lf 3440943) (lf 1035927981128999046)) (node (lf 96768768655502) (lf 12765570287955625001034) (lf 3285391) (lf 96768768655502))) (node (node (lf 1171471) (lf 1116994424628641944) (lf 1135037413930401964) (lf 136351656640566)) (node (lf 14698127515) (lf 14564335817) (lf 1794235) (lf 14698127515)) (node (lf 1400875) (lf 12470404365078758055954) (lf 3506491) (lf 1400875)) (node (lf 97318524493969) (lf 1135028616763637916) (lf 3187075) (lf 97318524493969))) (node (node (lf 13892706439) (lf 68723570860085) (lf 1085497268139327664) (lf 136353267253326)) (node (lf 1318945) (lf 1679437) (lf 8658067577) (lf 1318945)) (node (lf 1053944579064430763) (lf 16443416787) (lf 3490127) (lf 1053944579064430763)) (node (lf 11289920813158069854226) (lf 1612345298024710182) (lf 102264245534736) (lf 11289920813158069854226)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 136905372803241) (lf 100066027552796)) (node (lf 810733705035423890) (lf 178126521466952) (lf 139104933028053) (lf 133056342933606)) (node (lf 56628003266567) (lf 114912858300615) (lf 3277083) (lf 56628003266567)) (node (lf 26941189349415) (lf 1777753) (lf 3539303) (lf 26941189349415))) (node (node (lf 13624270987) (lf 3825655833) (lf 62129722712109) (lf 131953073193006)) (node (lf 10330573028833030774792) (lf 127008023044231) (lf 136905573990584) (lf 10330573028833030774792)) (node (lf 3825606697) (lf 132505178595473) (lf 3162419) (lf 3825606697)) (node (lf 26941189365777) (lf 14832853195) (lf 3359091) (lf 26941189365777))) (node (node (lf 43433863536651) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 1523770)) (node (lf 12550627467) (lf 1663051) (lf 68726792364093) (lf 12550627467)) (node (lf 58827831894059) (lf 1089990970954121427) (lf 3408193) (lf 58827831894059)) (node (lf 132503030800529) (lf 6376054863) (lf 3416479) (lf 132503030800529))) (node (node (lf 26939175854089) (lf 8389107741) (lf 64329148424243) (lf 128657222615126)) (node (lf 10805813401) (lf 7315529805) (lf 1056889) (lf 10805813401)) (node (lf 1417261) (lf 14564368533) (lf 3424599) (lf 1417261)) (node (lf 102816485367955) (lf 127558852591782) (lf 131951059927056) (lf 102816485367955)))) (node (node (node (lf 13356032135) (lf 31339772796967) (lf 1925227) (lf 1277980)) (node (lf 1253511) (lf 14228750536) (lf 1117027414004367540) (lf 136355146301546)) (node (lf 127005338443943) (lf 114363102478478) (lf 3309861) (lf 127005338443943)) (node (lf 1360113478899417102) (lf 136903762043033) (lf 3391851) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 8120639529) (lf 13429788193594314162220) (lf 102266795671606)) (node (lf 1269787) (lf 5973286983) (lf 2072811) (lf 1269787)) (node (lf 12416524455) (lf 1080978823225868432) (lf 3424567) (lf 12416524455)) (node (lf 7583703087) (lf 1810525) (lf 3228021) (lf 7583703087))) (node (node (lf 96216999387275) (lf 12685107371) (lf 132507057856721) (lf 136351925076026)) (node (lf 51131384569883) (lf 120410416455883) (lf 16980549869) (lf 51131384569883)) (node (lf 10994736874783114616842) (lf 1089990970954113170) (lf 3547567) (lf 10994736874783114616842)) (node (lf 32439284441139) (lf 194621209362531) (lf 3408255) (lf 32439284441139))) (node (node (lf 6493974569610265067656) (lf 139100905906333) (lf 1666395090623021106) (lf 131956025983066)) (node (lf 434217) (lf 15906480331) (lf 3195139) (lf 434217)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 3391835) (lf 7315267629)) (node (lf 1089973376486105234) (lf 62129454243913) (lf 95667712540696) (lf 1089973376486105234))))) (node (node (node (node (lf 1204363) (lf 4094107701) (lf 13282196226605859799080) (lf 1245208)) (node (lf 5570256915) (lf 3825606689) (lf 66528306159669) (lf 1917034)) (node (lf 12081004712) (lf 8707854109071898132620) (lf 3449251) (lf 12081004712)) (node (lf 15906218155) (lf 1540282755513507910) (lf 3514795) (lf 15906218155))) (node (node (lf 5033287691) (lf 12416639155) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 1761427) (lf 56630687883271) (lf 13872528070710125068344) (lf 138555109113976)) (node (lf 127005338427527) (lf 62127843434569) (lf 3244331) (lf 127005338427527)) (node (lf 96218744414351) (lf 51133398278219) (lf 3178861) (lf 96218744414351))) (node (node (lf 918820095555379338) (lf 136901614280857) (lf 132507057627309) (lf 128655075131446)) (node (lf 10537361555) (lf 14564270279) (lf 1990843) (lf 10537361555)) (node (lf 12416524425) (lf 63228026216531) (lf 3391803) (lf 12416524425)) (node (lf 7583703057) (lf 139103053652125) (lf 3375481) (lf 7583703057))) (node (node (lf 13892706443) (lf 4094124077) (lf 132506990739632) (lf 126457662455886)) (node (lf 1319067) (lf 1053962173398221003) (lf 1139544861982818492) (lf 1319067)) (node (lf 102816082649227) (lf 7852499029) (lf 3408207) (lf 102816082649227)) (node (lf 63225878470707) (lf 1612345848116297798) (lf 83572547584016) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 136904835915977) (lf 133051108442136)) (node (lf 1466515) (lf 1441222253529661472) (lf 136905641320661) (lf 2064508)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 3383707) (lf 56628540153895)) (node (lf 15906349229) (lf 14564384967) (lf 3424615) (lf 15906349229))) (node (node (lf 13624254603) (lf 1515577) (lf 15772442795) (lf 1425454)) (node (lf 1761463) (lf 127008023109831) (lf 136904835801273) (lf 1761463)) (node (lf 1035927981531652230) (lf 114912858316945) (lf 3457327) (lf 1035927981531652230)) (node (lf 96218677297294) (lf 12765570287955625000986) (lf 3375473) (lf 96218677297294))) (node (node (lf 25839664226315) (lf 1531963) (lf 1974385) (lf 138550679928886)) (node (lf 120407060603019) (lf 15638077641) (lf 1135040162709586106) (lf 120407060603019)) (node (lf 32438747504683) (lf 120410953392339) (lf 3522875) (lf 32438747504683)) (node (lf 132503030849705) (lf 1135028616360984732) (lf 3219847) (lf 132503030849705))) (node (node (lf 113811198697607) (lf 68723570860061) (lf 1990771) (lf 138552290541646)) (node (lf 2214830105) (lf 6241755211) (lf 8658067569) (lf 2214830105)) (node (lf 1053937981860438154) (lf 14295916693) (lf 3342675) (lf 1053937981860438154)) (node (lf 102816619602099) (lf 128108608413863) (lf 1179664) (lf 102816619602099)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 1080992019110232232) (lf 102265050841116)) (node (lf 954862087250813074) (lf 1679561) (lf 139104933028021) (lf 136354877866086)) (node (lf 56628540137479) (lf 114912858267791) (lf 3178789) (lf 56628540137479)) (node (lf 26941189349391) (lf 66526426882073) (lf 3309929) (lf 26941189349391))) (node (node (lf 11476885643) (lf 8120639543) (lf 68726792478765) (lf 133052584837166)) (node (lf 12416393365) (lf 963883583378350214) (lf 1121530463204868280) (lf 12416393365)) (node (lf 7046832169) (lf 132505178579089) (lf 3309875) (lf 7046832169)) (node (lf 3288719401) (lf 14698569931) (lf 3391859) (lf 3288719401))) (node (node (lf 43433863536647) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 126456320278586)) (node (lf 14698111115) (lf 58829174317131) (lf 14020102025498824900668) (lf 14698111115)) (node (lf 58827026554891) (lf 981902380739747986) (lf 3440961) (lf 58827026554891)) (node (lf 797232803100295312) (lf 1859683) (lf 3539325) (lf 797232803100295312))) (node (node (lf 97316511015053) (lf 103916399665309) (lf 1666395641519816786) (lf 1785946)) (node (lf 10805813393) (lf 7315628109) (lf 1056881) (lf 10805813393)) (node (lf 3288703019) (lf 16443482325) (lf 3473751) (lf 3288703019)) (node (lf 102816619585683) (lf 127008761233574) (lf 136349106503696) (lf 102816619585683)))) (node (node (node (lf 900812294652502150) (lf 1396146674501828646) (lf 58830516477995) (lf 126454307012636)) (node (lf 1499289) (lf 1630279) (lf 1135041812513849524) (lf 138554169589866)) (node (lf 100616656707719) (lf 114363102445710) (lf 3326245) (lf 100616656707719)) (node (lf 1360113478899384334) (lf 136903762026649) (lf 3441003) (lf 1360113478899384334))) (node (node (lf 95117487743115) (lf 8120639513) (lf 139104396091627) (lf 113261912113206)) (node (lf 50031738724379) (lf 7047028807) (lf 2072795) (lf 50031738724379)) (node (lf 11342766217) (lf 1728595) (lf 3473719) (lf 11342766217)) (node (lf 62125695688721) (lf 68725718605853) (lf 3277173) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 12550824107) (lf 132507057856689) (lf 138550948364346)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 16980549853) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 1744981) (lf 3178821) (lf 102816082665643)) (node (lf 63225610018867) (lf 133606435250403) (lf 3441023) (lf 63225610018867))) (node (node (lf 7674638247921714299016) (lf 1135011022429913260) (lf 16309313747) (lf 133055537627226)) (node (lf 160532187676712) (lf 13758980237) (lf 3260675) (lf 160532187676712)) (node (lf 7315365933) (lf 1761367) (lf 3440987) (lf 7315365933)) (node (lf 1089973376620322962) (lf 62129454243881) (lf 100065759117336) (lf 1089973376620322962))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa62f781bf0c5d 0xc72355c2cd0539 0x14b2356c321058a 0xfec346452d8b96) (w 0x176c2a946af8d0a 0x156e286855a8d63 0x155c2e4c5cb0b91 0x1ace14884a50aaf)) (q (w 0x14aa35ac3df07e1 0x178c27546b78bb6 0x143c2ec84ea8d73 0x171a35ec5c70d77) (w 0x176c2a246bf8bb6 0x158c2c2851c8a8b 0x129a360c29501fe 0x14242c846c38d7a))) (q (q (w 0x14aa363c3ed0d8b 0x1afc29c452b8d62 0x1b260a0841a8d7f 0x1aaa365c013063d) (w 0x1b3e18f86cd85f2 0x1b462ec85db0b5d 0x1b4e1fd84eb08b6 0xcbe19783330539)) (q (w 0x16a236ac2df0539 0x3fc21d85190b8a 0x1b5e0b481ae8877 0xa4236cc1130335) (w 0x14342f246db837a 0xf4433b46dd89d6 0x1b3c19046df8ce6 0x1b860aa819c8d9f)))) (q (q (q (w 0x7b428b85cd0a69 0x8dc10f453581fe 0xcb416f83188dc7 0x1b9e135828a8dcb) (w 0x1ba6235830308cd 0xb1415c832d0539 0x1bb62a285528dd7 0xfca377c43f08c9)) (q (w 0x1c407546f1824a 0x143e28785d08de7 0x15b22b5c5b30ad5 0x14c6298856d8b0e) (w 0x1532283c5070a79 0x17542a3450b8a16 0x142e28585828a9b 0x2237ac4f10d1d))) (q (q (w 0xc62063c0c70192 0x177c27546f7855e 0x1b7636e85428bbf 0x199237cc5090a5d) (w 0x19ca37dc00900ce 0x1c431746fd87aa 0x14e2380c6650dff 0x155c25345398bb6)) (q (w 0x1c1629c85528e07 0x172c2ba47078446 0x15c62ed85708aeb 0x13ac29785b30bc1) (w 0x14ca2edc19f0a5f 0x15d42b445338a1a 0x1c2e2ea85d28e13 0x1a32386c39d0969))))) (q (q (q (q (w 0x1c46321870f846e 0x354389c06701d5 0x1c5e03881aa8e2b 0xa5238cc0d50011) (w 0x141428f455f8abe 0x194075450581fe 0x1c6e24684b48a3f 0x2238ec3910641)) (q (w 0x59c004471f8132 0x22391c62f0e43 0x14ea392c0d501a2 0x17542be47278a9a) (w 0x12c22b9c5730afb 0x13d43464729891a 0x190c38382888e57 0x14b6296853c8e5b))) (q (q (w 0xfd229ec5cb0ad1 0x4940d7472f824a 0xc7415d803b0e63 0x19e2399c069063e) (w 0x18a239ac695068e 0x176239bc26b04d2 0x1766275828f0d62 0x9a430f473984ea)) (q (w 0x59c0d7473b8cae 0x188413a869e8e7b 0x1d061ec86868e7f 0x1a43a1c1670355) (w 0x119c16784188e8b 0x161c2f1474788d2 0xb34168846a8bc7 0x1d2e28485b08e93)))) (q (q (q (w 0x187434783bf0ced 0xa6414d833c8e9b 0x1d46159831e8e9f 0x1d4e137815504b1) (w 0x92e12681030495 0x16e2126c1bb0521 0xbe417547558b96 0x1d6618f83210eaf)) (q (w 0x75a2cdc6b10b35 0x175429d46b18286 0x143c2da475b8b6e 0x79c137847909b2) (w 0x154c146450f89d2 0x19941e986768b6b 0x145c2e684f88ebb 0x55c3afc0ff0002))) (q (q (w 0x1b437d476182a2 0x16de2ea85b68ec7 0x11e43b2c75b0441 0x88435f84a68ecf) (w 0x13a43b2847b0702 0x1afe0aa81a08703 0x1d6e23c875b0449 0x14ae0ce852b051d)) (q (w 0x1d9627481bb04d6 0x13e627d84f90001 0x163227dc2c50575 0x6c18f47698a9a) (w 0x34e06980088ed7 0x13ee19084fb0639 0x18423b6c18102e1 0x962308c235046e)))))) (q (q (q (q (q (w 0x13a4135828d0dda 0x19740aa86388edf 0x1dce198829c8ee3 0x153a3bac1130341) (w 0x121426c450d8a1a 0x1dde08983ec8a9f 0xcea3bcc5090a7d 0x1dee2338469059e)) (q (w 0x19921c0c4850701 0x1df637e86df05c2 0x15623bfc2370521 0x87a284c5b10a12) (w 0x1bf433245598e4e 0x1e061b9849c8b63 0x1e0e14687050441 0x1682393c72704a9))) (q (q (w 0x109c2a587858b66 0x60c0c481aa8a97 0x1e2609d81aa8f0f 0x95a2c8c7790b21) (w 0x554212477983ce 0x16762ea859c8f17 0xdb41ac478d8a76 0x1e46230844a8f1f)) (q (w 0x16e62dc85cb0b3d 0x9523c9c4770842 0xc243b147958a1a 0x19523ccc75d0f2f) (w 0xfe41f3479b81a2 0x18d40dd85f48f3b 0x18d60c981bd0beb 0x88a2fac6a90be9)))) (q (q (q (w 0x10cc26d479f8212 0x1e8e1fc84b08f43 0x163a3d2c43308b1 0xabc19045cb8b96) (w 0x1ea6018831c8f4f 0xa723d5c03701d5 0xf641f647ad86e2 0x1ec6038831c8f5f)) (q (w 0x7623d9c2a90631 0x51420c47b5820a 0xa723dbc46508d2 0x85424f47b986d6) (w 0x143a3ddc4b10972 0x1c741dd450f890a 0x1ef624184b08e3b 0x105a3dfc3f90971))) (q (q (w 0x1f0625884b50292 0x7640a181450971 0x1f0e0d681af02c2 0x10923e2c16b035d) (w 0x1c419047c78f0a 0x7740f2875e8f93 0x1f3602d80ea8f97 0xf323e7c2c7056d)) (q (w 0x12d21e5c3cb0536 0xa421e6c4b10292 0x1b0a382c2210e0a 0x15f42ee47d1890a) (w 0x1f5627583ad0fa7 0x1f5e27882750519 0x1c0e27a87030519 0x11f2182c3050899))))) (q (q (q (q (w 0xdf23ecc42704a6 0x10823edc391071e 0xb2c00f47dd8866 0x51e0a382cb8022) (w 0xc123efc40908d5 0x1f862358465031a 0xeb42d085b30b01 0x41a2c0c2d9084e)) (q (w 0x49c08e800902c2 0x119c223829c8b43 0x1e240d745b38e92 0x1ea601c87a88f13) (w 0x16ea2eec5dd09d5 0x16ee2c184770b0e 0x8823f1c0cd01d5 0x178427546dd8dba))) (q (q (w 0x1f9609d812a8bc3 0x178e27585e30af1 0x174c2eac5d50bb9 0x15962b282948ba7) (w 0x15e23f3c45d0961 0x14342f245798b0e 0x3aa3f4c4eb04b6 0x15742a147eb81da)) (q (w 0x157600d83928a87 0x1fb618e80170631 0x15762ae82b90725 0x1fb618c87ed0575) (w 0x1fbe11680190255 0xf9a368c6d109d5 0x4f425c47f187f6 0xfca3f9c41107e6)))) (q (q (q (w 0x158414a47f58242 0xfcc00e82b68ac3 0xfda3fcc3f10fef 0x1b241fb47fb8566) (w 0x17542a346c987e2 0x12c22eac2590a8f 0x50420b47fd8812 0xa562b182948fff)) (q (w 0x160a2b1c39f0969 0x151c12b45838b0e 0x14f629e858e8a8f 0x163e27587d3075d) (w 0xe4a3e9c2a30619 0x10242324801855e 0x1c0e11f87029007 0x1f12402c2350521))) (q (q (w 0x13c439c47c580ca 0x1f0e03287c28e73 0x2280c5010001 0x13f400045038a06) (w 0x627f800089fb 0x3fa27fc51701fd 0x146c07f45178a32 0x3fe28e80fe8a33)) (q (w 0x144a275c5e509d5 0x17342c445138b0e 0x14762e685208a37 0x13f2290c5cd0a49) (w 0x17142de44fd8b9e 0x145e2e285168a4b 0x22b0c5c50ac1 0x16b428c40018b5a))))))) (q (q (q (q (q (q (w 0x14062c285008a33 0x140a14ac5850529 0x1bf438045038aa2 0x161618187908aa3) (w 0x1cca2c3c4f10dcd 0xb643e945898006 0x40420c846a8b5b 0x16f63db844d031a)) (q (w 0x1b022e2c2690519 0x154a201c4010806 0x1b4422c45cd8d76 0xc6401a82ea8b9f) (w 0x63422645e5863e 0x1ff2373c46508d6 0x2940044701891e 0x11523c8c0ab0e67))) (q (q (w 0x173414844558da2 0x1b4604883568b9b 0x155e14885570951 0x10823dbc1530d81) (w 0x10cc2e747d38b3a 0x201e09d822c8b9f 0xf9c1d685830b25 0xc7a404c2d90546)) (q (w 0x202e01a80030576 0x22406c7ed05d6 0xa542cb480f802a 0x10843c285768b2f) (w 0xb6415183d90706 0x10243fc4811868e 0x205613585d89027 0xeb22bfc7550afd)))) (q (q (q (w 0xfe423245bb8b76 0x1f5616c87d4902f 0x20661e283c70539 0xd6a40dc5050b55) (w 0xd1c1c2481d8122 0x207640e8392903f 0xfc221cc5a90871 0xb1423248218816)) (q (w 0xbf417448238592 0xbdc177842085d3 0x2096282859885df 0x209e1fb82c907e5) (w 0x1bba40bc81707cd 0xe0a414c2cd05a2 0xb1440e482b8546 0xab440e482d8532))) (q (q (w 0x102c373482f8532 0xf0414e4831852e 0x149c0ae43c38786 0x74094415d8a2e) (w 0x12d2293c3f307e2 0x12ca419c22f072a 0x104c14e4835845e 0xe6c1cc829c906f)) (q (w 0x20ee20783f09073 0x20f61f882c70ff1 0xe861d0839f0539 0x1aaa41fc3770f75) (w 0x1eea1b8c3710602 0xa32355c2990826 0x9ac147484184d6 0x125c12084b29087))))) (q (q (q (q (w 0xa6416787ba908b 0x13fc290815a908f 0x177c3aa84768a43 0x212e12084b49093) (w 0x12e2426c2430971 0x10fc20a84670286 0x105c081849e909f 0x20ae1a3882a90a3)) (q (w 0x124442545e38bc6 0x214e3f985269097 0x20c242ac1d308d9 0x3dc0754831859a) (w 0x110414e485780c6 0x216615783f08883 0x216e18c82c70fd9 0x1b2a42ec4990969))) (q (q (w 0xdb414e42b18562 0x1054204812a8d97 0x11f4102848a90bf 0x714282486188ee) (w 0x120c11784b690c7 0xa64154881c896f 0x219e019831c90cb 0x14d2431c1c110c5)) (q (w 0x170424442038406 0xbec3d64535852a 0x21a6026831c8f5b 0x1192435c2e50639) (w 0x102437b886d85fa 0xcb43b9486f865a 0xcc420986e690e3 0xcc43d94873853a)))) (q (q (q (w 0x21d60a1846a8f67 0x21de190803901d5 0x1b9a436c86d0dcd 0x131426185e50592) (w 0x1ee243cc331052e 0x1af425447b985f6 0x21ee031831e8d7b 0x1b2243ec36906b5)) (q (w 0xc7243fc3f105a2 0xaac41d488180c6 0x220e181829c9077 0xe22442c3470705) (w 0x9622b9c3ad0ae6 0x76c116450b8a16 0xb1c41485e4910f 0x125c25a4829852e))) (q (q (w 0x222e2b685a29113 0xfc22c8c59107cd 0xdcc24f488d8812 0x122448c4b3111f) (w 0x2fc1d7404985fe 0xebe048800885ff 0x8fc32648938032 0x225e13784da912b)) (q (w 0xa32284c5090f49 0x13fa44cc23b04e2 0x10f244dc1b3036e 0x6dc07f489d85ea) (w 0x52c25c489f8366 0x6aa0a3c2cb028e 0x13141f142cb8396 0xc82451c3f11143)))))) (q (q (q (q (q (w 0x4b40d748a580d2 0x1db40d748a78f12 0x1c418f48a9835a 0x1b461b486d09157) (w 0x155e0de83fb0aad 0x22e070808b01c9 0x11a2072c1410259 0xe7430348ad8312)) (q (w 0x205a1cec2350e22 0x172c1f448178d8a 0x20fc25848af8b3e 0x1eec42887c0907f) (w 0x214610781fa8f83 0x79c458c4cd0ca9 0x4040e587469167 0x121411c8766916b))) (q (q (w 0x12c4362879c916f 0x1d9c11084830a7e 0x1364137861c8ecf 0x6aa1e0c3bd0782) (w 0x6c442148b988c6 0x14cc0ce48bb8356 0x22be08488ae917b 0x2245fc7dd0d1d)) (q (w 0x1ac2a888c1814e 0x222a8c19300ca 0x231606b88c3815a 0x231e3ae85b1014e) (w 0x12fc464c26b0d1d 0x1e0a466c75d1197 0x23343c1c4e9046a 0x1a2c07580ed03ce)))) (q (q (q (w 0x2bc321875d098a 0x154446380a10c0e 0x231e3ae88b10b62 0xa42382c2350e09) (w 0x6c408488cd8e0e 0x1c8c11a8745035e 0x29c32186070012 0x13a405780ad0142)) (q (w 0x1b7c46385510326 0x1d1632a80ed099a 0x1e6c06a88c30dbd 0x1e6e32a80eb01b2) (w 0x1e6a467c08f0011 0xcf23a2c5510e8a 0x113423380b301f2 0x6b40b083ef024a))) (q (q (w 0x234616282bb0356 0x42409287110e59 0x1d3c3fe846307e6 0x9ac46881b100f6) (w 0xaec3c7829b06d2 0x1d142a8839106b2 0xf8c07682c50012 0x7fc10c472d8d1e)) (q (w 0x41c140809f0172 0x1d3c0e781cb01f6 0x22dc34641ff80f6 0x3940f383d90962) (w 0xabc30386430d0a 0x6b446880a1015e 0xf3c1bb837903fe 0xeec18083710786))))) (q (q (q (q (w 0x1a1c345868f0e5a 0xb1426484c5097e 0x35c3e487b101d6 0x231c2a8800905c6) (w 0x22a20ffc745049e 0x6c00c87c90efa 0x228a140c003015a 0x1ec453874f08c6)) (q (w 0x1c9a1bcc31f0eda 0x79c30e822504de 0x13141da868b01c6 0x5340b881850f0e) (w 0x12fc34783790356 0x190c04680eb0112 0x1df44548109014a 0xa040ff8007014e))) (q (q (w 0x15444638745049e 0x4b40808170830b 0x228a1bcc8a9114e 0xc7c0c2829d059e) (w 0x29c3be837905ba 0xa040ff8007014a 0x15444638745049e 0x10940a688ba830b)) (q (w 0x154c37386890866 0x89429f85390f0a 0x1314347868b03ce 0x6141f78315097e) (w 0x1a1c454810906f2 0x13a416a877d05ba 0x29432180a7000e 0x7fc04680eb01da)))) (q (q (q (w 0x231c3a2824f0502 0x1c3c1c041858aa2 0xfbc0f3883f0d1a 0xaec454868b0d1e) (w 0x132426284bf06e2 0x1f243d883bb058a 0x2943398643030a 0x1c053808d0122)) (q (w 0x231c2a8828103fe 0xc7a0c2c745049e 0x22a20ffc7c90eae 0x135a1bcc1af006e) (w 0x120c133868f086e 0x13e424084ff0976 0x79c0ee81e50d16 0x884087811703b6))) (q (q (w 0x155429c870b0446 0xf8411a82910aa6 0x3b415783910d0a 0xec34380eb0f92) (w 0x6bc3e281b1006e 0x28430384e9035a 0x2401080af0c86 0xa040c286df014e)) (q (w 0x15444638745049e 0x1a143d7868a821f 0x1f2414f82af0976 0x1a3c0b5803b0d0e) (w 0xa340d8826b0356 0x14e436285530522 0x3b411a82230a7e 0x181c27480c901d6)))))))) (q (q (q (q (q (q (q (w 0x2405786430142 0xa040c286df014e 0x15444638745049e 0xa3208bc10f0212) (w 0x13a413482350e0e 0x28430380ed0703 0x42436f80af0c86 0x61408b861d021e)) (q (w 0xabc453410f8e8a 0x3ac01c80370f92 0x2bc0538009021e 0x93c0c286df0502) (w 0x43e2a888c70e8a 0x1d7405388c501d5 0x5e43af41178b62 0xa062748704830b))) (q (q (w 0xed60e385091085 0xec09682af0f91 0x1c40d681ab027a 0xabc01d88a6879f) (w 0x21da284c31f063a 0x2b4460455180ce 0x1d7415785510aab 0x50409447058dbe)) (q (w 0x2332383c3f107ee 0x1cb6089872789d2 0xe023a2c1550d0d 0x44c30e875781de) (w 0x2430386430192 0x1e6c05680a1015e 0x18bc36f879901d6 0x29c3828685021e)))) (q (q (q (w 0xe7432147058dbe 0x6ec079872c873b 0xcd42f7472d846a 0x1db60de81bb0d12) (w 0x3ac069c0d701a5 0x1df638282b3062e 0x13243be88a107ed 0x42438281130d0a)) (q (w 0x3aa3bec10f0c5e 0x1d8e18480a50ec6 0x1c143b180ab01a5 0x1d8c3be86428ec7) (w 0x13243a286548efb 0x1adc0ce8745899a 0x8d407982910aa6 0x1c1427480990c0e))) (q (q (w 0x1bec02687630c86 0x17bc0dd830900da 0x3ac087862f00c6 0x34c03687508f1f) (w 0x44c342877d0f1e 0x190c087862f0e0a 0x1d5c30347518ec6 0x34c32a861d013a)) (q (w 0x190c38280d9019a 0x223a8c7510ec6 0x1d443c7475785c6 0x15662ac82568ea3) (w 0x3cc34588b30501 0x16c2f784c50376 0x29c32186070012 0x45c05780ad0142))))) (q (q (q (q (w 0x18bc38287510b62 0xabc1fb4117821e 0x1c1620b84b28503 0x1c1a3a8c0d701d5) (w 0x1da41f64763855e 0x43c0de862e8ed3 0x454086875e8efb 0x1e6625e868e8f1f)) (q (w 0x11ea3cdc1bf0bd9 0x39c08b47af83ce 0x45c076872681cf 0x2bc32181130efa) (w 0x181c11a810f0c5e 0x1c9e05786430142 0xcf243bc0db01f5 0x12fc32048a18602))) (q (q (w 0x22ce05786429147 0x66a45dc5b708f5 0x79c10f48c58a66 0x23363ab87a6918f) (w 0x16942ad81bd1009 0x131c32a8155084e 0x181c16a80ed09d2 0x1a1c1eb81170142)) (q (w 0x29c00482e507c6 0xabc05780ad0e0e 0x1c9c34287a7021e 0x2016087862e8e4f) (w 0x1c9e05786430e4e 0xe2e1b4838b0d9d 0x1b9618f86e50ee5 0x1bac14e82df0639)))) (q (q (q (w 0x1b9637282af0552 0x150c3b9c2350445 0x44c1f588d18b2a 0x190c14f82af0d0a) (w 0x2843038805015e 0xf642a548d387f2 0x79c342826304aa 0x1a2c0aa870709ce)) (q (w 0xdac34383e3099e 0xb9422e835106da 0xc8418f839305aa 0x190c087824f11a6) (w 0x243728805015e 0x1c9c34480ad014e 0xf6446883e8849f 0x1a2c3b186850226))) (q (q (w 0x132c263868707c6 0x43c1fc824f0caa 0x181c40280af0c86 0x1c3a127c0ad0142) (w 0x66a2a5c22f0972 0xcd40aa85ef0376 0x12ec26386e70caa 0x201434383d90d16)) (q (w 0xcd439685ee91a3 0x44c46882e5063a 0x1b141f6872d900a 0x44c111853f0df2) (w 0x20041c98685053e 0x1b9414d880506da 0x1c9c34480a70012 0x284303824f0a96)))))) (q (q (q (q (q (w 0x234e0578643015a 0x12f434584850d1d 0xb5421348d58986 0x195414f81550642) (w 0x1a3c1ec84c107da 0x1a2c42c84850d0a 0x235e343880507c6 0x44c34282af07e9)) (q (w 0xf8a1fac8050212 0x20043b182e506a2 0x235c23b48d98f4e 0xe4c19f83510d16) (w 0xa6c46883ed053e 0x1be446984b10d1a 0x16dc29f87850d8a 0x152c1fa82230a76))) (q (q (w 0x23643428643049e 0x2b405380090dca 0x43c05787270d12 0x79c396875a91a3) (w 0x132c46a868b0caa 0x236434288d10986 0xfd4111853f0df2 0x152c46984b10d1a)) (q (w 0x2bc321810f049e 0x1b9414d80a10c0e 0x1a2405680a70012 0x1d40cd424f8e4e) (w 0x131c32a81550eea 0x129c25483f911ae 0x1e1428985c7016a 0x150429c86f90d8a)))) (q (q (q (w 0x13a408982230a7e 0x8e41ca880501da 0x45c37283990d1a 0x2bc32180a10c0e) (w 0x2419082e50d0e 0xcd42f780ad014e 0x1a24127838f063e 0xfe41fa40758e4e)) (q (w 0x150c2e482230952 0x55421385a50b3e 0xf5c1f184c70caa 0x1a1c03a86850ec6) (w 0xc8411c82d505ca 0xe641ca838f0d1a 0x43c27486e5049e 0x1a2440280af0c86))) (q (q (w 0x2405086070e4e 0x188a03ac0ad014e 0x183432d83c30702 0x284393811701da) (w 0x39c03a871d099a 0x95205ac3210552 0x9bc1ec81e70ed2 0x1a9c34e86a50ee2)) (q (w 0x1a2c24283c0849f 0x88c29d870b0d1e 0x1a5a1c0c4e90472 0x79c12a424f849e) (w 0x1a4434a826f02aa 0x15341f586310d32 0x88c29f853b0d8a 0x12d4258822f07f2))))) (q (q (q (q (w 0x8bc3b3424f849e 0xf640f383c1896a 0x187c31286210c4e 0xddc0878381049e) (w 0xa7c37583c30caa 0xf64287824e8703 0x183c309860b0bf6 0x2d41c086090c02)) (q (w 0x29c05688cd0142 0x1314266810f0992 0xe3c14f83bd097e 0xc0414e83770786) (w 0x1c7419082a9063a 0x1d7a05ac0e700ea 0x6e4028808503c2 0x6843a98255036a))) (q (q (w 0x1654299850d0336 0xf6413785eb07da 0x193c30a833502aa 0x1914323863d0c96) (w 0x233405a862b0c92 0x131405780a7015a 0xc741e18021053e 0x1c9c26484cd097e)) (q (w 0x1d4073871d021e 0x18e205ac3210552 0xf640f388b70782 0x17f431986370c76) (w 0x6d608786850226 0x6d431681130cad 0xa741bb80b50c86 0x29c05688cd0142)))) (q (q (q (w 0x133408784c9015e 0xaa414f84bf098a 0xc741808321071e 0x2407380750e3a) (w 0x2b43ab80a7015a 0x67a03ac075014e 0x9ac3c140b580a6 0x1a3c08b80ed03ce)) (q (w 0x1954262868b097e 0x284303875d099a 0x1d603a80af0c86 0x5e00a801707ed) (w 0x1d2073c1bb1085 0xfda03ac11701d2 0x1c059410f8036 0x1cc43b41b58006))) (q (q (w 0x144428a8059018a 0x16627e8001013e 0x1ce03a88cb0dbd 0x79c0dcc4c50d15) (w 0x1d43a286de849f 0x93c12a4381900a 0x151403a86df0702 0x3b43be828f0aa6)) (q (w 0x190c08b84e900e6 0x2c0428058849f 0x9540cd82590046 0x1b7c1d286fd033a) (w 0x1adc127880500ea 0x1df414785530a8a 0x13a4039811701da 0x954084888680b3))))))) (q (q (q (q (q (q (w 0x1ce299850d0336 0x93e11680ab119d 0x1d436f874500b1 0x1d436f88b1100a) (w 0x44c34240598d12 0x1b9c164831e8703 0x9ac32a43c18662 0x1b7c25f868f099a)) (q (w 0x10241f943f580ea 0x44c3878685094f 0x16411282210212 0x141c26284c907c6) (w 0x19541fa82550a92 0x1b7c4028745099a 0xdcc1d144fd80ea 0x102441d84b30972))) (q (q (w 0x27c02c80750b62 0xc8419882ba8a1f 0x29400482e3063a 0x45c28780e90156) (w 0x13241f185b100b2 0x3a603a86df098a 0x133432a81e709f9 0x1d436f84c50d16)) (q (w 0x428a80c489fb 0x1d94027805101b6 0x27c1d285ef01f6 0x1a3c3b784fd0c86) (w 0x151412a81eb097e 0x45c076828d0aa6 0x20143a283f509d2 0x131434584cd0caa)))) (q (q (q (w 0x1d5a000c0750dbe 0xcd418e80ab014a 0x16c402c800100c6 0x13f432180750dbe) (w 0x8fc074868c8003 0x27c3038001045e 0x12ca000c4fd0c86 0x9b412a404f86e6)) (q (w 0x12f41f1405183ba 0x1d63a4844080b3 0xaea062c2fb05d5 0xb1c15d40e98592) (w 0xb1e1ec8478822f 0xc421fac41308c9 0xcac22d44418546 0x13a629781a0898b))) (q (q (w 0x1c121c0c3810c85 0x13dc35144fd8206 0x14460de84568a1f 0x9ac289c79509d5) (w 0x56c28085288a2b 0x6a4018880e82b7 0x131c0fd45298356 0xc0c22641fb84c2)) (q (w 0x14e6233846b0a5f 0x1942a0c06b0011 0x6b40b085408a93 0xada2a0c1cb0352) (w 0x4f40d442b7904e 0xa7c1fb454b8286 0x16c622288b48b2b 0xc322fec43f08cd))))) (q (q (q (q (w 0x23c0fd460b85b2 0xf64322460f84c2 0x5c09381ac8c4b 0x18b61f183f28c57) (w 0x1ffa318c4cb098e 0x18ce25984b505a2 0xdcc14c87ff0971 0xcea31bc633093e)) (q (w 0x68c11646398536 0x6b401981708c77 0x50c09e81010a96 0x1a561fd84568a97) (w 0x1a961c187090619 0x21d236fc40908cd 0x84425946e5882a 0xec2375c49709ce))) (q (q (w 0xce414e43b185b2 0x207400282b88dfb 0x10cc22a42b986b6 0x3f40f6445589de) (w 0x140429185370232 0x95412c800b010a 0x1adc2a2819b033a 0x3f60aa828b0aa6)) (q (w 0x15140ce802304b1 0xa2c07e85530d6e 0x554211402382aa 0x7b620883f281fb) (w 0x4741f981450359 0xaec17d85e48a47 0x9f427345378fda 0x1b1c2f046b79032)))) (q (q (q (w 0xd1c2b946c787b2 0x1c16167841a8ae7 0x1a3438ec3970c0d 0xb3c45c84168e4f) (w 0x1cb63938672859f 0x15723a2c20f0459 0x6a23a9c3930592 0x23c0fe475b8066)) (q (w 0x1a4284408f845a 0x1d6e3ad81ac8a13 0x14e4259837300e9 0x5040d640758972) (w 0xb3c18f475d828a 0xa5c1e042cf81d2 0xa5c17586ac8783 0x1d9620a85388ebf))) (q (q (w 0xb261c982c90971 0x1cb23a1c0650e85 0x223b3c3950972 0x1dbe04c8769813a) (w 0x1b422c2c18d0b09 0xbc02446d1871a 0x1c7638e86728093 0x1e923b8c4f11085)) (q (w 0xcc41fa477589de 0x153e276854e8efb 0x207a3c1c4ef0f41 0xf4c2d6479587a2) (w 0x1e86166882c8b5b 0x20a23d2c3d31055 0x13b444c47ff859a 0xb261cd82c8900b)))))) (q (q (q (q (q (w 0xf3a2f1c3d30bc5 0xc28443cf8006 0xed627b83b48a13 0x1f423b2c1010ec9) (w 0xf4c2c047d189da 0x1a961ea86a48b03 0x2212404c3d51011 0xe6c432480f87a2)) (q (w 0x39e27880e6903f 0x7fa3eac3d30fa9 0x13c440a41ff80e2 0x14562788514902b) (w 0x20422b9c3d10ae5 0x13dc2ab481187aa 0xb3e3c482ce8aaf 0x1fda225c1870895))) (q (q (w 0xfa235ac6b507be 0xfbc07247f787b2 0x61c0b84829803a 0x20b6216803b1057) (w 0x20ae0d4875b1055 0xfaa421c2970899 0x4240d648658546 0x140954875809a)) (q (w 0x46c3a3487783fa 0x210c20c4885824a 0x210e3af82ba8833 0xec27d488783fe) (w 0x10be21783e29133 0x106e1f988270835 0x22202c8250809 0x12ca458c24f0246)))) (q (q (q (w 0xcac33248b5842e 0xadc1fb432b8bde 0xc17284fa856f 0x19dc3ca8672916f) (w 0x109a465c68b1173 0x124c24048cd85b2 0x58e0b181a88927 0x64200fc2d3003d)) (q (w 0x5e42904047808e 0x148613a878285a7 0xf8a468c1d10355 0x7bc24f48d38996) (w 0x106429c449f83f2 0x2356092822c8833 0x174e27685d30a9d 0x88246bc88f0971))) (q (q (w 0x90c08348d983ce 0x44c31f48db8482 0x7c411648dd8cce 0x3f42dc847883e3) (w 0x149a2dcc1e707b2 0xf6433c48df8812 0x199416c867691c3 0x3f43c6821e91c7)) (q (w 0x1e360f383d90226 0x101c17883630b2d 0x11f423c82bf026e 0x66c1f483ed084e) (w 0x1be41ec81550f1a 0x16dc29f87850d8a 0x44c0f3821f0a76 0x24096875a8a77))))) (q (q (q (q (w 0x11e0b980468a7f 0x5ce31e81550c8d 0x44c0cd852d118d 0x1954343868502aa) (w 0xc3a296c68b0c86 0x13aa298c19d0a62 0xcd42354597918a 0x231627785e08f1b)) (q (w 0x67c0cd80250309 0x6160de828e804b 0x1caa472c1e50449 0x1eba473c6f5092e) (w 0xb6434847af868e 0x23a6188830f0546 0x1b8432381130d21 0x161c34f48eb833e))) (q (q (w 0x173611b85cc91db 0x2342127c75b049d 0x13c426d48d180c2 0x23c600086ba91df) (w 0x170a479c5430dc5 0x826104848910c6 0x1fea47ac46f011d 0x2c08c47fb824e)) (q (w 0x106a08cc19b033a 0x215a47bc3f30eba 0x147408c48f98196 0x184075411989fe) (w 0x23ee0b581aa8a3b 0x6aa47ec7850845 0x5c15b48ff80d2 0x1f3606487cc802f)))) (q (q (q (w 0xc72449c2e31125 0x12ca480c05f05c6 0x4740f649038812 0x10e628b843883db) (w 0x145e36f81870a71 0x241621988fd1189 0x73c483c1cb020d 0x242e2a188c69213)) (q (w 0x229c001801d03fd 0x71c262401d835e 0x24364788552898b 0x9ac278890f851a) (w 0x244e00a80e49223 0x13aa1b1c3630915 0x243414844eb8002 0x1b7248bc1b1122b))) (q (q (w 0x79c2a346dd8002 0x1ab4450831c8a8f 0x5242fe854a9143 0x24660de88148bfb) (w 0x89248dc1130445 0xafc203491d83ce 0x144a48fc3e907da 0x110c14e451382aa)) (q (w 0x248e24a88709243 0xd8e23c836308f9 0x141428d85c307b6 0x10fc234492589fe) (w 0xf7e1ef82b6924f 0x11a42358447106d 0xcde19b86fc888f 0x1b442404447888e))))))))) (q (q (q (q (q (q (q (q (w 0x1bf60aa82548da3 0x80a40ac0011029 0x80e12c8255010a 0x17f2127c125049d) (w 0xf6423e45fd839e 0x1d6c0b881a89253 0xef413184e69257 0x24be25d83e2925b)) (q (w 0x125c20b82d10969 0x5243fa4931908a 0x1fd640d843c8293 0x11aa40dc2f10879) (w 0xc6a205c40b0672 0x1674213493385aa 0x247a49ac3d90bba 0x1e2a49bc5050b32))) (q (q (w 0x46c047478b85b2 0x1d603a84669273 0x1dfa49dc2370c29 0x6b4317493d8376) (w 0x250601680e2927f 0x1b7a4a1c2a30eed 0x6ba0c7c18f0312 0x224425c494580de)) (q (w 0xdde1bb849e9123 0x1aee35d85530499 0xcd420a81d508d5 0x57c0e481aa928f) (w 0x184444a85fe9293 0x22560de85d88bff 0x149a2edc1130bb5 0x754083494b8276)))) (q (q (q (w 0xa8c363494d83a6 0x8dc2f5494f8226 0xa3c14681bb0bee 0xec21682e88bef) (w 0x188c13a86a285d3 0x188e27c85a6885b 0x23a351c22f0971 0x102425c41218242)) (q (w 0xa3436d842c92a3 0x14d6160853492a7 0x219244ac4f71129 0x1e7425c48658226) (w 0x24ee49d86268f3b 0x255631f82370cd9 0x11f24abc1551199 0x14024acc1e7068e))) (q (q (w 0x41a4adc0c10186 0x44c3fb495d8302 0x19740aa869c92bf 0x196c0aa869a92c3) (w 0x1e6e3cd865a92c7 0xe8a444c2411111 0xfc03f49658932 0x33e06783ba92cf)) (q (w 0x25a632f81550d3d 0x200441788930ded 0x216443f86c90e0a 0x482364c41b055e) (w 0x103429c41218206 0x6c1c787ce8def 0x1fbc43b808e8f9f 0x21fe064871290ef))))) (q (q (q (q (w 0x7a3a8c05b0ea1 0x12ec43c401f8296 0x11061ea84408297 0x1312305c3d30c15) (w 0x3dc3e644c589ee 0x1b6e27b86da8f9b 0x23a234ac4f30d29 0xf544a743d187a2)) (q (w 0x14fe080853e87ab 0x211a1d8c3d30761 0x13d449e43d3859a 0x173627a85cc908f) (w 0x111a2e7c4ef0b9d 0xa6431c444783a6 0x21e60c381068c73 0x1a1a449c0bf0c41))) (q (q (w 0x6fc2f948e98866 0x220dfc15512c6 0xda41dd493d8f9a 0x1a3c3a685d2929f) (w 0x19e24b5c68d0d16 0x2fc33c496d8546 0x7dc004496f8c3e 0x106e092841a83ef)) (q (w 0x22da20cc4190e8d 0x504495497180d2 0x24e24b9c5390832 0x50436449398206) (w 0x1fba0a0c8590502 0x46c3ad46c9900e 0x17602e88fa900f 0x66a2abc23f0aad)))) (q (q (q (w 0x17c4354859837a 0x23ee057867290d7 0x12a1bdc37b01c5 0xec433404b865a) (w 0x24a61a3892890cf 0xc62403c1cf100d 0xc427d497590e2 0xcd443549778072)) (q (w 0x25e61ec88cc90d7 0x22a2480c3351201 0x185a037c12300de 0xc7a091c26b04ea) (w 0x7cc249497b806a 0x25f604b80e28927 0x259a4bfc4df0961 0x524090496783a6))) (q (q (w 0x52607885e68243 0x179e07780f30bd1 0xbaa0a4c1490bf5 0x131432445e98006) (w 0x20f2262c63f0bd6 0x4ec3b249818812 0x237c20483f31307 0x261e3f384e6930b)) (q (w 0x5224c4c167114d 0x3bc30b41498bce 0x13bc35045e78c02 0x28412444ed89da) (w 0x181c07985ee9317 0x408984e8931b 0x213620a884c89d3 0x16d2474c8e90d11)))))) (q (q (q (q (q (w 0x74420545b584d2 0x263e0de828a8817 0x17624c8c5ff0521 0x44c2f545d98002) (w 0x40437b49938be2 0xad409383f68def 0x23a6474868e856b 0x177a287c4f10a1d)) (q (w 0x42e645df8002 0x163e000858e8b9b 0x2c44cac0a90011 0xe0e00083828163) (w 0xe1a1d6c0010759 0x41c443878002 0xe1600083848713 0xc3a1d9c0010765))) (q (q (w 0x4188430f8002 0xc36000830c8623 0x1ce2189c0010625 0x43e847398002) (w 0x1b0e00086c28fa3 0x1ae22eec0010bb9 0x42f046b98002 0x16ee00085ba8bc3)) (q (w 0x14523f4c0010fd1 0x417f45158002 0x1156000845485ff 0x2122363c0010d8d) (w 0x429848498002 0x174e00085d28a63 0x2412462c0011189 0x428949058002)))) (q (q (q (w 0x173e00085ce8a27 0x24d248cc0011231 0x42cb49358002 0x176e00085da8b2f) (w 0x22522eac0010ba9 0x42a348958002 0x25ae000896a8a8f 0x1aea35ec0010d79)) (q (w 0x436946bb8002 0x102422288d68003 0x18ba369c6df1206 0x15e41c348d78356) (w 0x1fb400180c4932f 0x5409640c58a6e 0x6a448981aa8a6f 0xb641e886749227))) (q (q (w 0x19c4432864087a3 0x85412446758cf2 0xb640aa853090cb 0x132c4c186308a63) (w 0x1d1425a46318812 0x104c36549838482 0x762365c4b9096a 0x50c49c407980f2)) (q (w 0x9043a289029333 0x66e099819a8e8b 0x1ff2456c4451159 0x6343ef499b892a) (w 0x4e4202418d9006 0x4660cd8118933b 0xa2a0cdc0650595 0x1c2c2ee42cb921a))))) (q (q (q (q (w 0x267e0aa87e8921b 0xa724d0c2750309 0xfcc41d813d009e 0x15fc1d9404f8822) (w 0x12c01e457f88fa 0x15c41c3404b863a 0x110438487a49347 0x1c2609283f68883)) (q (w 0x163a4d2c07b0679 0xd1c1d9458f868e 0x26a61ec8808934f 0x56a311c6230879) (w 0x21410282a50f1e 0xfa43ec802902f6 0x108423b847d07ce 0x16dc2e583b3119a))) (q (q (w 0x159c2b4857d0b3a 0x1bd2042c2d907b2 0xb7c01e415b89be 0x29c00486fb0f52) (w 0xa7408381810316 0x104c20a88e70562 0xc2425c84b510e2 0x12c4473810682f7)) (q (w 0x1df42098205888a 0x9a430e45698dea 0x1c445442898512 0x12f4096857d8a12) (w 0x1ac408384c10482 0x15a414e886f0562 0x5ec43886f50286 0x2bc29649ab8e56)))) (q (q (q (w 0x72c260862f097a 0x21bc11781b11356 0x1bd40a18569053a 0x1bd425d872b02f6) (w 0x11a4209892082f7 0x1cac438817b08d6 0x13dc344417b8dea 0x1bd20bdc17b10df)) (q (w 0x139437a4921897a 0x2dc044809489cb 0x1db4296409586fa 0x924051853f0c5e) (w 0xd4c0578107045e 0x9ec0c484e5012a 0x41c22286b7115a 0x12d41e682990422))) (q (q (w 0x266c49084bb092a 0x1bd40bd886f0e56 0x1a2c29d8642812b 0x18bc051c6850d0e) (w 0x24096875b016f 0x41c15886550482 0x111422f845d0982 0x113c1a9836b09ce)) (q (w 0x8bc1e684b10942 0x248425d8495096a 0x1bd4437872b1336 0xf642c888d886a7) (w 0x1a14343868b0c86 0x14b6260865489cb 0x12c41fc86f509ca 0xa7c05784b5045e))))))) (q (q (q (q (q (q (w 0x12ec04a83530726 0x1cac24a899b1242 0x25637a817b10de 0x22aa0bdc8ad03ad) (w 0xe3c18c44e5871e 0x75c45684e705f6 0x1194255841509ca 0x20e4438844308d2)) (q (w 0x25443783990dea 0xbee26086f4812b 0x12c204ac0950e55 0x13962318871092a) (w 0x14ee43384c102e1 0x1bd20c0c1810dea 0x1cac0c0886f09ca 0x2fc28582fe8303))) (q (q (w 0x1a2c30e834704d2 0xbec25d865505ff 0x13961de86f5029a 0x5c400180691131) (w 0x2064272450b82da 0x19dc04a86730662 0x139a272c86f0dea 0x142a29fc4450306)) (q (w 0x266c272853f0982 0x1bd44378871092a 0x1fb2272c72b012a 0x219c221841305d6) (w 0x21bc3ef846908d6 0x25437a818109ca 0x12c20c0c9210e56 0x1bb414444e588c6)))) (q (q (q (w 0x18bc0aa876d04b2 0x187407880bf0e2e 0x84408386b70bde 0x105432a84b5045e) (w 0x19dc0c0846705f6 0xcb414e849509ca 0x1a1c39583310dea 0xa7424a87e704c6)) (q (w 0x1bd43958331065a 0x20640aa82fe8513 0x12ec2738655077a 0xa7424a87e705f6) (w 0x1a1c19886f5065a 0x139414487170c5e 0x19dc04a86730302 0xcc4196829d092a))) (q (q (w 0x1bd425e86f50e56 0x110c209880c8303 0x249c23487df08d6 0x22b410881068513) (w 0x12f406242ff8dea 0x102422f84ad09ce 0x1192062c2890826 0x25417f80c5040a)) (q (w 0x1cac0c086e50dea 0x108c1ec868a840b 0x195434381550d0a 0x139622f84b8895b) (w 0x8cc11887f50b71 0x21dc051868b0c86 0x41c0ba81cb0c5e 0x12d432a8483092e))))) (q (q (q (q (w 0xbb434386850982 0x105440584bd05d6 0x1df440184650fda 0xa24102871b09ca) (w 0x1bd4268844f0302 0x21bc39584a1012a 0x60625f86f482eb 0x8bc32a854b016d)) (q (w 0x5d60c08174816f 0x81639586e505fd 0x1bd443781810ffd 0x69431644e582ea) (w 0xdcc48186b10976 0x200c0c68443053a 0xc741448409097a 0x139439581810fda))) (q (q (w 0x69637a809502ea 0x1646204892f07e1 0x190a2dcc4bb0de9 0x13041208655118e) (w 0x139a316c22f0dea 0x18b40838445031e 0x203c084857b0a86 0xf8c345804f07e6)) (q (w 0x240c2c8829f0b72 0x25433983950812 0x12f41b881810cee 0x21c41b986f5065a) (w 0x8d4321404f82ea 0x18bc43b85918146 0x119c25786070e2e 0x139c17d81890caa)))) (q (q (q (w 0x41408084450a7e 0xdcc250844f0dea 0x1fbc2c8462d82ea 0x142c30387170c5e) (w 0x139c17d820d0caa 0x105422e8463020e 0x128422786f50966 0x50c271846688bb)) (q (w 0x164637a8211020e 0x41c00a82410259 0x1bd42fe882b0356 0x18bc46d80a2802b) (w 0x130432a850b002a 0x12bc2c884e708c2 0x113c316845d045e 0xe8425e83710942))) (q (q (w 0x13c4388373065a 0x1bd404a8175034a 0x21bc37a84bb0e56 0x10540bd84e6802b) (w 0x110c14484650956 0x5d404a86f5065a 0x6c08b417b8302 0x15d43ca41a59156)) (q (w 0x1174257859088c3 0x167c210843109ce 0x1a2c31683d908c2 0x1b341b9839f0976) (w 0x1cac16a83950dea 0x19dc04a867310de 0x543d686850302 0x248434384e502ea)))))) (q (q (q (q (q (w 0xbac0d2817a88bb 0x1eb4490845d1016 0x5d404a872b10de 0x25600a818109ca) (w 0x81407180fb01d5 0xe41b983751206 0xbac14e83a1006a 0x6343d684430092)) (q (w 0x21bc02784bd1006 0x13940ba86f50e56 0x5604a80150302 0xd633d86fd1125) (w 0x12600a833510dd 0x12d4120822f0145 0x195408384a11006 0x74c0e8862f0e56))) (q (q (w 0x137c2348465028a 0x12f4260801509c2 0x113c02486f50976 0x814273404f90de) (w 0x74c08388e7096a 0x1cac4a386f508d2 0x21bc00a8049009e 0x84c1a9837c812b)) (q (w 0xa7425884b5018a 0x110c27184dd020e 0x251c2b48095088a 0x12fc00a804f0e56) (w 0x13e43780490dea 0x211429387850959 0x74422f85770c5e 0xa7c3398289101e)))) (q (q (q (w 0x110c08385e51072 0x1242608431088a 0x13c1ca84bd07c6 0x12ec34584bf0cee) (w 0x5439589470dea 0x17a442d409590de 0x5d62f28839022e 0xf9c026829f0d9d)) (q (w 0x167c29985cb11d6 0x1dc18e417b8b4a 0x5ec21382d5060e 0x8343f781750536) (w 0x18bc27383d902aa 0x12ac2578685020e 0x6c40e981d107f2 0x25423484651006))) (q (q (w 0x1954343868b128e 0x12f426080150e56 0x12437a84bb097e 0x220203bc04f10de) (w 0x13c3ff80770f5a 0x5402484bf10de 0x12633280158dea 0x1e9421888170aed)) (q (w 0x13e1ec82a31022 0xd842b083290bdd 0xd8c12983b10766 0x72c29281070402) (w 0x10f431785a903a2 0x182c466815302aa 0x15b42c1859d0b6e 0x13441f385930b1a))))) (q (q (q (q (w 0x113c39584a10dea 0xf6402482d910de 0xd2c0f5857e80ef 0x5640a98622812b) (w 0x96449683b082eb 0x168c286858302f7 0x2540ba88cd0b4a 0x11da0d2c2d909a2)) (q (w 0x167c2c0875506ce 0x5d42af88cd0686 0x69406180c109f2 0x134403b82a1054a) (w 0x124437844f0dea 0xd9c3c9417587b2 0x167c3aa83a910c2 0x5640bd41a58842))) (q (q (w 0x30404a40c38186 0xecc0d283ac812b 0x140c2e185650686 0x3c15080c3012a) (w 0x172c2c183e907ce 0x16942cf85a30a1a 0x12ac20a81750842 0x110c234846507f2)) (q (w 0x13c339883905da 0xe5437a84d107b2 0xb6439584a110de 0x12ec345400f8092) (w 0x1bd433b800f009f 0x1bd43428687097e 0x1bd429686f5097a 0x20e4497883c801f)))) (q (q (q (w 0x102440186ef0886 0x1cac00a86f5001e 0x14c2f7400f90de 0x14c433b40958092) (w 0x1bd425e84bf0d0e 0xbec32a80c18092 0x30e00781b10646 0x1a1434584410ced)) (q (w 0x1bd436f84bb097e 0xc8c024886f0e56 0x16743c5852c82b3 0x19dc16c830f0ace) (w 0x12f434383230092 0x19cc0ac84310dea 0x30c39583370732 0x12fc007886f072a))) (q (q (w 0x12ac37441598dea 0x222c213417589ce 0xf6416c8155061e 0x1bd432a84bd0d0e) (w 0x60433b84c10092 0xc0c34586df0d0a 0x30c0ac833b0976 0x21bc39580150dea)) (q (w 0x30e00782cd0646 0xa7c151888d0d09 0x12ec34583470d4a 0xe643398323072a) (w 0x12fc33b82d90e56 0x3c25e8687066e 0x566024886f0dea 0x12f40ac85b907c5)))))))) (q (q (q (q (q (q (q (w 0x1bd4061809502b3 0x5660ac86f48187 0x1b7c0f686eb120d 0x21bc39586f50812) (w 0x73c375810682f7 0x1cac37a84630396 0x14f41f441a590de 0x6a40268109061e)) (q (w 0x83629f8787040b 0x1d6a102c2050355 0x5340b888cd115e 0x19dc16c820d040a) (w 0xbec34384bf07b2 0x119c1fc84ab097a 0x5ec34281a502ea 0x12ec181868b00b2))) (q (q (w 0x30c31781590676 0x3c1918371059a 0x1bd4395886f0092 0x21d4187400f802a) (w 0x168c2e5856d07d2 0xb641ec88cd0b3e 0x1640a6820480b3 0x156202cc2d907b2)) (q (w 0x137425840c383ce 0x5d63a984b082b3 0x5ec42942058ffa 0x137c411855d0812) (w 0x5437a820509ba 0x2bc395800f0726 0x1bd425e867307c6 0xd1c237833f10de)))) (q (q (q (w 0x83629686f482f7 0x3c00a815b0409 0x94e02786f482b7 0x60433b417b82f6) (w 0x3c4bf417b82f6 0x252150c6f50e56 0x1a1c24a8531066e 0x130425e84b10caa)) (q (w 0xc8c0d881a50c5e 0x1bd4150846508ce 0x19dc395886f001e 0xae41aa42a18302) (w 0x19cc05780a28573 0x118c02c85ad0c5e 0x139c11782ff0646 0xae414d84950d96))) (q (q (w 0x12f432a8687010a 0x113c00780150982 0x60433b84a102f6 0x1a1420a841307f2) (w 0x1a2c43782a10812 0x16637a872b0976 0x1641b584bb0571 0x1bd415084130812)) (q (w 0x1cac437800f002a 0xa944ad40598302 0x160c2e083e70766 0x167c2d1848b0b96) (w 0x1a2c1ec84210f26 0x80426086550b72 0xa74083868506be 0xfe420984150812))))) (q (q (q (q (w 0x128443786f509a2 0x28e34382d90e56 0xb641ec87bd0f25 0x1cac00787290d16) (w 0xab41aa42a18dea 0x1a144cd83f1053a 0x28c39483e30542 0x1114221843f0d0e)) (q (w 0x3c37a80590862 0x19dc395817b10de 0x13743fe40598302 0x1a1c298820c8147) (w 0x2540d883230cee 0x50c08381cb0c5e 0x1ff424b84090972 0x28c40183370dbe))) (q (q (w 0x1bd4395899b0302 0x1bd425e886f001e 0x1dc3e9858c8147 0xa8c40482f307ce) (w 0x1d4c04286730b5a 0x1194234865507f2 0x3c00a86f50982 0xf6433b82d902f6)) (q (w 0x28c34289210d0e 0x21bc0c0805904a6 0x2142d6867280ef 0x3c00a83f90ea6) (w 0x25406040858d0a 0x41c24a862f088e 0x1bac25881b1034a 0x130432a808508ce)))) (q (q (q (w 0x1cac437800f0dea 0x19dc0bd80770646 0x94c05189210d0e 0x12e203bc18100b2) (w 0x3c37a84c1016e 0x1054426872b0942 0x2484227800f00ee 0x1cac129846f0146)) (q (w 0x1e8c4d4407790de 0x56c2dd86730906 0xb641ec8077077a 0x5ec00789210d0e) (w 0x94c05186850cee 0x21bc0c0872b00b2 0xa8c102867280ef 0x120c2cf85cb07ce))) (q (q (w 0xa843c9842107f2 0x10fc34382d907b2 0x28c34280770862 0x60433b805904a6) (w 0x3c00a86f50e56 0x11aa007c17b10de 0x213c1f140158826 0x16620a87290fe6)) (q (w 0x111435b8495088d 0x3e007804880ef 0x1994438818d020d 0x1ff44cd8059092e) (w 0x2160ac84648093 0x21420a8445020d 0x21420a8106812b 0x12544c584b48147)))))) (q (q (q (q (q (w 0x202c16f80af053a 0x10540048067063a 0x31205bc0850826 0x130425f808f0152) (w 0x23e23487e50976 0x23ac32b85db0c79 0xc7c05380e88183 0x178437c80c1009a)) (q (w 0x72c05b808f0c5e 0x28c45684bd010a 0x3c04a84690362 0xf64325408f8982) (w 0x191c1f583e70226 0x1daa05bc3eb0226 0x178437c80c1009a 0x6c4007862f0982))) (q (q (w 0x23c23484bd0396 0x1b22060c0950146 0x72c45684bf018a 0x7f20acc4690562) (w 0x1406081590982 0x25405184bb011e 0x1f6c2f2408f810a 0x84c25f84e10512)) (q (w 0x104c221829d08be 0x23c24b84b5087e 0x3c48a4095810a 0xa7c2e580b68147) (w 0x18c18f85df0d0a 0x12f42be81d70c5e 0xac4096809508d2 0x10541fc800f018a)))) (q (q (q (w 0x84425f8241020a 0x2140478497096a 0xe22042c4bb0982 0x124042408f868e) (w 0x19542e2861c810b 0x3c4784095801e 0x206424a8986816f 0x243a060c33110e2)) (q (w 0x56613180c5801e 0x6d20adc00f0519 0xc4bb80eb0172 0x240bdc0670142) (w 0x8441248099013a 0x11c0bd82488303 0x91c4c64047820a 0x30404a8047020e))) (q (q (w 0xf34231822f0302 0x154c3f384b1096a 0x3c0c988f11246 0x130425e832d066a) (w 0x20a40018758808f 0x12c423181ad01ca 0x11c31780711246 0x13ea023c4bf097a)) (q (w 0x3aa060c2eb015e 0x1adc05780fb12ee 0x213405580c1020e 0x30625a82450482) (w 0x304033806d0e65 0x12f41968331066a 0x248c02387e7097e 0x1982023c049010a))))) (q (q (q (q (w 0x16d2042c347015e 0x3bc260865111e2 0x91435b86030c32 0x12c425a8413045e) (w 0x21344448107088a 0xf6404288488183 0x12f425f86690cc6 0x304241848d0cd6)) (q (w 0x1240238667001e 0xcfc1028660810b 0x11e423e89590906 0x79c1ec85df0eaa) (w 0x194433486630cd6 0x130425e84bf0976 0x11c042863f0cce 0xfc2023c00f0092))) (q (q (w 0x1772024c7f9058a 0x3c35c4085801e 0x39600786dc8183 0x15e41c4417b83ce) (w 0x69648684d68303 0x3020ebc00f1091 0x6f448a41fd8af2 0x8361e8830e840b)) (q (w 0x1762122c8bb0bb9 0x15ac2f04253801e 0xa863e385e08513 0x22d2152c40d08d5) (w 0x219425c42ad8422 0x1e142f042b18962 0x10cc27781a4858b 0x6ac29b81a8834b)))) (q (q (q (w 0x27438c80ea85f7 0xc1e00785da85ff 0x2512102c4f70409 0x87448f430f824e) (w 0x6c41fc86b28653 0x2542198c46908ca 0xa8219dc903111e 0x3c27542a185b2)) (q (w 0x9e413b81068687 0xd2e48684da84ef 0x67c0d081bf0f35 0xd4e14485ac837f) (w 0xc9619383250ac9 0xc9e05f82690ba9 0x1ae21aac26904a5 0x177a1afc2a3132e))) (q (q (w 0x9ac1a5436b801e 0x172c1ca879c8697 0xa8c1ec85df06be 0x1a7c1df862086eb) (w 0xb1616284268753 0x10e21d8c2370cb9 0x3c16242f785ee 0xf460078512879b)) (q (w 0x1d1a1f5c2750c39 0x1fa221cc101088a 0xb3419e443f83ce 0x105e1688416867b) (w 0x1222220c00f0b2d 0x9ac1a584d706ce 0x198222ec8f10ba2 0x19ac33486671252))))))) (q (q (q (q (q (q (w 0x3c1af44618cc6 0x12263a0868486bf 0x7da245c1bd0ee9 0xa8c047448d8156) (w 0x19fc163867a811f 0xddc1bd849e858f 0x177c2ba88ca86ef 0x3c05784cd06f7)) (q (w 0x11ea256c39503f2 0x1a1c34583750e6a 0x177c3aa84610ce6 0x133424181db001e) (w 0x154426584ad096a 0x2244001833b01d2 0x2bc0f7822703f2 0xcee04f80fb091a))) (q (q (w 0x10e13c804306ed 0xf419a84cd05cd 0x253402d803f00fe 0xc04f801f01aa) (w 0xcec0f7810702ca 0x12d424f829b0086 0x105408384cb095a 0x89c0f781f91122)) (q (w 0x7e260848d01aa 0x1cf2021c00f06f5 0x2bc021407f80ce 0x23a4288404383f2) (w 0x13040f7c00f0d12 0xfe400788f10b5e 0x7c11383950972 0x30200fc62f0086)))) (q (q (q (w 0xfe40f74043932e 0x59c03281ae83df 0x7e246822b003e 0x7e623d8347058d) (w 0x7e26684cb003d 0x21f425a836d06b5 0xb1e1958688844f 0x1c04481839f0491)) (q (w 0x4040828447091e 0xb9e160899c8493 0xcae12084911205 0x7cc24886d11095) (w 0xdcc3a483a28677 0x1bca1adc90312a2 0x5ac3984373811a 0x1c4057879112e2))) (q (q (w 0xdde001897686eb 0xdee01b873112ed 0x24aa08bc38f022d 0xc7a08dc1070236) (w 0x17ba17cc32105f2 0x3c165439f8d76 0x8b600f822c8597 0x8b2223c41508d5)) (q (w 0x258a235c11f0486 0x13c4420447b837a 0x61627b8184891b 0x26820cdc1610335) (w 0x1304318449f89ee 0x12be40587ec895b 0x221a018c03106f5 0x13cc000437b80e2))))) (q (q (q (q (w 0xcc627a83308003 0x45a147c00f051d 0x41436941178036 0xd2e278834a8977) (w 0x24c2018c0030061 0x92429744db8482 0x18ba124c6df0fbe 0xa4436d81b10e2e)) (q (w 0x1ab4441831c89cb 0xc444b6867089df 0x1aa405a420d841a 0x105c25940b58bde) (w 0x105e0dd85ee8623 0x9142db81f90e69 0x4a409d86f683f3 0x13c611c86c28967))) (q (q (w 0x199434388e90541 0x18f2279c50f0cee 0x8dc35043b18762 0x8dc24644f58c92) (w 0x185c13a865e89ef 0x3c21f45038e6e 0x143e05d86f2887f 0x144630e80f10bdd)) (q (w 0x1762223c1cf088d 0x5dc0ae45258bea 0x57612b82550052 0xaa4438897b0f65) (w 0x6ae12e81aa82ef 0x1e52296c127035d 0x13843f0452f83fa 0x3c4c8453188ca)))) (q (q (q (w 0x191c3bf869c8a6f 0x14fe00787d48a7b 0x17822acc00f0b1d 0x159e362855f801e) (w 0x18122b4c1550ba9 0x61427a4577846a 0xfda146c00f051a 0x11bc355457d885e)) (q (w 0x4e409983e88aff 0x1b7c18187de8267 0xa7443880148b03 0x154c10e8586802b) (w 0x55447885130b2e 0x3bc30e451384d6 0xf6432b40ef8c0e 0x1894323458d8cb2))) (q (q (w 0x76038801c8b1f 0xa222c8c1550db1 0x172c4a14593801e 0xc4c27485df083e) (w 0x237a144c2a30512 0x4ee25386df0276 0x167e07687e30a21 0x1a243438489117d)) (q (w 0x1a6413a861e8b47 0x7e60fc85dc8b4b 0x181a2dac5f51229 0x6411645578aae) (w 0x16ee26388d28b73 0x195434489190d1d 0x17562bc83848b83 0x1c0a037c00300dd)))))) (q (q (q (q (q (w 0x1a44c445d98e3a 0x219c01e45db8006 0x17c3d482df0082 0x177e08187b48083) (w 0xada2f4c7cd1181 0x10bc2be85f58036 0x4942fa8708885f 0x60c0c789128afb)) (q (w 0x11762e1845c8beb 0x108c28a886308e6 0x23143c2843300a2 0x9ac0d284eb0a1a) (w 0x1176431845c8bfb 0x17f4239853508ad 0x1d2c02884230a2a 0x13ac28688c50f0a))) (q (q (w 0xbcc13581a506ce 0x1eda29ac4330696 0x8cc17985350582 0x1d2c2c385cf08ae) (w 0xd9c275855b118a 0x10cc1a5826b034a 0x19b40a086728583 0x107c238830d0706)) (q (w 0x50623785790ada 0xe9c04383870699 0x1a5c0a0847d0fba 0x159415f82c307fa) (w 0x23143c286b90af2 0x113c27685dd0b6e 0xd2c13581a506ce 0x21e2b7865d0866)))) (q (q (q (w 0xa4c17783d90809 0x23143c28453010e 0x10cc22e88630696 0x70432e844f09da) (w 0x1c5c3364087838a 0xf8c0438455064a 0x53423781e70ef2 0x17f4431845d0c5e)) (q (w 0x143416081b1037a 0xd9c22784ed09d6 0x10cc1a5826b034a 0x882043c65d0d3a) (w 0x150c043823103ba 0x197422784ed09d6 0x5060848224810f 0x1aea0e0c55b0685))) (q (q (w 0xbd421d4221801e 0xb0e064851e8527 0x1232179c1a30a71 0x12641be42f5847e) (w 0x6342048048861b 0xc8401d8758864b 0x13ec01d875e869b 0x102428b437d8576)) (q (w 0xe9e11b82228707 0x182a1fec07b0bbd 0x3c35e44058b26 0x93c0f98908883f) (w 0xd1423e424f91aa 0x16a427c856103c6 0x114421e87f50b4e 0x9c006817d026e))))) (q (q (q (w 0x1fdc0d08597057e 0x178436284eb0a66 0xb1417885dd0b6e 0x130c345402787b2) (w 0xb16263868a83c7 0x1e320bbc29902ed 0x2b42f4434583a2 0xa74154887a8877)) (q (w 0x79c28a443d865e 0x18141cb868088a3 0xe1e1c38389068e 0x24ca238c3470ce5) (w 0x1f2c12a44c3853e 0x13ae4a583f2898f 0x894276c5430685 0xc7c23187048a2f))) (q (q (w 0x134c424453587e2 0x17843c284210faa 0x263a269c00f05b2 0x8c40ae4561801e) (w 0x58a0aec13503ce 0xf0c06741638396 0x14c46e40cf85c6 0xf8c29345659326)) (q (w 0x7cc345456f897a 0x1246248868a83e7 0x126a240c4810d15 0x11bc24e449b88de) (w 0xf8e23783e2893b 0xa4223fc47f0d15 0x3c1454291801e 0x12a600784a88517)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544997684231667760),(7,129),(10,9187564032779678744752),(11,8523413693231168536719),(14,70730646931628243549544618),(15,136901748514995),(17,21269960392203468486235826836610613295),(18,6125438744705404038538038238920710),(19,21270163236108662985882585866734747686),(24,7896138809287613046923),(26,52176945458194211648724393209652174875),(32,936862535705043083),(33,5906292806),(35,1139547611097399374),(36,8560329705974331482318),(37,40047192331988312521137636160897663115),(39,2072690),(40,11585118260682304167978),(44,9335174030110903435433),(46,1058442681200550027),(55,8634008573885799587975),(57,1072111691360620170398830813226),(58,76171514199765411257778348),(59,76473745654651475627057297),(60,8855378505021028368525),(63,932347938948300939),(66,416),(67,74962034730071763123576887),(69,8117414157133615882380),(71,12618090917005437362255),(74,1441254145809383456),(81,3758489632),(88,14429905034),(90,91280319496422627664584742),(91,413),(96,428),(97,34758831188952601950732314),(98,4026990624),(99,10537361542),(103,8080619774019407945867),(105,14698111110),(114,3758546994),(115,11806479189566281744401),(116,1049465171377447046),(119,10470228001),(126,13355929156955920621615),(127,222104838832168),(135,127008760971399),(139,15436816583),(140,6125540257300004097690147737665578),(141,70729023460508926341406892),(144,8929264587446643253417),(145,102265051390013),(153,1612345298024603689),(157,75264524664630714949877934),(160,170435509936178),(163,1121515067826962569),(164,85772108693537),(165,133606837706953),(172,12684034080),(173,175925887434784),(174,6368961373794408245402899765927982),(177,1085496714558021798),(185,8633913996085943459883),(186,75264635318065312367788238),(187,1085485721589457035),(189,63225878478903),(192,235851083300934),(194,1441214007192444960),(198,1121528813870252205),(199,1121528813870096557),(205,132502896615563),(210,563013732679901244),(213,851283145722814606),(218,117659959230603),(220,1794162),(223,747788327911460538984306098190),(224,321),(235,63779392733266),(241,1925234),(246,1121523315976298665),(247,13577938677313428070447),(248,828762948898177171),(249,100617462112370),(251,842273747645841542),(252,4908922549543367785345734207529010),(253,56826413423925238221193362),(254,343),(255,8634058125027579388042),(257,6368958884011645846577117779017768),(258,62126165450784),(260,36272091640024608841080881),(262,827014676889565655717609332750),(272,30789479956497),(275,9187568539678109270162),(278,1121499123901980838),(290,576524531696025650),(292,5111783787710920992413176068178065),(293,136351858475160),(294,11806492698715896414225),(295,8966203114338980913327),(297,4026925088),(315,103916399558813),(320,1040455773166624934),(324,316944992623153177490748727310),(325,175925887434800),(326,96723216235194864068059168),(327,175925887369248),(328,175925618933792),(329,37480722275687667310362664),(330,222656742391880),(336,4722852930459380867114),(338,1085494517749383337),(342,136904768463029),(344,9187523502580377649304),(346,1040455773166362759),(347,8523413693231168536710),(348,599232500292505204447992463560),(352,2596457950549179193851105958592560),(353,96218006134923),(354,1532018),(355,131955220938833),(356,1121514518809747640),(357,4026990640),(359,576949579437753854169768378502),(361,18438258805648117498970122),(371,36271648864106050285371436),(372,130305953980587),(375,1630361895557636173),(377,623994626214584597785366323367),(378,11806479223651947511833),(379,33853944816850376856010792),(380,113813212414094),(381,8486322025807343861928),(383,842261101517357198),(386,1135037413930541228),(387,463901001410535438),(390,75263749811297729922900116),(391,1040445325121503367),(392,75264635363109005356892328),(393,1504245711217672206),(402,75264524642109967228846253),(403,576510784042254365),(404,59822521210098784730594229708680224808),(405,9187573055923462529205),(407,116562259992721),(408,72846488431799449416040480),(411,132505379938449),(413,9187573047676252905653),(414,1080983221607956624),(417,432),(418,1085495067438080145),(421,68726725247035),(422,8634058125027579355278),(425,38689574294820702671994959),(426,32438814507037),(429,75264524642103368145567896),(431,56630755123279),(433,921139219441970303187357696050),(437,420),(440,14832836817),(441,113811198836883),(442,129206509297839),(443,1035945575932190859),(444,8633913992245169840270),(445,579425459663930110099156189318),(446,4746653365566915461945483857084550),(448,126456051392551),(449,76171514199766513923522731),(450,188022394642514),(451,103372308143979643743690822),(452,188022327492678),(453,977399330801049742),(462,119311441510457),(463,648588718844010528),(464,136903761952921),(467,170432422928422),(468,9298212941231439978587),(470,1558296054712647754),(471,14161100934),(472,1116994974383554617),(473,1558295504352788506),(474,37783101309046964621672465),(480,9298244509316563935374),(481,121510733349021),(485,138553297944732),(486,58830449360938),(487,64987400589598832329089163),(488,481918149437308975),(489,1135044011537080521),(490,316947410622438421332469669935),(495,73450914551752541345202310),(497,15705333875),(501,10470006845),(506,1121528814205796553),(510,1080978821682176161),(513,36573880323514957748928556),(514,481935193277063238),(517,1085494517279613073),(523,9664077871),(524,623996742093032377854448730280),(525,74962256293718160435437736),(527,66527433523256),(534,1135039057962598461),(535,8929264580850915565734),(540,9335169526511208628397),(541,14429692049),(542,968390482010407057),(543,517946396431958042),(544,26391433527334),(547,1121528812326477993),(549,1080994218401956011),(552,563013179299782698),(554,563012083009781840),(558,2596457950549216114387789445234737),(560,7505090787060779112545627602010162),(565,1121499123834757255),(568,117655462436947),(573,8855491099951259574315),(575,15235440754),(576,1099002567986659442),(580,128658296430691),(581,13577366650333239574575),(582,1441220604195176480),(584,136905640812658),(585,8966135550450710536373),(589,1135043461982617715),(590,1117027411990839411),(591,11806479219253095694365),(595,1121528813870399654),(596,1693419987324829752),(598,1121528813870080169),(599,8486466158589753491595),(601,623994626214580098034163835014),(603,1121523865060548665),(605,75264561580636857687212205),(609,936862531476611143),(610,111230030769542853118722102),(611,6368825186185023938097789209231366),(617,37783175096033157212422223),(621,76473745650164369345388712),(626,96721703286899162711785504),(628,4722830383870988599310),(629,8560329705972183736494),(630,311),(631,1067469673812541582),(632,4722911482202137485337),(633,9298240005717674803242),(634,1117024661197946937),(635,11806479223651947700256),(636,213856219643910),(637,8486466158039661658246),(638,75264635363109004216041653),(639,213308745809960),(640,222652312666118),(641,138550948626493),(642,224853617901608),(643,3449143),(644,7933036814229268979851),(645,70730646913613845308473515),(646,3547451),(647,977394930338185369),(648,10470162465),(649,38690238395604160391544879),(650,68723436568618),(651,3691397158),(652,220455571390504),(653,3187043),(654,96218006110353),(655,96218006110347),(656,14020088508102268911645),(657,1040455770481959054),(658,8855220860889174868000),(659,8560329705972183711912),(660,792729753094414482),(661,38687840053155602192662542),(662,1040427732599685255),(663,63228026224727),(664,1085496168627806416),(665,3547439),(666,614088083290492036487918715022),(667,11807033199947459985440),(668,9298244509318241452204),(669,9335106457972940046507),(670,792356587177355434948380983328),(671,481935743771099215),(672,1085463729074913426),(673,3547447),(674,3383611),(675,4722884429816101527578),(676,11745247375),(677,1053944579802652841),(678,3416379),(679,14020088512500852293692),(680,113812742340747),(682,1761418),(683,45943645766385134997987360),(684,517964540790104090),(685,3547457),(686,8486475169637500305608),(687,424),(688,1441214007192518703),(689,1121530461929537689),(690,69520835506133846053937167),(691,359),(692,4722848401019082498074),(693,3481935),(694,3514703),(695,76473487359719090081349800),(696,3383639),(697,4243165518152533098566),(698,3449175),(699,981868287690743863),(700,3514711),(702,8523413693231168676015),(703,9298280541962477576307),(704,1121528813870227632),(705,3514715),(706,130307833077937),(707,1441220604195176496),(708,64685206127272410331078795),(710,8634112156672665083962),(711,8634112154473641828406),(712,91277847448039477437923375),(714,127008760971335),(717,2974017),(718,3416427),(719,120406188081185),(720,8523206506205483950226),(721,109417084915129658790273098),(722,1135033560404377661),(726,100949254004974105169363023),(728,9335169526511208620205),(729,8892375597952793968813),(730,8855220860889174835232),(732,1121499123901980807),(733,1859771),(734,623996742093032377856596476104),(736,1135039059975331872),(738,11806492700365767835677),(740,3449209),(741,3449191),(742,66524144861216),(745,563016481593065532),(746,235851150450770),(748,64683139704580399163506713),(749,8486434621845811880075),(751,131953543487632),(753,38689869442725882091987023),(754,8634058125577939419334),(755,837755302798901281),(756,118208037265542),(762,616566985941785177053134708909),(763,792356585258722914493660520480),(767,136351656902713),(775,6936818044912748806298),(776,136349642858551),(789,1040455770549117063),(793,9187577558973266985127),(794,131951059410991),(795,623997044361407791257462669479),(796,117112015798416),(797,6789226075725338370219),(826,7261672156419722481872720093634607),(842,13577348635934797389872),(849,136904768684089),(854,113813011112078),(855,136354877808745),(856,833263249520951440),(858,73450914556265487358607560),(859,9335151509361906786461),(863,11142315338119445266446),(864,3099395317540793450536),(866,3481959),(867,4722884455657577693222),(869,9187564034978970435768),(874,954876934080757899),(875,1058448728514674830),(876,11142297321521979711530),(877,1441214006924009504),(879,1121528814205984944),(880,11142315338119512449038),(881,1396182408629731366),(883,9298244509318241714380),(888,1044962122311065775),(889,113811198836890),(893,80273946493006),(894,11585037196439035723823),(895,13892706350),(898,1117024664621293736),(899,8523413684433464967302),(900,1040455772025577647),(901,3416445),(902,1121530462063755417),(903,16643465271),(904,16644489273),(905,113810192154763),(906,113812004143243),(907,113811266068650),(910,117657945710681),(911,10268786822),(912,842269349062525062),(913,842267148361449518),(914,12550627462),(915,136349643120727),(918,136353804386393),(919,1044962120432017583),(920,1040432130981970062),(921,12282052742),(924,68722698223645),(925,1035930179346415677),(927,1135035759427665981),(929,102816149790859),(930,9187564043223428407462),(933,3481969),(934,138553096110173),(935,131955691233424),(936,120407261847691),(938,3449203),(939,986402131471908998),(940,8634058125027579117706),(941,96768768655499),(942,128104850071694),(944,32340684347767820887670790),(945,69823804979453883109982342),(946,9298280541963685331113),(947,1044952773643403353),(948,10268852362),(950,114912857038895),(951,1253514),(952,1441220604195110944),(953,170427993604121),(955,13208332681418425950255),(956,11585073225236054728730),(957,8892393606303452627088),(960,1117027414004408500),(961,14020088508102268911676),(962,3481963),(964,96218677321870),(965,109411771653779054783848495),(966,1085495067438088337),(967,31131758528153741401669642),(968,1499274),(971,13892731023),(972,1925244),(975,170435509944375),(976,1089990971021205705),(979,1040449725315760270),(981,94018982756491),(983,111829918476942290041921591),(984,114363102478511),(988,121510196502728),(989,9298280542513307254996),(991,136903694680169),(992,623997044361407791259610415304),(993,75264487681039784630943883),(994,129204361674891),(996,113813011087535),(998,10537279627),(999,14564311239),(1000,563016481593032760),(1003,1441220603993653277),(1004,7505387856700126030729720984199195),(1006,13356005721448725102666),(1007,1121528813870252208),(1013,10335928353),(1014,8486466158589753508040),(1015,8486331036855090659496),(1016,13208413754460270772294),(1017,1121523315976634537),(1018,37480832969660159670714408),(1019,13208386729564038815782),(1020,8560329705974331457736),(1021,1040455772629491847),(1022,1121530463808970968),(1024,1040450275608510671),(1025,1121528814205984976),(1026,1441220608355901472),(1027,1085468127255666827),(1031,12618090910408166268998),(1033,75264524642109967228846280),(1034,68723436552224),(1036,139103053611165),(1037,13429788193594314154028),(1038,8929206035155875692742),(1039,9187568539678377894089),(1040,1085494518957547718),(1041,132506990485703),(1042,198465338834984),(1043,127008761258150),(1044,128106460790951),(1045,8744810635517526139046),(1046,130305752514731),(1047,8929264583050610270409),(1048,9298244509318174679241),(1049,136905572950073),(1050,136905574121529),(1051,1121528814004502732),(1052,136903762043084),(1053,1121523315976560841),(1054,8560329705974532849870),(1055,9298280542513307295960),(1057,4746653365566915461945481910894726),(1058,1139547610493149365),(1059,11806461172968749006865),(1062,1121528812863414441),(1064,1103514961828012178),(1066,8892393620597372199057),(1067,113809990828177),(1068,1360149213027319846),(1070,1121515068766748853),(1071,9187564044322335940742),(1075,114363102224523),(1076,114363102478351),(1077,1085496716705276043),(1078,9298244509318241714379),(1080,132505379938511),(1081,76171514199766512648708300),(1083,599232499111769452597506064552),(1084,130304208887976),(1085,114363102445713),(1087,113810192179339),(1090,74962293209700666021634215),(1096,9298280542513306992820),(1098,62126433886240),(1099,114852675792881974466011165),(1101,213308745850927),(1102,13429788193594314203180),(1103,222104838873135),(1104,8855432564711244300430),(1105,139100435464246),(1106,932356186829086859),(1107,8486322025257252274310),(1108,8633913992245169733770),(1109,114363102445743),(1112,828762948495360138),(1113,1761334),(1115,8671005660219421343883),(1116,1540350933690376280),(1118,1950085030084952078),(1121,14429601930),(1123,11437499272096421175334),(1124,16911933499),(1126,13355924648408021327914),(1127,12013617286),(1128,132502896590993),(1130,1040432681274720431),(1131,96768432914478),(1132,1396179110363332663),(1133,136901614297260),(1135,75264524642109965081100456),(1136,8486484121854260568154),(1137,119860592730187),(1138,1396148323769171987),(1140,138554573144173),(1142,96723363782084074471358512),(1143,1711436585126035516),(1145,1950125162796302374),(1146,6863017558368784269427),(1147,74962256293718159898493070),(1148,113812004118673),(1149,1499222),(1150,1914089222441812010),(1151,932341891634380939),(1152,1085487920612253835),(1153,1121530463808970936),(1154,563012083009732650),(1157,15975398314228970872870),(1160,68723436617760),(1163,97315369451552),(1164,563012079788089376),(1165,1396172513092231215),(1166,1396179110363324454),(1170,61479310120983581885907971940762877992),(1172,111829881547431942942285874),(1173,8633913992795529773222),(1175,16980459747),(1178,4722884455657577725994),(1179,7261399777570449922909246547361830),(1180,8929061902373466005673),(1181,1116992773615460380),(1182,86321461862534),(1183,96768164479022),(1184,66497856824778177679360139),(1187,1121528812259319953),(1188,842269349196734606),(1191,8117553800061904306330),(1192,1121528813870317752),(1193,792357796324418884868403224608),(1194,1117005969499996217),(1195,109411734719758510718410799),(1197,1824007880823758854),(1198,98967926169768),(1199,108203104088588605979025455),(1200,9150639005135377129515),(1201,8855491099955487432747),(1202,75264672153005564112576664),(1203,72845455256518530608226440),(1204,9298212957725321977899),(1205,9298276038912739868732),(1207,8486484144393913065499),(1209,5111781311226121239389141825085612),(1210,1085484072322023622),(1212,109412029908202684592807978),(1214,4462655056206179551408873255616652),(1216,75264524642109967430238414),(1217,1121515066753458342),(1218,623997044324487282064853745838),(1222,10201727009),(1225,8486322008206566809616),(1226,118209782038662),(1228,8929061901823307538601),(1229,9335174030110903435477),(1231,4722848400468722704410),(1233,227055057428550),(1234,8855378519866314465441),(1235,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1292251c00f0945 0xd4434544a5801e 0xd66237835886a3 0x11621aec46f06b9) (w 0x3c22b4459801e 0x135e00784d688af 0x133a26cc00f09b1 0x123c34544cf88de)) (q (w 0x116e007845a891f 0x1eea2c9c46f0f01 0x11bc40e459788de 0x16de237882e8b53) (w 0x1e821e9c46f07a5 0x3c2f145cf88de 0x1786237881e8bbb 0x14aa0a5c14b0d15))) (q (q (w 0x11bc3e0452b801e 0x17f6237883e8bc7 0x18da301c00f0d8d 0x3c011460b88de) (w 0x188e35a868a8047 0x932312c00f1269 0x3c1ea424d801e 0x151e007854687ab)) (q (w 0x25aa316c46f10ed 0x3c44b463188de 0x192e23789388c6f 0x1a2a090c46f0241) (w 0x3c27444938926 0x12ee23784ba89d3 0xae2330c46f1331 0x11bc42842b988de)))) (q (q (q (w 0x171600785c48cc7 0xa822fbc00f0bed 0x3c1a942a1801e 0xcae195868a86a7) (w 0x2242124c2490d15 0x11bc113466b88de 0x11862378460844f 0x912272c00f09c9)) (q (w 0x3c4a94245801e 0xcee19d868a8ce3 0xc9a292c00f0a49 0x3c4cf4327801e) (w 0x13c600784f08cff 0x245a29ec00f0a79 0x3c2b446a5801e 0xe7e007839e8ad3))) (q (q (w 0xa222dac00f0b69 0x3c1604289801e 0x11bc00781f88583 0x144e007851283f3) (w 0x10ba22ec00f08b9 0x93c345442f88de 0xf7e1ef868a849f 0x15ba007c00f004d)) (q (w 0x3b4051402788de 0x15be47185a288df 0x1a2e06880d51185 0x171a354c2350189) (w 0x8dc06246ab816e 0x147c07682528d67 0x15543a181b10d16 0x76c28b88b28d6b))))) (q (q (q (q (w 0x42435a826304c2 0x15540b38065035e 0x724083468b8d16 0x5ac45341c9839a) (w 0x231a0e6c00300ca 0x13b411146b589da 0x147a35dc1090d73 0x6bc0d8803708de)) (q (w 0x11be03286bb0eb6 0x185235dc5ff0145 0x18f426283550bd2 0x3b405780030d16) (w 0x8d430343558a3e 0x2dc05185af06aa 0xfe4050851f01da 0x18040f3851686ab))) (q (q (w 0xfcc11a81090142 0xd522f4c68b08de 0x6bc14081b1006e 0x13b411281090eb6) (w 0x1942f481e70812 0x8d42ff80090c02 0x2bc05080a7056a 0x11bc00443558d16)) (q (w 0xad605382b506aa 0x18fa1aac0371281 0x494217446f8542 0x157c1ec88fc885f) (w 0x17a6333866909db 0x1e1415088e10845 0x18060a684310abe 0x1454135847309ad)))) (q (q (q (w 0x108c1ec858d0d32 0x2dc2af85d10f0a 0x10c430084cd097e 0x10ac2f4842b029a) (w 0x1572239c431029a 0x11cc34342b98572 0xa6c1ac44738856 0x12fc182844d0776)) (q (w 0xdc00381870856 0x121413584d68bd3 0x117c4c1841a8c03 0x4840d6838f10f2) (w 0xf8c09286f10e12 0x10ac0c3816d0066 0x19a629983428ccf 0x10ba35ec42b0d0d))) (q (q (w 0x68c1c140b18162 0x1144326442f894e 0x1aac25244518cba 0x2dc2e884d68d57) (w 0xfca361c3b104d6 0x1b0c35542f385e6 0xd0a228c451090a 0x193c35381e711e6)) (q (w 0x1d6c08484510cbe 0x10bc17983f908be 0x133c22485e90cce 0xf8c174814d0862) (w 0x10ac0c3816d08e6 0x20ac22f83f285d3 0x150c11b88c688a3 0xa841a186810c82)))))) (q (q (q (q (q (w 0x24e04980e28bd3 0x17a431f89550d69 0x194415086528bd3 0x10c42f4c5e90c7f) (w 0xba425f86bd029a 0xf8c22881250212 0x11cc215818702da 0x1ff441c80488ccf)) (q (w 0x68c33384090fbe 0x11cc1f1844308a2 0x1374215818702da 0x11bc320466785d2) (w 0x18fc1a18543123a 0x5342188109024a 0x61c0b686bd08e6 0x1aae21582e9097e))) (q (q (w 0xe3c25a822f0145 0xadc0d8851f01da 0xf8c355882b07ee 0x5b401b800308e6) (w 0xba421584dd030e 0x42409285e8871f 0x10c4333838f11ee 0x1af423983e3029a)) (q (w 0x10ac0c3816d0066 0x238a174c2e9097e 0x157c3c28425099a 0xba435e814d0862) (w 0x92c044821885d3 0x126c04c825d04be 0x24058842f0536 0x103443c845f0c56)))) (q (q (q (w 0x11cc1f1816f05e6 0x5c4260844d0892 0x2c60c3842b05d2 0x186212ec63f0cb1) (w 0x97e1df83a90542 0x175c2ad87eb02b5 0xd54281825f11de 0x21e410883050426)) (q (w 0xcc0b6804f0a96 0xb140c38171006e 0x10c40a6842b0162 0x1a7c150866e84bf) (w 0x13c0a6843104be 0x23ba12fc0b10856 0x9bc05b85d10e9a 0x97c34186530c36))) (q (q (w 0x21e4108821306aa 0xc140b684310a96 0x13c0c3842b02e2 0x97e05882c50372) (w 0x21e420c81f30c75 0x5b40b88807049e 0x10ac0278449058a 0x6c44b941f3830e)) (q (w 0x9be32986830b0e 0xf5c137879f08a1 0x154c2a187850846 0x190405b83430abe) (w 0x5b40a684310cf6 0x13c21581870892 0x97c0f982c50372 0x11bc323426f8162))))) (q (q (q (q (w 0xd0c2a1822305d3 0x10c422f875b0212 0x5c4224816d029a 0x10ac0c3804f058a) (w 0x9bc058825f03e6 0xa842c3866e84bf 0x6c412ec25d11da 0x10c42a9825f0a72)) (q (w 0x112416281b9029a 0x2c40c3842b009e 0xba212fc0b704de 0x10ac0a68431046e) (w 0x2c412f822f03e6 0x9bc11b864084df 0x6e412f822f03e6 0xa8434041f38162))) (q (q (w 0x10c40f9866d0d3a 0x2c40dc842b029a 0xcac1f0833a83e7 0x8bc0e0825c84bf) (w 0x12441c189030362 0xc0c0b6844710f2 0x61c22481f3089a 0x2c416281b9009e)) (q (w 0x9be218814d0856 0x6c422f883504b9 0x4b41a1882b0ab6 0xc0a6843104de) (w 0x21e412f849102e2 0xc0c162816d088e 0x13c22481f3089a 0x10ac05881b9030e)))) (q (q (q (w 0x117c41a828a84bb 0x4b4415826b0362 0x1e1421183d7085e 0x194c1a1855f0ab6) (w 0x97c12e867b0d06 0x7cc22388790922 0x113422480030606 0x6e4027817102da)) (q (w 0x53421880b1058a 0x5ba058c1870856 0xbf4433831d00e2 0x61c215844d065a) (w 0x9a4061416f8162 0x19543888643017e 0x242c32a40c38c3a 0x8bc40786430af6))) (q (q (w 0x30c0238903072a 0x168433980930cee 0x13c18487a7024a 0x137427084e3097e) (w 0x13bc0168037000e 0x20b40198321053e 0x219c2c2875b0212 0x13040b681710162)) (q (w 0x24e215818702de 0x30e32c86030cad 0x24c34386030d09 0x161414f875b0212) (w 0x20b401988670642 0x1304027817102da 0x2c40c3842b02de 0x1124181853a8067))))))) (q (q (q (q (q (q (w 0x61c05880330896 0x82c12240338856 0xd0c28681e10dfa 0x79c11b80e48127) (w 0x5b625f86768163 0x13a0b7c3fb0fed 0xb9c22b418782f6 0x40c26d41f388b2)) (q (w 0x9761b884e68417 0x196432b895f0c79 0xa2e2df836284df 0x1852173c1e70cfd) (w 0x9fa174c649093e 0xa7c2d441898312 0x1024262427f8ce6 0x16bc22b430387f2))) (q (q (w 0x193c3238433016e 0x11b435186a4860b 0xc1a195c413088a 0x6c40e5862f00a6) (w 0xce619c885486ab 0xe0e07281e70ca9 0x139a1c7c1e70489 0x9f416882cd0a62)) (q (w 0x4142c984450d6e 0x13c2608382859b 0xea605080ee85a3 0x16c01f87ab0321) (w 0xb4201fc44503a6 0xd20c8c21b0e22 0x79c2a384bd07a2 0xd0c2868655009e)))) (q (q (q (w 0x12fc28888d10c5e 0x9ec0c1827d04c6 0x3b401f876e806b 0xfe01a851101de) (w 0x111403b84130671 0x384064876880ef 0x543bd408b8116 0x1254045818b008a)) (q (w 0x1dc076844509ce 0x7e42e78672802b 0x13c36f84bd08da 0x11c2022c4830826) (w 0xd5434282450b6e 0x11c2588483008a 0xf1c40c83a10826 0x19544c681e7002a))) (q (q (w 0x1dc26085ef0cee 0x111401a804f007e 0x1a1200ac4bf0322 0x14cc32a86870b22) (w 0x72c31780270686 0x86c25585b30362 0x130427384950202 0xae2013c445009e)) (q (w 0xd4c32b40358b9e 0x7e40f386590ca6 0xc8c18480350ce6 0x1b7c0e588de806b) (w 0x1ebc137403f8202 0xfe4339862f0cea 0x172c3aa82b90396 0xdac1fa846908ca))))) (q (q (q (q (w 0x11c184803f006a 0x120c24a83e3004e 0x86c26084e7097a 0x12fc13e8445009e) (w 0x541958818804f 0x16b413f4035804e 0x19dc3438685080a 0x13c25e855f0ad6)) (q (w 0x1ff2022c047078a 0xd4191804509be 0x22e201ac027097e 0x20e4022c36b0aea) (w 0x9c1e38035072a 0xb32013c4bf009e 0x208201ac027097a 0x12f41f188191046))) (q (q (w 0x2843084077888a 0x3260f3808b81ca 0x194419883230809 0x86c06483b10cb2) (w 0x2c432940c99002 0xe3c32a40c98192 0x139c24184c1068e 0x19dc222827d00ee)) (q (w 0xa7c06440e1897e 0x12fc07086730726 0xd425e84c1002a 0x41424e836d0906) (w 0x9f403b84e7004e 0xd1c1224035888a 0x79c04586730193 0x120c01a86810cba)))) (q (q (q (w 0x130425f807709ce 0xd6013827d088a 0x1de32e85910d2d 0x156c299853d0b9a) (w 0x10e431781b10686 0x130425e80350b62 0x5601380150436 0x13a013c56707d1)) (q (w 0x236432a4015802a 0x22e0dd819c806b 0x151a070c16111fd 0x188432c80bf04d2) (w 0x130400a84bf0cf6 0x186a05fc4bd009e 0x9541ec8269119a 0x10fc286878512de))) (q (q (w 0x60e0f383430abe 0x60c02384ab04b9 0x40417d85f5029a 0x64401f8015097e) (w 0x86c25e804f07c6 0x11142338469017e 0x25bc2e5895e808f 0x11c31782e706d6)) (q (w 0x5425f846707f2 0x13c1f18191007e 0x2fc10d8445097a 0x25bc0898440808f) (w 0x72c31782e702aa 0x5425f80470362 0x13c1f18191007e 0x2fc10d8445097a)))))) (q (q (q (q (q (w 0x16641948362802b 0x8cc28c85050b7e 0x5432a403f8462 0x6dc49b40158982) (w 0x2fe0d886de808f 0x75a04ac7110129 0x41a0c1c34106ce 0x8e43e841918eba)) (q (w 0x74e29786830d02 0x190a12ec52f0c09 0x5a41f14035806a 0x41c093854082d3) (w 0x1b5c1f1427b800a 0x9fe133892484fb 0x88215cc06b0a59 0x181c32185ef046a))) (q (q (w 0x85408342cd931a 0x73c0e589510ffa 0xb4611b815a842b 0x2642bd855b0a6d) (w 0xacc1a387210712 0xace0ff8681053e 0x7fc14f81fd070d 0x15cc2bb830483fb)) (q (w 0x10b4266874d0146 0x1ec3d882d504a6 0x3b40d881d910ae 0x102426682b2860b) (w 0x2641b980ed060a 0xfe40a2829f01a2 0xfcc1fb80090362 0x1c403f81af035a)))) (q (q (q (w 0x10a0a2c3e30ff6 0xac608e82b1072a 0xac20c0c1810181 0xac61f7829f0132) (w 0x147c28780b90971 0xac400480d5036a 0xf8c3fd83ef0d1a 0x118c1fe4145828a)) (q (w 0xac645587430aa2 0x64415884cd0eb1 0x1c41f1814507e2 0x1fc3c841458996) (w 0x13340fe4191824a 0x1c26584a10132 0x7f60c88673028a 0x5a618781690ff5))) (q (q (w 0xb7c18a83ef0dcd 0xf8c0ec804b0a6a 0x132c28f80f901ea 0x1d0c06a8789036a) (w 0x5a4004872100fe 0x1c40a284a103fa 0xf8a03fc1910ce6 0x1ac03f82b70996)) (q (w 0x7d400441458982 0x1ac392816984c2 0x15da0c8c1a700ca 0x2404c82230a5e) (w 0xab425a8303072a 0xdac2af85070e96 0x85c26686730212 0x1d342e941a78422))))) (q (q (q (q (w 0x17e407882d083fb 0x156c0fe864f0c52 0x13340d3868d0686 0x41c0c8826304ee) (w 0x1840a2811d024a 0x130403f806b00ca 0x47638f85fe81e3 0x17fc076809905fd)) (q (w 0x6ac0d882cb04a6 0x6c4129414584c6 0x1294111864c8323 0xfe41b585c90a0e) (w 0x120c24d82990ff2 0x7d4044824b0432 0xf8c08e80090132 0x22609381090996))) (q (q (w 0xdac28382250c85 0x59c06a826103b6 0x10a044c1090112 0x19cc3b7872d0b2a) (w 0x6bc0b384cb07c6 0x148c08340438112 0x51426583e30086 0x10e26080f100fe)) (q (w 0xf8c03f810f056d 0xa8426a853e8113 0x19042bb8222823b 0x193c3b98612828b) (w 0x199408e8686834f 0x141c0a281a7068e 0x476084867306d6 0x13cc12380bb12a1)))) (q (q (q (w 0x1c9426680eb023a 0x5340b4411d824e 0x4760938725023a 0x3e405d895103b1) (w 0x35428f81b5048e 0x26042bf41698e86 0xaf436041ab9026 0x13641c4817d06ca)) (q (w 0x69c1a3852f09ae 0xa7404c82ed028a 0xdac2ba85070012 0x126408480850e16) (w 0x8bc09a84b50906 0x3b41008253018a 0x5120d3c72501d6 0x141c1ca80bb0a5e))) (q (q (w 0x98c08e414586d6 0xa642078596823b 0x13340a2811d034e 0x49c0b4872501d6) (w 0x7b408380890212 0x132c03f867307c6 0x10e07884c10086 0x10c092827d0af9)) (q (w 0x18bc260807f01e2 0x1e0c38580848087 0x22621984ec80ff 0x3c616284cd06b9) (w 0x4760bb86d512e9 0x37a093c2050cb5 0x60206fc02f0072 0x154c2fb4145867e)))))))) (q (q (q (q (q (q (q (w 0xbaa0b4c62f016e 0xd340d7417783c6 0x7d614f8180834f 0x142a0fec3590371) (w 0x1c5c0d680e1024a 0x7f41ab420180e2 0xa6c4d2858883fb 0x3ac10081fd0532)) (q (w 0x241ba80f10062 0x2bc055809100e2 0x7043b6828e8063 0x3c4317804f0a06) (w 0x1f340778091015e 0x1702100c031013e 0xd74108c3a502da 0x3c4018862f0402))) (q (q (w 0x1f340778091015e 0x1d3c0fe4031813e 0x1e4405780910062 0xcfc0fa831e8063) (w 0x1e44018806711f6 0xa7c0a288fa8063 0xb3c1cf862e828b 0x1b2c3fe84b1045e)) (q (w 0x15ec2ad848c8403 0x1c9c3468385047e 0xd74027868f0402 0xec076836906da) (w 0xbe419a887105c6 0x51418f83210aa2 0x181c00480f10caa 0x2bc47d80310df6)))) (q (q (q (w 0xcfc184809f0156 0xa6c0bb40318122 0x6d41db835d06ae 0x3c6018809106fe) (w 0x18ba0a2c1c109c9 0x12c42318221079e 0x5de19a85ef0d96 0x94424381c305a5)) (q (w 0x75c35d80c501ca 0x8d42448221079a 0x1a3432186870c0e 0x70415a87068383) (w 0xcd41f185ef02ee 0x47418f836d06a2 0xb7c01d81450d12 0x155437d802105ca))) (q (q (w 0x19cc056838d0722 0x190c303823501e2 0xc4048833f0612 0xd740f1402185aa) (w 0x476170809101e3 0xd5a0a2c8a70c5d 0x4720bbc29b05ba 0xeca08ec0210142)) (q (w 0x160c12983ad01ba 0x17bc30e80c10376 0x229c31780dd8cee 0xbac01d806705aa) (w 0x118c23f83f08383 0x18bc2f287170e9e 0xcfc0c080dd053e 0x3ac07c80f50382))))) (q (q (q (q (w 0x19cc04e82d5067e 0x19c1ab835d0062 0x5dc175803b0072 0x47404880210142) (w 0x84048809d0eae 0xe441c486728043 0xc8201cc33f053e 0x3042bc80390f2e)) (q (w 0xb0a010c0210122 0x2b4078403981ea 0x3aa048c2eb0122 0xc8417c80910772) (w 0x3b41d7806d0036 0xdbc06f40918042 0x3bc199843d0f72 0xc8418f82f9131a))) (q (q (w 0x3b401881b50722 0xc604880670042 0xcfc0fa80ed0aa1 0xc405086730122) (w 0xf8424040218042 0x159445e403183c6 0x190a048c4410686 0x82206ec25d03a6)) (q (w 0x1fc062825306ce 0x9042dc407f834a 0x3c6010880081bf 0x9ac246815d0ee1) (w 0x57607b851c823b 0x37e06f846b020d 0x39429784831065 0x6dc3fa4177848a)))) (q (q (q (w 0x9320bec17d037a 0x154c14640f381e6 0x1c4410241c1816e 0x15c02a84f88387) (w 0xf9c15e84a280ab 0x1a2c31740578802 0x75e0f888f483a7 0xc641c9805f0679)) (q (w 0x4d4101405f8642 0x156c286828f02b6 0x7c633486e0826b 0x3ca0fac3d90d35) (w 0x12cc09740f3846a 0x7ae0f5867e825f 0x1c4a100c1bb1029 0x34e00180ed01a6))) (q (q (w 0x1ab4101c021019d 0x6ec39c861700ce 0x34e06982e30c5e 0x1bc43ad84630639) (w 0x17b2104c12500d2 0x824480865f01a6 0x34e17181b907c6 0x806480859f0401)) (q (w 0x554100804d0115 0x8241a185330c5e 0xf8c343868f05c6 0x24042f780d30372) (w 0x19c27d408b899a 0x23ec171800306fe 0x1faa045c4c90116 0x19840ec40d380ce)))))) (q (q (q (q (q (w 0x34c44a86888403 0x35c045862f0a06 0xb8c00184fa8413 0x1d6a10cc0af042f) (w 0x82410c81250322 0x140c06b80d300ce 0xa5c154805e81a7 0x17e01082e3019e)) (q (w 0x17e02f8067042d 0x20ec18c870507e1 0xf8c09082030556 0x17c0dc82e30992) (w 0x12fc266808b01a6 0x22e080812c80bf 0x1e9c0018037114d 0x34e02f806905c6))) (q (q (w 0x17f434685d30d1d 0xeec28183bd06e2 0x21c4231834f019e 0x176c0dc831d0d5a) (w 0x1e9c02f80d3097e 0x3aa0c8c06905c6 0xc74450820980f6 0xeea10cc06905c6)) (q (w 0x64410c82458042 0x2520c8c2e301a6 0x1d3c067807d01da 0xb418e86ad069e) (w 0x40c09e860b027e 0x14e41a1855b025a 0x12fc452875b1052 0x64400188a702c2)))) (q (q (q (w 0x1e9c2ed81b90992 0x1f602f806905c6 0x1f414e83010489 0xb8c18e86ad01a6) (w 0xed42f5407d80d2 0x1924323863d0c9e 0x22840fe83ba812b 0x33e18e80070e9e)) (q (w 0x35c03e82e300d2 0x1d6c414853881a7 0xbcc101804a827f 0x17c452813f08c6) (w 0x13240dc83e3097e 0x1ab403e84fb063a 0xb8c06b89010006 0x72c070404b80d2))) (q (q (w 0x62c01e404b8096 0x1e2403c413f82c2 0xf6034813f007a 0x76203cc371129d) (w 0xfcc47b84110412 0xc7409f803d0346 0xf8c03e800309f6 0x35c26482e30372)) (q (w 0x147a01ec04b00d2 0x8bc25c85ff01f2 0x1fac3e68503018a 0x12fc18e832f00f2) (w 0x229402f8829099a 0xb8c06b803d0eb6 0xf602580d300d2 0x12e1bf82e3019d))))) (q (q (q (q (w 0x17342f180770a79 0x13341dd80950716 0xc7445083230e9e 0xd0c2ad85330d5a) (w 0x12c33987a70372 0x13242cf805f05c6 0x12fc01e862f0c6a 0x85c4a881688097)) (q (w 0x3ac07d80a10172 0x1e42cf803d00be 0xf0c281831d10e2 0x12c25f84cd0d5a) (w 0x12e171824505c6 0x1d4407684cd0421 0xf402589010c5e 0x187431b8654807b))) (q (q (w 0xf2025c8e90d1e 0x180c2f8403d80ce 0xf202fc5f31326 0x4943a2403d81ae) (w 0x1e62b387f680ef 0x175203ec22f0189 0x13c407280c108ea 0xa412b40958472)) (q (w 0x6400440b984aa 0x2741b98008819f 0xa1412a40d390fe 0xd0c283850d11b2) (w 0x13b206bc1e706d6 0x22c454400f801e 0x12ec03a408b82e2 0x75415240758812)))) (q (q (q (w 0x5a6397862e827f 0x5c634381f10ca9 0x25720c5c8a90c5d 0x50e0d681af0286) (w 0x1a1a0c8c5030a8d 0x10ec1d441a3897a 0x6b4050898c835b 0x7560de8512835b)) (q (w 0x5ea043c0870d4d 0x180a0ecc547050a 0xf32006c00b001a 0x18ba014c0290056) (w 0x57c317402b8396 0x72e13586a882bf 0x4620f8c5dd0d09 0x17fc072411984ce))) (q (q (w 0x240c4b2895083fb 0x826223862e8407 0xd12090c1210835 0x7c433b42118812) (w 0x85e1a384d283e3 0x153405b85530239 0x1d34025411d810a 0x1fe135807e8097)) (q (w 0x4d210cc45d0581 0x11ec0cf42398366 0xd3439841a18342 0x2a4037800900d2) (w 0x13c3534069855e 0x486090862e8153 0x916398803b1151 0x22123c15304a9))))))) (q (q (q (q (q (q (w 0x8e20ebc12503ae 0x21a11cc81504d6 0x18ba043c4f5046e 0x10dc21141a7834e) (w 0x206c1e6415382a6 0x170c1b182510846 0x99413385050b56 0x1e2125c36b0eaa)) (q (w 0x28c12581370262 0xa4a03cc3d9018a 0xa0c34a845b02fe 0x4c61fd823b047a) (w 0x8120bfc1af0c5d 0x18ba098c8950262 0x854358406f80de 0xc944c087df12a2))) (q (q (w 0x237a0d7c4090092 0x4fc08381d1108a 0x4fe204818d0fbe 0xcdc02483991335) (w 0xa72024c409027e 0x714148413f892a 0xfe425b41c58466 0x9ac22a81a5091a)) (q (w 0xce0198468834b 0xeea024c049035d 0xf8c0244215877a 0x8bc03a4049897a) (w 0x1d63b8848d0362 0x192a11dc39b0afd 0x47434f424d8486 0x97628a869884af)))) (q (q (q (w 0x92213ec4830e19 0x10240e8840b0c46 0x926247856283a3 0x19240b989050c9d) (w 0x852146c58f0c8e 0x9b41e84215867e 0x224007426d83c2 0x22415387608113)) (q (w 0x30c1ff81e903be 0x195c089826f044a 0x172c28386590c7a 0x33c1bc408986d6) (w 0x1c6379807106e6 0xde379801d006e 0x78404983ab04b5 0x7aa049c3430a1a))) (q (q (w 0x24c07f878f12b6 0x13b4213843505b6 0x434042859d0b1e 0x1a12061c645022a) (w 0x33e396839501e2 0x4a204ac3970129 0x5ac31740f18326 0x1ae035862e821b)) (q (w 0x18ba08ac1a90c5d 0x59c3174129839e 0x496092862e82cf 0x18ba032c0650c5d) (w 0x584317406180c2 0x4ae0c9812a82c3 0x18ba0b5c5890c5d 0x1f1431741a98f92))))) (q (q (q (q (w 0x7863e1862e839f 0x18ba0f5c1930a4d 0x7fc317425b8a12 0xa4e0c9870683ff) (w 0x18ba14cc1930ec5 0x1504317429b8a52 0xa963ad862e8543 0x18ba155c8b10c5d)) (q (w 0x64c42f42ad910a 0xac62a4862e855f 0x18ba159c7430c5d 0xdec31742bd8e62) (w 0xb0e167862e8583 0x1fba165c6f10c5d 0x64c46f42cf8326 0xb6e4a4862e85a7))) (q (q (w 0x18ba16ec1930c59 0x201c31742e18a3e 0x17602e862e85d7 0x18ba176c1931309) (w 0x147431741ed83da 0x66e0cd862e85e7 0x18ba17fc6f30c5d 0x46c31742fb85f6)) (q (w 0xc0646a862e8237 0x18ba05ac1930169 0x64c292430386ea 0x4be0c9812e860b) (w 0x16d209dc1930275 0x74317430f8326 0xc562be862e803b 0x13aa18cc5db0c5d)))) (q (q (q (w 0x93c31741938326 0x58e0b1862e849f 0x18ba01cc0390c5d 0x72431742b5856a) (w 0x386070862e8393 0x18ba18ec42f0c5d 0x9ec31741cd839a 0xae615c862e84f7)) (q (w 0x18ba192c3790c5d 0x57431743299256 0x806100862e82bb 0x18ba03bc0770c5d) (w 0x50c31742118422 0x22e045862e8287 0x18ba069c0d30c5d 0x914317424d849a))) (q (q (w 0x75e0eb862e848b 0x18ba038c0710c5d 0xdc31741d183a2 0x1a6034862e806f) (w 0x3a2195c1ad0ce5 0x22da008c0810022 0xd1c0bb408180ce 0xdc01e807081d3)) (q (w 0x103c09f84b4806f 0x34e07a80d2827f 0x1a3a0bbc26304a5 0x44c35c432f9222) (w 0xcce08982248663 0x231c132810b1249 0x246c32b81e704ce 0x44c013410b8ac2)))))) (q (q (q (q (q (w 0x53c1998924804f 0xa14119823104aa 0x1a3a085c1e70216 0x195425e841d023a) (w 0xcde0898516823b 0xac64c680990561 0x12e2179c2f301d6 0x9261d08249106e)) (q (w 0x1dbc30382350069 0x73410d83430a86 0x247201ac1e30436 0x150c10d86550702) (w 0xd60f180350686 0x1954058c0b10d19 0xe601c876e839b 0xf6c280834908f9))) (q (q (w 0x13fc112851b0222 0x95405c814f01fe 0x8c42a1850d0eaa 0xd0c1b582850466) (w 0xcd443d40b982f6 0xce60888224829f 0x1a2219ec0f90369 0x78a1a0c237040a)) (q (w 0x4fc25c41cd839a 0x20f43f9413f8742 0x3a433b43458822 0x19540f3832b0693) (w 0x47626481cd023a 0x22540e2823104fd 0x12f42e0427f840a 0x79c05c832a869f)))) (q (q (q (w 0x107408e834f0caa 0x1d205cc03507ca 0x195403ac0b70aa6 0x12f40e680350f32) (w 0x79c1a440358172 0xd419581cd0caa 0x2f40ec40358992 0xd601a81e28173)) (q (w 0xa942ff807b03c1 0x22c08480a104b6 0x6c46c822506fa 0x12fc00e834d022e) (w 0x150c10d86ff006e 0x4760f380350686 0x120c0bd839d02e9 0x11f423c8673067e))) (q (q (w 0x1a1433b84891252 0x47425f80b10d0e 0xd41b587550436 0x642058c65503ce) (w 0x852066c0bd019a 0x168c1a5847d05aa 0x334474868f0912 0x2142ce836b0eaa)) (q (w 0x2c432a81e7006a 0x38c2ef8096823b 0xb449f874f1142 0x424053825b0076) (w 0x6c112837d0116 0x98c28180d302ba 0xd3421f8255017a 0x86c37f801d029a))))) (q (q (q (q (w 0xd41a1850d0a86 0x474058865503ce 0x742b78256803b 0x167432a80b1023a) (w 0x3aa00ec035010a 0x832045c0ed0172 0x22c0268061058e 0x1d54060856d08c2)) (q (w 0x2c60f381ad06d6 0x2c425f80cd05e5 0x740768655006e 0x1a4a00ec0350436) (w 0xb44346403783ea 0xa2a058c0b70aa6 0x2e63b0851903d2 0x68442c8179001a))) (q (q (w 0xfec1ff81850462 0x196432d81270226 0x86c32b858d04de 0xd0c29980b70aa6) (w 0xd41b587550b96 0xcdc34840cd803a 0xd400e80cd03ce 0x164414188c6823b)) (q (w 0x49e0f383d10226 0x4440aec95b02d9 0x5d60e2885901fe 0x99413381270d26) (w 0x4740aa82e707a2 0x2dc2a980cd03ce 0x741a185430a66 0x22432d40cd89a2)))) (q (q (q (w 0x22600e80350436 0x42c08ec2371235 0x2dc2a9869b0d22 0x1d541a1850d0a86) (w 0x134400e803506d6 0x42e066832b0112 0x42c06bc15501ad 0x74066832b0112)) (q (w 0x13418d86508113 0xa7c16a830b0646 0x1ddc3ee848b0342 0x196432d865f0226) (w 0x2dc2d786570b1a 0xdac2e583430a66 0x7401a80850b3a 0x49c12e40cd8112))) (q (q (w 0x1a42085c1e702aa 0x49e0f3810b0666 0x150c00e8089019a 0x7601a83430a66) (w 0x189a044c3e30569 0x2c430882690072 0x19ca066c17b046e 0x79c0b6808901d2)) (q (w 0x7432a80cd006a 0x61603082b08113 0x79c10d871f03f9 0x644074816c8323) (w 0x79c045806b00ca 0x226044832b0caa 0x6c40a681410229 0x150c34788150a2a))))))))) (q (q (q (q (q (q (q (q (w 0x195404481e70686 0x22e0c2808a8113 0x22604480e98caa 0x506219827303e5) (w 0x64634d81bd0a79 0x24ec02680f501d5 0x6f436d86e10a6e 0xd0c29980b70aa6)) (q (w 0x68610d81c104d2 0x2f40d083410d41 0x154c10d819105ce 0x9fc34d4191816e) (w 0x1d540f380b70aa6 0x154c0ba41a186d6 0x5541a18533016e 0xf44133826505ce))) (q (q (w 0x12840d0868903ce 0x7426883e50322 0x170432a80350112 0x35c343401d8112) (w 0x1954044801d006a 0xc92044c04f003b 0x123434741758f3e 0x86c05b8553010e)) (q (w 0x64601a80890caa 0x5d60c2817501d5 0x150c076821b010e 0xd404481910686) (w 0x3b401a8174810f 0x1a240ea868e82eb 0x22432a8687010e 0x7740724087806a)))) (q (q (q (w 0x23a434782190462 0x88a072c6870d12 0x3920c8c4c70222 0xd404480870942) (w 0x21ea00ec655003a 0x463c683350022 0x21e08481b10651 0x13c32a808b0199)) (q (w 0x3fc0ae843e8113 0x9944638111032a 0x6cc1a185430caa 0x31404485cd036e) (w 0x18c00840cd846e 0x39602a86be8023 0x1a02066c0cd009d 0x8cc25f80ff12b6))) (q (q (w 0x99c132833902f6 0x197405881e705ce 0xd0c2a180890d3a 0x392066c035019a) (w 0xf4444d81e5043a 0x8c41a1853304a6 0x336066804e81cb 0x57611b81870ca9)) (q (w 0x57432e80d7009d 0x22401a80cd0d0e 0x33641284068113 0x5760a881b30db1) (w 0x4f409f883906b5 0xb4c0c9844300b2 0x16620483f30276 0x28a01fc247007d))))) (q (q (q (q (w 0x5401a88c7010e 0x21e00e83430a86 0xfa09dc0350d0d 0xd0c28683d90496) (w 0x79c042859d0b96 0xfe119836b0eaa 0x1cec3bc84bf12dd 0x113c01f86090072)) (q (w 0xd0c28684a109a2 0x21c11a801d0112 0x21e02786550276 0x125c463822f1205) (w 0x7b41f981070212 0x13c204801507c6 0xd0c2a18035010e 0x56044801d0caa))) (q (q (w 0x21e4ad84bf0cf1 0x9940ca889f087e 0x31405181130222 0x541a18543118e) (w 0x79c19b41118caa 0x110400580868277 0x99c14180ff0dc2 0x1a440aa867f07a2)) (q (w 0x44411882330276 0xd0c299803503ce 0x2e02780150caa 0x54005892f00b1) (w 0x22400e80350436 0xa141e8808a8017 0x1a1c32a81e70706 0x2e027800b006a)))) (q (q (q (w 0x2c32a88c90161 0xfe01f8698802b 0x6c40a6876505f5 0x5ec01f88150a2a) (w 0x86c32a81e704ae 0xd4005801d089e 0x11a01fc0150942 0x154c0ad80a304e2)) (q (w 0x11e1b585cb016e 0x11c1188233126d 0x195c32f811302ba 0x7422786590b1a) (w 0xdac2e583430a66 0xfc09380350016 0x14cc2a180150942 0x3a401a800b0686))) (q (q (w 0x14cc2a186550216 0xd4343800b0686 0x82401982fa807f 0x135c13e87ec8067) (w 0xcb4234843105fa 0x6e2023c249052e 0x2c3474087807e 0x22e27b868c8113)) (q (w 0x13404d820d0cc9 0x4b4194893f0542 0x3042b68047013a 0x123411785d10372) (w 0xcc19180b70aa6 0x7400a8765007e 0x2c10d88150362 0x1954044826b006a)))))) (q (q (q (q (q (w 0x195404481cb0c0e 0x1a6408e86a68067 0xcc00583430a86 0x195405b85530116) (w 0x1542d3889c8113 0x19bc472878b06a6 0x3dc21d80110ce6 0x21c34183270c52)) (q (w 0x13a40d881bb0bf2 0x1a642c8811302ba 0x14cc227869f12d2 0x2142ce83430a86) (w 0xcc32a80350016 0x11c3034011803a 0x6c40e585d104d6 0x154c246822f102a))) (q (q (w 0x3943324047816e 0x9ac24680470d0e 0xfc00e80890022 0x195401a80b70aa6) (w 0x1c3c0ba40118066 0x1a12019c3430a86 0xfe28982870662 0x6412c814d0289)) (q (w 0x3ac14280bd064a 0x150c10d818502ea 0xd407683430a1a 0x1ae2023c6550022) (w 0x1a642c88113050e 0x1a1c32a8047007e 0xd400583430a66 0xcc00a40118022)))) (q (q (q (w 0xf7401481908067 0x15a4282858b0053 0x9ac02881b3036e 0x5540bd868f0a26) (w 0x441f282370caa 0x2c1a1850d0a86 0xfe01a86870066 0x6dc2b4851b0051)) (q (w 0x35c44d82870366 0x2584289826b00a2 0x1a1c01f865d0d4e 0x14342a1801107ca) (w 0x5401a800b0686 0x8440e840158066 0x195403a868e8053 0x54008801d0016))) (q (q (w 0x2c197403381d2 0x4a4083403f8caa 0x124414e85810056 0x25444818831091e) (w 0x2c01a803f045e 0xcc008801d002a 0x263401c8510807f 0xcc01f81ad0052)) (q (w 0x74008800b0436 0x144c3474029802a 0x3f421886df0362 0x1a1c042859d0caa) (w 0x86c01482ed07ae 0x4401a800b003a 0x46321800b802a 0xb8c0d340158606))))) (q (q (q (q (w 0xa7c00ec18b0352 0x1abc0b783e70212 0x1a1434684890d0e 0xdac2e586ff0d12) (w 0xce0f18029802a 0x2bc11f871d083d 0x12a01ac0d30c0e 0x174401a804f0372)) (q (w 0x1a2434686af016e 0xa601480330022 0x541f181210c85 0x1952019c0290016) (w 0xa3c2a9854504aa 0xc0407181db04c6 0x177c3a78143012e 0x6c403d80fb1142))) (q (q (w 0x534016886705fe 0xc94122893f013e 0x49405282bd0316 0xb60f186ff0022) (w 0x269a014c0290066 0x1d5406085830fb2 0xd1c042859d06d6 0x8a43b3852e8067)) (q (w 0xec0bf82c3013e 0x2bc33982c109f6 0x1bfc055816d097e 0xe601e8790806b) (w 0x2bc27d82d50b45 0xd437f80850b3a 0xd600880ab002a 0x25f201fc0e10235)))) (q (q (q (w 0xc407d848f0792 0x5fc010809f0456 0xbc16f81890392 0xddc170803f0076) (w 0x2bc27d82c1000e 0xe40f183e10676 0x1bfc00880ab009e 0x75a017c029006a)) (q (w 0x24fc086895d0482 0xc6092824d057a 0xbfc433807b0401 0xc9449f818b02c2) (w 0x2ac09282bd0062 0xa401786ff0022 0xb82014c02f005a 0x6b4076807106ee))) (q (q (w 0xbfa016c029002a 0xc0c0c2802f864a 0x3b4321802d024a 0x1d62014c00b0052) (w 0xf8c090402d9086 0xbe37f802e8063 0x8ec41c885d0539 0x19dc0198686806b)) (q (w 0x13ec16a86550912 0x1bfc057806f0ce6 0xce00884bd0072 0xcc00a8039099d) (w 0xac01f40338022 0xfe01482eb020e 0xa72023c9950059 0xb7c0a580210926))))))) (q (q (q (q (q (q (w 0x11c01f80af09f6 0x78c03783e10072 0x4401986ff0052 0xa94231816a8067) (w 0xfc37f818a807f 0xf8c1658281104e 0xcc0928029002a 0x268c2a940158022)) (q (w 0x6c414f872d0522 0x1bfc49f801d013e 0x78c0dc80690ce6 0x54127822f024a) (w 0x7600880290066 0x5a40a183170319 0x74204807711b6 0xcc0928015049e))) (q (q (w 0xba00ec0290022 0x3b401981e3024a 0x54005801d0c86 0x7648c8130802b) (w 0x16bc32a86890d0a 0x1a3400a841d016e 0xbe041878e8053 0xa40d680810f21)) (q (w 0xc8c26140298022 0x43f881550c4a 0x1a142448687037a 0xa432a86890d1a) (w 0x600a836b0b96 0x196434d801d0d21 0x2200ec0b70b5e 0x1b840ab8657005e)))) (q (q (q (w 0xc1400e820702f2 0x18d40ce8961061e 0x1340318067037e 0xd0c29980290002) (w 0x600880ab002a 0x155a00ec01d0d39 0x2bc34486850e5a 0xbe0088015013e)) (q (w 0xbc350807f0151 0xa400e80010caa 0x31c2f34001802a 0x243e6861c803b) (w 0x15a4134802f931a 0x3ac05280bd003a 0x5434380ed013e 0x601480110002))) (q (q (w 0x4400080670e65 0x1102000c0110156 0x6cc17b401d8702 0x201430085d3047a) (w 0x1a3c135848d0ee2 0x1a3420e844f097a 0x154c00a81e30053 0x195400080b70ba2)) (q (w 0x9ac21b81348003 0x1094312804f0d1e 0x55405784fb05aa 0x16741a186870d0a) (w 0x19540058033810a 0xfe00a80110002 0x18c023c41702e1 0x401f804b809a))))) (q (q (q (q (w 0x20543cc4001802a 0x40558010807f 0x19c1bb80ea8003 0x3b40d686430f22) (w 0x462000c00b0002 0x2254102853304ca 0x181a028c1bd0686 0x9ac242809f0bb2)) (q (w 0x12f405786550d1e 0x1560f1868d0022 0x17bc0d883f90f19 0x8fc11080a3083e) (w 0x1a2404f80cf0c0e 0x1a34343815500a2 0xf9400a800b0caa 0x6008800100aa))) (q (q (w 0x1a1c344815500a1 0x8e434740518016 0x1a1c1a18155009e 0x3ba034c00b0caa) (w 0x21fc004406f813e 0x3b4055806f014a 0x2c00080718c86 0x1d610381408003)) (q (w 0x6c443688690a55 0x1ee2048581065a 0x12f4040c5c10029 0x110406188a2810f) (w 0xa340b98647037a 0x22600a800b0c92 0x7e447d40398072 0x18cc42c848304a2)))) (q (q (q (w 0x225411788f50212 0x14cc044820b040a 0xe400080150686 0x92c0be80728117) (w 0x4cc1788093045e 0xdc27683cd00f2 0x1a4c33e89630d36 0x172c2ce80390116)) (q (w 0x12841a1836b010a 0x19540438089002a 0xde04084d10002 0xde01b804f0101) (w 0x5401cc0510ca9 0xde043803707ca 0x39c2a985710711 0x21ac19085ef053e))) (q (q (w 0xc2437d800905ca 0x1a3c33b80a5068e 0x78c05786730caa 0xdc00a84c9097a) (w 0xca039c0110156 0x44055800b0096 0xce03980150caa 0x12e0d8876d0fbd)) (q (w 0xf8c25381090881 0x8bc24789028103 0x9ac03d802310e6 0x12c040804f0d1e) (w 0x1a1c0aa803307ca 0x2c01b80730caa 0x2c0388001002a 0x5600588b28003)))))) (q (q (q (q (q (w 0x1c9c303823f0951 0x8e34686af013e 0xc4019c1cf0f21 0x2c3218023024a) (w 0x5433980b70b8e 0x17415540318d12 0x6c40e3822f0bde 0x12f43478815091a)) (q (w 0x114c0d24037814a 0xe5425f868f102a 0xf9c047835f0cee 0x195434282a30912) (w 0x2dc2a980010cca 0xdac2e580c10af2 0xf8c18a404b8d0e 0x154c01880370096))) (q (q (w 0x1a2400a8673016e 0x400586430caa 0x8fc04f86068063 0x17610286430097) (w 0x2408487cd0169 0x82c16e88f5023e 0x405286650d12 0x142038c00b0c86)) (q (w 0x1a3403883e5097a 0x8bc134861d00ba 0xd0c10288950a66 0xc432a86890b82) (w 0x8c47d40318016 0x2c32180b70b8e 0x156c01b86868047 0x13c347834300fe)))) (q (q (q (w 0xc401184a10caa 0x8e344800b0c86 0x8c018804f0b81 0x1dc42cd84228047) (w 0x534027868f11d2 0x1a1c1eb82bd0362 0xf7c15b8065054a 0x49405580af0012)) (q (w 0x190c0008655014a 0xde01180310016 0xdc01183e50071 0x24f2011c03103c6) (w 0x2940174031814a 0x2ac04f80ef01b6 0xde0058643005f 0x58c08340238046))) (q (q (w 0x1dc092824d07c6 0x8c20480110596 0x14604f80108073 0x181c13584850bb1) (w 0x17632a868d0d1e 0x1a3434782f50c0d 0xab2032c5530caa 0x10840d881150862)) (q (w 0x25e416c80a3029a 0x181c33b8687047e 0x199434686850912 0x440118051097e) (w 0x154000855f0f0a 0x60c20183e680a3 0xa8c2a7815305de 0x1224343826b100a))))) (q (q (q (q (w 0x199434686850d1e 0x4405786730caa 0x1b1405b85d10aa6 0x144000855f0f0a) (w 0xd8414a405180aa 0x136423b8057113e 0x9b4242881504d6 0x109c16b84bf0d1e)) (q (w 0x1a14244868702aa 0x171c32a86650d1a 0x1e1436280b70ba2 0x41b587550abe) (w 0x1a1a02ac0510992 0x19dc014848912ae 0x154c01186550cca 0x157c3c280b70ba2))) (q (q (w 0xa602880550002 0x1461f180af0629 0x4402881250065 0x172014c0290002) (w 0x4425f809f015e 0x5540d186308067 0x19dc30e832704d2 0xcc01480310caa)) (q (w 0x11a018c0110156 0x17bc02981bb007e 0xa401886550cca 0x2ac49e40298002) (w 0x190c052809f131a 0xce00580290063 0xa4005806f0c85 0x42419440298066)))) (q (q (q (w 0x205415181b107da 0x199434284890d1e 0x1b143c8819b0caa 0x12fc05786730abe) (w 0x4401c80010992 0xce0148023006e 0x1994342808f0ced 0x19cc01fc0c10af2)) (q (w 0xe40008033002a 0x132402340338052 0x1f342f7867700a6 0x19943428009011e) (w 0x405280c10af2 0x165a01cc0af0ce6 0x200c1e986390746 0x6bc1f18429097a))) (q (q (w 0xe420480090f9a 0xa4011809f015e 0xcc0008011014a 0x188201cc0110156) (w 0x4332404780f2 0xb3c10782dc80a3 0x14e011884d096a 0x144029839503e1)) (q (w 0x19cc062822f00a3 0x12f42648503015e 0x1714023861e80ab 0x157c3c280b70aa6) (w 0x19941af8684808f 0x3141178053072a 0x5433984bf0a06 0xe401980110002)))))))) (q (q (q (q (q (q (w 0x11c32a40538052 0x1284011844f045e 0x11c09180c4808f 0x2bc3398051045e) (w 0xcc01c805500a6 0xce01b80110052 0x12fc1f180af0355 0xcc01480010992)) (q (w 0x10a405f40478046 0x140c26781ab04a6 0x5401180010092 0xe40198011008e) (w 0x6e4000c0370052 0x27c0278064802b 0xa605b80110002 0x1bc014800b0061))) (q (q (w 0x2e00580290c86 0x46c052819b0555 0x205424681b1045e 0x78c00a825f006e) (w 0x154c01180110002 0x13c347800b016e 0x1a2005c6550002 0x2c000803703c6)) (q (w 0x2005c4cb0003 0x3640004011899a 0x8e06a8000802b 0x2014c0cb0001) (w 0x1304000403181a2 0xde13080008067 0x201cc2c50001 0x59c000404782be)))) (q (q (q (w 0x13e0b280008093 0x2028c2790001 0x183c00040538e4a 0x15e0fd800080ab) (w 0x202ec2b30001 0xb6c00040658b76 0x1be256800080d3 0x2038c2770001)) (q (w 0x7c0004073845a 0x1de18c8000803f 0x203cc7230001 0x74c000407b91f2) (w 0x20638a800080ff 0x2021c0430001 0x37c000408583ee 0x21e1f5868e8003))) (q (q (w 0x6023800100f1 0x1bfc016801b03fd 0x2c01f807f00ee 0xe403f86730022) (w 0x27c396852e805b 0xe401fc6770ce6 0x1de016801100fe 0xaaa024c0490f21)) (q (w 0x98c03e8079814a 0x1f60248085006e 0x7c0d88177006d 0x2ac03e405d80ba) (w 0x1dc016804900ba 0x235c03580088093 0xc401180a30362 0xc403c8001045e))))) (q (q (q (q (w 0x1dc01680490046 0x1f5a000c02d005e 0xb6341861b0aee 0xac02a808d0535) (w 0xc740378107031e 0x2c019803907c6 0xae400440498002 0xc40118001008e)) (q (w 0xc603880548047 0x187202ec06100d1 0x1a1c34786890a42 0x174400880310e9a) (w 0x404019800b016e 0x10c08280470046 0xc601c800100fe 0x18613186b30c85))) (q (q (w 0x76c06486e30c81 0x1a3c2428061006e 0x19cc1a185430066 0x454084868d0022) (w 0x1fc02180470056 0x15402881488057 0x9ec004802b0132 0x66c011805d0092)) (q (w 0x10c0828101008e 0xe4018807f0002 0x1bfc1f180168047 0x10c02382bd0016) (w 0x4011812500fe 0x1d434c40018072 0x8c410f40238d22 0x544066402b83be)))) (q (q (q (w 0xc618384e9026e 0x2e2007c00f0c05 0x65c2e680a30272 0x172c4af8755001a) (w 0xac007815106d6 0x361a185430226 0x67c0de83a70061 0x150c299802b001a)) (q (w 0x172c4af82bf0686 0x36089860306d6 0x22540e281bd0049 0xd0c29980b70aa6) (w 0x9cc47481f2801f 0x81444a81bd040e 0x405b85af0942 0x4ac081860a804b))) (q (q (w 0x4102822f00e6 0xc619a89668057 0xabc09581030cd5 0x7bc25c404380e6) (w 0xa4c33887cf045e 0xd0c05b855b0b5e 0x2b421d80330002 0x11e339800b07c6)) (q (w 0x12615b834501e1 0x15602d833d01d5 0x2c1f180490001 0x43a023c04706fe) (w 0x2c1f180470032 0x405082cc8033 0x7bc0f540198032 0x6405b85af068a)))))) (q (q (q (q (q (w 0xcc000800b07c6 0xb241ce855c8033 0x19c411780a7044e 0x11e1a1855b0876) (w 0x190c02ec3d50d0d 0x225410280230cca 0x11c3398689037a 0x16bc01984a10022)) (q (w 0x400c800b016e 0x40c18884b4808f 0x1c030c0570cc6 0x98c1178037119e) (w 0x244182830f029a 0x402386350032 0x8bc0308036800f 0xc14187814d04c6))) (q (q (w 0x18d400380050122 0x160008019008e 0xa434480871129 0x160198001000a) (w 0x2c34480250d1d 0x1a22003c03307ca 0xcc00280070056 0x17ea002c0050156)) (q (w 0x8d4309860d093e 0xba432740198ce2 0x6603d80a10032 0xdc02b866309f9) (w 0x940a6801c804b 0xc141878263045e 0x442f080190c6a 0x1400083430ab6)))) (q (q (q (w 0x2200cc033000e 0x1efc013401d80aa 0x169439f83d90c86 0x2040da80bb01ea) (w 0xc3c11780090016 0xcc00c801d060a 0x6600380050002 0x1a1c30182a7001d)) (q (w 0x2c01183810c86 0x22540de8205040e 0x19cc01980b70b5e 0x1c2508001014e) (w 0x1e00c86890106 0x6c00580110eb1 0x1c001c00300da 0x9d430d4005800a))) (q (q (w 0x1a242ac88950d06 0x2b433980330e9a 0x14c00a8029017a 0xda002c001000a) (w 0x4241158859029a 0x814131822f00e6 0xd0c2998001112a 0x2ac02980050d12)) (q (w 0x1243424005800a 0x6b40de830700ca 0x3ac009804d0c86 0x14000868901da) (w 0x18c38f898c800f 0x1c00cc081001f 0x1407680eb0026 0x3bc04e8052800f))))) (q (q (w 0xbc003401b8052 0x1a22002c0050036 0x1e00080050386 0x4102804b0d19) (w 0x163448007000a 0x42403280170d09 0x14cc0de8307033e 0x1340d680010686)) (w 0x6c32180ed01d6 0xbc00c8689000a 0x3b400d80eb0026 0x5800a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,1695879),(2,1966195),(5,235),(6,307043890308155385178979950624),(7,932323747209199649),(8,219),(10,1794203),(13,1269793),(15,16711606451),(16,1728719),(20,1286299),(22,792357795512762158821604253728),(23,1499169),(24,72845418363030383189123208),(25,253),(26,623997044324401698825708150899),(27,103366039781530),(28,114),(30,14698537099),(31,1117012568718106739),(32,936862535705043083),(33,5111783787106052029029867001372719),(34,119861129666648),(39,11611234443),(40,12684992669),(41,1269894),(42,963870386151366795),(44,76473745654668521614262319),(46,70726403662511355594203183),(47,579425458335449234233570484240),(61,13892821137),(64,13892845707),(74,544998782669348889),(96,428),(110,623996741244247920398138277975),(121,1441182120482643985),(139,15436816583),(151,76171219020307545581469743),(163,1121515067826962569),(167,132505044304017),(172,12684034080),(192,5839142982),(213,623997044324473768516387455091),(214,1761313),(215,75264524642109967228846224),(257,616566985868110800645122334872),(267,37783175096033157212463183),(272,30789479956497),(297,4026925088),(324,32342566095827116572925966),(329,8523413684433464639535),(332,69823804979453883109654575),(347,8523413693231168536710),(360,1441218405239021600),(374,623997044324487282064853745711),(380,113813212414094),(390,75263749811297729922900116),(393,1504245711217672206),(405,704545),(417,432),(448,126456051392551),(463,79168595681312),(480,9298244509316563935374),(485,138553297944732),(490,34760565381070958293868591),(497,15705333875),(501,10470006845),(541,14429692049),(580,128658296430691),(595,1121528813870399654),(599,8486466158589753491595),(637,8486466158039661658246),(673,3547447),(684,517964540790104090),(685,3547457),(694,3514703),(734,623996742093032377856596476104),(742,66524144861216),(763,96723215973965194959642656),(767,136351656902713),(817,1103481976277581939),(821,9298280537012527595635),(893,80273946493006),(904,16644489273),(911,10268786822),(918,136353804386393),(924,68722698223645),(934,138553096110173),(950,114912857038895),(953,170427993604121),(968,1499274),(1000,563016481593032760),(1052,136903762043084),(1053,1121523315976560841),(1059,11806461172968749006865),(1075,114363102224523),(1137,119860592730187),(1187,1121528812259319953),(1222,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1e000805905d9 0x190c30383810ee5 0x1c05083430a86 0x14000800b07c6) (w 0x122410b8686802f 0xcc34786650cee 0x2c02a83e3035e 0x4400b86730012)) (q (w 0x1743424017800a 0xf8c00386650c86 0x5c05386730016 0x88a00bc0050002) (w 0x173447183130332 0x1a3438886430d0e 0x4149829f0cca 0xd0c2a180c10ada))) (q (q (w 0x2c1f180170022 0x17bc21d83ea8033 0x1a1c42382d1001a 0x1a3432186850912) (w 0xd0c2ad80010032 0xada006c00b002e 0xe7a00cc033025e 0x34388800900aa)) (q (w 0x181a006c0170002 0x19cc3468643012a 0x5c0068099014e 0x19cc39680dc801b) (w 0xf5434281ab013a 0xcc00880ad0ce6 0x190c00583e30d0e 0x14000800d0cca)))) (q (q (q (w 0xda00bc0af001b 0x1e44083804f02b2 0x8bc1208243003e 0xf8c00081ab0086) (w 0x14006800b0066 0x4400b803f002e 0x3600680ab001a 0x5e32180f30c0d)) (q (w 0x41c01a82130619 0x16f44a381470062 0xf402083cb053a 0x45c1c880a70012) (w 0x28419a814f0552 0xf8c14c807b00c6 0xcb401a401d8002 0xdc0278867020e))) (q (q (w 0x12d425c8663082a 0x884129822f04c6 0x45c004805f0376 0x41f18299053e) (w 0x1bec17c4023814e 0xc2401183931072 0x2c0028033003a 0x860068021014e)) (q (w 0x28401085ff073d 0x140008033003a 0x190200ec00d0016 0x6040088347005a) (w 0x53c075829f01f2 0xd0c2ad807b00c6 0x1db439c40218ce6 0xaec18f868f0c3a))))) (q (q (q (q (w 0x8e07583c101ea 0x2cc01180670e3d 0x26400b85ee8047 0xf8c00080070046) (w 0xcc01083430ab6 0x340058005003a 0x20407a861c800f 0x42fb82750012)) (q (w 0x1401083430ab6 0xcc00680070d1e 0x1a3200bc01d0166 0x26439685ff0fa2) (w 0x74003868f002e 0xe00680030066 0x102411482030cd5 0x112003c4a71076))) (q (q (w 0x14407d40178e5a 0x90c19a8037020e 0x10c257803b0482 0x7c00383c109f6) (w 0x2040338033002e 0x4057809f0f22 0x2c00883e3000a 0xc0558003001a)) (q (w 0x1d342ac86768007 0x2b40298002800f 0x19cc0198006801b 0xc00a8029017a) (w 0x16c4c64003801a 0x6400240078012 0x3ac00583e30026 0x400181ad01da)))) (q (q (w 0x29404f8006800b 0x3b40758013000a 0xa2434240058006 0x134321832b0cca) (w 0x1401780ed01d6 0xc000800b0d0e 0x3a000c0030036 0x3b404080eb0026)) (q (w 0xe400180010036 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,Z2655,Z3924⟩,⟨Z404,(R Z1550 u96 96),(R Z2962 u123 123),Z4131⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3325,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),Z2171,Z3738,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R (R (R Z1364 u11 11) u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨(R u79 (R u75 Z545 75) 79),Z1752,Z3071,Z4163⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z3498,Z952⟩,⟨(R (R Z1155 u31 31) u55 55),Z2269,Z3806,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z277,Z1424,Z2782,Z4040⟩,⟨Z637,(R u34 Z1811 34),(R u127 (R u125 Z3154 125) 127),Z637⟩,⟨(R u82 Z1000 82),Z2067,Z3578,(R u82 Z1000 82)⟩,⟨(R u32 Z1197 32),Z2362,Z3848,(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1494 u95 95),Z2901,Z4103⟩,⟨Z721,Z1892,(R u125 Z3211 125),Z721⟩,⟨Z1052,(R u34 Z2122 34),Z3635,Z1052⟩,⟨Z1242,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1303 18),Z2678,Z3934⟩,⟨(R u75 (R u65 Z434 65) 75),(R u32 (R Z1627 u31 31) 32),(R Z2989 u50 50),(R (R Z4137 u48 48) u112 112)⟩,⟨Z917,Z1958,Z3335,Z917⟩,⟨(R u82 Z1113 82),(R (R Z2196 u11 11) u59 59),Z3765,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u75 Z1375 75),(R u125 Z2731 125),Z3960⟩,⟨(R u75 Z554 75),Z1777,(R Z3096 u59 59),(R u75 Z554 75)⟩,⟨(R Z964 u81 81),Z2018,Z3524,(R Z964 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2283,Z3813,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1441 u96 96),(R Z2801 u114 114),Z4046⟩,⟨(R u79 Z646 79),(R u98 Z1828 98),(R u127 (R u125 Z3164 125) 127),(R u79 Z646 79)⟩,⟨(R u82 Z1011 82),Z2080,Z3593,(R u82 Z1011 82)⟩,⟨Z1211,(R Z2376 u112 112),Z3860,Z1211⟩⟩,⟨⟨Z342,(R u32 Z1503 32),(R (R Z2909 u119 119) u128 128),Z4109⟩,⟨(R u79 (R u75 Z755 75) 79),(R Z1901 u97 97),(R u63 Z3235 63),(R u79 (R u75 Z755 75) 79)⟩,⟨Z1064,(R u98 Z2145 98),Z3683,Z1064⟩,⟨Z1251,(R (R Z2616 u55 55) u59 59),Z3896,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),Z2682,Z3938⟩,⟨(R u75 (R u65 Z447 65) 75),(R u32 (R Z1631 u31 31) 32),Z2995,Z4153⟩,⟨Z934,(R Z1983 u55 55),Z3384,Z934⟩,⟨Z1126,(R u75 Z2211 75),Z3789,Z1126⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1395 32),Z2753,Z4028⟩,⟨(R u75 Z558 75),Z1790,(R (R Z3118 u123 123) u128 128),(R u75 Z558 75)⟩,⟨(R u18 Z971 18),Z2043,Z3542,(R u18 Z971 18)⟩,⟨Z1182,(R Z2300 u61 61),Z3829,Z1182⟩⟩,⟨⟨Z306,Z1452,Z2872,Z4053⟩,⟨(R u79 Z656 79),(R u98 Z1839 98),Z3177,(R u79 Z656 79)⟩,⟨Z1027,Z2093,Z3613,Z1027⟩,⟨Z1218,(R u63 Z2394 63),Z3873,Z1218⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1513 32),Z2920,Z4114⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),(R u63 (R u32 Z3268 32) 63),(R u32 Z791 32)⟩,⟨(R Z1074 u81 81),(R u98 Z2154 98),Z3716,(R Z1074 u81 81)⟩,⟨Z1264,(R (R Z2641 u119 119) u123 123),Z3912,Z1264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1337,(R Z2697 u114 114),Z3949⟩,⟨(R u79 (R u75 Z539 75) 79),(R u98 Z1736 98),Z3007,Z4157⟩,⟨(R Z941 u17 17),(R (R Z2005 u111 111) u119 119),Z3491,(R Z941 u17 17)⟩,⟨Z1135,Z2252,Z3800,Z1135⟩⟩,⟨⟨(R u65 Z238 65),Z1404,(R Z2776 u50 50),Z4032⟩,⟨(R u75 Z597 75),(R Z1795 u97 97),(R (R Z3122 u123 123) u128 128),(R u75 Z597 75)⟩,⟨(R u18 Z985 18),Z2056,Z3572,(R u18 Z985 18)⟩,⟨Z1188,Z2320,Z3837,Z1188⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z4060⟩,⟨(R u79 Z660 79),Z1866,(R Z3200 u61 61),(R u79 Z660 79)⟩,⟨Z1043,(R Z2114 u97 97),Z3617,Z1043⟩,⟨(R Z1234 u96 96),Z2499,Z3880,(R Z1234 u96 96)⟩⟩,⟨⟨Z395,Z1534,(R (R Z2934 u59 59) u61 61),Z4127⟩,⟨(R u79 Z808 79),(R u98 Z1932 98),Z3317,(R u79 Z808 79)⟩,⟨(R u18 Z1081 18),(R u98 Z2161 98),Z3722,(R u18 Z1081 18)⟩,⟨Z1274,Z2647,Z3917,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2656,Z3928⟩,⟨Z406,(R u32 Z1617 32),Z2965,Z4132⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3327,(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),(R Z2191 u59 59),Z3739,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨(R u75 Z547 75),Z1763,(R Z3092 u59 59),Z4164⟩,⟨Z960,Z2011,Z3505,Z960⟩,⟨Z1156,(R Z2271 u112 112),Z3808,Z1156⟩⟩,⟨⟨Z281,Z1429,Z2793,(R (R Z4041 u48 48) u112 112)⟩,⟨Z638,(R u34 Z1813 34),(R u127 (R u125 Z3161 125) 127),Z638⟩,⟨(R u82 Z1007 82),Z2070,Z3579,(R u82 Z1007 82)⟩,⟨(R u32 Z1199 32),Z2364,Z3849,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,Z2904,Z4104⟩,⟨Z722,Z1893,(R u125 Z3212 125),Z722⟩,⟨Z1053,(R u34 Z2125 34),Z3639,Z1053⟩,⟨Z1245,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),Z2679,Z3935⟩,⟨(R u65 Z437 65),(R u32 (R Z1628 u31 31) 32),(R Z2991 u50 50),(R (R Z4138 u48 48) u112 112)⟩,⟨Z922,Z1971,Z3337,Z922⟩,⟨(R u82 Z1114 82),Z2198,Z3774,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u75 Z1381 75),(R u125 Z2735 125),Z4017⟩,⟨(R u79 (R u75 Z555 75) 79),Z1778,Z3111,(R u79 (R u75 Z555 75) 79)⟩,⟨(R Z966 u81 81),Z2021,Z3536,(R Z966 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2294,Z3817,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1443 u96 96),(R Z2802 u114 114),Z4047⟩,⟨(R u79 Z647 79),(R u98 Z1829 98),(R u127 (R u125 Z3165 125) 127),(R u79 Z647 79)⟩,⟨(R u82 Z1012 82),Z2083,Z3594,(R u82 Z1012 82)⟩,⟨Z1212,(R Z2378 u112 112),Z3861,Z1212⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1504 32),(R (R Z2910 u119 119) u128 128),Z4111⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1903 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1065,(R u98 Z2148 98),Z3684,Z1065⟩,⟨Z1254,(R (R Z2619 u55 55) u59 59),Z3901,Z1254⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R u82 Z1328 82),Z2690,Z3939⟩,⟨Z504,(R u34 Z1719 34),Z3001,Z4154⟩,⟨Z935,(R Z1984 u55 55),Z3437,Z935⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3791,Z1129⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1399 32),Z2755,Z4029⟩,⟨(R u75 Z562 75),Z1791,(R (R Z3119 u123 123) u128 128),(R u75 Z562 75)⟩,⟨(R u18 Z972 18),Z2044,Z3543,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),(R Z2302 u61 61),Z3830,(R u32 Z1184 32)⟩⟩,⟨⟨Z310,Z1464,Z2878,Z4055⟩,⟨(R u79 Z657 79),(R u98 Z1841 98),Z3194,(R u79 Z657 79)⟩,⟨Z1032,Z2094,Z3614,Z1032⟩,⟨Z1224,(R u63 Z2396 63),Z3874,Z1224⟩⟩,⟨⟨Z353,(R u32 Z1515 32),Z2921,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u32 Z794 32),(R u34 Z1916 34),(R u63 Z3269 63),(R u32 Z794 32)⟩,⟨(R Z1075 u81 81),(R u98 Z2157 98),Z3718,(R Z1075 u81 81)⟩,⟨Z1265,(R (R Z2642 u119 119) u123 123),Z3913,Z1265⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1341,(R Z2699 u114 114),Z3951⟩,⟨(R u75 Z542 75),(R u98 Z1739 98),(R Z3012 u114 114),Z4158⟩,⟨Z948,(R Z2006 u111 111),Z3493,Z948⟩,⟨(R (R Z1151 u31 31) u55 55),Z2257,Z3801,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1407 32),(R Z2778 u50 50),Z4033⟩,⟨(R u75 Z598 75),(R Z1796 u97 97),(R u127 (R u125 Z3151 125) 127),(R u75 Z598 75)⟩,⟨(R u82 Z997 82),(R Z2059 u112 112),Z3574,(R u82 Z997 82)⟩,⟨(R u32 Z1190 32),(R Z2324 u111 111),Z3840,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z4061⟩,⟨Z671,Z1872,(R Z3201 u61 61),Z671⟩,⟨(R Z1044 u17 17),(R Z2115 u97 97),Z3619,(R Z1044 u17 17)⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3881,Z1235⟩⟩,⟨⟨Z399,Z1535,(R (R Z2935 u59 59) u61 61),Z4128⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1936 98),Z3318,(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3724,(R u18 Z1083 18)⟩,⟨(R Z1285 u81 81),Z2652,Z3918,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),(R Z2671 u50 50),Z3930⟩,⟨(R u1 Z423 1),(R u32 Z1618 32),Z2966,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3328,(R u82 Z910 82)⟩,⟨(R u82 Z1108 82),(R (R Z2193 u11 11) u59 59),Z3756,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3958⟩,⟨(R u79 (R u75 Z550 75) 79),Z1765,(R Z3093 u59 59),Z4165⟩,⟨Z961,Z2014,Z3517,Z961⟩,⟨Z1161,Z2276,Z3809,Z1161⟩⟩,⟨⟨Z293,Z1430,Z2794,Z4044⟩,⟨(R Z640 u15 15),(R u98 Z1826 98),(R u127 (R u125 Z3162 125) 127),(R Z640 u15 15)⟩,⟨(R u82 Z1009 82),Z2074,Z3589,(R u82 Z1009 82)⟩,⟨(R u32 Z1200 32),Z2374,Z3854,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1501 32),(R (R Z2906 u119 119) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z723,Z1894,(R u125 Z3213 125),Z723⟩,⟨Z1057,(R u34 Z2128 34),Z3641,Z1057⟩,⟨Z1247,Z2594,Z3886,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),Z2680,Z3936⟩,⟨(R u75 (R u65 Z443 65) 75),(R u32 (R Z1629 u31 31) 32),Z2992,(R (R Z4139 u48 48) u112 112)⟩,⟨Z924,(R Z1979 u55 55),Z3339,Z924⟩,⟨(R u82 Z1115 82),(R u75 Z2200 75),Z3786,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),Z2736,Z4018⟩,⟨(R u79 (R u75 Z556 75) 79),Z1780,Z3112,(R u79 (R u75 Z556 75) 79)⟩,⟨(R Z967 u81 81),Z2040,Z3539,(R Z967 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3823,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R Z1445 u96 96),(R Z2804 u114 114),Z4048⟩,⟨(R u79 Z648 79),(R u98 Z1836 98),(R u127 (R u125 Z3166 125) 127),(R u79 Z648 79)⟩,⟨Z1023,(R Z2086 u33 33),Z3595,Z1023⟩,⟨Z1214,(R Z2379 u112 112),Z3866,Z1214⟩⟩,⟨⟨(R u79 Z344 79),Z1507,(R Z2911 u128 128),Z4112⟩,⟨Z777,Z1905,(R u63 Z3265 63),Z777⟩,⟨(R Z1071 u81 81),(R u98 Z2151 98),Z3686,(R Z1071 u81 81)⟩,⟨(R Z1259 u17 17),(R (R Z2620 u55 55) u59 59),Z3902,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),Z2691,Z3944⟩,⟨(R Z506 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3003,Z4155⟩,⟨Z936,Z1985,Z3446,Z936⟩,⟨Z1130,Z2223,Z3792,Z1130⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1400 32),Z2757,Z4030⟩,⟨(R Z590 u11 11),Z1792,(R (R Z3120 u123 123) u128 128),(R Z590 u11 11)⟩,⟨(R u18 Z981 18),Z2047,Z3553,(R u18 Z981 18)⟩,⟨Z1185,(R u125 Z2310 125),Z3833,Z1185⟩⟩,⟨⟨Z316,(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u79 Z658 79),Z1852,Z3197,(R u79 Z658 79)⟩,⟨Z1038,(R Z2111 u97 97),Z3615,Z1038⟩,⟨Z1227,(R u63 Z2399 63),Z3875,Z1227⟩⟩,⟨⟨Z359,(R u32 Z1516 32),Z2922,Z4119⟩,⟨(R u79 Z804 79),(R u34 Z1917 34),(R u63 (R u32 Z3271 32) 63),(R u79 Z804 79)⟩,⟨Z1076,(R u98 Z2158 98),Z3719,Z1076⟩,⟨Z1267,(R (R Z2645 u119 119) u123 123),Z3914,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1343,Z2700,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u79 (R u75 Z543 75) 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3015 u114 114),Z4160⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),Z3495,Z950⟩,⟨(R (R Z1153 u31 31) u55 55),Z2259,Z3803,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,(R u32 Z1412 32),(R Z2779 u50 50),Z4034⟩,⟨Z618,(R u34 Z1801 34),(R u127 (R u125 Z3152 125) 127),Z618⟩,⟨(R u82 Z998 82),(R Z2063 u112 112),Z3575,(R u82 Z998 82)⟩,⟨(R u32 Z1191 32),Z2329,Z3845,(R u32 Z1191 32)⟩⟩,⟨⟨Z329,(R u125 Z1482 125),Z2897,Z4063⟩,⟨Z681,Z1880,(R u125 Z3208 125),Z681⟩,⟨(R Z1046 u17 17),(R Z2116 u97 97),Z3620,(R Z1046 u17 17)⟩,⟨Z1236,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3882,Z1236⟩⟩,⟨⟨Z400,Z1546,(R (R Z2938 u59 59) u61 61),Z4129⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),Z3319,(R u18 Z891 18)⟩,⟨(R u18 Z1089 18),Z2166,Z3735,(R u18 Z1089 18)⟩,⟨(R Z1286 u81 81),Z2653,Z3922,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1299 18),(R Z2673 u50 50),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u1 Z424 1),(R u32 Z1623 32),Z2969,(R (R Z4136 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1955,Z3333,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1109 82),(R (R Z2195 u11 11) u59 59),Z3763,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u75 Z1370 75),(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨(R u79 (R u75 Z551 75) 79),Z1766,(R Z3094 u59 59),Z4167⟩,⟨Z962,Z2017,Z3521,Z962⟩,⟨Z1167,Z2281,Z3810,Z1167⟩⟩,⟨⟨(R Z295 u66 66),Z1436,Z2795,Z4045⟩,⟨(R u79 Z645 79),(R u98 Z1827 98),(R u127 (R u125 Z3163 125) 127),(R u79 Z645 79)⟩,⟨(R u82 Z1010 82),Z2076,Z3591,(R u82 Z1010 82)⟩,⟨(R u32 Z1202 32),Z2375,Z3858,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1502 32),(R (R Z2907 u119 119) u128 128),Z4108⟩,⟨(R u79 (R u75 Z751 75) 79),(R Z1899 u97 97),(R Z3229 u128 128),(R u79 (R u75 Z751 75) 79)⟩,⟨Z1063,(R u34 Z2134 34),Z3682,Z1063⟩,⟨Z1248,(R (R Z2615 u55 55) u59 59),Z3895,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),Z2681,Z3937⟩,⟨(R u75 (R u65 Z446 65) 75),(R u32 (R Z1630 u31 31) 32),Z2994,(R (R Z4140 u48 48) u112 112)⟩,⟨Z926,(R Z1982 u55 55),Z3341,Z926⟩,⟨(R u82 Z1120 82),(R u75 Z2205 75),Z3787,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R u125 Z2744 125),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u79 (R u75 Z557 75) 79),Z1789,Z3117,(R u79 (R u75 Z557 75) 79)⟩,⟨(R Z969 u81 81),Z2041,Z3540,(R Z969 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3826,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z303,Z1447,Z2859,Z4049⟩,⟨Z653,(R u98 Z1837 98),(R u125 Z3175 125),Z653⟩,⟨Z1025,Z2091,Z3596,Z1025⟩,⟨Z1215,(R Z2381 u112 112),Z3868,Z1215⟩⟩,⟨⟨Z345,Z1510,Z2912,Z4113⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),(R u63 Z3266 63),(R u32 Z789 32)⟩,⟨(R Z1072 u81 81),(R u98 Z2152 98),Z3706,(R Z1072 u81 81)⟩,⟨Z1262,Z2630,(R (R Z3909 u48 48) u112 112),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R Z2696 u114 114),Z3945⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z3004,Z4156⟩,⟨Z937,Z1991,Z3488,Z937⟩,⟨Z1132,Z2233,Z3799,Z1132⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1401 32),Z2762,Z4031⟩,⟨(R u75 Z594 75),(R Z1794 u97 97),(R Z3121 u123 123),(R u75 Z594 75)⟩,⟨(R u18 Z983 18),Z2053,Z3560,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),(R u125 Z2319 125),Z3835,(R u32 Z1187 32)⟩⟩,⟨⟨Z319,(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z4059⟩,⟨(R u79 Z659 79),Z1855,(R Z3199 u61 61),(R u79 Z659 79)⟩,⟨Z1039,(R Z2112 u97 97),Z3616,Z1039⟩,⟨(R Z1229 u96 96),Z2488,Z3879,(R Z1229 u96 96)⟩⟩,⟨⟨Z382,Z1532,(R (R Z2933 u59 59) u61 61),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u79 Z805 79),(R u34 Z1922 34),(R u63 (R u32 Z3273 32) 63),(R u79 Z805 79)⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3721,(R u18 Z1077 18)⟩,⟨Z1273,(R (R Z2646 u119 119) u123 123),Z3916,Z1273⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z1363 u31 31) u59 59),Z2719,Z3955⟩,⟨(R u79 (R u75 Z544 75) 79),Z1746,(R Z3016 u114 114),Z4161⟩,⟨Z951,(R (R Z2009 u111 111) u119 119),Z3496,Z951⟩,⟨(R (R Z1154 u31 31) u55 55),Z2265,Z3805,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z276,(R u32 Z1413 32),Z2781,Z4038⟩,⟨Z628,(R u34 Z1802 34),(R u127 (R u125 Z3153 125) 127),Z628⟩,⟨(R u82 Z999 82),Z2064,Z3577,(R u82 Z999 82)⟩,⟨Z1192,Z2339,Z3847,Z1192⟩⟩,⟨⟨Z330,(R u125 Z1491 125),Z2898,Z4064⟩,⟨Z719,Z1882,(R u125 Z3209 125),Z719⟩,⟨Z1051,Z2117,Z3632,Z1051⟩,⟨Z1239,Z2525,Z3883,Z1239⟩⟩,⟨⟨Z402,(R Z1548 u96 96),(R u125 Z2955 125),Z4130⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1938 98),Z3323,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),Z2170,Z3737,(R u18 Z1094 18)⟩,⟨(R Z1287 u81 81),Z2654,Z3923,(R Z1287 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
